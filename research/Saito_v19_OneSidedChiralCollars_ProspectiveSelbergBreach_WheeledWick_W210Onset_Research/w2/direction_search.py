"""Reuse LP bases while searching normalized fixed directions, followed by exact repricing."""
from converse_search import *
from scipy.optimize._highspy._core import _Highs
from scipy.optimize import minimize
def model(A,lower,upper,cap):
    A=A.tocsc();m,n=A.shape;h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.addRows(m,np.asarray(lower,float),np.asarray(upper,float),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    h.addCols(n,np.zeros(n),np.zeros(n),np.array(cap,float),A.nnz,A.indptr,A.indices,A.data.astype(float))
    return h
def rawmixed(j):
    cols=[];vals=[];ptr=[0];bs=[]
    for rhs,unit,co in j.raw:
        bs.append(rhs/unit);cols.extend(co);vals.extend(k/unit for k in co.values());ptr.append(len(cols))
    return model(csr_matrix((vals,cols,ptr),shape=(len(bs),len(j.cap))),[-np.inf]*len(bs),bs,j.cap)
def price(h,c):
    h.changeColsCost(len(c),np.arange(len(c),dtype='int32'),c);h.run()
    if h.getModelStatus()!=MS.kOptimal:raise ArithmeticError(h.getModelStatus())
    return np.array(h.getSolution().col_value)
def search(n,b,folder):
    t0=__import__('time').monotonic();j=Mixed(n,b);es=j.es;D=design(n,'p2',(4,8));defs,rs,A,hs,_=D;R=HERE/'seeds'
    cp=R/f'R{n}_{b}.bin'
    if not cp.exists():cp=R/f'G{n}_{b}.bin'
    cuts,bas=unpack(cp)
    for m,r,axes,vec in cuts:j.square(m,r,vec,axes)
    Bp=model(A,rs,rs,[np.inf]*len(hs));Gp=rawmixed(j);dr=[d for d,r in j.dr]
    bgeo=np.array([[int(h%e==0)for e in es]if gcd(h,b)==1 else [0]*len(es)for h in hs],float)
    ggeo=np.array([[int(d%e==0)for e in es]for d in dr],float)
    wlo=lambda ds:np.array([(ln(n*n)[0]-ln(d)[1])/S for d in ds])
    bl=wlo(hs);gl=wlo(dr);best=[0.,None]
    def objective(a):
        v=np.r_[1.,a];bo=bgeo@v;go=ggeo@v;bc=bo*bo*bl;gc=go*go*gl;mu=price(Bp,bc);xx=price(Gp,-gc)
        bv=bc@mu;gv=gc@xx;val=bv/gv
        if val>best[0]:best[:]=[val,v.copy()]
        grad=2*(bgeo.T@(mu*bl*bo)-val*ggeo.T@(xx*gl*go))/gv
        return -val,-grad[1:]
    start=np.array([v/j.stdv[0]for v in j.stdv]);starters=[start]
    dp=R/f'D{n}_{b}.bin'
    if dp.exists():
        vv=unpack(dp);starters.append(np.array([x/vv[0]for x in vv]))
    uv=R/f'UV{n}_{b}.bin'
    if uv.exists():
        names,keys,hc,gc=unpack(uv);M=exact_mix([head_matrix(n,b,es,hs,head_proof_verified(D,R/k))for k in names],hc)
        gg=[]
        for k in keys:
            if k=='saturated':x=saturated(j,j.stdv)[1]
            elif k=='saturated_alternate':x=saturated(j,unpack(dp))[1]
            else:x=rv(j,j.stdv,R/k)[1]
            gg.append(mixed_matrix(j,x))
        G=exact_mix(gg,gc)
        B=np.array([[v/(sum(hc)*S)for v in row]for row in M]);G=np.array([[v/(sum(gc)*S)for v in row]for row in G]);ev,U=eigh(B,G)
        for v in U.T[-3:]:
            if abs(v[0])>1e-8:
                u=v/v[0]; starters.extend([u,.5*(u+start)])
    for k,v in enumerate(starters):
        optimize=minimize(objective,v[1:],jac=True,method='L-BFGS-B',bounds=[(-30,30)]*(len(v)-1),options={'maxiter':35,'maxls':15,'ftol':1e-12,'gtol':1e-8})
        print('direction',n,b,k,best[0],optimize.nfev,flush=True)
    z=[int(round(s*(1<<26)))for s in best[1]];folder=Path(folder);folder.mkdir(exist_ok=True)
    output=folder/f'{n}_{b}.json';output.write_text(json.dumps(z));print('best',n,b,best[0],__import__('time').monotonic()-t0,flush=True)
    return z
if __name__=='__main__':
    for a in __import__('sys').argv[1:]:
        n,b=map(int,a.split('/'));search(n,b,'/tmp/v19dir')
