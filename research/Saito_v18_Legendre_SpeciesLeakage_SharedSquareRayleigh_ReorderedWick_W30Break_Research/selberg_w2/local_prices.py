"""Re-use a certified harmonic basis for prospective nearby-selector optimization."""
from optimize import *
from scipy.sparse import csr_matrix
sys.path.insert(0,str(Path(__file__).resolve().parent/'primal_extra'))
from lift_vectors import NumericLU
from triangular_basis import triangular
def local(n,b):
    j=Joint(n,b);data=assemble(n,'buf1');low,hi,ids,logs,A=data;q=2*n
    sd=ROOT/'selberg_w2/primal_extra'
    seed=json.loads((sd/'basis_seeds'/f'{n}_{b}_buf1.dat').read_bytes())
    packed=zlib.decompress((sd/'verified_vectors'/f'{n}_{b}_buf1.dat').read_bytes()).decode().splitlines()
    xd=int(packed[0],16);xx=np.array([int(u,16)/xd for u in packed[1].split()])
    ixs={h:i for i,h in enumerate(ids)};rows=[r-1 for r in seed['d']];cols=[ixs[h]for h in seed['h']]
    ar=A[rows,:].tocsc();zz=triangular(q)[rows,:][:,rows].tocsr();C=(zz@ar[:,cols].astype('int32')).tocsc();C.eliminate_zeros()
    sm=[k for k,i in enumerate(cols)if ids[i]<=n];ix={r+1:i for i,r in enumerate(rows)};sr=[ix[ids[cols[k]]]for k in sm]
    rs=set(sr);cs=set(sm);ir=[k for k in range(len(rows))if k not in rs];ic=[k for k in range(len(cols))if k not in cs]
    H=C[sr,:][:,ic].tocsr();E=C[ir,:][:,ic].tocsr();lu=NumericLU(E.T)
    es=j.es
    vals=[];ind=[];ptr=[0];ei={e:i for i,e in enumerate(es)}
    for k,h in enumerate(ids):
        dd=[ei[int(d)+1]for d in A.indices[A.indptr[k]:A.indptr[k+1]]if int(d)+1 in ei] if gcd(h,b)==1 else []
        ind+=dd;ptr.append(len(ind))
    Z=csr_matrix((np.ones(len(ind)),ind,ptr),shape=(len(ids),len(es)))
    logs_def=np.array([(ln(hi)[0]-z[1])/S for z in logs]);logs_pos=np.array([(ln(n*n)[0]-z[1])/S for z in logs])
    rhs=np.array([j.s.row(i+1)for i in rows])
    B=(Z[cols,:].T@(Z[cols,:].multiply((xx*logs_pos[cols])[:,None]))).toarray()
    M=np.array(j.M)
    st=np.array(j.stdv)/j.stdv[0]
    j.train(j.stdv,2);x=j.numeric(j.stdv)[0]
    G=j.J.T@(j.J*(x*np.array([u/S for _,u in j.lens]))[:,None])
    _,vec=eigh(B,G+1e-10*np.eye(len(es)));end=vec[:,-1]/vec[0,-1]
    def prices(w):
        costs=(Z@w)**2*logs_def
        bs=costs[cols];r=bs[ic]-H.T@bs[sm];z=lu.solve(np.asarray(r));yp=np.zeros(len(rows))
        yp[sr]=bs[sm];yp[ir]=z;y=zz.T@yp
        val=(np.dot(y,rhs)-q*max(0.,np.max(ar.T@y-costs))+(w@M@w)*(ln(n*n)[0]-ln(hi)[1])/S)
        return val,y
    val=float(st@B@st)/(st@G@st);best=-1;keep=None
    for t in (0.,.01,.05,.125,.25,.5,1.):
        w=st+t*(end-st)
        try: g=j.numeric([round(s*2**25)for s in w])[0]
        except ArithmeticError: continue
        gv=np.dot((j.J@w)**2*(np.array([u/S for _,u in j.lens])),g)
        bv,y=prices(w)
        if bv/gv>best:best=bv/gv;keep=(t,w,y)
    lu.close()
    if keep is None:return None,0
    t,w,y=keep
    if not t:return None,0
    v=list(comp([round(c*2**26)for c in w]));ww=np.array(v,dtype=float)/v[0]
    # Transfer deficit prices to direct log(L/h) prices, debit the worst full-domain residual.
    D=S*v[0]**2;grid=1<<132
    wv=dict(zip(es,v));law={}
    for e,ve in wv.items():
        for f,vf in wv.items():
            for t,sg in mobwheel(b):
                dd=t*lcm(e,f);law[dd]=law.get(dd,0)+sg*ve*vf
    dy=[0]*q
    for r,yy in zip(rows,y):dy[r]=int(yy*grid)
    delta=ln(n*n)[0]-ln(hi)[1]
    for dd,cc in law.items():dy[dd-1]+=delta*cc*grid//D
    Bproof,yp=Heads(n,b,j).cert(v,dy);j.train(v,2);(gl,gh),basis=j.solve(v)
    wt=dict(v=v,yp=yp,g=basis);file=ROOT/'selberg_w2/witness'/f'opt_{n}_{b}.dat'
    # Compare only to the exact standard bound and capped upper certificates.
    ref=json.loads((sd/'bounds'/f'{n}_{b}_buf1.json').read_bytes());den,_,_,_,hs=standard(j.s,b)
    refB=F(int(ref['lower_tick66']),T)*hs/(den**2);stdcase=Joint(n,b);gw=read_wit(ROOT/'selberg_w2/witness'/f'std_{n}_{b}.dat')['g']
    for c in gw['cuts']:stdcase.add_square(c)
    _,refG=stdcase.price(stdcase.stdv,gw)
    if Bproof/gh>refB/refG:
        write_wit(file,wt);return float(Bproof/gh),float(refB/refG)
    return False,float(refB/refG)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for b in ((1,2,6,30)if n<=8192 else (6,30)):
            print(n,b,local(n,b),flush=True)
