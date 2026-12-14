"""Construct and check uniform strict no-separation certificates without enumerating selectors."""
from global_safe import *
from scipy.linalg import solve_triangular
SEP=WIT/'separation'
def cone_search(j,safe,cycles):
    k=len(j.es);d=len(j.ds);z=len(safe);J=j.J;M=np.array(j.M,dtype=float)
    B=[np.array([[v/S for v in r]for r in H])for H in safe]
    # Whitening only proposes separating directions. Accepted inequalities
    # are checked by two independent full integer inertia tests at the end.
    L=np.linalg.cholesky(M);Linv=solve_triangular(L,np.eye(k),lower=True);A=J@Linv.T
    C=[Linv@H@Linv.T for H in B];fees=np.array([x/S for x,y in j.lens])
    cap=j.cap;groups=[('head',v) for v in np.eye(k)];basis=j.stdv
    base=[];rhs=[]
    for den,r,co in j.raw:
        base.append(co);rhs.append((den,r))
    ptr=[0];ids=[];vv=[];yr=[]
    for co,(den,r) in zip(base,rhs):
        for i,v in co.items():ids.append(i);vv.append(v/den)
        ptr.append(len(ids));yr.append(r/den)
    ground=csr_matrix((vv,ids,ptr),shape=(len(yr),d+z+1))
    x=best=None;bestquality=-1e30
    # Keep a small interior reserve in both cones to permit downward quantization.
    for it in range(cycles):
        cuts=[];rhs2=[]
        for typ,v in groups:
            a=(A@v)**2
            if typ=='head':
                cuts.append(np.r_[-a*fees,[v@H@v for H in C],1]);rhs2.append(0)
            else:cuts.append(np.r_[a,[0]*z,0]);rhs2.append(.999)
        mat=vstack([ground,csr_matrix(np.asarray(cuts))],format='csr')
        eq=csr_matrix((np.ones(z),(np.zeros(z,dtype=int),np.arange(d,d+z))),shape=(1,d+z+1))
        res=linprog(np.r_[np.zeros(d+z),-1],A_ub=mat,b_ub=yr+rhs2,A_eq=eq,b_eq=[1],bounds=[(0,c)for c in cap]+[(0,1)]*z+[(-30,30)],method='highs',options={'threads':1})
        if not res.success:break
        x=res.x[:d];w=res.x[d:d+z]
        G=A.T@(A*(x*fees)[:,None]);X=A.T@(A*x[:,None]);H=sum(val*cc for val,cc in zip(w,C))
        sx=eigh(X,eigvals_only=True)[-1];shrink=1/max(1,sx)
        ev=eigh(shrink*G-H,eigvals_only=True)[0]
        if ev>bestquality:
            bestquality=ev;best=(x.copy(),w.copy(),shrink)
        if ev>.002:break
        for typ,mat in [('head',G-H),('cap',np.eye(k)-X)]:
            ev,v=eigh(mat);take=min(8,k)
            for i in range(take):
                if typ=='head' and ev[i] < res.x[-1]-1e-8 or typ=='cap' and ev[i]<.001-1e-8:groups.append((typ,v[:,i]))
    if best is None:return None
    x,w,shrink=best;den=1<<45;aa=[min(c*den,max(0,int(u*den*shrink*(1-1e-8))))for c,u in zip(cap,x)]
    eta=F(1)
    for _,r,co in j.raw:
        use=sum(c*aa[i]for i,c in co.items())
        if use:eta=min(eta,F(r*den,use))
    aa=[int(u*eta)for u in aa];ww=[int(np.clip(x,0,1)*den)for x in w];ww[np.argmax(ww)]+=den-sum(ww)
    return dict(x=aa,weight=ww,den=den)
def one(n,b,disc,spd,cycles=80):
    j=Joint(n,b)
    file=SEP/f'{n}_{b}.dat'
    if not disc and not file.exists():return None
    # All four optimal standard head laws satisfy the same raw divisor equalities.
    mats=[]
    for base in (1,2,6,30):
        den,x=standard_law(n,base);mats.append(law_matrix(n,b,j.es,den,x))
    if disc:
        wt=cone_search(j,mats,cycles)
        if wt is None:return None
    else:wt=read_wit(file)
    den=wt['den'];x=wt['x'];w=wt['weight'];assert len(w)==4 and sum(w)==den and min(w)>=0
    if not admissible(j,x,den,spd):
        if disc:return None
        raise AssertionError('invalid resources')
    # Componentwise rounding of matrix entries need not preserve PSD. Use the
    # exact integer weighted sum below for the actual global proof.
    Hi=[[sum(w[t]*mat[i][k]for t,mat in enumerate(mats)) for k in range(len(j.es))]for i in range(len(j.es))]
    G=matrix_sum(j,x,[lo for lo,hi in j.lens])
    if not spd.check(G):return None
    if not spd.check([[u-v for u,v in zip(r,s)]for r,s in zip(G,Hi)]):return None
    hi_float=np.array([[u/(den*S)for u in r]for r in Hi]);g_float=np.array([[u/(den*S)for u in r]for r in G])
    top=math.ceil(eigh(hi_float,g_float,eigvals_only=True)[-1]*10**7)+2
    while not spd.check([[top*u-10**7*v for u,v in zip(r,s)]for r,s in zip(G,Hi)]):top+=1
    assert top<10**7
    if disc:write_wit(file,wt)
    return dict(N=n,base=b,global_ratio_upper_tick66=-ticks(-F(top,10**7)),full_positive_definite=True,weighted_head_laws=4)
def main(ns,disc=False,cycles=80):
    s=Inertia();rows=[]
    try:
        base=json.loads((ROOT/'receipts/selberg_global_safe.json').read_bytes())['rows']
        for w in base:
            n,b=w['N'],w['base']
            if n not in ns or (w['upper_tick66']or 1<<90)<T:continue
            z=one(n,b,disc,s,cycles)
            if z:rows.append(z)
            print(n,b,z and z['global_ratio_upper_tick66']/T,flush=True)
    finally:s.close()
    if not disc:dump(ROOT/'receipts/selberg_separation.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,design='post-seal, using head-law and mixed-law witnesses verified on the raw support'))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--discover',action='store_true');p.add_argument('--cycles',type=int,default=80);p.add_argument('ns',type=int,nargs='*');a=p.parse_args();main(a.ns or [128,256,512,1024,2048,4096,8192,16384,32768],a.discover,a.cycles)
