"""Optimize log charge within a certified common rail/incidence mass budget."""
from physical_law import *
from residual_atoms import rounded
from cone_plugin import saturated
from scipy.linalg import eigh
from scipy.optimize._highspy._core import _Highs
def steer(n,b,iters):
    verify_seal();j=Mixed(n,b);es=j.es;Bint=matrix(n,b,es)[1];B=np.array([[z/S for z in r]for r in Bint]);q=len(j.dr);R=ROOT/'w2'/'seeds'
    source={}
    for tag in ('K','Q','H','N','NV'):
        p=R/f'{tag}{n}_{b}.bin'
        if p.exists():
            fun=rounded if tag in ('N','NV')else verify
            source[p.name]=fun(j,j.stdv,p)[1]
    sat=saturated(j,j.stdv)
    if sat:source['saturated']=sat[1]
    p=HERE/'seeds'/f'KR{n}_{b}.bin'
    if p.exists():source[p.name]=verify(j,j.stdv,p)[1]
    if not source:return
    bits={d:sum(1<<i for i,e in enumerate(es)if d%e==0)for d in j.by}
    ks=[(r,bits[d])for d,r in j.dr];fs=sorted({a for r,a in ks});idx={v:i for i,v in enumerate(fs)};pats=np.array([[int(v>>i&1)for i in range(len(es))]for v in fs],float)
    price=[(ln(n*n)[0]-ln(d)[1])/S for d,r in j.dr]
    # Mixture variables allow mass to be donated by any convex combination of
    # already certified primal laws, while keeping each raw Gram residual PSD.
    supplies=[]
    for x in source.values():
        v=defaultdict(F)
        for i,z in x.items():v[ks[i]]+=z
        supplies.append(v)
    # Include the full opened physical incidence supply, including smooth and
    # target contributions, and the residual factors of the earlier exact
    # primal laws. Reassigning either supply within its rail and incidence
    # pattern can only decrease each observed unweighted allocation Gram.
    labels=coordinates(n);phys=defaultdict(F)
    def signature(h):return sum(1<<k for k,e in enumerate(es)if h%e==0)
    cacheh={h:signature(h)for h in set(labels)if gcd(h,b)==1}
    for offset,h in enumerate(labels):
        if h in cacheh:phys[(n*n+1+offset)%j.top,cacheh[h]]+=1
    supplies.append(phys)
    from budget import unpack
    for ind,(name,law) in enumerate(source.items()):
        if not name.startswith(('K','H','Q')):continue
        pp=(R if not name.startswith('KR')else HERE/'seeds')/name
        if not pp.exists():continue
        den0,arr,parts=unpack(pp)
        if not parts:continue
        m0=int(den0,16);ext=defaultdict(F,supplies[ind])
        for h,rail,z in parts:ext[rail,signature(h)]+=F(int(z,16),m0)
        supplies.append(ext)
    nf=len(fs);ns=len(supplies);y0=q;w0=q+nf;ti=w0+ns;nc=ti+1
    raw=[];ub=[];lb=[]
    def row(a,l,u):raw.append(a);lb.append(l);ub.append(u)
    for h,sc,co in j.raw:row({i:v/sc for i,v in co.items()},-np.inf,h/sc)
    fmap=defaultdict(dict);gmap=defaultdict(dict)
    for i,(r,k)in enumerate(ks):fmap[k][i]=price[i];gmap[r,k][i]=1
    for k,a in fmap.items():a[y0+idx[k]]=-1;row(a,0,0)
    for k,a in gmap.items():
        for t,sup in enumerate(supplies):
            if sup[k]:a[w0+t]=-float(sup[k])
        row(a,-np.inf,0)
    row({w0+t:1 for t in range(ns)},1,1)
    ind=[];val=[];ptr=[0]
    for a in raw:ind.extend(a);val.extend(a.values());ptr.append(len(ind))
    A=csr_matrix((val,ind,ptr),shape=(len(raw),nc)).tocsc();h=_Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False);h.setOptionValue('dual_feasibility_tolerance',1e-8)
    m=len(raw);h.addRows(m,np.array(lb),np.array(ub),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    h.addCols(nc,np.array([0]*(nc-1)+[-1.]),np.zeros(nc),np.array(j.cap+[np.inf]*nf+[1]*ns+[3],float),A.nnz,A.indptr,A.indices,A.data)
    # Matrix B is checked and used only to propose scalar ray constraints.
    eig,V=eigh(B);Y=V/np.sqrt(np.maximum(1.e-8,eig))
    rays=list(Y.T);best=10;out=HERE/'seeds'/f'NT{n}_{b}.bin'
    if out.exists():
        _,x,_=rounded(j,j.stdv,out);u=generalized_upper(Bint,mixed_matrix(j,x));best=float(u)if u is not None else 10
    for it in range(iters):
        for v in rays:
            a=(pats@v)**2;w=v@B@v
            inds=np.array([y0+i for i,z in enumerate(a)if z>1e-18]+[ti],dtype='int32');vals=np.array([-z for z in a if z>1e-18]+[w]);h.addRow(-np.inf,0.,len(inds),inds,vals)
        h.run()
        if h.getModelStatus()!=MS.kOptimal:print('LP-status',n,b,it,h.getModelStatus(),flush=True);break
        z=h.getSolution().col_value;G=(pats.T*np.array(z[y0:w0]))@pats
        ev,U=eigh(Y.T@G@Y);t=min(z[ti],ev[0]);print('mix LP',n,b,it,z[ti],t,flush=True)
        if t>1/best+1e-8:
            scale=1<<42;ws=[max(0,round(a*scale))for a in z[w0:ti]];ws[np.argmax(ws)]+=scale-sum(ws)
            accum=defaultdict(int);x={i:min(j.cap[i]*scale,max(0,int(v*scale)))for i,v in enumerate(z[:q])if v*scale>=1}
            for i,v in x.items():accum[ks[i]]+=v
            eta=F(1)
            for rhs,_,co in j.raw:
                used=sum(v*x.get(i,0)for i,v in co.items())
                if used:eta=min(eta,F(rhs*scale,used))
            allow={k:sum(w*supply[k]for w,supply in zip(ws,supplies))for k in accum}
            for i in list(x):
                if allow[ks[i]]==0:x.pop(i)
            for k,used in accum.items():
                if used and allow[k]>0:eta=min(eta,allow[k]/used)
            x={i:v*eta.numerator//eta.denominator for i,v in x.items() if v*eta>=1};tmp=out.with_suffix('.trial');pack(tmp,[scale,[[i,format(v,'x')]for i,v in x.items()]])
            _,xx,_=rounded(j,j.stdv,tmp);u=generalized_upper(Bint,mixed_matrix(j,xx))
            if u and u<best:best=float(u);tmp.replace(out);print('cert',n,b,it,best,flush=True)
            elif tmp.exists():tmp.unlink()
        if best<1 or z[ti]-t<5.e-7:break
        rays=[Y@U[:,i]for i in range(min(5,len(ev)))if ev[i]<z[ti]-1.e-7]
if __name__=='__main__':
    for a in sys.argv[1:]:
        n,b,i=map(int,a.split('/'));steer(n,b,i)
