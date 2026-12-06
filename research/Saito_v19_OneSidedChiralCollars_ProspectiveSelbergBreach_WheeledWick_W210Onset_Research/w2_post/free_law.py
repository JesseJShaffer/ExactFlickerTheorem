"""Optimize log charge within a certified common rail/incidence mass budget."""
from physical_law import *
from residual_atoms import rounded
from cone_plugin import saturated
from scipy.linalg import eigh
from scipy.optimize._highspy._core import _Highs
def free(n,b,iters):
    verify_seal();j=Mixed(n,b);es=j.es;Bint=matrix(n,b,es)[1];B=np.array([[z/S for z in r]for r in Bint]);q=len(j.dr);R=ROOT/'w2'/'seeds'
    bits={d:sum(1<<i for i,e in enumerate(es) if d%e==0) for d in j.by}
    ks=[(r,bits[d])for d,r in j.dr];fs=sorted({a for _,a in ks});idx={v:i for i,v in enumerate(fs)}
    pats=np.array([[int(v>>i&1)for i in range(len(es))]for v in fs],float)
    price=[(ln(n*n)[0]-ln(d)[1])/S for d,r in j.dr];nf=len(fs);y0=q;w0=q+nf
    known=set(ks)
    hs=coordinates(n);table={h:sum(1<<i for i,e in enumerate(es)if h%e==0)for h in set(hs)if gcd(h,b)==1}
    for k,h in enumerate(hs):
        if h in table:known.add(((n*n+1+k)%j.top,table[h]))
    # Add admissible residual directions. Only the final exact cone check
    # controls acceptance, independently of the search dictionary.
    types=sorted(known);tid={v:i for i,v in enumerate(types)};ti=w0+len(types);nc=ti+1
    raw=[];ub=[];lb=[]
    def row(a,l,u):raw.append(a);lb.append(l);ub.append(u)
    for h,sc,co in j.raw:row({i:v/sc for i,v in co.items()},-np.inf,h/sc)
    fmap=defaultdict(dict);gmap=defaultdict(dict)
    for i,(r,k)in enumerate(ks):fmap[k][i]=price[i];gmap[r,k][i]=1
    for k,a in fmap.items():a[y0+idx[k]]=-1;row(a,0,0)
    for k,a in gmap.items():a[w0+tid[k]]=-1;row(a,-np.inf,0)
    baseidx={e:i for i,e in enumerate(es)}
    for (m,r),(axes,M) in j.matrices.items():
        ids=[(w0+i,k)for i,(rail,k)in enumerate(types)if rail%m==r];seen=set()
        from math import lcm
        for i,e in enumerate(axes):
            for jj,f in enumerate(axes[:i+1]):
                if M[i][jj] is None:continue
                group=lcm(e,f)
                if group in seen:continue
                seen.add(group);mask=(1<<baseidx[e])|(1<<baseidx[f]);rhs=M[i][jj]
                row({u:1 for u,k in ids if (k&mask)==mask},rhs,rhs)
    ind=[];val=[];ptr=[0]
    for a in raw:ind.extend(a);val.extend(a.values());ptr.append(len(ind))
    A=csr_matrix((val,ind,ptr),shape=(len(raw),nc)).tocsc();h=_Highs();h.setOptionValue('threads',1);h.setOptionValue('output_flag',False);h.setOptionValue('dual_feasibility_tolerance',1e-8)
    m=len(raw);h.addRows(m,np.array(lb),np.array(ub),0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    h.addCols(nc,np.array([0]*(nc-1)+[-1.]),np.zeros(nc),np.array(j.cap+[np.inf]*(nf+len(types))+[3],float),A.nnz,A.indptr,A.indices,A.data)
    # Matrix B is checked and used only to propose scalar ray constraints.
    eig,V=eigh(B);Y=V/np.sqrt(np.maximum(1.e-8,eig))
    rays=list(Y.T);best=10;out=HERE/'seeds'/f'NF{n}_{b}.bin'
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
            scale=1<<44;x={i:min(j.cap[i]*scale,max(0,int(v*scale)))for i,v in enumerate(z[:q])if v*scale>=1}
            eta=F(1)
            for rhs,_,co in j.raw:
                used=sum(v*x.get(i,0)for i,v in co.items())
                if used:eta=min(eta,F(rhs*scale,used))
            den=1<<46;u=None
            for frac in (F(99999999,100000000),F(999999,1000000),F(9999,10000),F(999,1000),F(99,100)):
                factor=eta*frac*den/scale;xs={i:v*factor.numerator//factor.denominator for i,v in x.items() if v*factor>=1}
                tmp=out.with_suffix('.trial');pack(tmp,[den,[[i,format(v,'x')]for i,v in xs.items()]])
                try:_,xx,_=rounded(j,j.stdv,tmp)
                except ValueError:continue
                u=generalized_upper(Bint,mixed_matrix(j,xx));break
            if u and u<best:best=float(u);tmp.replace(out);print('cert',n,b,it,best,flush=True)
            elif tmp.exists():tmp.unlink()
        if best<1 or z[ti]-t<5.e-7:break
        rays=[Y@U[:,i]for i in range(min(5,len(ev)))if ev[i]<z[ti]-1.e-7]
if __name__=='__main__':
    for a in sys.argv[1:]:
        n,b,i=map(int,a.split('/'));free(n,b,i)
