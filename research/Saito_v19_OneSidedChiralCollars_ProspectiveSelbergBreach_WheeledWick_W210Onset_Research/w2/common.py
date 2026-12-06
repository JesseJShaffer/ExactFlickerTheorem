"""Propose and rigorously reprice a common mixed law against a single feasible head law."""
from selector import *
from scipy.optimize import linprog
from scipy.sparse import hstack,vstack
def reprice(j,path):
    den,record=unpack(path);x={u:F(int(z),den) for u,z in record}
    if min(x.values(),default=0)<0 or any(z>j.cap[u]for u,z in x.items()):raise ValueError('common mixture cap')
    nd=common_den(x.values());num={i:int(z*nd)for i,z in x.items()}
    if any(sum(c*num.get(i,0)for i,c in co.items())>rhs*nd for rhs,unit,co in j.raw):raise ValueError('common mixture resource')
    passed,total=j.cone(x)
    if passed!=total:raise ValueError('common mixture cone')
    return x
def search(j,B,path,iters=24):
    n=len(j.dr);p=len(j.es)
    bb=np.array([[z/S for z in rr]for rr in B]); 
    ps={d:[i for i,e in enumerate(j.es)if d%e==0]for d in j.by}
    log=np.array([(ln(j.n*j.n)[0]-ln(d)[1])/S for d,r in j.dr])
    mat=np.array([[int(i in ps[d])for d,r in j.dr]for i in range(p)],dtype=float)
    best=-1
    if path.exists():return
    rays=[np.eye(p)[i]for i in range(p)]
    for _ in range(iters):
        idx=[];ind=[0];val=[];rhs=[]
        for ra,unit,co in j.raw:
            for i,v in co.items():idx.append(i);val.append(v/unit)
            rhs.append(ra/unit);ind.append(len(val))
        for v in rays:
            a=(v@mat)**2*log;K=v@bb@v
            for i in np.flatnonzero(a):idx.append(i);val.append(-a[i])
            idx.append(n);val.append(K);ind.append(len(val));rhs.append(0)
        A=csr_matrix((val,idx,ind),shape=(len(rhs),n+1))
        res=linprog([0]*n+[-1],A_ub=A,b_ub=rhs,bounds=[(0,k)for k in j.cap]+[(0,4)],method='highs')
        if not res.success:raise ArithmeticError(res.message)
        mass=res.x[:-1];t=res.x[-1]
        den=1<<32;xx={i:F(int(z*den),den)for i,z in enumerate(mass)if z*den>=1}
        num={i:int(v*den)for i,v in xx.items()};factor=F(1)
        for ra,unit,co in j.raw:
            take=sum(num.get(i,0)*c for i,c in co.items())
            if take:factor=min(factor,F(ra*den,take))
        bad=j.badblocks(xx)
        # A reliable global safe shrink with exact final audit; minimizing damage
        # per row is a proposal only and cannot affect the eventual enclosure.
        if bad:
            de,acc=j.residuals(xx);top=1.
            for m,r,sub in j.blocklist:
                _,gr=j.matrices[m,r];R=acc[m,r];M=np.array([[gr[i][k]for k in sub]for i in sub],float)
                X=M-np.array([[R[i][k]/de for k in sub]for i in sub])
                vals,U=eigh(M);ix=vals>max(1.,vals[-1])*1e-11
                if np.any(ix):
                    A0=U[:,ix]/np.sqrt(vals[ix]);top=max(top,eigh(A0.T@X@A0,eigvals_only=True)[-1])
            factor=min(factor,F(max(1,int((1<<38)/top)-50),1<<38))
        gm=(mat*(mass*log))@mat.T
        vals,U=eigh(gm-t*bb)
        rays.extend([U[:,k]for k in range(min(8,p))if vals[k]<-1e-7])
        for _,m,r,es,v in bad[:15]:j.square(m,r,v,es)
        val=t*float(factor)
        # Optimize the actual worst generalized direction at this candidate.
        try:test=1/eigh(bb,gm,eigvals_only=True)[-1]*float(factor)
        except Exception:test=-1
        if test>best:
            den=1<<44;packed={i:int(z*factor*den)for i,z in xx.items()}
            for tries in range(7):
                xs={i:F(v,den)for i,v in packed.items()if v}
                ok,total=j.cone(xs)
                if ok==total:break
                den*=2
            else:continue
            score=test/(1<<tries)
            if score>best:
                best=score;pack(path,[den,sorted(packed.items())])
        if not bad and len(vals) and vals[0]>-1e-7:break
    if not path.exists():raise ArithmeticError('common SPD search has no regular mass')
