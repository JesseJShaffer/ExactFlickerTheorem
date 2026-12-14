"""Source-only common-law certificates from convex mixtures of feasible head and resource laws."""
from selector import *
from scipy.optimize import linprog
def head_proof_verified(data,path):
    den,xx,yy=unpack(path);den=int(den,16);xx=[(j,int(z,16))for j,z in xx]
    _,rhs,A,ids,_=data;marks=[0]*len(rhs)
    for j,v in xx:
        if v<=0:raise ArithmeticError('nonpositive head witness')
        for i in A.indices[A.indptr[j]:A.indptr[j+1]]:marks[i]+=v
    if not all(k==den*int(r)for k,r in zip(marks,rhs)):raise ArithmeticError('inconsistent head witness')
    return den,xx,[]
def mix_matrix(mats,counts,upper):
    total=sum(counts);p=len(mats[0]);assert min(counts)>=0 and total
    return [[(ceildiv(sum(z*m[i][j]for z,m in zip(counts,mats)),total) if upper else sum(z*m[i][j]for z,m in zip(counts,mats))//total) for j in range(p)]for i in range(p)]
def exact_mix(mats,counts):
    return [[sum(z*m[i][j]for z,m in zip(counts,mats))for j in range(len(mats[0]))]for i in range(len(mats[0]))]
def rep(n,b,data,gdict,path):
    names,gs,hc,gc=unpack(path);R=HERE/'seeds';es=list(divisor_amp(n,b)[1])
    mats=[head_matrix(n,b,es,data[3],head_proof_verified(data,R/k))for k in names]
    if min(hc+gc)<0 or sum(hc)!=sum(gc) or sum(hc)==0:raise ValueError('convex law')
    B=exact_mix(mats,hc);G=exact_mix([gdict[k]for k in gs],gc)
    u=generalized_upper(B,G)
    if u is None:raise ArithmeticError('singular mixture')
    return u
def discover(n,b,data,gdict,path):
    es=list(divisor_amp(n,b)[1]);R=HERE/'seeds';p=len(es)
    names=[z.name for z in sorted(R.glob(f'{n}_*_p2_4-8*.bin'))if '4-8-9'not in z.name]
    mats=[head_matrix(n,b,es,data[3],head_proof_verified(data,R/k))for k in names]
    gs=list(gdict);gg=[gdict[k]for k in gs];A=np.array([[[v/S for v in rr] for rr in m]for m in mats]);G=np.array([[[v/S for v in rr] for rr in m]for m in gg])
    h=len(names);g=len(gs);v=[np.eye(p)[i]for i in range(p)]
    E=np.zeros((2,h+g+1));E[0,:h]=1;E[1,h:h+g]=1;bounds=[(0,1)]*(h+g)+[(None,None)]
    best=None;u=1.;cand=None
    for _ in range(36):
        M=np.array([list(np.einsum('i,aij,j->a',z,A,z))+list(-u*np.einsum('i,aij,j->a',z,G,z))+[1.]for z in v])
        sol=linprog([0]*(h+g)+[-1],A_ub=M,b_ub=np.zeros(len(M)),A_eq=E,b_eq=[1,1],bounds=bounds,method='highs')
        if not sol.success:break
        w=sol.x;B=np.einsum('a,aij->ij',w[:h],A);C=np.einsum('a,aij->ij',w[h:h+g],G)
        try:ev,U=eigh(B,C);score=ev[-1]
        except Exception:score=1e8
        if best is None or score<best:
            best=score;cand=w.copy()
        ev,U=eigh(u*C-B);v.extend([U[:,i]for i in range(min(3,p))])
        if ev[0]>-1e-7:
            if best is None or best>1e4:break
            u=max(0,best-1e-5);v=[]
            v.extend(np.eye(p))
    if cand is None:return
    def rational(w):
        den=1<<26;out=[max(0,round(a*den))for a in w];k=np.argmax(out);out[k]+=den-sum(out);return out
    hcs=rational(cand[:h]);gcs=rational(cand[h:h+g])
    hh=[i for i,k in enumerate(hcs)if k];gg=[i for i,k in enumerate(gcs)if k]
    if best is not None and best<5:
        pack(path,[[names[i]for i in hh],[gs[i]for i in gg],[hcs[i]for i in hh],[gcs[i]for i in gg]])
