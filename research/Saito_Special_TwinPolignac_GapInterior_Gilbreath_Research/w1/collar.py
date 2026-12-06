"""Two-arm T2_SYM LP with shared address compatibility, exact moments and certificate checks."""
from support import *
from collections import defaultdict
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog
def smooth_range(lo,hi,z,W):
    ps=[p for p in primes(z) if W%p]
    def gen(a,i):
        if lo<a<=hi:yield a
        for j in range(i,len(ps)):
            p=ps[j]
            if a*p>hi:break
            yield from gen(a*p,j)
    return list(sorted(gen(1,0)))
def make_matrix(X,d,Q,c):
    W=30;L=W*(X//W);U=L+120;z=isqrt(U+d);H=Q//W
    lower=(c-1)*L//c;upper=max(U,(c+1)*L//c);assert lower>z
    bank=Source(Q,L,U);head=[v for v in range(1,H+1) if gcd(v,W)==1 and all(p<=z for p,_ in fac(v))]
    rows=[(a,b)for a in head for b in head if lcm(a,b)<=H and d%gcd(a,b)==0]
    rhs=[bank.arm(W,d,a,b)for a,b in rows]
    assert rows[0]==(1,1)
    mix0=[v for v in range(1,upper//(z+1)+1) if gcd(v,W)==1 and all(p<=z for p,_ in fac(v))]
    mix1=[v for v in range(1,(upper+d)//(z+1)+1) if gcd(v,W)==1 and all(p<=z for p,_ in fac(v))]
    sm0=smooth_range(lower,upper,z,W);sm1=smooth_range(lower+d,upper+d,z,W)
    S=set(sm1);valid=[r for r in range(W)if gcd(r*(r+d),W)==1]
    def compatible(v,u):
        g=gcd(v,u)
        if d%g:return False
        t=lcm(v,u);a=(v*((-d//g)*pow(v//g,-1,u//g)%(u//g))) if u>g else 0
        assert gcd(t,W)==1
        lb=max(lower,v*(z+1)-1,u*(z+1)-d-1)
        return any((upper-a-t*((r-a)*pow(t,-1,W)%W))//(t*W)>(lb-a-t*((r-a)*pow(t,-1,W)%W))//(t*W) for r in valid)
    rowid={(a,b):i for i,(a,b)in enumerate(rows)}; store={};total=0
    @lru_cache(None)
    def visible(v):return [a for a in head if v%a==0]
    def add(a,b,pa,pb):
        nonlocal total
        feats=tuple(sorted(rowid[i,j] for i in visible(a)for j in visible(b)if(i,j)in rowid))
        total+=1
        if any(rhs[k]==0 for k in feats):return
        key=(feats,int(pa and pb),int(pa or pb))
        store.setdefault(key,(a,b))
    for v in mix0:
        for u in mix1:
            if compatible(v,u):add(v,u,v==1,u==1)
    for s in sm0:
        y=s+d
        if gcd(y,W)!=1:continue
        if y in S:add(s,y,False,False)
        for u in mix1:
            if y%u==0 and y//u>z:add(s,u,False,u==1)
    for s in sm1:
        x=s-d
        if gcd(x,W)!=1:continue
        for v in mix0:
            if x%v==0 and x//v>z:add(v,s,v==1,False)
    cols=sorted(store);ptr=[0];ix=[]
    for feats,*_ in cols:ix.extend(feats);ptr.append(len(ix))
    A=csc_matrix((np.ones(len(ix)),ix,ptr),shape=(len(rows),len(cols)))
    meta=dict(X=X,L=L,U=U,W=W,d=d,z=z,Q=Q,c=c,smooth_lower_open=lower,smooth_upper_closed=upper,
        smallest_smooth=[min(sm0),min(sm1)],tiny_donors=0,raw_joint_atoms=total,distinct_admissible_columns=len(cols),rows=len(rows),
        positive_rows=sum(y>0 for y in rhs),zero_rows=len(rows)-sum(y>0 for y in rhs),max_D=bank.maxD,progression_calls=bank.calls,
        row_order='lexicographic (a,b), coprime to W, gcd(a,b)|d, W*lcm(a,b)<=Q, head-smooth')
    return A,rows,rhs,cols,meta
def verify_lp(x,y,rhs,cols,idx):
    assert all(t>=0 for t in x.values())
    ax=[F()for _ in rhs]
    for j,v in x.items():
        for i in cols[j][0]:ax[i]+=v
    assert ax==rhs
    assert all(sum(y.get(i,0) for i in c[0])<=c[idx] for c in cols)
    primal=sum(v*cols[j][idx]for j,v in x.items())
    assert primal==sum(rhs[i]*v for i,v in y.items())
    return primal
def go():
    out=[]
    for X,d,Q,c in product((10000,30000,100000),(2,6,30),(960,8190),(16,64)):
        A,rows,rhs,cols,m=make_matrix(X,d,Q,c)
        for idx,key in ((1,'PP'),(2,'at_least_one_prime')):
            result=linprog([c[idx] for c in cols],A_eq=A,b_eq=rhs,bounds=(0,None),method='highs-ds')
            assert result.success,(m,result.message)
            cv=lambda arr:{i:F(float(z)).limit_denominator(100000)for i,z in enumerate(arr)if abs(z)>1e-7}
            x,y=cv(result.x),cv(result.eqlin.marginals)
            obj=verify_lp(x,y,rhs,cols,idx)
            m[key]=dict(optimum=str(obj),x=[[i,str(j)]for i,j in x.items()],y=[[i,str(j)]for i,j in y.items()])
        m['evidence_class']='PROSPECTIVE_SEALED';m['target_label_queries']=0;out.append(m)
    save('forecasts/F2.json',dict(id='F2',evidence_class='PROSPECTIVE_SEALED',rows=out,target_label_queries=0,
        formulation='Signed arm keys: prime unit head, mixed z-smooth head with abstract free >z cofactor, or full z-smooth collar donor. Cartesian mixed heads require joint CRT placement in collar; a smooth arm fixes exact shifted divisibility for its partner. No hidden target labels or caps. Exact primal/dual attached.'))
if __name__=='__main__':go()
