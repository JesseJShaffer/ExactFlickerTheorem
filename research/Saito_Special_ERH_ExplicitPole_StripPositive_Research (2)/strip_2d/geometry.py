"""Exact rational descriptions of the strip and its ordinate sections."""
from fractions import Fraction as F
from math import gcd, lcm
from functools import reduce

TGRID = 1 << 22
QSCALE = 1 << 48

def trim(p):
    p=list(p)
    while p and p[-1]==0:
        p.pop()
    return p

def primitive(p):
    p=trim(p)
    if not p:
        return []
    scale=lcm(*(F(x).denominator for x in p))
    coeff=[int(x*scale) for x in p]
    factor=reduce(gcd,map(abs,coeff))
    return [x//factor for x in coeff]

def add(*parts):
    n=max(map(len,parts))
    return [sum(p[j] for p in parts if j<len(p)) for j in range(n)]

def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            out[i+j]+=x*y
    return out

def times(p,a):
    return [z*a for z in p]

def cost(a,lam,x,t):
    y=t*t
    u=a*a-x*x+y
    j=u*u+4*x*x*y
    h1=a*u/j
    h2=2*a**3*(u*u-4*x*x*y)/j**2
    return h2 if lam is None else h1+lam*h2

def section(a,lam,q,x,multiplicity):
    """Descending sign is never assumed. Ascending coefficients in y=t²."""
    u=[a*a-x*x,1]
    v=[0,4*x*x]
    u2=mul(u,u)
    j=add(u2,v)
    n1=times(mul(u,j),a)
    n2=times(add(u2,times(v,-1)),2*a**3)
    n=n2 if lam is None else add(n1,times(n2,lam))
    return primitive(add(times(n,multiplicity),times(mul(j,j),-q)))

def sturm(p):
    seq=[p,primitive([i*p[i] for i in range(1,len(p))])]
    while seq[-1]:
        s,t=list(map(F,seq[-2])),seq[-1]
        while len(s)>=len(t):
            shift=len(s)-len(t)
            c=s[-1]/t[-1]
            for i,v in enumerate(t):
                s[i+shift]-=v*c
            s=trim(s)
        seq.append(primitive([-x for x in s]))
    return seq[:-1]

def sign_at(p,n,d):
    top=0
    den=1
    for c in reversed(p):
        top=top*n+c*den
        den*=d
    return (top>0)-(top<0)

def variations(signs):
    last=0
    flips=0
    for s in signs:
        if s and last and s!=last:
            flips+=1
        if s:
            last=s
    return flips

def bands(p):
    """Return inner and outer positive ordinate intervals at integer TGRID ticks."""
    p=trim(p)
    while p and p[0]==0:
        p=p[1:]
    if not p:
        return [],[]
    assert p[-1]<0
    seq=sturm(p)
    divisor=seq[-1]
    if len(divisor)>1:
        # Square-free reduction prevents all Sturm values vanishing at a
        # repeated dyadic root when a bisection endpoint lands on that root.
        s=list(map(F,p))
        quotient=[F(0)]*(len(s)-len(divisor)+1)
        while len(s)>=len(divisor):
            j=len(s)-len(divisor)
            coeff=s[-1]/divisor[-1]
            quotient[j]=coeff
            for k,z in enumerate(divisor):
                s[j+k]-=coeff*z
            s=trim(s)
        assert not s
        seq=sturm(primitive(quotient))
    initial=variations((s[0]>0)-(s[0]<0) for s in seq)
    total=initial-variations((s[-1]>0)-(s[-1]<0) for s in seq)
    def count(k):
        return initial-variations(sign_at(s,k*k,TGRID*TGRID) for s in seq)
    high=TGRID
    while count(high)<total:
        high*=2
    cuts=[]
    for ordinal in range(1,total+1):
        lo,hi=0,high
        while hi-lo>1:
            mid=(lo+hi)//2
            if count(mid)>=ordinal:
                hi=mid
            else:
                lo=mid
        cuts.append((lo,hi))
    assert all(x[1]<y[0] for x,y in zip(cuts,cuts[1:]))
    inner=[];outer=[]
    for i,(out_r,inexact_r) in enumerate(cuts):
        l=cuts[i-1][1] if i else 0
        r=out_r
        if l>=r:
            raise ValueError("ordinate roots are too tightly spaced for this grid")
        if sign_at(p,(r+l)**2,(2*TGRID)**2)>0:
            if l and sign_at(p,l*l,TGRID*TGRID)==0:
                l+=1
            assert l<=r
            assert (l==0 or sign_at(p,l*l,TGRID*TGRID)>0) and sign_at(p,r*r,TGRID*TGRID)>0
            inner.append((l,r))
            outer.append((cuts[i-1][0] if i else 0,inexact_r))
    return inner,outer

def union(items):
    merged=[]
    for l,r in sorted(items):
        if merged and l<=merged[-1][1]:
            merged[-1][1]=max(merged[-1][1],r)
        else:
            merged.append([l,r])
    return merged

def sum_pair(a,lam,b):
    return 2*cost(a,lam,b-F(1,2),F(0))

def beta_frontier(rays,b1=None):
    """Strictly certified upper endpoint of the minimum beta2; diagonal when b1=None."""
    best=None
    for idx,(a,lam,rhs) in enumerate(rays):
        def valid(j):
            b=F(j,TGRID)
            return sum_pair(a,lam,b)+sum_pair(a,lam,b1 if b1 is not None else b)>rhs
        low=TGRID//2
        high=TGRID
        if valid(low):
            j=low
        elif not valid(high):
            continue
        else:
            while high-low>1:
                mid=(high+low)//2
                if valid(mid):
                    high=mid
                else:
                    low=mid
            j=high
        if best is None or j<best[0]:
            best=(j,idx)
    return best
