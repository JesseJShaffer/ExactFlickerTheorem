"""Source-only receivers for permitted periods, prime-generated profiles and certified logs."""
from fractions import Fraction as F
from functools import cache, cached_property
from math import gcd, isqrt, prod
from bisect import bisect_left, bisect_right
from pathlib import Path
import json
import sys
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
S = 1 << 190
T = 1 << 66
ROOT = Path(__file__).resolve().parent.parent

def ceildiv(a,b):
    return -((-a)//b)

def lnpart(a,b):
    if a==b: return 0,0
    assert b<a<=2*b
    x,y=a-b,a+b
    u,l=ceildiv(S*x,y),S*x//y
    lo=hi=0
    for j in range(76):
        lo+=2*l//(2*j+1)
        hi+=ceildiv(2*u,2*j+1)
        l=l*x*x//(y*y)
        u=ceildiv(u*x*x,y*y)
    return lo,hi+ceildiv(2*u*y*y,153*(y*y-x*x))

LN2=lnpart(2,1)
@cache
def ln(n):
    k=n.bit_length()-1
    lo,hi=lnpart(n,1<<k)
    return lo+k*LN2[0],hi+k*LN2[1]

@cache
def primes(n):
    yes=bytearray(b'\1')*(n+1)
    yes[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if yes[p]: yes[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return tuple(i for i in range(n+1) if yes[i])

class Support:
    def __init__(self,n):
        self.n=n
        self.Q=2*n
        self.l=n*n
        self.u=self.l+self.Q
        self.max_period=0
        self.target_label_queries=0
    @cached_property
    def forbidden(self):
        return set(primes(self.Q))-set(primes(self.n))
    def row(self,d):
        if not 1<=d<=self.Q: raise ValueError(('outside D horizon',d))
        if d in self.forbidden: raise ValueError(('head-external prime',d))
        self.max_period=max(self.max_period,d)
        q1,r1=divmod(self.u,d);q0,r0=divmod(self.l,d)
        assert self.u==q1*d+r1 and self.l==q0*d+r0
        full,tail=divmod(self.Q,d);first=d-r0
        assert q1-q0==full+int(first<=tail)
        return q1-q0
    def target_label(self,*unused):
        self.target_label_queries+=1
        raise RuntimeError('target lookup disabled')

@cache
def fit(z,b):
    phi=list(range(z+1)); mu=[1]*(z+1)
    for p in primes(z):
        for u in range(p,z+1,p):
            phi[u]-=phi[u]//p
            mu[u]*=-1
        for u in range(p*p,z+1,p*p):mu[u]=0
    rr=[r for r in range(1,z+1) if mu[r] and gcd(r,b)==1]
    v={r:F(1,phi[r]) for r in rr}
    tot=sum(v.values())
    aa={r:mu[r]*r*sum(t for j,t in v.items() if j%r==0)/tot for r in rr}
    den=1
    for a in aa.values():den=den*a.denominator//gcd(den,a.denominator)
    return den,{r:int(a*den) for r,a in aa.items()}

def lcm(a,b):return a//gcd(a,b)*b

def expanded(z,b):
    den,w=fit(z,b)
    co={}
    for e,v in w.items():
        for f,t in w.items():
            j=lcm(e,f)
            co[j]=co.get(j,0)+v*t
    return den,co

def mobwheel(b):
    out=[(1,1)]
    for p in primes(b):
        if b%p==0:out += [(p*d,-v) for d,v in out]
    return out

def standard(s,b,unit_rail=False):
    n=s.n;z=1 if unit_rail else isqrt(s.Q//b)
    den,co=expanded(z,b)
    law={}
    for d,v in co.items():
        for t,sg in mobwheel(b):
            assert gcd(d,t)==1
            law[d*t]=law.get(d*t,0)+sg*v
    M=sum(v*s.row(d) for d,v in law.items())
    _,aa=fit(z,b)
    amp=[0]*(n+1)
    for j,v in aa.items():
        for d in range(j,n+1,j):amp[d]+=v
    hs=[F(s.Q*amp[d]**2,d) for d in range(2,n+1) if gcd(d,b)==1]
    while len(hs)>1: hs=[hs[i]+hs[i+1] for i in range(0,len(hs)-1,2)]+(hs[-1:] if len(hs)%2 else [])
    return den,aa,law,M,hs[0] if hs else F(0)

def domain(n,low,high):
    """Enumerate a head-smooth interval by ordered prime factorizations; no slot loop."""
    ps=primes(n);Q=2*n
    def rec(h,start,fac):
        a=max(start,bisect_left(ps,ceildiv(low,h)))
        z=bisect_right(ps,high//h)
        for i in range(a,z):
            yield h*ps[i],(*fac,ps[i])
        z=bisect_right(ps,isqrt(high//h))
        for i in range(start,z):
            yield from rec(h*ps[i],i,(*fac,ps[i]))
    if low<=1<=high:yield 1,()
    yield from rec(1,0,())

def divisors(factors,Q):
    ds=[1];i=0
    while i<len(factors):
        p=factors[i]; prev=len(ds);pw=1
        while i<len(factors) and factors[i]==p:
            i+=1;pw*=p
            ds.extend(ds[j]*pw for j in range(prev) if ds[j]*pw<=Q)
    return ds

def dump(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
def pair(x):return [str(x.numerator),str(x.denominator)]
def ticks(x):return (x.numerator*T)//x.denominator
