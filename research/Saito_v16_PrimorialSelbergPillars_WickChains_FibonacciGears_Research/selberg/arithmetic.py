"""Integer Selberg squares and directed rational bounds for positive logarithms."""
from decimal import Context, Decimal
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,isqrt
from hashlib import sha256
import json
QLOG=1<<96
SHOW=10**9
ctx=Context(prec=65)

def up(a,b):return -(-a//b)
def joint(a,b):return (a//gcd(a,b))*b
def count(L,U,d):return U//d-L//d
def rough(n,b):return gcd(n,b)==1
def rough_terms(b):
    ts=[(1,1)]
    for p in (2,3):
        if b%p==0:ts += [(p*r,-v) for r,v in ts]
    return ts
@lru_cache(None)
def primes(n):
    a=bytearray(b'\1')*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return tuple(p for p in range(2,n+1) if a[p])
@lru_cache(None)
def logtick(n):
    if n==1:return (0,0)
    x=ctx.ln(Decimal(n))
    l,d=ctx.next_minus(x).as_integer_ratio()
    u,e=ctx.next_plus(x).as_integer_ratio()
    return (l*QLOG//d,up(u*QLOG,e))
def logquot(n,d):
    lo,hi=logtick(n);a,b=logtick(d);return (lo-b,hi-a)
def fpair(f):return [str(f.numerator),str(f.denominator)]
def box(tlo,thi,den=1):
    return [tlo*SHOW//den,up(thi*SHOW,den)]
def ratio(tlo,thi,den,h):return box(tlo*h.denominator,thi*h.denominator,den*h.numerator)
def balanced(terms):
    layer=list(terms)
    if not layer:return F(0)
    while len(layer)>1:layer=[layer[i]+layer[i+1] for i in range(0,len(layer)-1,2)]+([layer[-1]] if len(layer)%2 else [])
    return layer[0]
def digest(obj):return sha256(json.dumps(obj,separators=(',',':'),sort_keys=True).encode()).hexdigest()

@lru_cache(None)
def weights(z,b):
    phi=list(range(z+1));mu=[1]*(z+1)
    for p in primes(z):
        for d in range(p,z+1,p):
            phi[d]-=phi[d]//p;mu[d]*=-1
        for d in range(p*p,z+1,p*p):mu[d]=0
    rows=[u for u in range(1,z+1) if mu[u] and rough(u,b)]
    common=1
    for u in rows:common=joint(common,phi[u])
    v={u:common//phi[u] for u in rows};den=sum(v.values())
    a={r:mu[r]*r*sum(t for u,t in v.items() if u%r==0) for r in rows}
    assert a[1]==den
    return den,a
@lru_cache(None)
def expanded(z,b):
    den,aa=weights(z,b);out={}
    items=list(aa.items())
    for i,(r,v) in enumerate(items):
        for s,w in items[:i+1]:
            j=joint(r,s);out[j]=out.get(j,0)+v*w*(1 if r==s else 2)
    return den,tuple((j,coef) for j,coef in sorted(out.items()) if coef)
def amplitudes(L,U,z,b):
    den,a=weights(z,b)
    arr=[0]*(U-L)
    for k,v in a.items():
        for j in range((-L-1)%k,U-L,k):arr[j]+=v
    return den,[x if rough(L+i+1,b) else 0 for i,x in enumerate(arr)]
def ceiling_root(v):
    s=isqrt(v);return s+(s*s!=v)
def two(logco,values):
    lo=hi=0
    for p,v in zip(logco,values):
        a,b=logtick(p);lo+=a*v;hi+=b*v
    return lo,hi
