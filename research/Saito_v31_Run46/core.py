"""Discrete source clock and conserved quotient coordinates; exact integer helpers."""
import json
from pathlib import Path
from functools import lru_cache
from bisect import bisect_left,bisect_right
ROOT=Path(__file__).resolve().parent
PLAN=json.loads((ROOT/'PLAN.json').read_text())
def save(name,data):
    (ROOT/'results').mkdir(exist_ok=True)
    (ROOT/'results'/ (name+'.json')).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
def ceildiv(a,b):return -((-a)//b)
def ipow(x,n):
    assert n>=0
    r=1
    while n:
        if n&1:r*=x
        x*=x;n>>=1
    return r
def ipowmod(x,n,m):
    r=1%m
    while n:
        if n&1:r=r*x%m
        x=x*x%m;n>>=1
    return r
def root(n,k=2):
    assert n>=0 and k>0
    if k==2:
        if n<2:return n
        x=1<<ceildiv(n.bit_length(),2)
        while True:
            y=(x+n//x)//2
            if y>=x:return x
            x=y
    l=0;h=1<<ceildiv(max(1,n.bit_length()),k)
    while l<h:
        m=(l+h+1)//2
        if ipow(m,k)<=n:l=m
        else:h=m-1
    return l
@lru_cache(None)
def prime_bank(U):
    # Forward prime pulse birth at p*p. A compact pure-addition source bank.
    if U<2:return ()
    struck=bytearray(U+1);ps=[]
    for p in range(2,U+1):
        if struck[p]:continue
        ps.append(p)
        if p*p<=U:
            for n in range(p*p,U+1,p):struck[n]=1
    return tuple(ps)
def grid(A,x):
    t,r=divmod(x,A);assert A*t+r==x and 0<=r<A;return t,r
def qrmul(A,a,b):
    t,r=a;u,v=b;c,s=divmod(r*v,A);return A*t*u+t*v+u*r+c,s
def reflect(A,E,x):
    t,r=grid(A,x);T,R=grid(A,E);b=int(r>R);z=(T-t-b,R-r+A*b);assert z[0]*A+z[1]==E-x;return z
def shear(x,p,d):
    t,r=divmod(x,d);u,v=divmod(t,p);return u,r+d*v
def pulse(p,k,x):
    d=ipow(p,k);return x//d-(x-1)//d
def band(p,k,x):return p*pulse(p,k+1,x)-pulse(p,k,x)
def proper(p,x):return p>=2 and p*p<=x and pulse(p,1,x)==1
def depth(p,x):
    assert x>0
    e=0
    while x%p==0:e+=1;x//=p
    return e
def chi(x):return (0,1,0,-1)[x%4]
def factor(x,bank):
    f=[]
    for p in bank:
        if p*p>x:break
        if x%p==0:
            e=depth(p,x);x//=ipow(p,e);f.append((p,e))
    if x>1:f.append((x,1))
    return tuple(f)
def species(f):
    R=S=C=1
    for p,e in f:
        c=int(e>=3 and e%2==1);a=int(e==1);b=e//2-c
        R*=ipow(p,a);S*=ipow(p,b);C*=ipow(p,c)
    return R,S,C
@lru_cache(maxsize=100000)
def ap(n,offset,p):
    assert p>0 and offset>=0
    if offset>=n:return 0
    k=(n-1-offset)//p+1
    return (((1<<(k*p))-1)//((1<<p)-1))<<offset
@lru_cache(maxsize=100000)
def inv(q,p):
    assert q%p;return ipowmod(q%p,p-2,p)
def affine(n,st,d,p,r):
    if d%p==0:return (1<<n)-1 if st%p==r%p else 0
    return ap(n,((r-st)*inv(d,p))%p,p)
def clip(n,st,d,l,h):
    j=max(0,ceildiv(l-st,d));k=min(n-1,(h-st)//d)
    return ((1<<(k-j+1))-1)<<j if j<=k else 0
def rough_count(a,b,head):
    # Aggregate full-head phase restriction on a coordinate interval.
    if a>b:return 0,0
    n=b-a+1;mask=(1<<n)-1;ops=0
    for p in head:
        mask &= ~ap(n,(-a)%p,p);ops+=1
        if not mask:break
    return mask.bit_count(),ops
