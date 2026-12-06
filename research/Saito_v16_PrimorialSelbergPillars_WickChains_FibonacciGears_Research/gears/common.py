"""Physical address moments, gear bands and strict quotient-source slices."""
from functools import cache
from math import gcd,isqrt
from bisect import bisect_right
from prices import primes_to
from v15groups import heron
FIB=[0,1];LUC=[2,1]
for j in range(30):FIB.append(FIB[-1]+FIB[-2]);LUC.append(LUC[-1]+LUC[-2])
NS=sorted(set(1<<k for k in range(5,16))|set(FIB[11:23])|{216,900,30030})
WS=(2,6,30,210)
@cache
def head(n):return primes_to(n)
@cache
def ie(w):
    ds=[(1,1)]
    for p in (2,3,5,7,11,13):
        if w%p==0:ds.extend([(j*p,-s) for j,s in ds])
    return ds
def count(n,w,d=1):
    if gcd(w,d)>1:return 0
    l=n*n;u=l+2*n
    return sum(s*(u//(j*d)-l//(j*d)) for j,s in ie(w))
def offsets(n,w):
    lo=n*n
    def series(t,k):
        j=t//k
        return k*j*(j+1)//2
    return sum(s*(series(lo+2*n,j)-series(lo,j)) for j,s in ie(w))-lo*count(n,w)
def segments(n,w,kind,merged=True):
    ds=[v for v in range(2,n+1) if gcd(v,w)==1]
    if kind in ('Fib','Lucas','Dyad'):
        edges=([3]+[v for v in (FIB if kind=='Fib' else LUC) if v>3]) if kind!='Dyad' else [1<<k for k in range(1,30)]
        groups={}
        for d in ds:groups.setdefault(bisect_right(edges,d)-1,[]).append(d)
        sets=list(groups.values())
        while merged and len(sets)>1 and len(sets[-1])<5:sets[-2].extend(sets.pop())
        return sets
    ps=[p for p in head(n) if w%p];pows=set()
    for p in ps:
        v=p*p
        while v<=n:pows.add(v);v*=p
    powers=[d for d in ds if d in pows];remain=set(ps)|pows
    comps=[d for d in ds if d not in remain]
    bands=[ps] if kind=='Global' else list(heron(tuple(ps),int(kind[-1])))
    return [b for b in bands+[powers,comps] if b]
def mixed(n):
    l=n*n;u=l+2*n;ps=head(n);out=[0]*(n+1)
    for d in range(2,n+1):
        a=l//d+1;b=u//d
        assert n<a<=b<l
        bit=bytearray([1])*(b-a+1)
        for p in ps:
            if p*p>b:break
            start=max(p*p,-(-a//p)*p)
            if start<=b:bit[start-a::p]=bytes(1+(b-start)//p)
        out[d]=sum(bit)
    return out
