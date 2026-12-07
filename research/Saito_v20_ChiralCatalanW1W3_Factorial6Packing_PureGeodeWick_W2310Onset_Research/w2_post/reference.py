"""Independent Python pricing using divisor inclusion-exclusion on each quotient slice."""
from functools import cache, lru_cache
from math import gcd, isqrt
import numpy as np


@cache
def primes(n):
    f = bytearray([1])*(n+1)
    f[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if f[p]:
            f[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if f[p]]


@lru_cache(maxsize=1)
def price_inputs(n,w,m):
    limit=2*n
    active=[p for p in primes(n) if w%p]
    d=np.arange(1,limit+1,dtype=np.int64)
    support=d[np.gcd(d,w)==1]
    table=np.array([pow(i,-1,m) if gcd(i,m)==1 else 0 for i in range(m)],dtype=np.int64)
    lo=n*n//support
    hi=(n*n+2*n)//support
    terms=[(1,1)]
    for p in primes(17):
        if w%p==0 and m%p:
            terms += [(e*p,-s) for e,s in terms]
    data=[(sign,lo//e,hi//e,table[support%m]*pow(e,-1,m)%m) for e,sign in terms]
    parents=[]
    for q in active:
        if q*active[0]>limit:
            break
        cols=[]
        for p in active:
            if p>=q or p*q>limit:break
            cols.append((p,p*q))
        if cols: parents.append((q,cols))
    return support,data,active,parents


def vector_prices(n,w,m,r):
    support,data,active,parents=price_inputs(n,w,m)
    val=np.zeros(support.size,dtype=np.int64)
    for sign,l,u,phase in data:
        a=r*phase%m
        val+=sign*((u-a)//m-(l-a)//m)
    result=np.zeros(2*n+1,dtype=np.int32)
    result[support]=val
    return result.tolist(),active,parents


def reprice(n,w,m,r):
    prices,active,candidates=vector_prices(n,w,m,r)
    horizon=2*n
    cost0=sum(prices[q] for q in active)
    saved_pair=saved_star=0
    for q,columns in candidates:
        if not prices[q]:continue
        parents=[(p,prices[d]) for p,d in columns if prices[d]]
        if not parents:continue
        if len(parents)==1:
            saved_pair+=parents[0][1]
            saved_star+=parents[0][1]
            continue
        # All positive parents meet distinct prime factors. A triple with
        # period longer than this shell occupies at most one physical row.
        def upper(p,f):
            d=q*p*f
            return prices[d] if d<=horizon else 1
        def lower(p,f,g):
            d=q*p*f*g
            return prices[d] if d<=horizon else 0
        best=0
        for j,(p,t) in enumerate(parents):
            a=t
            penalty=0
            for f,b in parents[:j]:
                u=upper(p,f)
                a=max(a,b+t-u)
                penalty+=u
            best=max(best,a,best+t-penalty)
        enhanced=best
        for ordered in (parents,parents[::-1],sorted(parents,key=lambda v:v[::-1],reverse=True),
                        sorted(parents,key=lambda v:v[::-1])):
            selected=[]
            flat=rich=0
            for p,t in ordered:
                overlap=sum(upper(p,f) for f in selected)
                center=min(selected,default=0)
                saved=sum(lower(p,f,center) for f in selected if f!=center)
                if t>overlap:
                    selected.append(p)
                    flat+=t-overlap
                    rich+=t-overlap+saved
                else:
                    enhanced=max(enhanced,rich+max(0,t-overlap+saved))
            best=max(best,flat)
            enhanced=max(enhanced,rich)
        saved_pair+=best
        saved_star+=max(enhanced,best)
    return [prices[1],cost0,cost0-saved_pair,cost0-saved_star]
