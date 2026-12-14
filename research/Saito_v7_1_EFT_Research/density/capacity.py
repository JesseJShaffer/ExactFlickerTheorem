"""Exact-rational coset supply and optimal allocation in the finite capacity model."""
from fractions import Fraction as F
from math import isqrt,prod,comb
from pathlib import Path
from functools import lru_cache
import argparse
import json

HERE=Path(__file__).resolve().parent
E=F(6573568213,31250000000000)
HEADS={6:3,30:5,210:7,2310:11}
B=43
SIEVE=10001

def bank(n):
    flags=bytearray([1])*(n+1)
    flags[0:2]=bytes(2)
    assert isqrt(n)<=len(flags)-1
    for p in range(2,isqrt(n)+1):
        if flags[p]:
            j=p*p
            while j<=n:
                flags[j]=0
                j+=p
    return flags

PRIME_FLAGS=bank(SIEVE)
def isprime(n):
    return bool(PRIME_FLAGS[n])

def millionths(x):
    return (x.numerator*10**6)//x.denominator

def round_up_ratio(x,scale):
    return F(-(-x.numerator*scale//x.denominator),scale)

def product(values):
    return prod(values,start=F(1))

def parameters(h):
    w=2*h
    assert 0<w<1 and w*(1-E)>2*E*(1-w)
    mean=((1+E)*(1-w)*(w-E)-4*E*w*(1-E))/h
    supply=4*(1-w+E*(3+w))
    return mean,supply

PRIMES=tuple(p for p in range(3,B+1,2) if isprime(p))
CB=product(1-F(1,(p-1)**2) for p in PRIMES)
# Beyond the last (odd) B, bound 1-prod(1-u) by sum u. For the infinite
# tail use the integral for 1/(2k)^2 after the final k=(SIEVE-1)/2.
TAIL_ERROR=round_up_ratio(sum((F(1,(p-1)**2) for p in range(B+2,SIEVE+1,2)
                              if isprime(p)),F(1,2*(SIEVE-1))),10**10)

def sqrt_up(x,scale=10**18):
    return F(isqrt(x.numerator*scale**2//x.denominator)+1,scale)

@lru_cache(None)
def excess(alpha):
    if alpha==0:return TAIL_ERROR,0
    # Evaluate the normalized tail from B to SIEVE in outward fixed-point
    # integer products. Normalized local factors are p(p-2)/(p-1)^2 when
    # p does not divide M, and p/(p-1) when it does.
    lo,hi=centered()
    Q=10**52
    candidates=[]
    for r in (2,4,6,8,10,12):
        upper=sum(comb(r,i)*((-1)**(r-i))*(hi[i] if (r-i)%2==0 else lo[i])
                  for i in range(r+1))
        assert upper>=0
        candidates.append((F(upper,Q)*F((r-1)**(r-1),r**r)/alpha**(r-1),r))
    # A two-moment one-sided bound is often sharper near the center.
    variance=F(hi[2],Q)-1
    candidates.append(((sqrt_up(variance+alpha**2)-alpha)/2,'variance'))
    best,method=min(candidates,key=lambda x:x[0])
    # For p>SIEVE the variance is prod(1+1/(p-1)^3)-1. Bound by
    # s/(1-s) using the integral over all odd integers, s<=1/[4(SIEVE-1)^2].
    tail_var=F(1,4*(SIEVE-1)**2-1)
    return min(TAIL_ERROR, round_up_ratio(best+sqrt_up(tail_var)/2,10**12)),method

@lru_cache(None)
def centered():
    precision=10**52;low=[precision]*13;high=low.copy()
    for p in range(B+2,SIEVE+1,2):
        if not isprime(p):continue
        a=p*(p-2);b=p*(p-1);v=(p-1)**2
        for k in range(2,13):
            m=(p-1)*a**k+b**k;d=p*v**k
            low[k]=low[k]*m//d
            high[k]=-(-high[k]*m//d)
    return low,high

ALPHAS=tuple(F(i,1000) for i in (0,5,10,15,20,25,30,40))

def groups(primes,shape):
    # M prime factors have CRT probabilities 1/p. Conditional on a pinned
    # upper prime and a lower reduced prime residue, these are 1/(p-1).
    rows=[(1,F(1),F(1))]
    for p in primes:
        divisor=F(1,p if shape=='midpoint' else p-1)
        rows=[(d,prob*(1-divisor),a) for d,prob,a in rows]+[
              (d*p,prob*divisor,a*F(p-1,p-2)) for d,prob,a in rows]
    return rows

SUPPORT=sorted(groups(PRIMES,'midpoint'),key=lambda row:row[2],reverse=True)
assert sum(x[1] for x in SUPPORT)==1 and sum(x[1]*x[2] for x in SUPPORT)*CB==1

@lru_cache(None)
def type_data(head):
    primes=tuple(p for p in PRIMES if p<=head)
    mid=groups(primes,'midpoint')
    pin=groups(primes,'pin')
    return {d:(u,v) for (d,u,_),(j,v,_) in zip(mid,pin,strict=True) if j==d},prod(primes)

def allocate(mean,supply,tau,W,optimistic,alpha=F(0),use_pin=True):
    # In the lower certificate allow the entire discarded positive tail
    # for free, then optimally fill benefit slots. In the model construction,
    # fill fractions within each finite atom independently of its remaining tail.
    heads=HEADS[W] if W!=1 else 1
    weight,rad=type_data(heads)
    primes_for_type=tuple(p for p in PRIMES if p<=heads)
    c=16*CB*(1+alpha if optimistic else 1)
    spill=excess(alpha)[0] if optimistic else F(0)
    rooms={}
    base=F(0)
    for d,(delta,nu) in weight.items():
        U=supply*nu if use_pin else 100*nu
        free=min(U,tau*delta+16*nu*spill)
        rooms[d]=U-free
        base+=free
    wanted=mean-base
    if wanted<=0:return F(0)
    filled=F(0)
    for d,prob,a in SUPPORT:
        k=prod(p for p in primes_for_type if d%p==0)
        benefit=c*a-tau
        assert benefit>0
        if rooms[k]<=0:continue
        add=min(rooms[k],prob*benefit,wanted)
        filled+=add/benefit
        rooms[k]-=add
        wanted-=add
        if wanted==0:return filled
    raise ArithmeticError('Capacity ledger cannot supply requested budget')

