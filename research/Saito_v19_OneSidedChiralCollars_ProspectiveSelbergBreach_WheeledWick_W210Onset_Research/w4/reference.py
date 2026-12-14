"""Independent Python replay of selected high-scale owner-capacity winners.
The overlap recursion is the v18 reference. The CRT prices and caps below
are rebuilt by divisor inclusion/exclusion and direct periodic extrema.
"""
from math import gcd,lcm,isqrt
from functools import cache
from itertools import accumulate
import numpy as np

@cache
def primes(n):
    mark=bytearray([1])*(n+1);mark[:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if mark[i]:mark[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if mark[i]]
@cache
def terms(w):
    e=[(1,1)]
    for p in primes(17):
        if w%p==0:e=e+[(f*p,-s) for f,s in e]
    return e
def lane(d,m,r):
    if gcd(d,m)!=1:raise ValueError('nonunit divisor')
    return m,r*pow(d,-1,m)%m
def rank(x,w,m,r):
    value=0
    for a,sign in terms(w):
        g=gcd(a,m)
        if r%g:continue
        b=m//g
        u=a*(r//g*pow(a//g,-1,b)%b)
        value+=sign*((x-u)//(a*b)+1)
    return value
@cache
def residues(k):
    a=np.array([gcd(x,k)==1 for x in range(k)],dtype=np.int32)
    return np.array([0]+list(accumulate(a.tolist()*2)),dtype=np.int32)
@cache
def span(k,n):
    v=residues(k);complete,tail=divmod(n,k);sl=v[tail:tail+k]-v[:k]
    base=int(v[k])*complete
    return base+int(sl.min()),base+int(sl.max())
@cache
def extremes(w,m,r,size):
    k=w//gcd(w,m)
    return span(k,size//m)[0],span(k,(size+m-1)//m)[1]

def solve(n,w,mod,res,native):
    Q=2*n;L=n*n;U=L+Q
    period=lcm(w,mod)
    horizon=Q if native else Q//period
    active=[p for p in primes(n) if w%p]
    @cache
    def cap(d):
        mo,k=lane(d,mod,res)
        return extremes(w,mo,k,(Q+d-1)//d)[1] if mo else 0
    @cache
    def count(d):
        assert d<=horizon
        mo,k=lane(d,mod,res)
        return rank(U//d,w,mo,k)-rank(L//d,w,mo,k) if mo else 0
    goal=count(1) if horizon else extremes(w,mod,res,Q)[0]
    total=[0,0,0]
    cut=isqrt(Q)
    used_at_cut=0
    floor=[None,None,None]
    quadruples=0
    previous=[]
    for q in active:
        tq=count(q) if q<=horizon else cap(q)
        parents=[]
        for p in previous:
            if p*q>horizon:
                break
            t=count(p*q)
            if t:
                parents.append((p,t))
        previous.append(q)
        best=0
        enhanced=0
        for order in (parents, parents[::-1],sorted(parents,key=lambda t:(-t[1],-t[0])),sorted(parents,key=lambda t:(t[1],t[0]))):
            kept=[]
            value=0
            improved=0
            for p,t in order:
                overlaps=[]
                for f,v in kept:
                    d=q*p*f
                    overlaps.append(count(d) if d<=horizon else min(t,v,cap(d)))
                penalty=sum(overlaps)
                # Upper-bound the union of overlaps by a spanning star.
                # The centre with smallest prime admits the widest fourth-moment horizon.
                saving=0
                if len(kept)>=2:
                    f0=min(f for f,v in kept)
                    for f,v in kept:
                        d=q*p*f*f0
                        if f!=f0 and d<=horizon:
                            saving+=count(d)
                            quadruples+=1
                if t>penalty:
                    value+=t-penalty
                    improved+=t-penalty+saving
                    kept.append((p,t))
                # A candidate can be added as the last term even when not retained.
                else:
                    enhanced=max(enhanced,improved+max(0,t-penalty+saving))
            best=max(best,value)
            enhanced=max(enhanced,improved)
        base_bound=0
        for j,(p,t) in enumerate(parents):
            penalty=0
            pair=t
            for f,v in parents[:j]:
                d=q*p*f
                u=count(d) if d<=horizon else min(t,v,cap(d))
                penalty+=u
                pair=max(pair,v+t-u)
            base_bound=max(base_bound,pair,base_bound+t-penalty)
        best=max(best,base_bound)
        strong=max(best,enhanced)
        assert 0<=best<=strong<=tq
        if q<=cut:used_at_cut+=tq-strong
        for i,v in enumerate((tq,tq-best,tq-strong)):
            total[i]+=v
            if floor[i] is None and total[i]>=goal:
                floor[i]=q
    return dict(N=n,W=w,split_modulus=mod,residue=res,native=native,goal=goal,horizon=horizon,
                owners_include_two=(2 in active),capacity=total,first_possible_cover=floor,
                fourfold_pricings=quadruples, common_cut=cut, survivors_at_cut=max(0,goal-used_at_cut))
