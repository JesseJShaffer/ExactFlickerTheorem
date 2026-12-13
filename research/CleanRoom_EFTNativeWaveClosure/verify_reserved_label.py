#!/usr/bin/env python3
"""Check reserved prime subsets on the physical Flicker grid, then price the same union."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_reciprocal_tiers import BA, ceiling, price1, slope_loss
from verify_split_wave_mask import (SCALE, Z, double_cell, fits, log_ratio,
                                    newton_grid, proth_labels, rung, up)
from verify_vaughan_type_two_carry import power_le

HERE=Path(__file__).resolve().parent


def subsets(S):
    for n in range(len(S)+1):
        for t in combinations(sorted(S),n):
            yield frozenset(t)


def allowed(s,B,H,T,Y,head):
    # Labels through Y cannot move, preserving separation. Search only the bounded large list.
    forced=frozenset(p for p in s if p<=Y)
    if max(s,default=1)>head or prod(forced)>T:
        return None
    choices=[v for v in subsets(s-forced) if prod(v)<=B and prod(s-v)<=H*H]
    return max(choices,key=prod) if choices else None


def transfer(s,t,cfg,v):
    b,h,_,y,_=cfg
    assert v<=s and all(p>y for p in v)
    l,j=prod(v),prod((s|t)-v)
    assert prod(t)<=prod(s) and l<=b and prod(s-v)<=h*h
    assert l*j==prod(s|t) and j<=l*h*h*h*h
    return l,j


def spectrum(cfg):
    b,h,t,y,cap=cfg
    assert 1<=t<=h and y<=h and y*t<=h*h
    stats=Counter()
    primes=source_bank(cap)
    fam={}
    for s in subsets(primes):
        old=fits(s,*cfg,False)
        v=allowed(s,*cfg)
        assert not old or v is not None
        if v is None:
            continue
        fam[s]=v
        stats['base' if old else 'additional']+=1
        if prod(s)<=b*h or prod(p for p in s if p<=y)>t:
            continue
        # Independent unique assignment for the one-label and two-label regions.
        singles=sorted(p for p in s if h<p and t*p<=h*h and prod(s-{p})<=b)
        pairs=[]
        for p,q in combinations(sorted(s),2):
            if p<=y or p*p<=h or q>h or t*p*q>h*h or prod(s-{p,q})>b:
                continue
            if any(p<r<=h for r in s-{p,q}):
                continue
            if any(h<r<=h*h and prod(s-{r})<=b for r in s):
                continue
            pairs.append([p,q])
        assert len(pairs)<=1 and not (singles and pairs)
        if singles:
            assert prod(s-{max(singles)}-{p for p in s if p<=y})<=b
        stats['single_unique']+=int(bool(singles))
        stats['single_ties']+=int(len(singles)>1)
        stats['pair_unique']+=len(pairs)
    for x in range(1,b*h*h+1):
        P=profile(x,source_bank(isqrt(x)))
        if any(e>1 or p>cap for p,e in P):
            continue
        s=frozenset(p for p,_ in P)
        # Exhaust all divisors of the squarefree x by physical pulses.
        witness=any(pulse(d,x) and x//d<=h*h and not any(pulse(p,d) for p in primes if p<=y)
                    for d in range(1,min(x,b)+1))
        assert (s in fam)==(witness and prod(p for p in s if p<=y)<=t)
        stats['independent_masks']+=1
    phi={s:prod(p-1 for p in s) for s in fam}
    G=sum(Q(1,v) for v in phi.values())
    lam={s:(1-2*(len(s)%2))*prod(s)*sum(Q(1,phi[r]) for r in fam if s<=r)/G for s in fam}
    assert lam[frozenset()]==1 and all(abs(x)<=1 for x in lam.values())
    kernel=Counter()
    for s in fam:
        assert all(s-{p} in fam for p in s)
        for u in fam:
            a,d=(s,u) if prod(s)>=prod(u) else (u,s)
            l,j=transfer(a,d,cfg,fam[a])
            kernel[l*j]+=lam[s]*lam[u]
            stats['unions']+=1
            stats['shared']+=int(bool(s&u))
    assert sum(v/d for d,v in kernel.items())*G==1
    W=prod(primes)
    if W<=30030:
        total=0
        for x in range(1,W+1):
            v=sum(val for s,val in lam.items() if pulse(prod(s),x))
            squared=sum(val for d,val in kernel.items() if pulse(d,x))
            assert squared==v*v and (any(pulse(p,x) for p in primes) or squared==1)
            total+=squared
        assert total*G==W
        stats['period_slots']+=W
    return dict(bounds=cfg,G=str(G),checks=stats)


def witness(pair):
    bits=(383,397,214,32,35,213,31,34,661) if pair else (383,397,214,68,213,67,658)
    assert sum(bits)==2000
    cert=proth_labels(bits)
    primes=[p for p,_ in cert]
    x=prod(primes)
    N=isqrt(x)
    W,ruler=rung(N,source_bank(3000))
    assert N*N<x<N*N+2*N+1 and all(pulse(p,x) for p in primes)
    m=primes[0]*primes[1]
    s,t=(frozenset(primes[2:(5 if pair else 4)]),frozenset(primes[(5 if pair else 4):-1]))
    B,H=1<<218,1<<36
    cfg=(B,H,1,1,1<<215)
    def le(n,i):
        return power_le(N,n,Q(i,1000))
    assert le(m,781) and not le(m,779) and le(B,218) and le(H,36)
    for a in (s,t):
        assert prod(a)>B*H and not fits(a,*cfg,False)
        assert allowed(a,*cfg) is not None
        assert sum(H<p<=H*H and prod(a-{p})<=B for p in a)==int(not pair)
    l,j=transfer(s,t,cfg,allowed(s,*cfg))
    assert le(m*l,999) and not le(m*l,992) and le(j,350) and BA(Q(992,1000))>=Q(351,1000)
    assert x//(m*l*j)==primes[-1] and pulse(m*l*j,x)
    return dict(two_labels=pair,x=x,N=N,W=W,ruler=ruler,proth=cert,m=m,
                masks=[sorted(s),sorted(t)],moved=l,attached=j,
                grid=newton_grid(x,W,m,l,j),previous=newton_grid(x-W,W,m,l,j),
                species=exact_species([(p,1) for p in sorted(primes)]))


@lru_cache(maxsize=None)
def pair_gain(d):
    # h times the integral of 1 - log(2/(tu)) - delta on disjoint two-label cells.
    # Retain cells with a positive lower bound at the worst possible delta, 24/215.
    gain=volume=count=0
    assert d%2==0
    for a in range(d//2,d):
        for k in range(d,2*d):
            left=SCALE-log_ratio(2*d*d,a*k)[1]
            if 215*left<=24*SCALE:
                continue
            # u in (a/d,(a+1)/d], t in (k/d,(k+1)/d], v >= (k+1-a)/d, v>u.
            b=max(a+1,k+1-a)
            if b>=d:
                continue
            w=log_ratio(a+1,a)[0]*log_ratio(d,b)[0]
            gain+=w*left
            volume+=w
            count+=1
    return Q(gain,d*Z*SCALE),Q(volume,d*Z),count


def prices(lo,hi):
    v=ceiling-hi
    h=(lo-slope_loss)/4
    cap=Q(215,1000)
    delta=max(0,(v-cap)/cap)
    assert Q(0)<=delta<=Q(24,215) and 0<2*h<=v and 2*h<cap
    base=v+h-max(Q(3,5),2*h/v)*h/4-delta*(h+max(0,v-cap)/2)
    assert base==price1(lo,hi)[1]
    L=Q(log_ratio(2,1)[0],SCALE)
    gain=h*(L*L/2-delta*(1-L))
    constant,measure,_=pair_gain(200)
    more=h*(constant-delta*measure)
    assert gain>more>0
    return base,base+gain,base+gain+more


def ten(d):
    sc=1000*d
    levels={}
    for i in range(-2*d,3*d+1):
        lo=Q(800*d+20*i,sc)
        levels[i]=tuple(int(2*p*SCALE) for p in prices(lo,lo+Q(40,sc)))
    costs=[0,0,0]
    total=0
    for i,j,num in double_cell(5,d):
        a,b=400*d+20*i,400*d+20*j
        for k,s in enumerate(levels[i+j]):
            costs[k]+=up(6*Z*SCALE*400*num,5*sc*a*b*s)
        total+=1
    assert all(l<m<n for l,m,n in levels.values())
    if d==10:
        from verify_simplex_reuse import price
        for k in range(3):
            y=sum(Q(6,5)*price(Q(i,d),Q(j,d),5)*400*Z*SCALE/
                  ((400*d+20*i)*(400*d+20*j)*levels[i+j][k])
                  for i in range(-d,4*d) for j in range(-d,3*d-i+1))
            assert abs(up(y.numerator,y.denominator*SCALE)-up(costs[k],SCALE))<=1
    return dict(mesh=d,upper=[up(c,SCALE) for c in costs],cells=total)


def main():
    cases=[spectrum(cfg) for cfg in ((5,2,1,1,5),(10,3,1,1,11),(13,4,2,2,13),
                                    (19,5,1,1,17),(31,8,2,2,19),(47,9,1,1,23))]
    stats=Counter()
    for row in cases:
        stats.update(row['checks'])
    print(stats,flush=True)
    assert min(stats[k] for k in ('pair_unique','single_unique','single_ties','shared'))>0
    examples=[witness(flag) for flag in (False,True)]
    stats['addressed_large_cases']=len(examples)
    gains=[pair_gain(d) for d in (20,50,100,200)]
    assert all(c>Q(24,215)*v for c,v,_ in gains)
    table=[ten(d) for d in (10,1000)]
    before=json.loads((HERE/'reciprocal_tiers_receipt.json').read_text())
    budget=before['budget'].copy()
    old,first,both=table[-1]['upper']
    assert old==before['ten'][-1]['upper'][1] and old>first>both
    diff=(old-both)*(budget['units']//SCALE)//4
    budget['joint_target']-=diff
    budget['separated_target']-=diff
    budget['debit']-=old-both
    assert budget['debit']*budget['units']==4*budget['joint_target']*SCALE
    print(table,budget,flush=True)
    out=dict(all_checks_ok=True,native_operator_receipts=stats,frames=cases,witnesses=examples,
             gains=[[str(g),str(v),n] for g,v,n in gains],ten=table,budget=budget)
    (HERE/'reserved_label_receipt.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
