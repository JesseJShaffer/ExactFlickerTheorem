"""Bank-only square-onset forecasts, with directed integer-ratio enclosures."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from model import small_mask

SCALE=1<<96
FORECAST_SCALE=1<<32

def up(a,b):return -(-a//b)

def reduced_log(a,b):
    """Enclose 2*atanh((a-b)/(a+b)) on 1<=a/b<=2, in 96-bit ticks."""
    assert b<=a<=2*b
    tlo=(a-b)*SCALE//(a+b);thi=up((a-b)*SCALE,a+b)
    plo,phi=tlo,thi;vlo=vhi=0
    t2lo=tlo*tlo//SCALE;t2hi=up(thi*thi,SCALE)
    for k in range(48):
        vlo+=2*(plo//(2*k+1));vhi+=2*up(phi,2*k+1)
        plo=plo*t2lo//SCALE;phi=up(phi*t2hi,SCALE)
    # t<=1/3: geometric tail <= 2*t^97/(97*(1-1/9)).
    vhi+=up(9*phi,4*97)
    return vlo,vhi

LN2=reduced_log(2,1)

@lru_cache(None)
def log_ratio(a,b=1):
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    aa,bb=(a,b<<k) if k>=0 else (a<<(-k),b)
    if aa<bb:
        k-=1;aa,bb=(a,b<<k) if k>=0 else (a<<(-k),b)
    assert bb<=aa<2*bb
    lo,hi=reduced_log(aa,bb)
    return (lo+k*LN2[0],hi+k*LN2[1]) if k>=0 else (lo+k*LN2[1],hi+k*LN2[0])

@lru_cache(None)
def source_bank(C):
    mask=small_mask(C,C)
    primes=tuple(p for p in range(2,C+1) if not mask[p])
    rho=Q(1)
    for p in primes:rho*=Q(p-1,p)
    P=C+1
    while any(P%p==0 for p in primes if p*p<=P):P+=1
    assert P>C and all(P%p for p in primes if p*p<=P)
    assert isqrt(P)<=C
    return primes,P,rho

@lru_cache(None)
def onset_density(C,x):
    """Requested first-incidence formula at x, never a target-prime query."""
    _,P,rho=source_bank(C);assert x>=P*P
    xl,xh=log_ratio(x);cl,ch=log_ratio(C)
    assert xl>2*ch
    ll=log_ratio(xl-ch,ch)[0];lh=log_ratio(xh-cl,cl)[1]
    low=max(Q(0),min(Q(1),1-Q(lh,xl)/rho))
    high=max(Q(0),min(Q(1),1-Q(ll,xh)/rho))
    assert low<=high
    center=(low+high)*FORECAST_SCALE/2
    tick=center.numerator//center.denominator
    error=max(abs(Q(tick,FORECAST_SCALE)-low),abs(high-Q(tick,FORECAST_SCALE)))
    return tick,up(error.numerator*FORECAST_SCALE,error.denominator)

def exact_aggregate_counts(C,h,counts,key_of):
    """For h<P^3, rough composites are products of two forced-bank primes.

    Only aggregate band/residue counts are returned. No target-primality
    predicate or labels above P^2 are queried or exposed to the LP.
    """
    _,P,_=source_bank(C);assert h<P**3
    limit=h//P
    assert limit<P*P
    mask=small_mask(C,max(C,limit))
    forced=[p for p in range(P,limit+1) if not mask[p]]
    composite=Counter();pairs=0
    for i,p in enumerate(forced):
        if p*p>h:break
        for q in forced[i:]:
            b=p*q
            if b>h:break
            key=key_of(b);pairs+=1
            for depth in range(4):composite[key[:depth]]+=1
    exact={key:n-composite[key] for key,n in counts.items() if len(key)<=3}
    assert all(0<=exact[k]<=counts[k] for k in exact)
    return exact,dict(P=P,source_prime_ceiling=C,derived_factor_ceiling=limit,
                      derived_factors_below_square=True,forced_prime_count=len(forced),
                      ordered_products=pairs,maximum_target=h,regime_cube=P**3,
                      individual_target_labels_queried=0)

def make_forecasts(data,C):
    counts=data['counts']
    if not counts:return {'A':{},'B':{}}, {'A':{},'B':{}},{}
    ticks=Counter();max_err=0
    for b,key,_ in data['atoms']:
        tick,error=onset_density(C,b);max_err=max(max_err,error)
        for depth in range(5):ticks[key[:depth]]+=tick
    A={k:Q(ticks[k],FORECAST_SCALE) for k in counts}
    exact,proof=exact_aggregate_counts(C,data['h'],counts,data['key_of'])
    B={k:Q(exact[k]) if len(k)<=3 else Q(counts[k]*exact[k[:3]],counts[k[:3]]) for k in counts}
    boundsA={k:(Q(0),Q(n)) for k,n in counts.items()}
    boundsB={k:(Q(exact[k]),Q(exact[k])) if len(k)<=3 else (Q(0),Q(n)) for k,n in counts.items()}
    proof.update(maximum_A_probability_enclosure_width_ticks=max_err,
                 forecast_scale=FORECAST_SCALE,rho_C=str(source_bank(C)[2]),
                 B_phase_rule='uniform eligible-slot allocation within exact band/mod-12 parent')
    return {'A':A,'B':B},{'A':boundsA,'B':boundsB},proof
