"""Singular-series and root-pair model forecasts. All local factors use residue arithmetic."""
from decimal import Decimal,localcontext
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import factorial,prod,isqrt
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parents[1]
DEGREES=(5,7,9,11)
def dump(path,obj):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
@cache
def moduli(limit):
    return [p for p in range(2,limit+1) if all(p%k for k in range(2,isqrt(p)+1))]
def rational_decimal(value,places=12):
    with localcontext() as ctx:
        ctx.prec=places+20
        return format(Decimal(value.numerator)/Decimal(value.denominator),f'.{places}f')
def factor(points,p):
    return F((p-len({x%p for x in points}))*p**(len(points)-1),(p-1)**len(points))
@cache
def coefficient(points):
    # S_k(points) divided by the common, k-specific product over primes above 3.
    k=len(points)
    coeff=prod(factor(points,p) for p in (2,3))
    for p in moduli(max(points)):
        if p>3 and len({x%p for x in points})!=k:
            coeff*=F(p-len({x%p for x in points}),p-k)
    return coeff
@cache
def universal_ratio(B=1009):
    # (U3/U2)_p = 1-2/((p-1)(p-2)); the sum over all integers above B telescopes.
    upper=prod(F(p*(p-3),(p-1)*(p-2)) for p in moduli(B) if p>3)
    return upper*(1-F(2,B-1)),upper
@cache
def series(d):
    pair=coefficient((0,d));terms=[coefficient((0,a,d)) for a in range(1,d)]
    return pair,sum(terms),terms
def mean(d,X):
    p,t,_=series(d);a,b=universal_ratio()
    with localcontext() as ctx:
        ctx.prec=75
        lg=Decimal(X).ln()
        return a*t/p/F(lg.next_plus()),b*t/p/F(lg.next_minus())
def geode(roots,r):return (1-r)*prod((r-a)*(r-a-1) for a in roots)
def starts(deg,cap):
    m=(deg-1)//2
    for x in combinations(range(2,cap-m+2),m):
        yield tuple(a+i for i,a in enumerate(x))
@cache
def polynomial(roots):
    v=[geode(roots,r) for r in range(2*len(roots)+2)];out=[]
    while v:out.append(v[0]);v=[b-a for a,b in zip(v,v[1:])]
    return tuple(out)
@cache
def bank(deg,cap=14):
    return [(root,polynomial(root)) for root in starts(deg,cap)]
def best_poisson(d,mu):
    n,q=mu.numerator,mu.denominator
    weights=[n**k*q**(d-k)*(factorial(d)//factorial(k)) for k in range(d+1)]
    best=None
    for roots,coeff in bank(d):
        s=sum(x*y for x,y in zip(coeff,weights))
        if best is None or s*best[1]>best[0]*coeff[0]:best=(s,coeff[0],roots)
    return F(best[0],best[1]*(q**d)*factorial(d)),best[2]
def threshold(d):
    # For each minorant e^t E[P] decreases from P(0) with nonpositive coefficients.
    den=10**6;lo,hi=0,50*den
    assert best_poisson(d,F(hi,den))[0]<0
    while hi-lo>1:
        m=(lo+hi)//2
        if best_poisson(d,F(m,den))[0]>0:lo=m
        else:hi=m
    return [lo,hi]
def run():
    # The arithmetic model has no address interface. Counter is incremented before rejection.
    from guard import Guard
    guard=Guard()
    with localcontext() as ctx:
        ctx.prec=70
        def modeled(d,X):
            a,b=mean(d,X);mu=(a+b)/2
            return Decimal(series(d)[0].numerator)/Decimal(series(d)[0].denominator)*(-Decimal(mu.numerator)/Decimal(mu.denominator)).exp()
        points=[10000,100000,1000000,2000000,10**7,10**8,10**9]
        forecasts=[dict(X=x,ratios={key:format(modeled(a,x)/modeled(b,x),'.12f') for key,a,b in [('30/6',30,6),('6/2',6,2),('210/30',210,30)]}) for x in points]
    ratios=universal_ratio()
    source={str(d):dict(pair_normalized=str(series(d)[0]),triple_sum_normalized=str(series(d)[1]),
                         triple_normalized_by_offset=[str(v) for v in series(d)[2]]) for d in (2,4,6,12,30,42,60,90,210)}
    dump(ROOT/'forecasts/F5.json',dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=guard.queries,
        model='Pair singular factor times Poisson void at conditional mean sum(S3/S2)/log(X); endpoint model, rounded 12 places; predictions only',
        universal_ratio_cutoff=1009,universal_ratio_interval=list(map(str,ratios)),rational_factors=source,rows=forecasts))
    pred=[]
    for d in (30,60,90,210):
        a,b=mean(d,10**9);m=F(round((a+b)/2*1000000),1000000)
        pred.append(dict(d=d,conditional_mean_model_interval=[rational_decimal(a,15),rational_decimal(b,15)],
                displayed_endpoints='nearest decimal; exact factors in F5',mean_for_polynomial=str(m),
                best={str(deg):dict(roots=list(root),expected=str(val),positive=val>0) for deg in DEGREES for val,root in [best_poisson(deg,m)]}))
    dump(ROOT/'forecasts/F6.json',dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=guard.queries,
         model='Poisson factorial moments; root starts 2..14 disjoint; positivity threshold multiples of 1e-6',
         thresholds={d:threshold(d) for d in DEGREES},rows=pred))
if __name__=='__main__':run()
