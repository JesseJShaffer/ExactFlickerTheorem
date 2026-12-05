"""Exact constants and finite Selberg quadratic identity for the block deduction."""
from fractions import Fraction as F
from math import gcd, prod
from itertools import combinations


def check():
    e=F(6573568213,31250000000000)
    lam=F(2001,2000)
    h=lam-1
    a=2*h-2*(1+lam)*e
    average=(a*(1-e)+e*(1-3*e))/h
    assert a>0 and average>F(73712,100000)
    assert (average-F(7,10)*lam)**2/(10*2000**2)>F(3,10**11)
    for M in (342,3319,3320):
        ps=(2,3,5,7,11,13,17,19)
        z=19
        subsets=[s for i in range(len(ps)+1) for s in combinations(ps,i) if prod(s)<=z]
        f={prod(s):prod([F(1 if 2*M%p==0 else 2,p) for p in s],start=F(1)) for s in subsets}
        g={prod(s):prod([f[p]/(1-f[p]) for p in s],start=F(1)) for s in subsets}
        G=sum(g.values())
        mu={prod(s):(-1)**len(s) for s in subsets}
        w={d:sum(mu[r//d]*mu[r]*g[r] for r in g if r%d==0)/(G*f[d]) for d in f}
        quad=sum(w[d]*w[t]*f[d]*f[t]/f[gcd(d,t)] for d in w for t in w)
        assert w[1]==1 and quad==1/G and all(abs(w[d])<=d for d in w)
    return dict(norm=str(e),midpoint_ratio=str(lam),unsigned_constant_term=str(a),
                mean_lower_coefficient=str(average),explicit_residual_density_lower='1/100000000000',
                checked_sieve_quadratic_forms=3)
