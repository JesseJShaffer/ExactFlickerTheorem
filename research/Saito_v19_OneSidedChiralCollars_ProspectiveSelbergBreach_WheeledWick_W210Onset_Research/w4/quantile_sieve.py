"""A rational support-safe square upper for the surviving prefix."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import gcd,isqrt,lcm

@cache
def weights(w,z):
    mob=[1]*(z+1);phi=list(range(z+1))
    for p in range(2,z+1):
        if phi[p]!=p:continue
        for d in range(p,z+1,p):
            phi[d]-=phi[d]//p;mob[d]*=-1
        for d in range(p*p,z+1,p*p):mob[d]=0
    support=[d for d in range(1,z+1) if mob[d] and gcd(d,w)==1]
    norm=sum((Fraction(1,phi[d]) for d in support),Fraction())
    res={};scale=1<<24
    for d in support:
        subtotal=sum((Fraction(1,phi[a]) for a in support if a<=z//d and gcd(a,d)==1),Fraction())
        res[d]=round(scale*Fraction(mob[d]*d,phi[d])*subtotal/norm)
    assert res[1]==scale
    coef=defaultdict(int)
    for d,x in res.items():
        for f,y in res.items():coef[lcm(d,f)]+=x*y
    return scale,tuple(sorted(coef.items()))

def bound(n,w,ctr):
    z=min(256,isqrt(2*n//w))
    assert z>=1 and z**3<=n*n+2*n
    scale,expanded=weights(w,z)
    square=sum(co*ctr(n,w,d) for d,co in expanded)
    A=ctr(n,w,1)
    # Each prefix survivor has integer amplitude scale, each remaining slot contributes a square.
    assert square>=0
    survivors=min(A,square//(scale*scale))
    return dict(prefix=z,rough_upper=survivors,expanded_raw_moments=len(expanded),alpha_lower=str(Fraction(A-survivors,A)))
