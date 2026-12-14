"""Count primes with the first two binary Geode layers and disjoint square axes."""
from bisect import bisect_right
from math import isqrt


def quartic_count(counter, first, last, head):
    if first > last:
        return dict(prime_count=0, moments=[0,0,0], square_branch=0, geode_layers=[0,0])
    if first < 2 or head < 2:
        raise ValueError('Require first>=2 and a head at least 2.')
    counter.require_square_horizon(last)
    primes=counter.primes
    depth=bisect_right(primes, head)
    u = primes[depth] if depth<len(primes) else head+1
    if last>=u**4:
        raise ValueError(f'This projection needs B < u^4, with residual factor floor u={u}.')
    ceiling=lambda a,b:-(-a//b)
    zero=counter.proper_clear(first,last,depth)
    singles=pairs=squares=0
    n_pairs=0
    for i in range(depth,bisect_right(primes,isqrt(last))):
        p=primes[i]
        singles+=counter.progression(max(p,ceiling(first,p)),last//p,1,0,depth)
        # Every proper collision of two distinct owners uses a third rough factor.
        rmax=last//(p*u)
        for j in range(i+1,bisect_right(primes,min(isqrt(last),rmax))):
            r=primes[j]
            n_pairs+=1
            d=p*r
            a=max(u,ceiling(first,d),ceiling(r,p))
            b=last//d
            if a<=b:pairs+=counter.progression(a,b,1,0,depth)
        # Repeated owner p: residual r is strictly below u^2 and rough, hence prime.
        bottom=max(u,ceiling(first,p*p))
        top=last//(p*p)
        if bottom<=top:
            squares+=counter.progression(bottom,top,1,0,depth)-int(bottom<=p<=top)
    g1=2*singles
    g2=5*(singles+2*pairs)
    numerator=15*zero-10*g1+g2+5*squares
    assert numerator>=0 and numerator%15==0
    return dict(prime_count=numerator//15,moments=[zero,singles,pairs],
                square_branch=squares,geode_layers=[g1,g2],potential_pair_terms=n_pairs)
