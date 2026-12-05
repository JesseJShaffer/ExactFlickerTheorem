"""Build the exact Schur bank by collapsing upper divisor fibers to their lcm."""
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, lcm, prod


def lattice_bank(primes, first_jump, bareiss, log_prime):
    W = prod(primes)
    jordan = prod(p*p - 1 for p in primes)
    mu = {1: 1}
    for p in primes:
        mu.update({p*d: -sign for d,sign in mu.items()})
    ds = sorted(mu)
    pins = [d for d in ds if d < first_jump]
    def entry(d,e):
        return mu[d]*mu[e]*((W//lcm(d,e))**2 - (jordan if d==e==1 else 0))
    gram = [[entry(d,e) for e in pins] for d in pins]
    lam = bareiss(gram,[mu[d]*(W//d) for d in pins])
    common = lcm(*(a.denominator for a in lam))
    scaled = [int(a*common) for a in lam]
    divisor = common*W
    raw = {d:d*sum(entry(d,e)*a for a,e in zip(scaled,pins)) for d in ds}
    common_factor = gcd(divisor,*raw.values())
    denom = divisor//common_factor
    nums = {d:n//common_factor for d,n in raw.items()}
    assert sum(n*(W//d) for d,n in nums.items())==0
    assert all(nums[d]==denom*mu[d] for d in pins)
    assert all(sum(n for d,n in nums.items() if j%d==0)==0 for j in range(2,first_jump))
    assert sum(n for d,n in nums.items() if first_jump%d==0)==denom
    low=high=Fraction(0)
    for p in primes:
        z=Fraction(sum(n*(W//d) for d,n in nums.items() if d%p==0),denom*W)
        left,right=log_prime(p)
        low+=min(-z*left,-z*right)
        high+=max(-z*left,-z*right)
    coef_hash=sha256(json.dumps([[d,n] for d,n in nums.items()],separators=(',',':')).encode()).hexdigest()
    return dict(period=W,numerators=nums,denominator=denom,first_jump=first_jump,pins=pins,
                coefficient_sha256=coef_hash,drift_floor_ceil_trillionths=[
                    (low*10**12).__floor__(),(high*10**12).__ceil__()])
