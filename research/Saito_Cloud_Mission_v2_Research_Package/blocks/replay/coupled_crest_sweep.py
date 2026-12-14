"""A standalone zero-PNT capacity sweep on the single- and paired-endpoint quotient grids."""
import argparse
import bisect
import json
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
from pathlib import Path

from crest_schur import log_prime

TICK = 10**10
LOG_SCALE = 10**18


def ceiling(value):
    return -((-value.numerator)//value.denominator)


@lru_cache(maxsize=None)
def log_upper(value):
    """Directed upper log for positive rational value >=1, using only integers."""
    assert value >= 1
    n, d = value.numerator, value.denominator
    k = n.bit_length() - d.bit_length()
    if n < (d << k):
        k -= 1
    d <<= k
    # t=(m-1)/(m+1) for the reduced mantissa m in [1,2).
    t = ((n-d)*LOG_SCALE+n+d-1)//(n+d)
    power = t
    total = 0
    for i in range(24):
        total += (power + 2*i)//(2*i+1)
        power = (power*t*t + LOG_SCALE**2-1)//LOG_SCALE**2
    # Exact remainder at t<=1/3 bounded by 2*(1/3)^49/(49*(1-1/9)) < 1/LOG_SCALE.
    # 693147180559945310/1e18 exceeds log(2) by the exact Taylor test below.
    return F(k*693147180559945310+2*total+1, LOG_SCALE)


def baseline():
    primes = (2,3,5)
    lower = upper = F(0)
    for p in primes:
        a,b=log_prime(p)
        w=F(1,p)-F(1,30)
        lower += a*w
        upper += b*w
    assert log_prime(2)[1] < F(693147180559945310, LOG_SCALE)
    return lower, upper


def entropy_cap(lo,hi,a_lower):
    width=hi-lo
    if not lo or width>lo:
        return None
    entropy = lo*log_upper(hi/lo) + width*log_upper(hi/width)
    return ceiling(entropy*TICK/a_lower)


def table(bank, J):
    d=bank['denominator']
    numer={int(k):v for k,v in bank['numerators'].items()}
    w=0
    r={0:0}
    for j in range(1,J+1):
        w += sum(v for k,v in numer.items() if j%k==0)
        r[j] = d-w
    return d,r,int(d*(1-F(*bank['max_height']))),int(d*(1-F(*bank['min_height'])))


def grid(lam,J,a_lower):
    points={F(0)}
    for j in range(1,J+2):
        if lam is not None:
            points.add(lam/j)
        points.add(F(1,j))
    points=sorted(points)
    # The open-lower, closed-upper atom has constant coefficients.
    cells=[]
    for lo,hi in zip(points,points[1:]):
        m=(lo+hi)/2
        j=1//m
        t=lam//m if lam is not None else None
        cells.append((hi,entropy_cap(lo,hi,a_lower),j,t))
    return cells


def bounds_for_cells(cells,lower,upper):
    # Outward rounding relaxes the feasible polytope.
    return [(h,cap,j,t,lower*h//1,ceiling(upper*h)) for h,cap,j,t in cells]


def interval(table4, j):
    d,r,tail_lo,tail_hi=table4
    return (r[j],r[j]) if j in r else (tail_lo,tail_hi)


