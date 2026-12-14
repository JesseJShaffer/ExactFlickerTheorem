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


def minimum(rows,weights):
    """Convex piecewise-linear minimum cost under capacities and successive prefix boxes."""
    base_cost=0
    left=right=0
    slopes=[]
    for row,w in zip(rows,weights):
        hi,cap,j,t,lo_bound,hi_bound=row
        width=hi_bound-left if cap is None else min(cap,hi_bound-left)
        assert width >= 0
        if width:
            bisect.insort(slopes,(w,width))
        right += width
        while left < lo_bound:
            slope,capacity=slopes.pop(0)
            take=min(capacity,lo_bound-left)
            left += take
            base_cost += take*slope
            if capacity>take:
                slopes.insert(0,(slope,capacity-take))
        while right > hi_bound:
            slope,capacity=slopes.pop()
            take=min(capacity,right-hi_bound)
            right -= take
            if capacity>take:
                slopes.append((slope,capacity-take))
        assert left<=right
    return base_cost+sum(slope*capacity for slope,capacity in slopes if slope<0)


def interval(table4, j):
    d,r,tail_lo,tail_hi=table4
    return (r[j],r[j]) if j in r else (tail_lo,tail_hi)


def projection(bank,tab,rows,lam,baseline_range):
    den=tab[0]
    ratio_lo,ratio_hi=baseline_range
    a_lo,a_hi=(F(s,10**12) for s in bank['drift_floor_ceil_trillionths'])
    dif=F(1) if lam is None else lam-1
    const_lo=dif*TICK*a_lo/ratio_hi
    const_hi=dif*TICK*a_hi/ratio_lo
    low_weights=[]
    up_weights=[]
    for h,cap,j,t,lo_b,hi_b in rows:
        lo,hi=interval(tab,j)
        if t is not None:
            lo2,hi2=interval(tab,t)
            lo,hi=lo2-hi,hi2-lo
        low_weights.append(lo)
        up_weights.append(-hi)
    lower=const_lo+F(minimum(rows,low_weights),den)
    upper=const_hi-F(minimum(rows,up_weights),den)
    return lower//1,ceiling(upper)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--crests',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--slots',type=int,default=840)
    parser.add_argument('--ratios',type=str,default='1005,1010,1015,1016,1017,1018,1019,1020,1021,1022,1023,1025,1030')
    args=parser.parse_args()
    level=args.slots
    a=baseline()
    banks=json.loads(args.crests.read_text())['banks']
    lo30,hi30=a
    banks.append({'period':30,'denominator':1,'numerators':{1:1,2:-1,3:-1,5:-1,30:1},
                  'min_height':[0,1],'max_height':[1,1],
                  'drift_floor_ceil_trillionths':[lo30*10**12//1,ceiling(hi30*10**12)]})
    tabs=[table(bank,level) for bank in banks]
    prefix=grid(None,level,a[0])
    lo,hi=TICK,6*TICK//5
    history=[[lo,hi]]
    for i in range(24):
        rows=bounds_for_cells(prefix,lo,hi)
        trials=[projection(bank,tab,rows,None,a) for bank,tab in zip(banks,tabs)]
        lo2=max([lo]+[x[0] for x in trials])
        hi2=min([hi]+[x[1] for x in trials])
        assert lo2<=hi2
        if (lo,hi)==(lo2,hi2):
            break
        lo,hi=lo2,hi2
        history.append([lo,hi])
    sweep=[]
    for ci in map(int,args.ratios.split(',')):
        c=F(ci,1000)
        lam=c*c
        cells=grid(lam,level,a[0])
        rows=bounds_for_cells(cells,lo,hi)
        signed={str(bank['period']):projection(bank,tab,rows,lam,a)[0]
                  for bank,tab in zip(banks,tabs)}
        direct=lo*lam-hi
        best=max(max(signed.values()),direct//1)
        sweep.append(dict(c=[c.numerator,c.denominator],cells=len(rows),direct_prefix_lower_ticks=direct//1,
                          paired_lower_ticks=signed,best_lower_ticks=best,strict_positive=best>0))
    out={'tick':TICK,'prefix_normalizer':'A30','objective':'(psi(c²x)-psi(x))/(A30 x)',
         'method':'independent cumulative bounds and factorial-binomial interval capacities, exact convex piecewise-linear dynamic programming',
         'J':level,'prefix_history':history,'sweep':sweep}
    args.output.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    main()
