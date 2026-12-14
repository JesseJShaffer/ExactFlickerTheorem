"""Independent whole prime-only rough slice with the address used as the kFlexp centre."""
import argparse
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
TICKS=10**12

def pack(v):
    return [v.numerator*TICKS//v.denominator, -(-v.numerator*TICKS//v.denominator)]

def prime_base(limit):
    v=bytearray([1])*(limit+1)
    v[0:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if v[p]:
            v[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if v[p]]

def sq_images(d,primes):
    ps=[p for p in primes if d%p==0]
    local={p:{x*x%p for x in range(1,p)} for p in ps}
    def chi(x):
        value=1
        for p in ps:
            r=x%p
            if not r:
                return 0
            if r not in local[p]:
                value=-value
        return value
    return chi

def data(d):
    y=d*d
    upper=y+2*d
    left=y
    right=upper+1
    rest=list(range(left,right+1))
    rank=[0]*len(rest)
    primes=prime_base(isqrt(right))
    for p in primes:
        for i in range((-left)%p,len(rest),p):
            while rest[i]%p==0:
                rest[i]//=p
                rank[i]+=1
    for i,n in enumerate(rest):
        rank[i]+=int(n>1)
    chi=sq_images(d,primes)
    signs={a:[0,0,0] for a in [-1,1]}
    weighted={k:F(0) for k in ('total','split','inert','chi_times_shift_over_p',
                                'liouville_times_shift_over_p','split_shift_over_p',
                                'inert_shift_over_p','adjacent_flog2_absolute_upper')}
    prime_count=0
    for n in range(y+1,upper+1):
        i=n-left
        if rank[i]!=1:
            continue
        physical=F(1,n)
        prime_count+=1
        a=chi(n)
        assert a in (-1,1)
        shifted=chi(n*n-1)
        lh=(-1)**(rank[i-1]+rank[i+1])
        signs[a][shifted+1]+=1
        weighted['total']+=physical
        side='split' if a==1 else 'inert'
        weighted[side]+=physical
        weighted[side+'_shift_over_p']+=physical*shifted
        weighted['chi_times_shift_over_p']+=physical*a*shifted
        weighted['liouville_times_shift_over_p']-=physical*lh
        weighted['adjacent_flog2_absolute_upper']+=F(3,n-1)*physical
    assert sum(sum(v) for v in signs.values())==prime_count
    assert weighted['chi_times_shift_over_p']==weighted['split_shift_over_p']-weighted['inert_shift_over_p']
    assert weighted['split']+weighted['inert']==weighted['total']
    return dict(D=d,physical_interval_open_closed=[y,upper],rough_prime_count=prime_count,
                shifted_character_histogram_split=signs[1],shifted_character_histogram_inert=signs[-1],
                harmonic_enclosures={name:pack(x) for name,x in weighted.items()},
                normalized_character_correlation=pack(weighted['chi_times_shift_over_p']/weighted['total']),
                normalized_liouville_correlation=pack(weighted['liouville_times_shift_over_p']/weighted['total']),
                lpf_gpf_flog_offset_zero_count=prime_count)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    obj=dict(tick_denominator=TICKS,
             carrier="all D^2-rough addresses in (D^2,D^2+2D], which are precisely its primes",
             physical_centre="X=n, consecutive collar endpoints (n-1,n+1)",
             rows=[data(d) for d in (163,427,907,1483,2683,5923,15,39)])
    f=HERE/'prime_shell.json'
    if a.write:
        f.write_text(json.dumps(obj,indent=2)+'\n')
    elif json.loads(f.read_text())!=obj:
        raise ValueError("Physical prime-only shell receipts differ.")
    print('Eight complete prime-only rough square shells and harmonic correlations: PASS')
if __name__=='__main__':
    main()
