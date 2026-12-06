"""Uniform lower bound on the W=30 composite quantile, without shell data."""
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
import json

BASE=Path(__file__).resolve().parents[1]
Q0=2*2438993
Q1=2*3500000
T=1<<60

def primes(x):
    good=bytearray([1])*(x+1)
    for p in range(2,isqrt(x)+1):
        if good[p]:good[p*p::p]=bytes((x-p*p)//p+1)
    return [p for p in range(2,x+1) if good[p]]

def discrepancy(w):
    # For every interval of consecutive integers of length t,
    # its reduced-residue count minus phi*t/w is a difference of two prefixes.
    phi=sum(gcd(i,w)==1 for i in range(w))
    v=low=high=0
    for i in range(1,w+1):
        v+=w*(gcd(i,w)==1)-phi
        low=min(v,low);high=max(v,high)
    assert v==0
    return phi,high-low

def produce():
    ps=primes(1200)
    # C_d differs from Q phi/(d*w) by at most (range + phi)/w,
    # including the floor difference in the length of the quotient interval.
    best=None
    for w in (2310,30030,510510):
        phi,spread=discrepancy(w)
        free=[p for p in ps if w%p!=0]
        low_r=[T//p for p in free];high_r=[-(-T//p) for p in free]
        prefix=[0]
        for v in high_r:prefix.append(prefix[-1]+v)
        for j,p0 in enumerate(free):
            small=prefix[j];low=high=squarelo=0
            for k,p in enumerate(free[j:],1):
                l=low_r[j+k-1];h=high_r[j+k-1]
                low+=l;high+=h;squarelo+=l*l
                # Unit-normalized Bonferroni: B - A*B - sum of B-pairs.
                scaled=2*low*T-2*small*high-(high*high-squarelo)
                terms=k+j*k+k*(k-1)//2
                # 10*tail > wheel population suffices for quantile >=p0.
                # Bound normalized loss for all Q>=Q0 at that smallest length.
                rail_hi=Fraction(4,15)+Fraction(8,Q0)
                margin=Fraction(10*phi*scaled,2*w*T*T)-Fraction(10*terms*(spread+phi),w*Q0)-rail_hi
                if margin>0 and (best is None or (p0,margin)>(best[0],best[1])):
                    best=p0,margin,w,p,phi,spread,terms
    p,margin,w,end,phi,spread,terms=best
    result=dict(id='F8',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,
                N_interval=[Q0//2,Q1//2],uniform_q90_lower=p,base=w,phi=phi,
                prefix_discrepancy_numerator=spread,last_medium_prime=end,
                number_of_uniform_terms=terms,strict_rank_margin_per_slot=[str(margin.numerator),str(margin.denominator)],
                forecast_first_exception_bracket=[2438994,2874846],bracket_status='model prediction only',
                uniform_method='Bonferroni lower count of base-coprime composites avoiding all primes below the floor and having a medium-prime divisor; all phase bounds uniform; zero physical count queries',
                previous_sample_data='model bracket uses only the onset region stated in the public mission; no monotonicity assumption in the proof')
    (BASE/'forecasts/F8.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    return result
if __name__=='__main__':print(produce())
