"""Original sixteen-stratum dyadic contraction gap on all six named conductors."""
import argparse
from fractions import Fraction
import json
from math import gcd, isqrt, lcm
from pathlib import Path
from prime_shell import prime_base, sq_images

HERE=Path(__file__).resolve().parent
TICKS=10**9

def dyadic_floor(d):
    y=d*d
    basis=prime_base(isqrt(2*y))
    chi=sq_images(d,basis)
    period=lcm(12,d)
    if d%4!=3 or any(d%(p*p)==0 for p in basis if p*p<=d):
        raise ValueError('The comparison requires odd fundamental D congruent to 3 mod 4.')
    carrier=[[] for _ in range(4)]
    for r in range(period):
        if gcd(r,period)==1:
            slot=2*int(chi(r)<0)+int(r%12 in (5,7))
            carrier[slot].append(r)
    masses=[[Fraction(),Fraction()] for _ in range(4)]
    counts=[0]*4
    per_bin=[]
    cuts=[y+y*j//16 for j in range(17)]
    for a,b in zip(cuts,cuts[1:]):
        first=a+1
        flag=bytearray([1])*(b-a)
        for p in basis:
            if p*p>b:
                break
            strike=max(p*p,first+(-first)%p)
            if strike<=b:
                flag[strike-first::p]=bytes((b-strike)//p+1)
        ns=[sum(flag[(r-first)%period::period].count(1) for r in rs) for rs in carrier]
        assert sum(ns)==flag.count(1)
        for i,n in enumerate(ns):
            counts[i]+=n
            masses[i][0]+=Fraction(n,b)
            masses[i][1]+=Fraction(n,first)
        per_bin.append(ns)
    lower=min(2*min(masses[i][0]/(masses[i][0]+masses[i+2][1]),
                    masses[i+2][0]/(masses[i+2][0]+masses[i][1])) for i in range(2))
    return {'D':d,'window_open_closed':[y,2*y],'total_class_counts':counts,'class_counts_per_bin':per_bin,
            'rational_gap_lower':str(lower),'relative_contraction_lower_ticks':lower.numerator*TICKS//lower.denominator,
            'class_harmonic_mass_intervals':[[str(a),str(b)] for a,b in masses]}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    obj={'denominator':TICKS,'metric':'lower bound on 1 - max of absolute signed/unsigned channel mass',
         'rows':[dyadic_floor(d) for d in (163,427,907,1483,2683,5923)]}
    baseline={163:954602823,907:971614204,2683:976074915,5923:976313163}
    assert all(row['relative_contraction_lower_ticks']==baseline[row['D']] for row in obj['rows'] if row['D'] in baseline)
    path=HERE/'dyadic_margin.json'
    if args.write:
        path.write_text(json.dumps(obj,indent=2)+'\n')
    else:
        assert obj==json.loads(path.read_text())
    print([(r['D'],r['relative_contraction_lower_ticks']) for r in obj['rows']])

if __name__=='__main__':
    main()
