"""Small exhaustive finite models for the universal statements used by the release."""
from itertools import combinations_with_replacement
from fractions import Fraction
from math import gcd,isqrt
def run():
    rows=0
    for count in range(1,11):
        for factors in combinations_with_replacement((2,3,5,7),count):
            for bound in (7,8,26,27,124,125,342,343):
                s=sum(p**3>bound for p in factors)
                q=factors[(9*count+9)//10-1]
                assert (10*s<=count)==(q**3<=bound)
                assert all(p**3>bound for p in factors[count-s:])
                rows+=1
    supports=[(2,m) for m in (4,8,16)]+[(6,m) for m in (12,18,24,36,72)]
    for w,m in supports:
        assert all((gcd(a,w)==1)==(gcd(a,m)==1) for a in range(2*w*m))
    assert gcd(3,6)!=1 and gcd(3,2)==1
    for n in range(1,2049):
        assert n*n+2*n<=(2*n)**2
        assert isqrt((n+1)**2-1)==n
    return dict(evidence_class='CERTIFIED_FINITE',quantile_multisets_and_boundaries=rows,
        radical_equal_support_examples=supports,radical_one_way_counterexample=dict(m=3,W=6,M=2),
        square_cutoff_endpoint_checks=2048)
