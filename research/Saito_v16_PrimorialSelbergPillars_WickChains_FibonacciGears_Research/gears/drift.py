"""Finite cyclic discrepancies used in the all-N, fixed-primorial proof."""
from fractions import Fraction as F
from math import gcd
from pathlib import Path
import json
def run(w,K=32):
    c=[int(gcd(n,w)==1) for n in range(w)];phi=sum(c);a=F(phi,w);ss=c+c
    mx=[max(sum(ss[i:i+j]) for i in range(w)) for j in range(w)]
    def blocks(t):return phi*(t//w)+mx[t%w]
    eps=max(F(mx[i])-a*i for i in range(w))+a
    upper=sum(F(2,k*(k+1))*(blocks(k+1)-a*k) for k in range(2,K+1))+F(2,K+1)*eps
    assert upper<2
    return dict(W=w,phi=phi,maximum_count_of_k_consecutive=mx,universal_discrepancy=str(eps),
                limsup_first_power_discrepancy_per_N_upper=str(upper),
                liminf_B_minus_H_per_N_lower=str(2-upper))
if __name__=='__main__':
    (Path(__file__).parent/'drift_audit.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',
        no_observed_shells=True,target_label_queries=0,cutoff=32,rows=[run(w) for w in (1,2,6,30,210)]),sort_keys=True,separators=(',',':'))+'\n')
