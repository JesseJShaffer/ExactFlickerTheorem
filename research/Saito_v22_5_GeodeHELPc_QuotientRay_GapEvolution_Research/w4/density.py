"""Exact physical exposure of the repaired gap-1586 ray and new prime-blocker certificates."""
from pathlib import Path
from hashlib import sha256
from math import gcd,lcm
from collections import Counter
import json
from order import make_prime_certificates,verify_prime_certificates
from cover import candidate
ROOT=Path(__file__).resolve().parents[1]
X0,S,L,R=21864127487202,60850052705442,775,811
G=L+R
def ceil(a,b):return -((-a)//b)
def multiplicity(l,h,r,m):return max(0,(h-r)//m-(l-1-r)//m)
def run():
    lower=json.loads((ROOT/'receipts/w4_cover.json').read_text())['last']
    upper=808100000000000000000000;law=json.loads((ROOT/'receipts/w4_law12.json').read_text())
    analytic=law['target']['W1S_range_start'];B=law['target']['B1_envelope_components'][0]
    r0=X0-L;ps=(2,3,7,11,13,17,19,23,29,31,37,41)
    assert all(S%q==0 for q in ps) and gcd(r0*(r0+G),S)==1
    live=[i for i in range(2,G,2) if all((r0+i)%p for p in ps)]
    assert len(live)==289
    P=5*43*47
    full=(1<<len(live))-1;ms={}
    for q in (5,43,47):
        for j in range(q):
            x=r0+S*j
            if x%q==0 or (x+G)%q==0:ms[q,j]=None;continue
            ms[q,j]=sum(1<<i for i,s in enumerate(live) if (x+s)%q)
    groups={}
    for j in range(P):
        masks=[ms[q,j%q] for q in (5,43,47)]
        if None in masks:continue
        bits=masks[0]&masks[1]&masks[2]
        groups[j]=bits
    assert all(lcm(S,w)==5*S for w in (9699690,223092870))
    assert len(groups)==3*41*45
    best=sorted(groups,key=lambda j:(groups[j].bit_count(),j))[:4]
    bins=[];blockers=[];offsets=[]
    def interval(a,b):
        l=ceil(a-r0,S);h=(b-r0)//S
        return dict(left=a,right=b,all_ray_starts=h-l+1,
          walls_clear_19_and_23=sum(multiplicity(l,h,j,5) for j in range(5) if ms[5,j] is not None),
          both_walls_clear_through_47=sum(multiplicity(l,h,j,P) for j in groups),
          top_four_starts=sum(multiplicity(l,h,j,P) for j in best))
    n=10**20
    while n<=upper:
        a=max(lower,n);b=min(2*n-1,upper)
        if a<=b:
            counts=interval(a,b);bins.append(counts)
            for j in best:
                k=ceil(ceil(a-r0,S)-j,P)*P+j
                priority=[s for i,s in enumerate(live) if groups[j]>>i&1]
                priority.sort(key=lambda s:(abs(s-G//2),s))
                for _ in range(16):
                    x=r0+k*S
                    if x>b:break
                    witness=next((x+s for s in priority if candidate(x+s)),0)
                    if witness:blockers.append(witness)
                    offsets.append([k,x,x//223092870,x%223092870,k,0,witness])
                    k+=P
        n*=2
    proofs=make_prime_certificates(blockers);valid=verify_prime_certificates(proofs)
    for k,x,t,r_ray,co,rem,p in offsets:
        assert t*223092870+r_ray==r0+S*k==x and x==r0+S*co+rem
        if p:assert p in valid and x<p<x+G
    raw=dict(orders=proofs,columns=['k','left','t_wave_23','r_slot_23','translated_ray_quotient','translated_ray_remainder','interior_prime_or_zero'],starts=offsets)
    (ROOT/'receipts/w4_ray_blockers.json').write_text(json.dumps(raw,sort_keys=True,separators=(',',':'))+'\n')
    out=dict(target_gap=G,search_band=[10**20,upper],proven_lower=lower,unfiltered_odd_interior=792,after_stride=289,stride=S,origin_center=X0,
      wheel_lcm={str(w):lcm(S,w) for w in (9699690,223092870)},refined_modulus_k=P,admissible_classes=len(groups),head47_survivor_histogram=dict(Counter(v.bit_count() for v in groups.values())),best_classes=[[j,groups[j].bit_count()] for j in best],
      exact_repaired_density_numerator=len(groups),exact_repaired_density_denominator=S*P,
      band_counts=interval(lower,upper),early_empirical_intersection=interval(max(analytic[0],B[0],lower),min(analytic[1],B[1],upper)),
      bins=bins,physical_samples=len(offsets),certified_interior_blockers=len(blockers),unresolved=len(offsets)-len(blockers),
      selection='Four lowest remaining-odd-slot classes through 47; ties least k residue. First sixteen starts per chosen class in each dyadic physical bin. Outcome is post-opening. Model envelopes rank intervals only.')
    (ROOT/'receipts/w4_density.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run()
