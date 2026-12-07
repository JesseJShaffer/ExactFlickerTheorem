"""Check every order proof, gap witness, recovered species, and original ray coordinate."""
import gzip
import json
from math import gcd,isqrt,prod
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent))
from certify import NAMES,rsc
from centered import log_merit_ticks
from order_test import excludes_two_factors

def verify():
    proof=json.loads(gzip.decompress((HERE/'witnesses.json.gz').read_bytes()))
    valid={2};cubic=0
    for s,(qs,ws) in sorted(proof['order_pool'].items(),key=lambda pair:int(pair[0])):
        n=int(s);assert n>2 and n%2 and len(qs)==len(ws)==len({p for p,e in qs})
        F=prod(p**e for p,e in qs)
        assert F>1 and (n-1)%F==0 and excludes_two_factors(n,F)
        for (p,e),w in zip(qs,ws):
            assert p in valid and e>0 and 1<w<n and pow(w,n-1,n)==1 and gcd(pow(w,(n-1)//p,n)-1,n)==1
        cubic+=int(F*F<=n);valid.add(n)
    # The cubic test must detect the factor pair of every composite toy control
    # whose prime divisors all lie in 1 modulo F, including squares and R=0.
    for F in range(2,32):
        for i in range(1,F):
            for j in range(i,F):
                n=(1+i*F)*(1+j*F)
                if F**3>n:assert not excludes_two_factors(n,F)
    forecasts=json.loads((ROOT/'forecasts/F3_LIMBS.json').read_bytes())
    proj=json.loads((ROOT/'receipts/w3_centered.json').read_bytes())
    rays={r['delta']:r for r in forecasts['corridors']}
    centered={r['delta']:r for r in proj['corridors']}
    outputs=[]
    for row in proof['gaps']:
        p,q,k,delta=(row[x] for x in ('p','q','k','delta'))
        assert p in valid and q in valid and 1<=k<=4096 and p<q and p%2==q%2==1
        X=rays[delta]['r0']+k*rays[delta]['M'];a,b=row['offsets'];g=q-p
        assert X+a==p and X+b==q and a<0<b and g==row['gap']
        assert len(row['odd_interior'])==(g-2)//2
        count=dict.fromkeys(NAMES,0);unknown=0;types={'factor':0,'Fermat':0}
        for n,(witness,fs,lab) in zip(range(p+2,q,2),row['odd_interior']):
            tag,v=witness;types[tag]+=1
            if tag=='factor':assert 1<v<n and n%v==0
            else:assert tag=='Fermat' and 1<v<n and pow(v,n-1,n)!=1
            if fs:
                assert len(fs)>=2 and set(fs)<=valid and prod(fs)==n and fs==sorted(fs) and rsc(fs)==lab;count[lab]+=1
            else:assert lab is None;unknown+=1
        assert unknown==row['unknown_species_count'] and count==row['known_odd_species']
        # A prime-free open interval carrying these endpoints straddles the
        # physical center, so the center's immediately adjacent primes are the stated endpoints.
        assert g<=centered[delta]['maximum_observed_spacing_signal']
        outputs.append(dict(delta=delta,k=k,p=p,q=q,gap=g,offsets=[a,b],merit_outward_1e4=log_merit_ticks(g,p),
            equals_corridor_max_observed_spacing=g==centered[delta]['maximum_observed_spacing_signal'],
            same_width_as_max_preliminary_merit_row=g==centered[delta]['spacing_signal_at_max_preliminary_merit'],
            odd_interior=(g-2)//2,even_interior=g//2,compositeness_witness_counts=types,
            completely_factored_odd_slots=sum(count.values()),unknown_odd_species_count=unknown,
            exact_species_known=count,complete_odd_species_histogram=(unknown==0)))
    out=dict(evidence_class='POST_OPENING_INDEPENDENT_RECURSIVE_ORDER_AND_INTERIOR_CERTIFICATES',
             order_pool_prime_count_including_two=len(valid),cubic_order_nodes=cubic,
             observed_spacing_maxima={r['delta']:r['maximum_observed_spacing_signal'] for r in proj['corridors']},
             gaps=outputs,scope='All claimed finite gaps have independently certified endpoints and complete odd-interior compositeness. Partial valuations enumerate exact species only for the stated subset. Maxima use the secondary centered search cohort. No assertion of first occurrence.')
    (ROOT/'receipts/w3_supplement.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print('Supplement: '+', '.join(str(x['gap']) for x in outputs)+' verified; every odd interior covered.')
    return out
if __name__=='__main__':verify()
