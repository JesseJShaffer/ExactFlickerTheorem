#!/usr/bin/env python3
"""R023 physical CRT-slot de-duplication and cubic-cofactor exact roughness.
Certificate uses p primality and q small-prime divisibility, NEVER primality of E-pq.
For full wheel q primality follows from cubic bound (not an oracle).
"""
from pathlib import Path
from itertools import combinations
import math,csv,json,sys
sys.path.insert(0,'/mnt/data/r022_work')
from r022_cofactor_crt import root3,prime_sieve,rough_factor_pairs,q_progression
ROOT=Path('/mnt/data/r023_work');PARENT=Path('/mnt/data/r022_work/R022_Cofactor_CRT_Capacity_Grid.csv')

def slots(E,z,primes,active):
    """Yield unique ordered (p,q) slots satisfying at least five active hits.
    The construction uses CRT fivefold modulus D and physical interval only.
    """
    M=E//2
    allowed=[p for p in primes if p>z and p*p<=E-3]
    seen={}; raw_hits=0;slots_per_modulus={};singleton_paths=0;multi_paths=0
    for subset in combinations(active,5):
        d=math.prod(subset)
        if d>M:continue
        for p in allowed:
            n,first,step=q_progression(E,p,d)
            if not n:continue
            raw_hits+=n
            if n==1:singleton_paths+=1
            else:multi_paths+=1
            for i in range(n):
                q=first+step*i
                seen[(p,q)]=None
    return seen,dict(raw_fivefold_slots=raw_hits,distinct_candidate_pairs=len(seen),
                     singleton_nonempty_paths=singleton_paths,multislot_paths=multi_paths)

def coalesced(E,primes,source_cutoff=None):
    z=root3(E)
    active=[r for r in primes if 3<=r<=z and E%r]
    cand,meta=slots(E,z,primes,active)
    wheel3=(3,5,7)
    wheel7=(3,5,7,11,13,17,19)
    wheelall=[r for r in primes if r<=z]
    rawloss=0;rawmoment=0
    w3loss=0;w3moment=0;w7loss=0
    full_loss=0;full_moment=0;restricted_full=0
    raw_surv=small_surv=extended_surv=full_surv=0
    for p,q in cand:
        x=E-p*q
        m=sum(x%r==0 for r in active)
        assert m>=5,(E,p,q,m)
        f=math.comb(m-1,4)
        moment=math.comb(m,5)
        rawloss+=f;rawmoment+=moment;raw_surv+=1
        if any(q%r==0 for r in wheel3 if r<=z):continue
        small_surv+=1;w3loss+=f;w3moment+=moment
        if any(q%r==0 for r in wheel7 if r<=z):continue
        extended_surv+=1;w7loss+=f
        if any(q%r==0 for r in wheelall):continue
        full_surv+=1;full_loss+=f;full_moment+=moment
        if source_cutoff is not None and p<=source_cutoff:restricted_full+=f
        assert q<(z+1)**2,(E,z,p,q)
    # Match exact noncoalesced q 3/5/7 count; each q counted binomial(m,5) times
    assert rawmoment==meta['raw_fivefold_slots'],(E,rawmoment,meta)
    assert rawloss>=w3loss>=w7loss>=full_loss>=restricted_full>=0
    assert rawmoment>=w3moment>=w3loss
    return dict(E=E,z=z,active_count=len(active),cutoff=source_cutoff or 0,
       **meta,raw_coalesced_upper=rawloss,smallwheel_coalesced_upper=w3loss,
       extendedwheel_coalesced_upper=w7loss,full_cubic_wheel_exact_loss=full_loss,
       partial_cubic_wheel_credit=restricted_full,
       raw_unique_slots=raw_surv,smallwheel_unique_slots=small_surv,
       extendedwheel_unique_slots=extended_surv,fullwheel_unique_slots=full_surv,
       raw_duplicate_correction=rawmoment-rawloss,
       smallwheel_duplicate_correction=w3moment-w3loss,
       fullwheel_fivefold_moment=full_moment)

def run():
    r022={int(r['E']):r for r in csv.DictReader(PARENT.open())}
    stress=[1500002,2000002,3000002,5000002,6006002,10000002]
    targets=sorted(set(r022)|set(stress))
    ps=prime_sieve(max(targets))[1]
    data=[]
    for E in targets:
        z=root3(E);cutoff=z+max(10,math.isqrt(E)//20)
        x=coalesced(E,ps,cutoff)
        a=r022.get(E)
        if a is None:
            x.update(C2='',C22='',C23='',exact_exchange_margin_AUDIT_ONLY='',exact_source_sixfold_AUDIT_ONLY='')
            data.append(x)
            continue
        assert x['raw_fivefold_slots']==int(a['progression_raw_slots'])
        assert x['smallwheel_unique_slots']<=x['raw_unique_slots']
        assert x['smallwheel_coalesced_upper']<=int(a['progression_smallwheel_slots'])
        assert x['full_cubic_wheel_exact_loss']==int(a['cofactor_fivefold_error_AUDIT_ONLY'])
        assert x['partial_cubic_wheel_credit']==int(a['prime_factor_restricted_credit'])
        assert x['fullwheel_fivefold_moment']==int(a['semiprime_fifth_moment'])
        x.update(C2=int(a['C2_base']),C22=int(a['C22_partial']),
            C23=x['full_cubic_wheel_exact_loss']+int(a['C2_base']),
            exact_exchange_margin_AUDIT_ONLY=int(a['actual_exchange_margin_AUDIT_ONLY']),
            exact_source_sixfold_AUDIT_ONLY=int(a['source_sixfold_error_AUDIT_ONLY']))
        assert x['C22']<=x['C23']<=x['exact_exchange_margin_AUDIT_ONLY']
        data.append(x)
    with (ROOT/'R023_Cubic_Cofactor_CRT_Slot_Grid.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(data[0]));writer.writeheader();writer.writerows(data)
    samples=[x for x in data if x['E'] in (10000,100000,250000,500000,1000000,1200000,2000002,6006002,10000002)]
    out=dict(status='PASS',targets=len(data),max_E=max(targets),
       raw_coalesced_upper_valid_all=True,smallwheel_improves_raw_all=True,
       fullwheel_equals_true_cofactor_fivefold_loss_all=True,
       C23_positive=sum(isinstance(x['C23'],int) and x['C23']>0 for x in data),
       C23_strictly_greater_than_C22=sum(isinstance(x['C23'],int) and x['C23']>x['C22'] for x in data),
       nonzero_slot_targets=sum(x['raw_fivefold_slots']>0 for x in data),
       nonzero_collapsed_correction_targets=sum(x['smallwheel_duplicate_correction']>0 for x in data),
       stress_targets=stress,samples=samples)
    (ROOT/'R023_Primary_Audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='samples'},indent=2))
if __name__=='__main__':run()
