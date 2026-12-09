#!/usr/bin/env python3
"""Non-singleton band cover and nested-wave lower propagation.
All producer intervals are prespecified or split in half; min band width 4.
No target-label query in the lower producer. Previous exact finite results
are used only in the separately tagged nested propagation stage.
"""
import json
from pathlib import Path
from functools import lru_cache
from importlib.machinery import SourceFileLoader
D=Path(__file__).parent
P=SourceFileLoader('pven',str(D/'15_pven_incidence_bounds.py')).load_module()
P.source_bank=lru_cache(None)(P.source_bank)

def certify_prefix(A,d):
    good=0; accepted=[]; attempts={}; failed=None
    def certify(l,r):
        nonlocal good,failed
        assert r-l+1>=4
        attempts[r-l+1]=attempts.get(r-l+1,0)+1
        rec=P.pven_cap(A,d,r,j0=l)
        if rec['excluded_all_dead_in_band']:
            assert l==good+1
            good=r; accepted.append(rec); return True
        if r-l+1<8:
            failed=rec;return False
        mid=(l+r)//2
        return certify(l,mid) and certify(mid+1,r)
    for k in range(12):
        l=4*(1<<k);r=2*l-1
        if k==0:l=1
        if not certify(l,r):break
    assert all(x['last_index']-x['first_index']+1>=4 for x in accepted)
    assert P.verify_reference(A,d,max(1,good)) is None if good else True
    return {'A':A,'delta':d,'first_unexcluded_index':good+1,'covered_prefix':good,
        'accepted_non_singleton_bands':accepted,'attempts_by_band_width':attempts,
        'unresolved_band':failed,'post_open_prefix_pass':True}

def nested_lower(A,d,W,e,L):
    # A multiple of W, delta = c W + e; e is canonical phase of W.
    assert A%W==0 and d%W==e
    G=A//W;c=d//W
    return max(1,P.ceildiv(L-c,G))

def run():
    cases=[(30,0),(30,15),(60,0),(120,0),(210,0),(420,0)]
    previous=json.loads((D/'V1_REFERENCE_RECEIPT.json').read_text())['results']
    lower=json.loads((D/'PVEN_WAVE_INCIDENCE_RECEIPT.json').read_text())['cases']
    simple={(r['A'],r['delta']):r['lower_index'] for r in lower}
    records=[]
    for A,d in cases:
        r=certify_prefix(A,d);r['single_band_lower']=simple[A,d]
        r['nested_propagation_from_prior_finite_certificates']=[{'subwave_width':s['A'],'subwave_phase':s['delta'],'prior_exact_incidence':s['first_index'],
            'macro_lower':nested_lower(A,d,s['A'],s['delta'],s['first_index'])} for s in previous if s['A']<A and A%s['A']==0 and d%s['A']==s['delta']]
        r['combined_lower']=max(r['first_unexcluded_index'],r['single_band_lower'],*(x['macro_lower'] for x in r['nested_propagation_from_prior_finite_certificates']))
        r['combined_physical_start_lower']=A*r['combined_lower']+d
        records.append(r)
        print(A,d,'block',r['first_unexcluded_index'],'combined',r['combined_lower'],flush=True)
    return {'schema':'PVEN_PREFIX_COVER_V2','minimum_tested_band_width':4,'max_prespecified_dyadic_stage':11,
       'destination_prime_label_queries_in_producer':0,'finite_source_local_quotient_enumeration':True,'results':records}
if __name__=='__main__':(D/'PVEN_PREFIX_COVER_RECEIPT.json').write_text(json.dumps(run(),indent=2)+'\n')
