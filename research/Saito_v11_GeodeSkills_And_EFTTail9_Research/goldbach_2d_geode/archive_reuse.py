"""Apply new mixed polynomials to byte-verified v10 moments; no old census run."""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from math import comb,prod,isqrt
from pathlib import Path
import json
from polynomials import DEN,evaluate_moments

HERE=Path(__file__).resolve().parent
ARCHIVE_SHA='049bf3f9ba131567b380547019816b293fefad7138cec9eeffc8e2bbf17ce08a'
HEAD=(2,3,5,7,11,13,17)

def certify_cell(cell):
    q=cell['Q'];m=cell['M'];o=cell['OMC6']
    assert len(o)==6 and o[1]==o[5]+o[3] and o[5]==o[1]+o[2]-o[0]+o[4]
    assert sum(q)==o[0] and q[0]==o[5]
    for k,v in enumerate(m):assert v==sum(n*comb(r,k) for r,n in enumerate(q) if r>=k)
    assert sum(cell['owner_split'])==m[1]
    if 'bivariate_moments' not in cell:return
    mixed=cell['bivariate_moments']
    assert len(mixed)==8 and all(len(v)==8 for v in mixed)
    assert all(v>=0 for row in mixed for v in row)
    for k in range(8):assert sum(mixed[i][k-i] for i in range(k+1))==m[k]

def augment(cell):
    certify_cell(cell)
    out=deepcopy(cell);nums=evaluate_moments(cell['bivariate_moments'])
    out['nonadditive_numerators']=nums
    out['nonadditive_integer_lower']=[-((-v)//DEN[d]) for v,d in zip(nums,(3,5,7))]
    out['nonadditive_coverage']=[str(F(v,cell['OMC6'][5])) if cell['OMC6'][5] else '0' for v in out['nonadditive_integer_lower']]
    assert all(v<=DEN[d]*cell['OMC6'][5] for v,d in zip(nums,(3,5,7)))
    return out

def phase_geometry(lo,hi,wheel,E=None):
    ps=[p for p in HEAD if wheel%p==0]
    assert prod(ps)==wheel and lo<hi
    width=hi-lo;count,sliver=divmod(width,wheel)
    local=[p-(1 if E is not None and E%p==0 else (1 if p==2 else 2)) for p in ps]
    raw=prod(local)
    # Count precisely one new phase period, using only the finite head residues.
    checked=0
    for a in range(lo,lo+wheel):
        b=E-a if E is not None else a+2
        if all(a%p and b%p for p in ps):checked+=1
    assert checked==raw
    return dict(evidence_class='complete_census',axis='physical_m',lo=lo,hi_exclusive=hi,
        phase=lo%wheel,width=width,W=wheel,complete_periods=count,
        complete_end_exclusive=lo+count*wheel,residual_sliver=sliver,
        raw_bilateral_units_per_period=raw,head_local_factors=local,
        checked_one_phase_period_units=checked,raw_complete_period_discrepancy=0,
        raw_complete_period_units=count*raw,
        seed_policy='raw unit counts exclude head-prime seeds; proper-shadow moments retain those seeds')

def derive():
    blob=(HERE/'input_v10_receipt.json').read_bytes()
    assert sha256(blob).hexdigest()==ARCHIVE_SHA
    archive=json.loads(blob)['physical_census']
    assert isqrt(archive['max_target'])<=archive['prime_bank_max']
    frames=[]
    for f in archive['frames']:
        certify_cell(f['native'])
        out={k:deepcopy(f[k]) for k in ('evidence_class','E','W','head','axis','carrier_count','native',
            'head_policy','mod12_rail_counts','adjacent_shared_count','adjacent_00_01_10_11')}
        out['shadow']=augment(f['shadow']);out['chiral_plus_minus']=[augment(c) for c in f['chiral_plus_minus']]
        out['head_prime_seed_repair']=augment(f['head_prime_seed_repair'])
        out['phase_anchored_geometry']=phase_geometry(3,f['E']//2,f['W'],f['E'])
        out['computation']='new polynomial contraction of immutable archived mixed moments'
        frames.append(out)
    twins=[]
    for f in archive['twin_frames']:
        certify_cell(f['native'])
        out={k:deepcopy(f[k]) for k in ('evidence_class','W','a_low','a_hi_exclusive','native')}
        out['shadow']=augment(f['shadow']);out['chiral_plus_minus']=[augment(c) for c in f['chiral_plus_minus']]
        out['phase_anchored_geometry']=phase_geometry(f['a_low'],f['a_hi_exclusive'],f['W'])
        out['computation']='new polynomial contraction of immutable archived mixed moments'
        twins.append(out)
    return dict(evidence_class='complete_census',input_sha256=ARCHIVE_SHA,
        old_census_reexecuted=False,old_census_runtime_assertions_preserved_by_source_custody=True,
        max_target=archive['max_target'],prime_bank_max=archive['prime_bank_max'],
        inherited_proper_source_strokes=archive['proper_source_strokes'],
        inherited_step2_zero_persistence_checks=archive['step2_odd_source_zero_persistence_checks'],
        frames=frames,twin_frames=twins,
        scope='exact supplied v11 shadow definition; no prime filter; mixed moments through total degree seven')

if __name__=='__main__':
    print(json.dumps(derive(),sort_keys=True,indent=2))
