"""Native observable, parameter, geometry and post-commitment consistency checks."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
N=20_000_000
WHEELS=(30030,60060)
OFFSETS=(0,1,455,2160)
NAMES={'native/unit','native/bits','lambda37_66/unit','lambda37_66/bits'}

def check_prospective(data):
    assert data['stage']=='prospective_complete'
    assert data['evidence_class']=='CERTIFIED_FINITE'
    assert data['target_factor_queries_before_serialization']==0
    assert (data['known_sieve_max_source'],data['next_prime'],data['unknown_square'])==(397,401,160801)
    cc=data['carriers'];assert len(cc)==8
    assert {(x['n'],x['W']) for x in cc}=={(N+k,w) for k in OFFSETS for w in WHEELS}
    for row in cc:
        n,w=row['n'],row['W'];h=row['h'];a=row['absolute_count_lp']
        u=n*n+2*n
        assert h==u//(w+1)**2 and row['max_target']==u//(w+1)
        assert isqrt(row['max_target'])<=row['forced_geometry_bank_last_prime']<401**2
        assert all(row['forced_geometry_bank_last_prime']%p for p in range(2,isqrt(row['forced_geometry_bank_last_prime'])+1))
        assert n*n>w**3 and row['raw_tail_incidences']>0
        assert (w==60060)==(a['unknown_slots']==0)==(h<401**2)
        assert set(a['source_valid_layers'])=={'L0','L1','L2','L3'}
        for tile in row['physical_intervals']:
            assert tile['axis']=='physical_m' and tile['anchor']==n*n+1
            length=2*n;period=tile['period'];q,r=divmod(length,period)
            assert period in (w,2*w) and tile['full']==q and tile['sliver']==r and tile['phase']==(n*n+1)%period
            assert tile['interior_units']==q*(period//30030)*5760
        lo,hi=map(Fraction,a['source_valid_layers']['L3']);assert 0<lo<=hi
        if w==60060:assert lo==hi
    cases=data['signed_transition_LPs'];assert len(cases)==6
    assert {(c['source'],c['target'],c['W']) for c in cases}=={(N,N+k,w) for k in OFFSETS[1:] for w in WHEELS}
    for c in cases:
        s=c['series'];assert c['unresolved_floor']==401**2
        assert (c['W']==60060)==(c['unresolved_slots']==0)
        assert set(s)=={'A','B'}
        for r0s in s.values():
            assert set(r0s)=={'0','1'}
            for proj in r0s.values():
                assert set(proj)==NAMES
                for row in proj.values():
                    assert row['evidence_class']=='CERTIFIED_FINITE'
                    assert set(row['layers'])=={'L0','L1','L2','L3'}
                    rng=None
                    for k in ('L0','L1','L2','L3'):
                        a,b=map(Fraction,row['layers'][k]['at_center'])
                        lo,hi=map(Fraction,row['layers'][k]['source_valid_enclosure'])
                        assert lo<=a<=b<=hi and (rng is None or rng[0]<=a<=b<=rng[1])
                        rng=(a,b)
                    if c['W']==30030:assert Fraction(row['critical_tolerance']['D0'])<=0
                    if c['W']==60060:
                        assert not row['critical_tolerance']['conditional_phase_boxes']
                        assert Fraction(row['critical_tolerance']['D0'])==Fraction(row['critical_tolerance']['D1'])
    return True

def check_receipt(data,prospective=None):
    if data.get('stage')=='prospective_complete':return check_prospective(data)
    assert data['stage']=='post_commitment' and data['evidence_class']=='CERTIFIED_FINITE'
    assert len(data['actual_carriers'])==8 and len(data['signed_results'])==6
    if prospective is not None:
        import run
        assert data['prospective_sha256']==sha256(run.encode(prospective)).hexdigest()
    for r in data['actual_carriers']:
        assert len(r['owners'])==3 and r['owners'][1]==0 and r['owners'][2]>0
        assert sum(v[3] for v in r['cells'] if v[2]==2)==r['owners'][2]
        assert len(r['cells'])==36 and len(r['physical_chirality'])==9
        assert sum(v[2] for v in r['physical_chirality'])==r['physical_kept_witnesses']>0
        assert r['even_owner']+sum(t[1] for t in r['odd_owners'])==sum(r['owners'])
        pp=[p for p,k in r['odd_owners']];assert pp==sorted(set(pp)) and min(pp)>2
        assert r['independent_physical_square_cutoff']==r['n']
        assert r['head_minus_semiprime_identity']['pre_aggregate'][0]==r['physical_kept_witnesses']+r['owners'][2]
    for r in data['signed_results']:
        assert r['case_chebyshev']['factor_coverage']==isqrt(r['case_chebyshev']['h'])
        assert set(r['measures'])==NAMES
        for name,series in r['measures'].items():
            a,b=map(Fraction,series['actual_outward']);s=Fraction(series['actual_surrogate'])
            # Signed bit-price endpoint errors straddle the tabulated surrogate.
            assert a<=s<=b
            assert set(series['LP_comparisons'])=={'A/0','A/1','B/0','B/1'}
            for c in series['LP_comparisons'].values():
                assert Fraction(c['source_lower'])<=a<=b<=Fraction(c['source_upper'])
                if r['W']==60060 and name.endswith('/unit'):
                    assert a==b==Fraction(c['center_lower'])
    return True

def controls(p,r):
    def rejects(fn):
        try:fn()
        except (AssertionError,KeyError,ValueError):return True
        raise AssertionError('Changed receipt accepted')
    for fld,val in [('known_sieve_max_source',60060),('target_factor_queries_before_serialization',1)]:
        q=deepcopy(p);q[fld]=val;rejects(lambda:check_prospective(q))
    q=deepcopy(p);q['carriers'][4]['absolute_count_lp']['unknown_slots']=1
    rejects(lambda:check_prospective(q))
    q=deepcopy(p);q['carriers'][0]['physical_intervals'][0]['axis']='reciprocal'
    rejects(lambda:check_prospective(q))
    q=deepcopy(r);q['actual_carriers'][0]['owners'][2]+=1
    rejects(lambda:check_receipt(q,p))
    q=deepcopy(r);q['prospective_sha256']='0'*64
    rejects(lambda:check_receipt(q,p))
    return 6

def validate(base=HERE):
    p=json.loads((base/'prospective.json').read_bytes());r=json.loads((base/'receipt.json').read_bytes())
    check_prospective(p);check_receipt(r,p)
    return {'negative_controls':controls(p,r)}

if __name__=='__main__':print(validate())
