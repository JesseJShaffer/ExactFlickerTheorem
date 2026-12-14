"""Independent structural checks and targeted negative controls for the v11 lane."""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import json
import archive_reuse
import density
import polynomials
import thresholds
from shared import P,E,local,rootup,first,pin,up,TAG

HERE=Path(__file__).resolve().parent

def data_types(node):
    if isinstance(node,dict):
        if 'evidence_class' in node:assert node['evidence_class'] in ('complete_census',TAG)
        for k,v in node.items():assert isinstance(k,str);data_types(v)
    elif isinstance(node,list):
        for v in node:data_types(v)
    else:assert type(node) in (str,int,bool,type(None))

def cell(node):
    archive_reuse.certify_cell(node)
    if 'bivariate_moments' not in node:return
    nums=polynomials.evaluate_moments(node['bivariate_moments'])
    assert node['nonadditive_numerators']==nums
    lower=[-((-n)//polynomials.DEN[d]) for n,d in zip(nums,(3,5,7))]
    assert node['nonadditive_integer_lower']==lower
    assert all(n<=node['OMC6'][5]*polynomials.DEN[d] for n,d in zip(nums,(3,5,7)))
    assert node['nonadditive_coverage']==[str(F(n,node['OMC6'][5])) if node['OMC6'][5] else '0' for n in lower]

def add_cells(parts,whole):
    for key in ('OMC6','Q','M','owner_split','nonadditive_numerators'):
        assert [sum(part[key][i] for part in parts) for i in range(len(whole[key]))]==whole[key]
    for i in range(8):
        for j in range(8):assert sum(part['bivariate_moments'][i][j] for part in parts)==whole['bivariate_moments'][i][j]

def geometry(g):
    assert g['axis']=='physical_m'
    lo=g['lo'];hi=g['hi_exclusive'];w=g['W'];width=hi-lo
    assert g['width']==width and g['phase']==lo%w
    q,sliver=divmod(width,w)
    assert g['complete_periods']==q and g['residual_sliver']==sliver
    assert g['complete_end_exclusive']==lo+q*w and g['raw_complete_period_discrepancy']==0

def benchmark(b):
    assert b['max_target']==2000002
    assert isqrt(b['max_target'])<=b['prime_bank_max'] and b['prime_bank_max'] in P
    assert b['proper_source_strokes']>=b['step2_odd_source_zero_persistence_checks']>0
    assert len(b['frames'])==3
    for f in b['frames']:
        assert f['axis']=='physical_m' and f['W']==30030 and f['head']==13
        for k in ('native','shadow','head_prime_seed_repair','strict_unit_shadow'):cell(f[k])
        for ch in f['chiral_plus_minus']:cell(ch)
        add_cells(f['chiral_plus_minus'],f['shadow'])
        add_cells([f['strict_unit_shadow'],f['head_prime_seed_repair']],f['shadow'])
        assert sum(f['mod12_rail_counts'])==f['shadow']['OMC6'][0]
        assert f['native']['OMC6'][5]==f['shadow']['OMC6'][5]
        assert sum(f['adjacent_00_01_10_11'])==f['adjacent_shared_count']
        g=f['phase_anchored_geometry'];geometry(g)
        expected=archive_reuse.phase_geometry(f['lo'],f['hi_exclusive'],f['W'],None if f['kind']=='twins' else f['E'])
        assert g['raw_bilateral_units_per_period']==expected['raw_bilateral_units_per_period']
        previous=f['lo']
        for index,block in enumerate(f['blocks']):
            assert block['lo']==previous and block['hi_exclusive']<=f['hi_exclusive']
            previous=block['hi_exclusive'];cell(block['shadow'])
            if index<g['complete_periods']:
                assert block['hi_exclusive']-block['lo']==f['W']
                assert block['raw_bilateral_units']==g['raw_bilateral_units_per_period']
        assert previous==f['hi_exclusive']
        add_cells([t['shadow'] for t in f['blocks']],f['shadow'])
        assert sum(t['raw_bilateral_units'] for t in f['blocks'])==f['strict_unit_shadow']['OMC6'][0]
        assert len(f['seed_address_rank_owner_rows'])==f['head_prime_seed_repair']['OMC6'][0]
        for a,bb,ra,rb,oa,ob in f['seed_address_rank_owner_rows']:
            assert a<=13 or bb<=13
            assert (ra==0)==(oa==0) and (rb==0)==(ob==0)
            if oa:assert a%oa==0 and oa*oa<=a
            if ob:assert bb%ob==0 and ob*ob<=bb
    gold,adj,twin=b['frames']
    assert gold['E']==2000000 and adj['E']==2000002 and twin['kind']=='twins'
    assert gold['strict_unit_shadow']['OMC6'][0:1]+gold['strict_unit_shadow']['OMC6'][5:]==[65933,9719]
    assert gold['strict_unit_shadow']['nonadditive_integer_lower'][1:]==[9684,9687]
    assert gold['shadow']['OMC6'][5]==9720 and gold['shadow']['nonadditive_integer_lower'][1:]==[9685,9688]
    assert gold['seed_address_rank_owner_rows']==[[3,1999997,0,1,0,19],[7,1999993,0,0,0,0]]
    assert gold['adjacent_00_01_10_11']==[1,0,0,0]
    assert adj['shadow']['OMC6'][5]==7332
    assert twin['lo']==1036800 and twin['hi_exclusive']==1999998
    assert twin['shadow']['OMC6'][0]==47628 and twin['shadow']['OMC6'][5]==6424
    assert twin['shadow']['nonadditive_integer_lower'][1:]==[6369,6397]
    rec=b['source_reconciliation'];assert rec['source_benchmark_reproduced']
    assert rec['seed_retained_benchmark']==[9720,9685,9688] and rec['strict_unit_benchmark']==[9719,9684,9687]
    assert rec['W5_source_sha256']==polynomials.W5_SHA

def single(s):
    assert s['factorial_error']==str(E) and s['profiles']==density.weights()
    assert s['upper_prime_bands']==[['7/6','4/3'],['4/3','2']]
    rows=s['parameter_probes'];assert len(rows)==54
    assert {(r['B'],r['grid']) for r in rows}=={(199,160000),(251,160000),(307,160000),(307,320000)}
    for r in rows:
        B=r['B'];grid=r['grid'];cert=r['certificate'];z=F(r['threshold'])
        assert z==F(r['threshold_ticks'],grid)
        period=prod(p for p in P if p<=B);assert r['head_period']==period
        assert F(cert['tail_variance_upper'])==local(B)[0]
        assert cert['tail_variance_tick_denominator']==10**16
        assert cert['tail_variance_ticks']==up(local(B)[0],10**16)
        den=period*2*grid*10**8
        assert cert['weighted_call_denominator']==den
        call=F(cert['weighted_call_numerator'],den);assert call==F(cert['call_upper'])
        values=[(F(p['mean_lower'])-F(p['type_supply_upper'])*call)/(16*z) for p in s['profiles']]
        assert [str(v) for v in values]==r['profile_lower_certificates']
        assert r['uniform_lower_enclosure']==density.enclose(values[0])
        assert r['directed_head_cells']>0 and len(r['head_histogram_sha256'])==64
    for index,w in enumerate(s['profile_winners']):
        assert w['profile']==index and w['weights']==s['profiles'][index]['weights']
        value=max(F(r['profile_lower_certificates'][index]) for r in rows)
        assert F(w['exact_lower'])==value and w['enclosure']==density.enclose(value)
    assert s['best']==max(s['profile_winners'],key=lambda w:F(w['exact_lower']))
    assert F(s['best']['exact_lower'])>F(83176073534,10**12)
    assert F(s['improvement_over_audit_lower'])==F(s['best']['exact_lower'])-F(s['audit_certified_lower'])

def tuples(t):
    assert t['profiles']==8 and len(t['profile_receipts'])==8
    ps=t['head_primes'];assert ps==[3,5,7,11,13,17,19,23]
    period=prod(ps);assert t['head_period']==period
    v,c=local(23);sv=F(16900975,1614437941248000)
    profiles={}
    for p in t['profile_receipts']:
        r=p['r'];edge=p['edge_weight_over_four'];price=p['prices_over_32']
        assert r in (12,16) and edge in (2,4)
        mass=F(r-2)+F(edge,2)
        nu=sum(F(j,32)*prod(F(1,q-1) for q in ps if d%q==0) for d,j in zip((15,21,35,105),price))
        delta=sum(F(j,32*d) for d,j in zip((15,21,35,105),price))
        normal=16*mass*(1-nu)
        eta=F(p['eta_numerator'])*sv/(10**6*period*normal)
        assert F(1,r)<=eta<=1 and F(p['eta_upper'])==eta
        assert F(p['tail_variance_upper'])==c+(v-c)*eta
        assert p['head_mass']==str(mass) and p['priced_type_mean']==str(nu) and p['priced_unweighted_mean']==str(delta)
        profiles[r,edge,tuple(price)]=(mass,nu,delta,normal,F(p['tail_variance_upper']))
    assert len(t['best'])==8 and len(t['joint_all_four_prices'])==8 and len(t['best_by_spill_parameter'])==24
    for group in ('best','joint_all_four_prices','best_by_spill_parameter'):
        for row in t[group].values():
            mass,nu,delta,normal,var=profiles[row['r'],row['edge_weight_over_four'],tuple(row['prices_over_32'])]
            h=F(row['h']);d=F(row['pin']);cut=F(row['threshold']);alpha=F(row['spill_parameter'])
            assert h in (F(1,2000),F(1,6)) and cut in (F(0),F(7,10))
            assert alpha in (F(1,400),F(1,200),F(1,100)) and 0<d<=1-h
            if d>1-2*h:m=first(2-d,2,h,E)/d;s=4*(d+E*(4-d))/d
            else:m,s=pin(h,d,E)
            spill=normal*(rootup(alpha*alpha+var)-alpha)/2
            want=mass*(m-s*nu)-cut*(1+h)/d*mass*(1-delta)-spill
            assert F(row['target_mean_lower'])==want and F(row['spill_upper'])==spill
            assert F(row['normalization'])==normal and want>0
            value=(row['greedy_full_cells']+F(row['greedy_remaining_mass'])/row['greedy_boundary_capacity'])/period
            assert F(row['lower_certificate'])==value and row['strict_lower_millionths']==up(value)-1
            assert 0<value<1
            if group=='joint_all_four_prices':assert all(row['prices_over_32'])
    for p,values in t['local_lags_1_to_15'].items():
        p=int(p);assert len(values)==15
        for k,value in enumerate(values,1):assert F(value)==(F(1,(p-1)**3) if k%p==0 else -F(1,(p-1)**4))
    for r in (12,16):
        assert t['best'][f'{r}/1/6/0']['strict_lower_millionths']>119447
        assert t['best'][f'{r}/1/6/7/10']['strict_lower_millionths']>63970
    inherited=json.loads((HERE/'input_v10_receipt.json').read_text())['consecutive_tuples']['best']
    for h in ('1/2000','1/6'):
        for cut in ('0','7/10'):
            key='12/'+h+'/'+cut
            assert t['best_by_spill_parameter'][key+'/1/100']['lower_certificate']==inherited[key]['lower_certificate']

def check_receipt(data):
    data_types(data)
    assert data['evidence_class']==TAG and data['mission']=='v11-T3'
    assert data['polynomial_certificates']==polynomials.certify()
    assert data['marked_crt_thresholds']==thresholds.derive()
    assert data['archived_mixed_reuse']==archive_reuse.derive()
    benchmark(data['new_benchmark']);single(data['single_density']);tuples(data['consecutive_tuples'])
    p=data['provenance'];assert not p['original_v10_census_reexecuted'] and not p['original_W5_census_reexecuted']
    assert p['immutable_input_sha256']=={name:sha256((HERE/name).read_bytes()).hexdigest() for name in ('input_mission.json','input_v10_receipt.json','input_w5_source.txt')}
    return True

validate=check_receipt

def main():
    data=json.loads((HERE/'receipt.json').read_text());check_receipt(data)
    mutations=[
        lambda r:r['polynomial_certificates'].__setitem__('critical_P5_3_3',9),
        lambda r:r['marked_crt_thresholds']['rows'][1]['root_certificate'].__setitem__('exact_final_pincer_checks',0),
        lambda r:r['new_benchmark'].__setitem__('prime_bank_max',13),
        lambda r:r['new_benchmark']['frames'][0]['phase_anchored_geometry'].__setitem__('phase',0),
        lambda r:r['new_benchmark']['frames'][0]['shadow']['nonadditive_numerators'].__setitem__(1,87155),
        lambda r:r['single_density']['best'].__setitem__('exact_lower','1'),
        lambda r:r['consecutive_tuples']['best']['16/1/6/0'].__setitem__('spill_parameter','0')]
    for mutate in mutations:
        broken=deepcopy(data);mutate(broken)
        try:check_receipt(broken)
        except (AssertionError,ValueError,KeyError):pass
        else:raise AssertionError('Negative control was accepted')
    print('Goldbach structural checks passed; seven targeted negative controls rejected.')

if __name__=='__main__':main()
