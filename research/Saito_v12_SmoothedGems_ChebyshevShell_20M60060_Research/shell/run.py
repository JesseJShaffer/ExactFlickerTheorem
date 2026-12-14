"""Generate source forecasts, commit to disk, then open independent shell truth."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from arithmetic import GRID,SCALE,DENSITY_SCALE,REF
from forecast import forecast_case

HERE=Path(__file__).resolve().parent


def encoded(x):return (json.dumps(x,sort_keys=True,separators=(',',':'))+'\n').encode()


def forecast():
    doc={'evidence_class':'CERTIFIED_FINITE','stage':'source_only_before_target','natural_log_scale':SCALE,'eft_probability_scale':DENSITY_SCALE,
         'reference_ablation':list(REF),'source_horizon_rule':'C = floor square root of N; divisors above C below P squared derived only by known head mask',
         'windows':[forecast_case(n) for n in GRID]}
    (HERE/'forecast.json').write_bytes(encoded(doc))


def finish():
    from truth import audit
    blob=(HERE/'forecast.json').read_bytes();doc=json.loads(blob)
    assert [r['n'] for r in doc['windows']]==list(GRID) and doc['stage']=='source_only_before_target'
    rows=[audit(n,pred) for n,pred in zip(GRID,doc['windows'])]
    result={'evidence_class':'CERTIFIED_FINITE','forecast_sha256':sha256(blob).hexdigest(),'truth_opened_after_commit':True,'rows':rows,
       'theorems':{'evidence_class':'PROVED_EXACT','unique_large_factor':True,'weighted_telescope':True,'prime_power_valuation_identity':True,'signed_exponent_lift':True,
                   'wallis_rational_functions':['H_c(n)=n+1/4+1/(32(n+c)); c=1/4,1/2','3n+1']},
       'verdicts':{'shell_identity':'KEEP','two_scale_prices':'KEEP','eft_as_unconditional_cap':'REJECT','finite_geode_supplier':'NARROW','wallis':'KEEP'}}
    (HERE/'receipt.json').write_bytes(encoded(result));check()


def check():
    from fractions import Fraction as F
    b=(HERE/'forecast.json').read_bytes();p=json.loads(b);r=json.loads((HERE/'receipt.json').read_bytes())
    assert r['forecast_sha256']==sha256(b).hexdigest() and r['truth_opened_after_commit']
    assert tuple(x['n'] for x in r['rows'])==GRID
    def verify(row,pred):
        n=row['n'];assert n==pred['n'] and sum(row['three_way_address_counts'])==2*n
        deep=pred['cube_covering_bank'];assert deep['C']**3<=deep['max_cofactor']<(deep['C']+1)**3<=deep['P_cubed']
        assert deep['known_rough_slots']-deep['forced_product_counts']==deep['exact_unseen_prime_slots']==row['three_way_address_counts'][1]
        assert deep['individual_target_truth_queries']==pred['prospective_target_budget']['target_individual_primality_tests']==0
        assert deep['physical_anchor']==n*n+1 and deep['phase_period']%30==0
        assert divmod(2*n,deep['phase_period'])==(deep['complete_periods'],deep['residual_width'])
        assert deep['phase_anchor_residue']==deep['physical_anchor']%deep['phase_period']
        assert pred['late_prime_oracle_calls']==0 and set(REF)<=set(row['layers'])==set(pred['layers'])
        assert sum(x[-1] for x in row['chiral_species_owner_count_cells'])==row['three_way_address_counts'][1]
        for name,case in row['layers'].items():
            assert case['power_exponent_vector_residual']==0 and set(case['two_scale'])=={'2','3','4','5'}
            assert abs(case['eft_phase_error']['signed'])<=case['eft_phase_error']['l1']
            low=case['mass_ticks']['unseen'][0]; W=pred['layers'][name]['weight']
            for v in pred['layers'][name]['geode_after_forced_bank'].values():
                u=F(v['upper_ln_ticks']);assert u>=low and v['below_two']==(u<2*W*pred['ln_N_ticks'][0])
            assert case['mass_ticks']['target'][0]>0
            budget=pred['prospective_target_budget']['layers'][name]
            value=budget['bounds']['deep_U6'];cap=F(deep['layers'][name]['geode_after_forced_bank']['6']['upper_ln_ticks'])
            assert F(value['lower_ln_ticks'])==budget['total_lower_ln_ticks']-budget['known_upper_ln_ticks']-cap
            assert value['min_prime_count']<=row['three_way_address_counts'][2] and value['positive']==(F(value['lower_ln_ticks'])>0)
        assert row['shell_binomial_and_legs']['stripping_identity'] and row['actual_last_source_prime_including_sentinel']>=n
    for x,y in zip(r['rows'],p['windows']):verify(x,y)
    from copy import deepcopy
    for mutate in [lambda x:x['three_way_address_counts'].__setitem__(2,0), lambda x:x['layers']['W0'].__setitem__('power_exponent_vector_residual',1),lambda x:x['layers']['W1'].__setitem__('two_scale',{})]:
        bad=deepcopy(r['rows'][0]);mutate(bad)
        try:verify(bad,p['windows'][0])
        except AssertionError:pass
        else:raise AssertionError('corruption accepted')
    for mutate in [lambda y:y['cube_covering_bank'].__setitem__('C',1),lambda y:y['cube_covering_bank'].__setitem__('residual_width',-1), lambda y:y['prospective_target_budget']['layers']['FT1_1_3']['bounds']['deep_U6'].__setitem__('lower_ln_ticks','0')]:
        bad=deepcopy(p['windows'][0]);mutate(bad)
        try:verify(r['rows'][0],bad)
        except AssertionError:pass
        else:raise AssertionError('corrupted prospective source accepted')
    return True


if __name__=='__main__':
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group();g.add_argument('--forecast',action='store_true');g.add_argument('--finish',action='store_true');g.add_argument('--write',action='store_true');g.add_argument('--check',action='store_true');args=ap.parse_args()
    if args.forecast or args.write:forecast()
    if args.finish or args.write:finish()
    if args.check:check()
    if not any(vars(args).values()):check()
    print('W3 stage complete')
