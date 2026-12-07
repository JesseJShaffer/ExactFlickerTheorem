"""Validate and serialize the six integer-comparable Run 39A sections."""
from fractions import Fraction
import json
from seal import ROOT,check

def load(name):
    return json.loads((ROOT/'receipts'/(name+'.json')).read_bytes())
def save(file,obj):
    file.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n')
def discrete(x):
    if isinstance(x,dict):return all(isinstance(k,str) and discrete(v) for k,v in x.items())
    if isinstance(x,list):return all(map(discrete,x))
    return type(x) in (str,int,bool)

def run():
    seal=check()
    e=load('w1_records')
    m=load('w2_metrics')
    waves=load('w3_cross')
    nested=load('w4_summary')
    high=load('high_global_search')
    f1=json.loads((ROOT/'forecasts/F1.json').read_bytes())
    floors=e['records_50']
    slots=[dict(g=row['g'],U_W210=next(w['U'] for w in row['wheels'] if w['W']==210)) for row in f1['rows'] if row['g']<=210]
    data=dict(record_gaps_50_floors=floors,w210_open_slots_2_to_210=slots,
              nested_subwave_summary=nested['nested_subwave_summary'],**waves)
    assert set(data)==set(('record_gaps_50_floors','w210_open_slots_2_to_210','wave_crossovers_exact','canonical_witnesses','causal_interference_audit','nested_subwave_summary'))
    assert len(slots)==105 and slots[-1]=={'g':210,'U_W210':47}
    assert len(floors)==50 and floors[-1]['p_first']==738832927927 and floors[-1]['g']==540
    assert len(high['first_and_repeats'])==71 and high['listed_missing']==high['other_record_ties']==[]
    assert high['exhaustive_strict_records']==50 and high['exhaustive_repeat_events']==21
    for r in floors:
        assert len(r['exact_species_counts_14'])==14 and r['L_min_det']<=r['p_first']
        inside=max(0,r['g']//2-1)
        assert sum(r['exact_species_counts_14'].values())==sum(r['pseudo_model_B_counts'].values())==inside
    assert all(r['L_min_det']<=r['p_first'] and Fraction(r['ratio'])==Fraction(r['p_first'],r['L_min_det']) for r in e['census_and_record_floors'])
    assert len(waves['wave_crossovers_exact'])==15 and len(waves['canonical_witnesses'])==3
    assert waves['causal_interference_audit']['violations']==0 and load('w3_offset_audit')['violations']==0
    for r in nested['nested_subwave_summary']:
        a,w=r['A'],r['W']; v=next(x for x in waves['wave_crossovers_exact'] if x['A']==a)
        assert r['Gamma']*w==a and r['first_full_dead_macro_wave_j']==v['t_crit_b1']
        assert 0<=r['max_R_dead_observed']<=r['Gamma']
        if r['zero_leakage_subwave_top_vs_bottom_ratio']!='UNDEFINED_ZERO_DENOMINATOR':
            assert Fraction(r['zero_leakage_subwave_top_vs_bottom_ratio'])>=0
    assert len(nested['nested_subwave_summary'])==7 and nested['equivalence_violations']==nested['full_source_score_violations']==0
    assert len(e['census_and_record_floors'])==m['control_target_count']==150 and m['truncated_band_shortages']==0
    assert load('w1_floor_independent')['matching_wheel_width_rows']==1350
    assert e['record_verifications']=={'endpoints':142,'events':71,'odd_interior':6533}
    assert discrete(data)
    save(ROOT/'CROSSCHECK_R39A_V21.json',data)
    anc=load('mutations_static')
    assert len(anc['mutations'])==8 and anc['mutant_bounds_emitted']==0 and len(anc['static_scan']['blueprints'])==2
    assert len(set(k['trap'] for k in anc['mutations']))==8
    facts={'G-V21-1':'Fresh execution compares every regenerated member and canonical ZIP bytes in verify_saito_v21.py.',
           'G-V21-2':'Six sealed forecasts, four disjoint rooms, zero target queries, all forecast hashes match the original commitment.',
           'G-V21-3':'Integer native kernels; every observed floor, offset, cone and dead-run inequality passed.',
           'G-V21-4':'Six canonical sections, exact integer data and rational strings. A zero denominator has an explicit sentinel.',
           'G-V21-5':'Eight adversarial families rejected; zero mutant bounds emitted.',
           'G-V21-6':'Two universal, narrow-import static blueprints; no new compilation claimed.'}
    save(ROOT/'receipts/gate_evidence.json',dict(acceptance=facts,seal=seal,
         complete_ten_control_first_cohorts=m['complete_ten'],exhausted_first_cohorts=m['complete_band_shortages'],
         total_heldout=m['pooled_holdout']['n']))
    (ROOT/'Saito_v21_CLEAN_REPLAY.txt').write_text('Saito v21 deterministic clean replay\n'+'\n'.join(k+' | '+v for k,v in facts.items())+
        '\nFORECAST_COMMITMENTS SHA-256 '+seal+'\nMain physical domain 1,000,000,000; independent record/control search through '+str(high['hi'])+
        '.\nActual wall time, regenerated-file count and byte-identical archive hash are emitted by the outer verifier.\n')
if __name__=='__main__':run()
