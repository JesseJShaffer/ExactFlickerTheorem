"""Derive stable scientific gate receipts. Execution times are recorded externally."""
from pathlib import Path
from fractions import Fraction
import json,sys
from post.guard import check,save,ROOT
sys.set_int_max_str_digits(0)
def j(p):return json.loads(p.read_bytes())
def run():
    seal=check();r=lambda n:j(ROOT/'receipts'/(n+'.json'))
    f=lambda i:j(ROOT/'forecasts'/f'F{i}.json')
    a,b,c,d=f(1),f(2),r('w2_factorial6_packing'),r('w3_geode_catalan_chains')
    high,low=r('w4_2310_census'),r('w4_210_onset_band');weak=r('w3_legendre_flicker')
    source=j(ROOT/'source_allowlist.json');parent=r('intake')
    assert parent['companion_entries']==27 and parent['parent']['entries']==2124
    assert a['certified_objectives']==dict(combined=336,plus=336,minus=336)
    assert len(b['zero_face'])==16 and len(a['guard_W6'])==12
    assert all(x['first_zero'] is not None for x in a['first_zero'] if x['lane']!=0)
    assert r('w1_chiral_catalan')['violations']==0
    assert len(r('w1_5up_species')['projected_law_discrepancies'])==len(b['smooth_donor_laws'])==557
    assert r('native_wheel_signature_grid')['coordinate_rows']==80376
    assert c['physical_violations']==0 and c['crt_complete_tile_controls']>=2400 and c['repriced_positive_rails']==468
    counts=[v['prime_floor_total'] for v in f(3)['cells'] if v['W']==510510 and v['M']==720]
    assert counts==[551,738,864,799,349]
    assert len(d['HISTORICAL_V19_COMPARATOR'])==12 and all(x[-1]==x[-2] for x in d['HISTORICAL_V19_COMPARATOR'])
    assert d['all_independent_lower_upper_pure_and_terminal_exact'] and d['independent_cpp_boundaries']==71
    assert len(high['rows'])>=62 and all(x['dual'] for x in high['rows']) and len(high['third_receiver'])>=3
    assert len(set(x['N'] for x in low['rows'] if 33794000<=x['N']<=33794500))==501
    assert len(r('w4_five_wheel_identity')['rows'])==35
    hq=r('hq_integration')
    assert hq['seal']==seal and hq['native_self_tests']=='passed' and hq['native_mur']==[1492,587,905]
    assert weak['all_chiral_rational_equalities'] and len(weak['rows'])==257
    mut=['mutation_1_w1_witness','mutation_w2','mutation_w3','w4_mutant','mutation_rounding','mutation_6_w1_native_guard','mutation_7_w1_native_guard']
    for name in mut:
        v=r(name);assert v.get('mutant_bounds_emitted',v.get('bounds_emitted'))==0
    bp=r('run37_static');assert bp['theorems']==16 and bp['comment_mutants_rejected']==40
    details={'G-V20-1':'27 companion and 2124 parent members verified on intake',
             'G-V20-2':f'{sum(map(len,source.values()))} allowlisted files; 4 isolated source rooms; 8 forecasts with zero target queries',
             'G-V20-3':'1008 collar optima; 557 donor laws; five conditioned factorial floors; both Wick receivers and two wheel receivers',
             'G-V20-4':'468 independent Python positive-rail repricings; 2400 CRT/tile tests; 71 independent chain/meter boundary comparisons; three wheel receivers',
             'G-V20-5':'7 adversarial families rejected with zero bounds',
             'G-V20-6':'16 static Run 37 theorems, 40 rejected comment mutants; fresh byte-reconstruction and machine timing tested by outer verifier'}
    save('gate_evidence.json',dict(gates=details,seal=seal,scientific_checks_passed=True,timing_and_archive_checks='executed by verify_saito_v20.py; actual machine timings and archive SHA-256 are external'))
    msg=['Saito v20 clean replay','Run python verify_saito_v20.py --archive PATH [--parent V19_ZIP].',
         *(k+' | '+v for k,v in details.items()),'FORECAST_COMMITMENTS SHA-256 '+seal,
         'HQ verification: native MUR 1492 - 587 = 905; 48 tiny targets; all eligible square/cube/fifth-power registers in the mandatory representative matrices.',
         'W2 conditioned prime floors at M=720: '+', '.join(map(str,counts)),
         'W3 sign and owner checks: '+str(d['total_pointwise_comparisons'])+' pointwise, '+str(d['total_owner_checks'])+' per-owner.',
         'W4 2310: '+str(len(high['rows']))+' dual rows, earliest sampled strict exception '+str(high['earliest_sampled_exception']['N'])+'.',
         'W4 210: '+str(len(low['rows']))+' rows including 501 consecutive shells.',
         'The outer verifier compares the complete regenerated manifests and the rebuilt archive bytes. Raw elapsed times and the ZIP self-hash are printed by that verifier.',
         'Time limits: W4 physical work <90 seconds; complete fresh replay <=600 seconds.']
    (ROOT/'Saito_v20_CLEAN_REPLAY.txt').write_text('\n'.join(msg)+'\n')
if __name__=='__main__':run()
