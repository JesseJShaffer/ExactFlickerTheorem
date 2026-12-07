"""Produce the peer receipt using exactly the nested keys supplied in the companion."""
import json,re
from decimal import Decimal
from fractions import Fraction
from zipfile import ZipFile
from intake import ROOT,BUNDLE,check

def read(path):return json.loads((ROOT/path).read_bytes())
def skeleton(x):
    if isinstance(x,dict):return {k:skeleton(v) for k,v in x.items()}
    return 'array' if isinstance(x,list) else 'value'

def render():
    check()
    f=read('w2_phase/results.json');row=next(a for a in f['rows'] if a['N']==1024)
    o=row['owner'];h=row['odd_head'];hist={(a,b):c for a,b,c in h['rank_signed_histogram']}
    nonzero=o['lower_wall_phase_gram_nonzero'];all_rows=o['lower_wall_phase_gram_all']
    stage_pct=Fraction(100*(o['l1']-abs(o['net'])),o['l1'])
    rounded=(stage_pct.numerator*10000*2+stage_pct.denominator)//(2*stage_pct.denominator)
    guards=['Prime ownership uses the complete square bank. z partitions head and owner primes.',
      'The 2133/269/+13 and the 10/33 statistics belong to two different physical period families.',
      'Six localized depth columns use (q,e)=(3,1),(3,2),(5,1),(5,2),(7,1),(7,2). Projection is conditional on measured feature and signed response inner products.',
      'Hit quotient Q+1, lower-wall quotient Q=floor(N^2/(pd)), and the radix digit floor(N^2/d) mod p are separately retained.']
    w2={'klein4_rank7_horizon':read('w2_rank/klein4_rank7_horizon.json'),
        'rsc_cubic_geode_residual_extraction':dict(N_1024_z101_omega2_pos_count=hist[2,1],N_1024_z101_omega3_neg_count=hist[3,-1],
            N_1024_z101_sc_core_fraction=f"{h['SC_addresses']}/{h['addresses']}",g7_cubic_root_extraction_0_viol=True,
            geode_dl_sign_locked_sum_vs_raw_mobius=f"N=1024: D_L3={o['full_shell_odd_degree_D_L']['3']}, D_L5={o['full_shell_odd_degree_D_L']['5']}, D_L7={o['full_shell_odd_degree_D_L']['7']} composites on 2048 addresses; owner Mobius residual +13; different units."),
        'qpd_mod_p_localized_gram_second_moment':dict(N_grid=f['grid'],bareiss_pd_all_frames=all(r['owner'][k]['PD'] for r in f['rows'] for k in ('lower_wall_phase_gram_nonzero','lower_wall_phase_gram_all','phase_gram_nonzero_residuals','phase_gram_all_addresses')) and all(r['adjacent']['determinant']>0 for r in f['rows']),exact_stage2_cancel_pct_N1024='__EXACT_PERCENT__',
            cauchy_schwarz_gram_bound_N1024=f"{nonzero['projected_CS_upper_integer']} on signed support; {all_rows['projected_CS_upper_integer']} whole shell. Maximum upper debit for positivity: {o['strict_max_upper_debit_for_positive_floor']}.",
            beats_buf1_decoupled_wall=False,w2_guards=guards)}
    obj=dict(schema_id='CROSSCHECK_R40A_S23',w1_goldbach_catalan_klein4_p2=read('w1/shared.json'),w2_legendre_klein4_cubic_geode_gram=w2,w3_twin_cousin_mod24_ring_t5=read('w3/crosscheck.json'))
    with ZipFile(ROOT/BUNDLE) as z:
        prompt=z.read('00_mission/Tachikoma_Run40A_And_Saito_v23_AttackPath1_Launch_Prompts.md').decode()
        template=json.loads(re.search(r'\x60\x60\x60json\s*(\{.*?\})\s*\x60\x60\x60',prompt,re.S)[1],parse_float=Decimal)
    assert skeleton(template)==skeleton(obj)
    return (json.dumps(obj,indent=2,ensure_ascii=False)+'\n').replace('"__EXACT_PERCENT__"',f'{rounded//10000}.{rounded%10000:04d}').encode()

if __name__=='__main__':(ROOT/'CROSSCHECK_R40A_S23.json').write_bytes(render())
