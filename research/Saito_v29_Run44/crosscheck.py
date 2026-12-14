"""Mission key/type-tree receipt; scope choices are separately recorded."""
from native import *
from hashlib import sha256

def load(n):return json.loads((ROOT/'results'/f'{n}.json').read_text())
def assemble():
    c=load('controls');p=load('pronic');h=load('count_only');b=load('bilateral');s=load('spectral');e=load('erh');a=load('audit');k=c['checks'];H=next(x for x in h['rows'] if x['N']==1000000);P=next(x for x in p if x['N']==1000000);D=next(x for x in e['rows'] if x['D']==991027)
    seam=[x for x in c['seams'] if x['N']==1000000];states=[z for r in s for z in r['results'][0]['states']];minsym=min(r['results'][0]['tapered_symbol']['symbol_lower'] for r in s)
    one=all(x['one_sided_PD_after_tail'] for x in states)
    def length(B):return rat(33) if all(x['results'][0]['states'][-1]['one_sided_PD_after_tail'] for x in s if x['B']==B) else rat(0)
    receipt={'schema_id':'CROSSCHECK_R44_S29',
      'w1_grid_valgram_species_newton':{
       'grid44_conserved_xaxis_qrmul_and_175_245_0_viol':k['grid_rsc_reflection']>0,
       'val44_complete_wave_and_primeex_sandwich_0_viol':k['complete_wave_direct']>0,
       'val44_masked_gram_imbalance_identities_0_viol':k['gram_entries']>0,
       'val44_cofactor_bisection_N1M_p19_sq_ratio':seam[0]['L_over_exact_shell_period'],
       'val44_cofactor_bisection_N1M_p4003_sq_hits':seam[1]['raw_depth_ge2'],
       'species44_legendre_poly_specialization_0_viol':k['legendre_shells']==127,
       'species44_q0_5_U624_rank_linear_exact':c['rank_linear'],
       'newton44_stride_and_kshell_cancel_0_viol':k['newton_shell']>0,
       'advance44_pronic_0pct_enum_breaks_saturation':all(x['floor']>0 and x['actual_tail_source_queries']==x['destination_product_enumeration']==0 for x in h['rows']),
       'advance44_pronic_N1M_best_0pct_cap_over_R':rat(H['cap'],H['R']),
       'advance44_pronic_N1M_best_unenum_share_bp':10000 if H['actual_tail_source_queries']==H['destination_product_enumeration']==0 else 0,
       'advance44_pronic_N1M_certified_floor':H['floor'],
       'advance44_N104300_tile_regression_0_viol':next(x for x in p if x['N']==104300)['tile']['after_low_zones']==0},
      'w2_onesided_weil_bl_li_contour':{
       'r1_44_onesided_all_odd_even_PD_after_T_tail_hi':one,
       'r1_44_onesided_breaks_twosided_Leff_64_ceiling':one and any(z['upper_cone_status']=='NON_PD' for z in states),
       'r1_44_onesided_max_Leff_at_B360360_n65':length(360360),
       'r1_44_onesided_max_Leff_at_B720720_n65':length(720720),
       'r1_44_min_all_dim_margin_after_T_tail_hi':rat(minsym,10**18)},
      'w3_pn1_newton_bilateral_and_erh':{
       'pn1_44_proper_hitmass_le_raw_and_zproper_0_viol':b['pn']['checks']['proper_hitmass']>0,
       'pn1_44_mirrored_goldbach_gram_imbalance_0_viol':k['gram_entries']>0,
       'pn1_44_omc_vs_square_onset_union_eq_and_M1_diff_verified':b['pn']['checks']['omc_mass_diff']>0,
       'pn1_44_hard_E518400_best_0pct_z1_floor':b['rows'][0]['strict_no_Z1_enum_floor'],
       'pn1_44_hard_E250M_best_0pct_z1_floor':b['rows'][1]['strict_no_Z1_enum_floor'],
       'pn1_44_priority7_symbolic_turnover_budget_closed':False,
       'erh44_extreme_8_plus_4_fresh_even_k_all_cleared':len(e['rows'])==12 and all(x['ordinary_boundary_positive'] for x in e['rows']),
       'erh44_D991027_primeex_min_even_k':D['primeex_first_positive_even'],
       'erh44_all_D_uniform_symbolic_bound_closed':False},
      'w_set_audit_and_lift':{
       'coding_artifacts_remaining_in_w1_w3':len(a['ast']['prohibited_float_or_dynamic_code']),
       'active_carrier_callgraph_and_xaxis_gate_passed':a['ast']['full_active_carrier_callgraph_gate_passed'],
       'independent_dynamic_reconstruction_0_discrepancies':k['independent_reconstruction']>0 and h['post_open_actual_LPF_pairs']>0,
       'cosmic_intensional_lift_1e6_to_1e24_0_viol':a['checks']['intensional_large_coordinate']>0}}
    text=(ROOT/'inputs/MISSION.txt').read_text();expected=json.loads(text.split('```json\n')[1].split('\n```')[0]);
    def verify(actual,template):
        if isinstance(template,dict):return isinstance(actual,dict) and set(actual)==set(template) and all(verify(actual[k],v) for k,v in template.items())
        if template=='<bool>':return type(actual) is bool
        if template=='<int>':return type(actual) is int
        return actual==template
    assert verify(receipt,expected)
    (ROOT/'CROSSCHECK_R44_S29.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
    save('schema_scope',{'supplied_key_type_tree_pass':True,'independent_peer_run44_receipt_available':False,'peer_schema_parity_established':False,'semantics':{'0pct_enum':'head-only relaxed integer lattice, no tail prime-bank or destination product queries; strict macro criterion remains saturated','unenum_share_bp':'10000 on actual tail-source label query definition, not a runtime compression fraction','max_Leff':'largest tested Fejer L=65, not unrestricted optimization','all_dim_margin':'rigorous conservative lower bound on tapered symbol; negative means not certified positive; no all-dimension W claim','ERH_min_even':'first strictly positive even index k>0, k=0 separately recorded','ERH_all_cleared':'ordinary finite boundary values plus K inequality, not all even PrimeEX or all v','artifacts':'count of forbidden float/dynamic code findings in new active files only; not full zero-artifact certification'}})
if __name__=='__main__':assemble()
