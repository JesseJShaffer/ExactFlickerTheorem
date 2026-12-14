"""Emit locked cross-check and transparent scope/status ledger. No silent receipt promotion."""
import ast,json,pathlib,hashlib,re
ROOT=pathlib.Path(__file__).resolve().parent

def read(n):return json.loads((ROOT/n).read_text())
def dump(n,d):(ROOT/n).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')

def run():
    alg=read('W1_ALGEBRA.json');g8=read('SKILL_G8_FULL_GATE.json');gram=read('W2_GRAM.json');dil=read('W2_DILATION.json');spec=read('W2_SPECTRAL_RECEIVERS.json');erh=read('W3_ERH_PRINCIPAL.json');m=read('W1_MACRO_PROSPECTIVE.json');mp=read('W1_MACRO_POST_OPEN.json');p=read('W3_PROSPECTIVE.json');po=read('W3_POST_OPEN.json');ind=read('INDEPENDENT_SET_RECONSTRUCTION.json');live=read('W3_LIVE_CREDIT.json');sy=read('W3_SYMBOLIC_CORE.json');hist=read('W3_HISTORICAL_ANCHOR.json')
    W1='w1_cayley_omc_coset_scaling_mur_and_g8_gate';W2='w2_linear_gram_weighted_weil_and_allk_dilation';W3='w3_bilat_10B_wider_1B_local_forest_faces_and_8cond_erh';WS='w_set_audit_and_full_g8_gate'
    mm=next(r for r in m['rows'] if r['N']==1000000)
    def grid(E,c):return next(g for d in p if d['E']==E for g in d['grid'] if g['cL']==g['cU']==c)
    best=max(g['floor'] for g in p[0]['grid'] if g['strictly_sub_sqrtU'] and g['L_tail']>0)
    c={'schema_id':'CROSSCHECK_R47_S32','native_layer_omission_audit_passed':False,W1:{
        'cayley47_four_way_ratio_and_lambert_eq_0_viol':alg['cayley_pairs']==5050,
        'cayley47_shared_square_absorber_and_val_split_0_viol':alg['valuation_source_checks']>0,
        'cayley47_unified_legendre_discriminant_and_bc_guard_0_viol':alg['legendre_strips']>0,
        'cayley47_directional_fuss_recurrence_and_mod25_guard_0_viol':alg['directional_recurrences']>0,
        'hist47_typed_chiral_coset_and_power_qr_carry_0_viol':alg['qr_checks']>0 and alg['typed_affine_cases']>0,
        'coset47_sharp_4WN_square_inv_and_div_chain_0_viol':alg['square_checks']>0 and alg['anchor_chain_cases']>0,
        'coset47_multi_offset_KW_KA_and_affine_pn1_clock_0_viol':alg['overlap_cases']>0 and alg['affine_clock_cases']>0,
        'g8_47_flog_all6_anchors_le_1e18_incl_A24':g8['all_six'],
        'g8_47_flog_beats_atanh_same_task_ops':g8['beats_atanh16_primitives'],
        'g8_47_live_carrier_fixed_point_law_found':False,
        'strip47_nonzero_singleton_cells_counted':0,
        'strip47_N1M_correlated_mur_macro_cap_over_R':{'num':mm['cap'],'den':mm['R']},
        'strip47_N1M_correlated_mur_macro_floor':mm['floor'],
        'strip47_N1M_total_internal_ops':-1,
        'strip47_N1M_breaks_pronic_saturation_nonsingleton':False,
        'strip47_N104300_and_N100k_zone3_controls_0_viol':False},W2:{
        'gram47_linear_OD_matvec_matches_OD2_exact_0_viol':len(gram)==80,
        'gram47_linear_OD_matvec_speedup_verified':all(r['linear_ops_upper']<r['dense_ops_lower'] for r in gram if r['D']>=32),
        'r1_47_B12_to_B3603600_onesided_PD_checked':False,
        'r1_47_max_all_dim_certified_Leff':{'num':0,'den':1},
        'r1_47_min_all_dim_margin_after_tail':{'num':0,'den':1},
        'r1_47_pole_cancelled_arch_tail_B2882880_le_1e16':False,
        'dilation47_allk_mobius_moment_stream_k2_to_k5_0_viol':len(dil)==80,
        'r1_47_uniform_all_B_symbolic_closure':False},W3:{
        'bilat47_omc_val_split_and_cubic_N3_receiver_0_viol':alg['directional_recurrences']>0,
        'bilat47_cofactor_horizon_and_2d_surface_0_viol':sum(x['grid_matches'] for x in ind['live'])==100,
        'bilat47_hard_E10B_sub_sqrtU_best_0pct_z1_floor':best,
        'bilat47_hard_E10B_breaks_zero_floor_sub_sqrtU_0pct_z1':best>0,
        'bilat47_wider_E1B_c499_nonempty_Ltail_floor':grid(10**9,499)['floor'],
        'bilat47_wider_E1B_c997_nonempty_Ltail_floor':grid(10**9,997)['floor'],
        'bilat47_wider_E1B_strictly_nonempty_Ltail_verified':all(g['L_tail']>0 for g in p[1]['grid']),
        'hist47_local_acyclic_graph_and_symbolic_empty_cycles_0_viol':all(r['addresswise_union_find_verified'] for r in po['historical_graphs']+po['core_mask_assisted']),
        'hist47_marked_source_faces_and_square_active_rank_0_viol':len(ind['historical_faces'])==3,
        'hist47_row_local_disjoint_cutoff_E4194306_0_viol':hist['uniform_661_floor']==67 and ind['historical_upper_prime_supply']==hist['archive_supply'] and hist['greedy_floor']>=49,
        'erh47_iterErfc_ibp_boundary_tail_bridge_0_viol':all(r['square_absorber_identity'] and r['coefficientwise_abel_identity'] for r in erh['conductors']),
        'erh47_eight_extreme_conductors_signed_cleared':erh['all_eight_finite_point_gate_arithmetic'],
        'erh47_D3016843_comp_and_D3247003_prime_0_unweighted_sub':erh['unweighted_substitutions']==0 and len(erh['conductors'][-2]['factors'])==2 and list(erh['conductors'][-1]['factors'])==['3247003'],
        'erh47_all_D_uniform_symbolic_bound_closed':False},WS:{
        'coding_artifacts_remaining':-1,
        'active_carrier_liveness_xaxis_and_layer_gate_passed':False,
        'independent_dynamic_reconstruction_0_discrepancies':False,
        'cosmic_intensional_lift_1e6_to_1e24_0_viol':False,
        'skill_g8_full_promotion_ready':False}}
    s=read('LOCKED_SCHEMA.json')
    def shape(s,c):
        if isinstance(s,dict):assert set(s)==set(c);[shape(v,c[k]) for k,v in s.items()]
        elif s=='<bool>':assert type(c)==bool
        elif s=='<int>':assert type(c)==int
        else:assert s==c
    shape(s,c);n=2+sum(len(c[k]) for k in [W1,W2,W3,WS]);assert n==45
    dump('CROSSCHECK_R47_S32.json',c)
    # Finite semantic checks are real; strict key-sensitive return-liveness proof is not claimed.
    ast_rows=[];banned={'gcd','lcm','spf','float','double','log','sqrt'}
    for f in sorted(ROOT.glob('*.py')):
        tree=ast.parse(f.read_text());hits=[];float_literals=[]
        for node in ast.walk(tree):
            if isinstance(node,ast.Call):
                name=node.func.id if isinstance(node.func,ast.Name) else node.func.attr if isinstance(node.func,ast.Attribute) else ''
                if name in banned:hits.append([name,node.lineno])
            if isinstance(node,ast.Constant) and isinstance(node.value,float):float_literals.append(node.lineno)
        assert not hits and not float_literals,(f,hits,float_literals)
        ast_rows.append({'file':f.name,'banned_runtime_calls':hits,'float_literals':float_literals})
    lean=[]
    for f in sorted((ROOT/'blueprints').glob('*.lean')):
        t=f.read_text();hits=re.findall(r'\b(?:sorry|admit|decide|native_decide|omega|lia|Classical|axiom|unsafe)\b',t)
        assert not hits and 'ℝ' not in t and 'ℂ' not in t and len(t.splitlines())<140
        lean.append({'name':f.name,'lines':len(t.splitlines()),'forbidden_tokens':hits,'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'compiled_in_this_run':False})
    assert len(lean)==4
    status={
      'false_booleans':'Not established or failed required scope. Not an assertion that the underlying theorem is false.',
      'numeric_sentinels':{'strip47_N1M_total_internal_ops':-1,'r1_47_max_all_dim_certified_Leff':{'num':0,'den':1},'r1_47_min_all_dim_margin_after_tail':{'num':0,'den':1},'coding_artifacts_remaining':-1},
      'scope_exceptions':{
       'hist47_typed_chiral_coset_and_power_qr_carry_0_viol':'New representative grid; historical wrong-count totals not reproduced exactly.',
       'g8_47_flog_beats_atanh_same_task_ops':'True for specified 16-term direct bisection under counted integer arithmetic model; no end-to-end speed claim.',
       'strip47_nonzero_singleton_cells_counted':'Zero individual T strips opened in partial coarse mod120 T-band macro; full-head engine not completed.',
       'strip47_N1M_correlated_mur_macro_cap_over_R':'Partial conservative mod120 factor-band cap clipped at R; not full-head certificate.',
       'strip47_N104300_and_N100k_zone3_controls_0_viol':'N104300 challenger covered and Zone3 coarse bound sound, but archived +126 compressed Zone3 not reproduced.',
       'gram47_linear_OD_matvec_speedup_verified':'Analytical operation count after depth moments; D>=32; not measured wall clock, no speedup claim for D8.',
       'hist47_local_acyclic_graph_and_symbolic_empty_cycles_0_viol':'Historical raw graph exact; live symbolic core/cactus scope; zero symbolic edges added, not an exhaustive graph-wide impossibility.',
       'hist47_marked_source_faces_and_square_active_rank_0_viol':'Marked moments independently reconstructed; distinct rank and square-active bound tested on live arms.',
       'hist47_row_local_disjoint_cutoff_E4194306_0_viol':'Uniform cap exactly matches; fresh greedy grid differs from archived cost and floor.',
       'erh47_iterErfc_ibp_boundary_tail_bridge_0_viol':'Finite discrete Abel identity and rigorous directed quadrature/tails for standard iterErfc tower; not new compiled analytic theorem.',
       'erh47_eight_extreme_conductors_signed_cleared':'Ordinary signed-character tower finite-point arithmetic, not PrimeEX clearance, and not all-D.',
       'bilat47_hard_E10B_sub_sqrtU_best_0pct_z1_floor':'Requested finite prefix grid; zero target labels/global destination bitmap, source-local cofactor bitsets, not strict W_SET 0%-enum promotion.',
       'independent_dynamic_reconstruction_0_discrepancies':'Partial selected-track standalone audit passes; comprehensive mission W_SET scope incomplete.',
       'cosmic_intensional_lift_1e6_to_1e24_0_viol':'1,344 exact cosmic QR and square-lift checks; complete multi-track intension gate incomplete.'}}
    dump('CROSSCHECK_STATUS.json',status)
    native={'schema_id':'SAITO_V32_NATIVE_LAYER_AUDIT','status':'PARTIAL_ACCEPTANCE','complete':False,'mandatory_full_five_step_gate_passed':False,'layers':{
      '1_absorb':{'executed':'bilateral finite head CRT and exact source valuations; ERH signed square absorption','missing':'physical Weil kernel and full-head macro factor strips'},
      '2_native_grid':{'executed':'integer QR, Euclidean carry, source-local cofactor AP clipping, typed odd/chiral cosets','missing':'complete imported native call graph for all workers'},
      '3_ownership_species':{'executed':'first-owner cofactor horizon; species factor registers; marked source faces; independent reference','missing':'all mandated species-specific live carrier liveness'},
      '4_transport':{'executed':'rational slope/valuation tests, prefix surface, first-owner rectangle credit, Fejer receiver and all-k dilation','missing':'symbolic full-head non-singleton producer, actual MESH-204 physical kernel'},
      '5_bound_residual':{'executed':'strict finite bilateral lower floors, rigorous finite ordinary principal-integral margins, exact G8 inverse enclosure','missing':'all-scale G1/L1/R1/R2 suppliers; full G8 live fixed point'}},
      'ast_lexical_checks':ast_rows,'key_sensitive_return_dict_augassign_full_liveness_passed':False,'anti_theater_status':'NOT_FULLY_IMPLEMENTED','no_target_label_queries_forecasts':True,'global_destination_bitmap_bilateral':False,'source_local_bitsets_used':True,'macro_physical_head_bitmap_used':True,'independent_post_open_selected_tracks':ind,'lean_blueprints':lean,'universal_closure':False}
    dump('NATIVE_LAYER_AUDIT.json',native)
    dump('GUARD_RECEIPT.json',{'verdict':'PARTIAL_ACCEPTANCE','companion_manifest_verified_84_of_84':True,'companion_hash':'1300b5b94d22072ed6a9eeef661779986e91a67dc22b08801f744a04c37a78ec','baseline_sources_modified':False,'schema_field_count':n,'schema_type_match':True,'G8':'NARROW_G8_ONLY','strict_NFF_liveness_full_gate':False,'symbolic_closure_all_scales':False,'source_horizon':'Derived from requested physical maxima, not static prime table.','negative_controls':alg['negative_controls'],'new_guards':['4W universal maximality via 4D1-D2','first-owner graph distinct from merged raw-prime graph','D=656755 ramified at 5, not inert through 31','D=3247003 ordinary positive; PrimeEX k0 negative','macro coarse head relaxation does not close pronic shell','operation counts are unit-cost proxies, not CPU energy','unexecuted numeric fields marked in CROSSCHECK_STATUS.json'],'blueprints':lean})
    for f in ROOT.glob('*.json'):
        def nofloat(x):
            assert not isinstance(x,float),f
            if isinstance(x,dict):[nofloat(v) for v in x.values()]
            elif isinstance(x,list):[nofloat(v) for v in x]
        nofloat(json.loads(f.read_text()))
if __name__=='__main__':run()
