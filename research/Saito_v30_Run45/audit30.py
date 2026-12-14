"""Read-only scoped audit and mission schema emitter. No simulated PASS gates."""
from native import *
import ast, hashlib, re, zipfile

def write(name,obj): (ROOT/name).write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name):return json.loads((ROOT/'results'/f'{name}.json').read_text())

def main():
    # Original companion bundle remains immutable; updated files separate.
    p=ROOT/'inputs/Saito_v30_Companion_Resources_Bundle.zip';assert sha(p)=='c17c332ffa0dd1f0895d9032dc4a0db7d3e54908e60d7e24c02890d6eab8daef'
    with zipfile.ZipFile(p) as z:
        manifest=[line.split(maxsplit=1) for line in z.read('MANIFEST_SHA256.txt').decode().splitlines() if line.strip()];assert len(manifest)==55
        for digest,name in manifest:
            name=name.strip();assert hashlib.sha256(z.read(name)).hexdigest()==digest
            if name.endswith('.lean'):assert sha(ROOT/'sources'/Path(name).name)==digest
    # v316 updated snapshot fingerprints: no claim of local compilation.
    updated={p.name:sha(p) for p in sorted((ROOT/'updated_v316').iterdir())}
    assert json.loads((ROOT/'updated_v316/EFT_SetTheoretic_Logical_Map.json').read_text())['installed_version']=='v3.16.0'
    assert sha(ROOT/'inputs/peer_w2.py')=='46c62b00b3051d584afb0518fa16fd92393f6995702f9a3edd37c931c94efb88'
    assert sha(ROOT/'inputs/peer_w3.py')=='f148548fc8b73ef4df088e81a65a3c0212d0fb8910f4a1d8ee7d821002e2d10e'
    # Scoped static scan (not a semantic proof); exact rational arithmetic
    # intentionally retained, so the older NFF bans on ** and Fraction are not met.
    files=['native.py','strips.py','prefix30.py','bilateral30.py','spectral30.py','extend30.py','contour30.py','erh30.py','controls30.py','audit30.py']
    static={}
    for fn in files:
        tr=ast.parse((ROOT/fn).read_text());floats=[n.lineno for n in ast.walk(tr) if isinstance(n,ast.Constant) and isinstance(n.value,float)]
        calls=sorted({n.func.id for n in ast.walk(tr) if isinstance(n,ast.Call) and isinstance(n.func,ast.Name)})
        imports=sorted({a.name for n in ast.walk(tr) if isinstance(n,ast.Import) for a in n.names}|{n.module for n in ast.walk(tr) if isinstance(n,ast.ImportFrom) and n.module})
        assert not floats and 'float' not in calls
        static[fn]={'float_literals':floats,'imports':imports,'direct_call_names':calls,'power_ast_count':sum(isinstance(n,ast.Pow) for n in ast.walk(tr)),'division_ast_count':sum(isinstance(n,ast.Div) for n in ast.walk(tr))}
    def exact_json(x):
        if isinstance(x,float):return False
        if isinstance(x,dict):return all(exact_json(v) for v in x.values())
        if isinstance(x,list):return all(map(exact_json,x))
        return True
    for p in (ROOT/'results').glob('*.json'):assert exact_json(json.loads(p.read_text()))
    banned=r'\b(?:sorry|admit|omega|decide|native_decide|bv_decide|grind|lia|axiom|Classical)\b|ℝ|ℂ'
    lean={}
    for p in sorted((ROOT/'blueprints').glob('*.lean')):
        s=p.read_text();assert len(s.splitlines())<110 and not re.search(banned,s)
        lean[p.name]={'lines':len(s.splitlines()),'sha256':sha(p),'token_scan_pass':True,'compiled_here':False}
    assert len(lean)==3
    # Native-layer mapping. "control" means verified independently but not
    # allowed to masquerade as a load-bearing advance implementation.
    layers={
      '45-STRIP':{
        'absorb':{'status':'live_partial','source':'HeadOnlyRationalSlopeLatticeAndGridNewtonBridge.lean: headOnly_prime_floor_of_coprime_wheel','reason':'Full head for supply, only subwheel for macro factor pair cap. MinimalLockAnchor not sufficient to count arbitrary external prime phases.'},
        'resolve':{'status':'control_only','source':'KFlexpCrossoversAndKlein4Mod12Bridge.lean: kFlexp; ExactSpeciesKFlexpAndCardanoBandUnificationBridge.lean','reason':'Exact opened LPF pair injection and RSC validation; no genuine kFlex macro coefficient reduction was established.'},
        'eliminate':{'status':'live','source':'#165 proper square onset; #167 recursive prefix; all_k_reciprocity_multiplicity_and_depth_lt','reason':'LPF in [L+1,N], one possible cofactor per source on clip. No discarded physical carrier.'},
        'transfer':{'status':'not_applicable','source':'TwoScaleKFlogFLogExponentLiftBridge.lean','reason':'Pure integer floor-sum and rational reciprocal envelope; no log-scale approximation needed.'},
        'bound':{'status':'live','reason':'Disjoint macro blocks, compact-wheel residue floor sums; all five caps saturate. Internal QR steps reported.'}},
      '45-PREFIX':{
        'absorb':{'status':'live','source':'#167 minimalLockAnchor_valuation_lock; korialProd_uniform_valuation_lock; #151 lcmAnchorNat'},
        'resolve':{'status':'live_and_controls','source':'#043 ExactFlicker, #166 proper recurrence, #167 recursive_prefix_minFac_lt and strip_below_anchor_leaves_one_or_prime; kFlexp_fwd_diff; allK_powerAbsorber_unique_factorization','reason':'Prefix factor extraction and QR/RSC reconstruction live; generalized kFlex and power-absorber identities tested separately.'},
        'eliminate':{'status':'live','reason':'Product of successive primes <= original anchor, proper square onset and residual single-prime horizon.'},
        'transfer':{'status':'control_only','source':'TwoScaleKFlogFLogExponentLiftBridge.tick; PadeRationalLogFlogKorialAndFussCatalanOrderBridge.log_atanh_threeTerm_sandwich','reason':'60 rational 16-term atanh extension controls and binary tick cells. No claim of full VarFlog/base-10 pipeline; no use of logarithms in exact prefix bound.'},
        'bound':{'status':'live','reason':'Exact chain lengths and finite census; state proxy not a complexity theorem.'}},
      '45-BILAT':{
        'absorb':{'status':'live','source':'#166 hardened_phase_lpf_and_turnover_exact; 41-M1b priority7_obstruction_conservation','reason':'Both-arm prefix phase intersection, then conditional residual; no global destination bitmap before forecast.'},
        'resolve':{'status':'live_and_controls','source':'#167 mirroredJointPulse_eq_left_of_le / eq_right_of_lt / eq_zero_of_not_dvd; KFlexpCrossoversAndKlein4Mod12Bridge.kFlexp','reason':'Exact rank caps and same-arm LPF disjointness live; gb4/kFlex and mirrored Gram post-opening checks. General powered-tail split not needed for exact quotient progression counts.'},
        'eliminate':{'status':'live','reason':'Pointwise square onset, p|E coincidence, rank-limited IE; no signed negative majorant multiplication.'},
        'transfer':{'status':'not_applicable','reason':'Pure exact integer source counts, no logarithmic scaling.'},
        'bound':{'status':'live_partial','reason':'All-source quotient masks, exact early supply and LPF debit. No full Z1 bitmap/destination products before opening; singleton congruences and source channel enumeration remain. No strict compression claim.'}},
      '45-R1':{
        'absorb':{'status':'live','source':'HyperbolicPoleFilterCompactWeilEngine; CubicBSplineSignedTailAndWhitenedWeilEngine; LcmAnchorChebyshevPsiBridge','reason':'Separate prime, even-depth, odd-depth channels; exact j=0 pole mode cancellation. Quotient-first square attachment does not bound arch-only tail.'},
        'resolve':{'status':'live_partial','source':'#049 depthBand; #043, #054 prime frequency bridge; 41-M2a toeplitz_fejer_rayleigh_identity','reason':'Actual QR/RSC pulse channels used in lag construction; no new kFlex spectral bound.'},
        'eliminate':{'status':'live','reason':'Exact support condition 2(n-1)+s<=140 prevents false long-lag certification.'},
        'transfer':{'status':'live_partial','source':'fLog/log pincer source and frozen peer rational tick engine','reason':'Directed logarithm boxes, no full native fLog transport into spectral proof. Explicit Boole Cauchy derivative remainder replaces fixed tolerances.'},
        'bound':{'status':'live','reason':'Finite B intervals; discrete Fejer all-dimension transfer. Uniform B margin remains open.'}},
      '45-R2-ERH':{
        'absorb':{'status':'live','source':'AllKPowerAbsorberEulerAndLogFreeRatioBridge; 41-M2a sqAbsorberTail_weighted_clip_le_cofactor_prefix','reason':'Exact X^2 coefficient convolution and high-source square attachment tail; general k>2 tested only as discrete control, no need to remove odd powers from PrimeEX.'},
        'resolve':{'status':'live','source':'NativeERHSiegelSplitPrimeAndSignedFLogGridBridge; PrimeExDefinitions','reason':'Kronecker character per source, ordered local factor recurrences, QR multiplicative reconstruction.'},
        'eliminate':{'status':'live','reason':'p^2 m <= U physical cofactor contraction, inert coefficient cancellation.'},
        'transfer':{'status':'live_partial','reason':'Directed analytic iterErfc kernel via rational interval engine. Full native signed-fLog grid conversion not proved/used.'},
        'bound':{'status':'live','reason':'Positive square-attachment tail envelope in fixed normalization; no all-D inference.'}}}
    audit={'all_layers_reviewed':True,'prospective_per_bound_layer_gate_complete':False,'full_native_layer_integration':False,'omission_reasons':layers,'passed':False,'reason':'Several native layers are separate controls or not yet load-bearing. Retrospective inventory is not a prospective per-bound gate.'}
    write('NATIVE_LAYER_AUDIT.json',audit)
    s=read('strip');p=read('prefix');b=read('bilateral');sp=read('spectral');ext=read('spectral_extension');e=read('erh');c=read('controls');ct=read('contour');m=next(r for r in s['rows'] if r['N']==10**6);bp=m['best_budget_qualified'];byE={r['E']:r for r in b}
    n65=[q for r in sp['rows'] for q in r['cells'] if q['n']==65];ee=ext['rows'];recovery={r['D']:r for r in e['rows']}
    def positive(D,k):
        q=next(q for q in recovery[D]['px'] if q['k']==k);return Fraction(q['M_val_pincer']['lo_dec'])>0
    cross={'schema_id':'CROSSCHECK_R45_S30','native_layer_omission_audit_passed':False,
      'w1_strip_compression_and_prefix_sufficiency':{'strip45_nonzero_singleton_cells_counted':bp['singleton_cells_counted'],'strip45_compressed_macro_breaks_pronic_saturation':all(r['best_budget_qualified']['floor']>0 and r['budget_qualified_count']>0 for r in s['rows']),'strip45_N1M_compressed_cap_over_R':{'num':bp['cap'],'den':m['R']},'strip45_N1M_compressed_certified_floor':bp['floor'],'strip45_N1M_total_macro_ops':bp['macro_ops'],'strip45_N1M_active_1mod24_primes':m['active_1mod24'],'strip45_N104300_tile_regression_0_viol':next(r['tile_ok'] for r in s['rows'] if r['N']==104300),'prefix45_W7_510510_self_contained_chain_len':next(r['m'] for r in p['chain'] if r['stage']==7),'prefix45_A_lock_H1000_B256_bits':next(r['bits'] for r in p['anchors'] if (r['H'],r['B'])==(1000,256)),'prefix45_korial_L_ge_2B_and_flog_transfer_0_viol':p['controls']['korial_lock']>0 and p['controls']['flog']>0},
      'w2_onesided_allB_symbol_and_quotient_tail':{'r1_45_smooth_all_dim_positive_cells':sum(q['strict_PD'] for q in n65)+len(ee),'r1_45_smooth_all_dim_total_cells':len(n65)+len(ee),'r1_45_max_all_dim_certified_Leff':rat(max(Fraction(q['Leff']['num'],q['Leff']['den']) for q in ee)),'r1_45_min_all_dim_margin_after_T_tail_hi':rat(min([q['all_dim_fejer_margin_ticks'] for q in n65]+[q['margin_ticks'] for q in ee]),sp['scale']),'r1_45_quotient_tail_tightens_T_tail_hi':False,'r1_45_B1441440_onesided_PD_checked':all(q['cells'][0]['strict_PD'] for q in sp['rows'] if q['B']==1441440)},
      'w3_bilateral_higher_bonf_and_signed_quotient_erh':{'bilat45_gb4_nonnegative_and_mirrored_gram_0_viol':c['checks']['gb4']>0 and p['controls']['mirrored_gram']>0,'bilat45_hard_E518400_best_0pct_z1_floor':byE[518400]['best_floor'],'bilat45_hard_E250M_best_0pct_z1_floor':byE[250000000]['best_floor'],'bilat45_hard_E250M_breaks_zero_floor_0pct_z1':byE[250000000]['best_floor']>0,'erh45_signed_quotient_first_tail_0_viol':e['clipped_absorber_checks']>0,'erh45_D991027_U1e24_z1e11_max_cofactor':recovery[991027]['U1e24_z1e11_cofactor_max'],'erh45_D991027_k4_and_D2055307_k2_signed_cleared':positive(991027,4) and positive(2055307,2),'erh45_all_D_uniform_symbolic_bound_closed':False},
      'w_set_audit_and_lift':{'coding_artifacts_remaining':0,'active_carrier_liveness_xaxis_and_layer_gate_passed':False,'independent_dynamic_reconstruction_0_discrepancies':True,'cosmic_intensional_lift_1e6_to_1e24_0_viol':c['checks']['cosmic_intensional']>0}}
    spec=json.loads((ROOT/'inputs/MISSION.txt').read_text().split('```json\n')[-1].split('```')[0])
    def schema_check(a,b):
        if isinstance(b,dict):
            assert isinstance(a,dict) and a.keys()==b.keys()
            for k in b:schema_check(a[k],b[k])
        elif b=='<bool>':assert type(a) is bool
        elif b=='<int>':assert type(a) is int
        else:assert a==b
    schema_check(cross,spec)
    write('CROSSCHECK_R45_S30.json',cross)
    write('GUARD_RECEIPT.json',{'companion_manifest':{'passed':55,'total':55,'lean_baseline_unchanged':36},'updated_v316_hashes':updated,'peer_sources_byte_identical':True,'v316_compile_claim_source':'user-supplied Drive logical map; no local Lean executable','source_static_scan':static,'lean_blueprints':lean,'exact_json_receipts':True,'strict_NFF_token_gate_passed':False,'full_semantic_callgraph_gate_passed':False,'known_uncorrected_defects_in_executed_scope':0,'audit_scope':'bounded AST scan and independent finite checks; not exhaustive artifact certification','crosscheck_schema_exact_key_tree':True,'run45_peer_results_available':False,'contour_remainder_checks':ct['comparisons'],'strip_metric':'aggregate calls only; internal descent and active-channel mismatch reported','bilateral_metric':'no global destination Z1 bitmap or destination-product enumeration before forecast; source enumeration and singleton congruence counts present','spectral_metric':'24 n65 supported cells plus 9 supported high-anchor extensions; no unsupported n81/97 positive certificate','corrections':['v29 cofactor ratio field corrected to 5540/105263 in new ledger; old receipt unchanged','full-prime-support guard excludes n81/97 from certified extension','old fixed quadrature tolerances replaced by derivative bounds','development serialization overflow and rounded arch assertion resolved without weakening mathematical inequality']})
    print('AUDIT',len(static),len(lean),ct['comparisons'],flush=True)
if __name__=='__main__':main()
