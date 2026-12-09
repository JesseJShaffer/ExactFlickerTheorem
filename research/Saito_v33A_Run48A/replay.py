"""Deterministic Phase A replay. Pass the original companion ZIP for custody.
No benchmark timing is serialized into result JSONs.
"""
import argparse,json,hashlib,zipfile
from pathlib import Path
from native48 import SCALES,windows,root,source_bank,firstwave_row,cosmic_rows,g8_decision,ipow
from meter48 import metered_namespace
from independent48 import run as independent_run
from audit48 import audit

HERE=Path(__file__).resolve().parent
EXPECTED='3e23948cefcc653179710752978f546750f245160cbf66cfde95c2482c6a7285'
def dump(name,obj):
    (HERE/name).write_text(json.dumps(obj,sort_keys=True,indent=2,ensure_ascii=True)+'\n')

def custody(path):
    h=hashlib.sha256(path.read_bytes()).hexdigest()
    if h!=EXPECTED:raise ValueError('archive hash')
    with zipfile.ZipFile(path) as z:
        names=z.namelist();manifest=z.read('MANIFEST_SHA256.txt').decode();rows=[]
        for line in manifest.splitlines():
            sha,name=line.split(maxsplit=1);name=name.strip().lstrip('*');actual=hashlib.sha256(z.read(name)).hexdigest();rows.append([name,actual,sha==actual])
        if len(rows)!=96 or not all(r[2] for r in rows) or len(names)!=97 or sum(n.endswith('.lean') for n in names)!=76 or len({Path(n).name for n in names})!=len(names):raise ValueError('manifest contract')
        (HERE/'COMPANION_MANIFEST.txt').write_text(manifest)
    return {'archive_sha256':h,'payload_hashes_verified':len(rows),'lean_snapshots':76,'baseline_commit':'1e436c891a4624e6204e2814a5c05d09ad7714a8','baseline_read_only':True}

def bracket_exp(a,b,x,y,den=16):
    # Exact slope brackets on a rational grid: (b/a)^k vs (y/x)^den.
    if min(a,b,x,y)<=0 or b<=a:return {'defined':False,'reason':'zero quantity or no scale separation'}
    def ge(k):
        if k>=0:return ipow(y,den)*ipow(a,k)>=ipow(x,den)*ipow(b,k)
        return ipow(y,den)*ipow(b,-k)>=ipow(x,den)*ipow(a,-k)
    lo=-den;hi=den
    while not ge(lo):lo*=2
    while ge(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if ge(m):lo=m
        else:hi=m
    return {'defined':True,'lower':{'num':lo,'den':den},'upper':{'num':hi,'den':den},'exact_comparison':'cross-multiplied integer powers; upper open'}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--bundle',type=Path,default=HERE.parent/'Saito_v33_Companion_Resources_Bundle.zip');args=parser.parse_args()
    verified=custody(args.bundle);dump('CUSTODY.json',verified)
    Ns=[n for shard in SCALES for n in shard];limit=root(max(windows(n)[1] for n in Ns))+1
    P,bank=source_bank(limit);bank['prime_count']=len(P)
    ns,counts,current=metered_namespace();rows=[]
    for shard,S in enumerate(SCALES,1):
        for N in S:
            counts.clear();current[0]='setup';r=ns['shell_row'](N,P);r['shard']=shard;r['operation_counts']=dict(counts);r['total_internal_ops']=sum(counts.values());r['ops_scope']='executed explicit operators and unit collection/control events, post-bank; charged chain comparisons conservatively; no bit-cost claim';rows.append(r)
    print("S1-S4 done",flush=True)
    counts.clear();current[0]='setup';zone=ns['shell_row'](100000,P,(10000085000,10000114984,29989));zone['operation_counts']=dict(counts);zone['total_internal_ops']=sum(counts.values())
    cases=[(30,0),(30,8),(30,15),(120,0),(120,8),(210,0),(210,17),(840,0),(840,17),(2310,0),(2310,19)]
    print('Zone3 done',flush=True)
    fi=[firstwave_row(A,d,P) for A,d in cases];print('S5 done',flush=True);cosmic=cosmic_rows(P);g8=g8_decision(P);dump('SKILL_G8_FINAL_DECISION.json',g8)
    prospective={'source_bank':bank,'shell_rows':rows,'zone3':zone,'firstwave_rows':fi,'cosmic_rows':cosmic,'target_primality_queries_in_lower_and_shell':0,'source_local_enumeration':True,'bank_is_generated_from_requested_horizon':True,'phase_pairing_scope':'pair CRT maxima and global disjoint slot matching; larger simultaneous group relaxation remains','mean_upper_symbolic':'T06: Y=2^(2A), W=product(p<=Y), K=W/product(p|A,p|W), j0 first full frame beyond Y, Pcap=(A*K/W)*phi(W); J<=j0+Pcap. No materialization of enormous W; numeric upper in rows is independently proved T07 replay witness.'}
    dump('TRACK1_PROSPECTIVE.json',prospective)
    # Independent post-open labels are computed only AFTER prospective file exists.
    ind=independent_run(json.loads((HERE/'TRACK1_PROSPECTIVE.json').read_text()));dump('INDEPENDENT_SET_RECONSTRUCTION.json',ind)
    print('Independent reconstruction done',flush=True)
    controls=ind['controls'];a=audit();dump('KEY_LIVENESS_RECEIPT.json',a)
    lookup={r['N']:r for r in rows};r=lookup[1000000];small=lookup[10000];r100=lookup[100000]
    # Direct one-source baseline on precisely the same full-head task (not historical op count).
    counts.clear();current[0]='baseline';L,U,q0=windows(1000000);_,R,_=ns['head_slots'](L,U,q0,P);basepairs,v,c=ns['direct_pairs'](L,U,R,P,q0,root(U));baseline_ops=sum(counts.values())
    # The historical Run47 operation convention differs; never claim same-counter win.
    measured_baseline={'fullhead_and_direct_source_event_count':baseline_ops,'pairs':len(basepairs),'same_physical_pairs':basepairs==set(tuple(p) for p in r['source_pairs']),'comparison_note':'Hybrid includes all five stages and graph; direct baseline is head and pair enumeration only. Both charged under explicit-event counter. Not a like-for-like complete cascade speedup.'}
    exponents=[]
    for k in range(len(rows)-1):
        x,y=rows[k],rows[k+1];N,M=x['N'],y['N'];exponents.append({'N0':N,'N1':M,'ops':bracket_exp(N,M,x['total_internal_ops'],y['total_internal_ops']),'subcurv_physical_mass':bracket_exp(N,M,x['sub_curv_mass'],y['sub_curv_mass']),'full_graph_beta1':bracket_exp(N,M,x['graph_full']['beta1'],y['graph_full']['beta1'])})
    global_ops=bracket_exp(rows[0]['N'],rows[-1]['N'],rows[0]['total_internal_ops'],rows[-1]['total_internal_ops'])
    synth={'uniform_all_N_legendre_closed':False,'all_tested_positive_and_sub9671_comparator':all(x['floor']>0 and x['total_internal_ops']<x['active_1mod24_primes'] for x in rows),'empirical_adjacent_exponent_brackets':exponents,'whole_range_ops_exponent':global_ops,'finite_range_only':True,'cosmic_parametric_not_empirical_fit':cosmic,'baseline_comparison':measured_baseline,'obstruction_scope':'On any nonempty full head-rough physical support S, moduli 23 and 29 give v<=22+28=50, so beta1=e-v+kappa>=|S|-49. Parallel edges preserved. Signed two-margin projection has nonzero kernel for any positive cycle rank (alternating cycle, including two-edge parallel cycle). This obstructs unique reconstruction from only those marginals, not Tail9 in general.','N1M_full_beta1':r['graph_full']['beta1'],'N1M_subcurv_beta1':r['graph_subcurv']['beta1'],'firstwave_improvements':[{k:t[k] for k in ('A','delta','L_add','L_coupled','gain')} for t in fi],'finite_hybrid_floors':[{k:x[k] for k in ('N','R','owner_cap','floor','total_internal_ops','active_1mod24_primes')} for x in rows]};dump('SYNTHESIS_TAIL9.json',synth)
    # A full native omission gate would require strict concrete sub-naive evaluator,
    # independent compressed marginals, and upstream AST harness; do not mark passed.
    native={'all_omitted_layers_justified':False,'steps':{'1_absorb':{'live':'head_slots creates exact rough R','source':'#165 and square onset'},'2_transport':{'live':'quadratic_arcs + full_head_arc_mask + exact fallback','source':'#010/#013; 44-M1a; 44-M1c'},'3_species_filter':{'live':'full head source eligibility; #169 first-owner exclusion; factor_from_pairs','source':'#169; 44-M1c T2/T3/T4','validation_only':['fixed-cofactor power uniqueness','power QR','4W phase']},'4_exact_recombine':{'live':'disjoint physical projection in shell_row; coupled Pven cap in firstwave_row','diagnostic_only':'modular graph uses already supplied exact source-generated marginals; not independent compressed margin producer'},'5_bound_residual':{'live':'head cardinality minus exact source union; certified pair/Hall lower incidence'}},'unjustified_omissions':['Full native non-enumerative Tail 9 compression and independent modular margins not instantiated.','Full upstream key-sensitive NFF harness not available; scoped liveness audit only.','Tails 1-8 used as exact checks and selected live operators, not a full concrete MacroStripCertificateV2 across all shards.'],'native_layer_omission_audit_passed':False}
    dump('NATIVE_LAYER_AUDIT.json',native)
    allok=ind['discrepancies']==0 and all(x['violations']==0 for x in rows+[zone])
    # 39-field locked tree (2 top-level scalars + 37 section leaves; fraction objects counted as one field).
    cross={'schema_id':'CROSSCHECK_R48A_S33A','native_layer_omission_audit_passed':False,'track1_shards_s1_to_s4_kurama_tail9':{'s1_micro_kurama_v2_cascade_0_viol':all(x['violations']==0 for x in rows if x['shard']==1) and allok,'s1_N10k_nonsingleton_floor':small['strict_only_floor'],'s2_challenger_N104300_and_zone3_N100k_126_0_viol':controls['challenger'] and zone['R']==1601 and zone['floor']>=126 and zone['violations']==0,'s2_v17_M112707_strict_triprime_verified':controls['triprime'],'s3_N1M_nonzero_singleton_cells_counted':r['arc_stats']['nonzero_singleton_cells_counted'],'s3_N1M_kurama_v2_bilinear_cap_over_R':{'num':r['strict_only_cap'],'den':r['R']},'s3_N1M_kurama_v2_bilinear_certified_floor':r['strict_only_floor'],'s3_N1M_total_internal_ops':r['total_internal_ops'],'s3_N1M_breaks_pronic_saturation_sub9671_ops':False,'s3_macro_v2_concrete_physical_evaluator_subnaive':False,'s4_post_million_N2M_5M_10M_scaling_0_viol':all(x['violations']==0 for x in rows if x['shard']==4) and allok},'track1_modular_fiber_peeling_and_bilinear_analysis':{'fiber_multigraph_parallel_edges_preserved_0_viol':controls['parallel_1_22'] and controls['parallel_5_47'] and allok,'fiber_N10k_peelable_fraction':small['graph_full']['peelable_fraction'],'fiber_N10k_cycle_rank_beta1':small['graph_full']['beta1'],'fiber_N100k_peelable_fraction':r100['graph_full']['peelable_fraction'],'fiber_N1M_subcurv_peelable_fraction':r['graph_subcurv']['peelable_fraction'],'fiber_N1M_subcurv_cycle_rank_beta1':r['graph_subcurv']['beta1'],'kur_guard_01_385_and_pf02_30_controls_0_viol':controls['385'] and controls['PF02'],'bilinear_2d_beats_single_arc_mur_ops_N1M':False},'track1_shard_s5_firstwave_and_wsynth_generalization':{'s5_translated_C13_30_8_eq_2_and_fi_guard_01_0_viol':controls['phase'] and controls['mean_guard'],'s5_shifted_wave_4WN_pven_horizon_checked':all(x['bracket_ordered'] and x['upper_witness_violations']==0 for x in fi),'s5_coupled_pven_strictly_improves_additive_L_pven':all(x['L_coupled']>x['L_add'] for x in fi),'s5_bracket_Lpven_le_J_le_Ucoset_all_tested_0_viol':all(not x['errors'] for x in ind['firstwave']),'wsynth_five_shard_scaling_fit_0_viol':allok and all(x['ops']['defined'] for x in exponents),'wsynth_ops_exponent_alpha_le_one':global_ops['upper']['num']<=global_ops['upper']['den'],'wsynth_tail9_universal_obstruction_or_closure_isolated':False,'wsynth_uniform_all_N_legendre_closed':False},'track4_skill_g8_final_g2_gate':{k:g8[k] for k in ('g8_chiral_175_245_and_A24_pole_controls_0_viol','g8_live_carrier_fixed_point_law_found','g8_structural_obstruction_proved','g8_final_verdict_code','skill_g8_full_promotion_ready')},'track4_wset_keysensitive_liveness_and_audit':{'keysensitive_dict_and_augassign_liveness_passed':a['scoped_key_liveness_passed'] and a['full_upstream_wset_certified'],'coding_artifacts_remaining':len(a['forbidden_hits']),'runtime_gcd_calls_on_carriers':a['runtime_gcd_calls_on_carriers'],'independent_dynamic_reconstruction_0_discrepancies':ind['discrepancies']==0,'cosmic_intensional_lift_1e8_to_1e24_0_viol':all(x['violations']==0 for x in cosmic) and all(x['passed'] for x in ind['cosmic'])}}
    dump('CROSSCHECK_R48A_S33A.json',cross)
    count=2+sum(len(v) for v in cross.values() if isinstance(v,dict));guard={'all_acceptance_gates_passed':False,'mission_status':'PARTIAL_ACCEPTANCE','locked_field_count':count,'all_finite_checks_passed':allok,'independent_discrepancies':ind['discrepancies'],'strict_macro_floor_scope':'No full non-singleton-only positive bound. Safe trivial strict cap R; finite hybrid floor recorded separately.','g8_verdict_scope':'Existing scalar grade-only interface; not impossibility of any future mark-enriched law.','unresolved':['Full all-scale Tail9 and genuine sub-naive MacroStripCertificateV2 witness','Full strict W_SET key-sensitive NFF gate','Lean blueprints not compiled in this environment','No uniform claim on future marked G8 variants'],'sentinels_used':0,'tracks_executed':['S1','S2','S3','S4','S5','W_SYNTH','G8','W_SET_SCOPED']}
    dump('GUARD_RECEIPT.json',guard)
    print('Completed Phase A finite checks:',allok,'discrepancies:',ind['discrepancies'],'fields:',count)

if __name__=='__main__':main()
