"""Deterministic Phase A replay. Pass the original companion ZIP for custody.
No benchmark timing is serialized into result JSONs.
"""
import argparse,json,hashlib,zipfile
from pathlib import Path
from native48 import SCALES,windows,root,source_bank,shell_row,cosmic_rows,g8_decision,ipow,head_slots,bisect_right
from meter48 import metered_namespace
from independent48 import independent_bank,controls
from independent_rerun import audit_shell,audit_firstwave
from rerun48 import firstwave_rerun
from meter_rerun import build
from g8_jet import run as g8jet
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
    Ns=[n for S in SCALES for n in S];limit=root(max(windows(n)[1] for n in Ns))+1
    P,bank=source_bank(limit);bank['prime_count']=len(P)
    ns,counts,current=build();rows=[];old=[]
    for sh,S in enumerate(SCALES,1):
        for N in S:
            counts.clear();current[0]='new';r=ns['shell_rerun'](N,P);r['ops_new_full_producer']=sum(counts.values());r['shard']=sh;rows.append(r)
            if N==1000000:
                counts.clear();current[0]='strict';o=ns['shell_row'](N,P);o['metered_strict_hybrid_full_ops']=sum(counts.values())
            else:o=shell_row(N,P)
            o['shard']=sh;old.append(o)
    zone_args=(10000085000,10000114984,29989)
    counts.clear();current[0]='new';zone=ns['shell_rerun'](100000,P,zone_args);zone['ops_new_full_producer']=sum(counts.values());oldzone=shell_row(100000,P,zone_args)
    L,U,q0=windows(1000000);_,R,_=head_slots(L,U,q0,P);curv=root(root(1000000*1000000*1000000))//2
    counts.clear();current[0]='old_transport';op,ost=ns['hybrid_pairs'](L,U,R,P,q0,curv,1000000);oldops=sum(counts.values())
    counts.clear();current[0]='direct_transport';dp,_,_=ns['direct_pairs'](L,U,R,P,q0,root(U));directops=sum(counts.values())
    counts.clear();current[0]='new_transport';np,nst=ns['clipped_source_pairs'](L,U,R,P,q0,root(U));newops=sum(counts.values())
    comp={'old_quadratic_hybrid_transport_ops':oldops,'old_direct_transport_ops':directops,'new_unique_odd_transport_ops':newops,'all_pair_outputs_equal':op==np==dp,'same_task':'same full-head pair cover, same precomputed P/R, same explicit-operator counter; telemetry included, not bit/energy cost','shared_bank_work':bank,'new_source_visits':nst['source_visits']}
    dump('TRANSPORT_COMPARISON.json',comp);print('S1-S4 and strict comparator done',flush=True)
    cases=[(30,0),(30,8),(30,15),(120,0),(120,8),(210,0),(210,17),(840,0),(840,17),(2310,0),(2310,19)]
    fi=[firstwave_rerun(A,d,P,100000000) for A,d in cases];cosmic=cosmic_rows(P);g8=g8_decision(P);g8['marked_jet_extension']=g8jet();dump('SKILL_G8_FINAL_DECISION.json',g8)
    data={'source_bank':bank,'shell_rows':rows,'strict_hybrid_rows':old,'zone3':zone,'strict_zone3':oldzone,'firstwave_rows':fi,'cosmic_rows':cosmic,'target_primality_queries_in_lower_and_shell':0,'physical_incidence_limit':100000000,'mean_upper_symbolic':'44-M1b T06 finite exponent box: A*phi(W)<W implies a dead frame in a complete common period beyond head births. T07 greedy CRT upper is a finite executable alternative.','scope':'Finite packed frame-index Pven intersection; complete source horizons, no zero frame-axis enumeration or uniform growth claim.'};dump('TRACK1_PROSPECTIVE.json',data);print('S5 and G8 done',flush=True)
    Q=independent_bank(limit)
    sh=[audit_shell(a,b,Q) for a,b in zip(rows+[zone],old+[oldzone])];fr=[audit_firstwave(a,Q) for a in fi];ctrl=controls(Q)
    cs=[]
    for r in cosmic:
        N=r['N'];B=r['B'];bad=0
        for p in Q[:bisect_right(Q,97)]:
            v=1;e=0
            while v*p<=B:v*=p;e+=1
            f=0;x=N
            while x:x//=p;f+=x
            if f<e+1 or (p==2 and e+1<3):bad+=1
        cs.append({'N':N,'violations':bad,'pass':bad==0 and r['violations']==0})
    discrepancies=sum(len(x['errors']) for x in sh+fr)+sum(not x for x in ctrl.values())+sum(not x['pass'] for x in cs)+int(P!=Q)+g8['marked_jet_extension']['violations']+int(not comp['all_pair_outputs_equal'])+sum(r['violations'] for r in old+[oldzone])
    ind={'shells':sh,'firstwave':fr,'controls':ctrl,'cosmic':cs,'discrepancies':discrepancies,'scope':'independent segmented dynamic source bank, explicit set progressions, physical-edge cut recalculation and post-open exact owner unions'};dump('INDEPENDENT_SET_RECONSTRUCTION.json',ind);print('Independent set audit done',flush=True)
    a=audit();dump('KEY_LIVENESS_RECEIPT.json',a)
    exps=[]
    for i in range(1,len(rows)):
        x,y=rows[i-1],rows[i];ox,oy=old[i-1],old[i]
        exps.append({'N0':x['N'],'N1':y['N'],'new_ops':bracket_exp(x['N'],y['N'],x['ops_new_full_producer'],y['ops_new_full_producer']),'subcurvature_mass':bracket_exp(x['N'],y['N'],ox['sub_curv_mass'],oy['sub_curv_mass']),'fixed_graph_beta1':bracket_exp(x['N'],y['N'],ox['graph_full']['beta1'],oy['graph_full']['beta1'])})
    end=bracket_exp(rows[0]['N'],rows[-1]['N'],rows[0]['ops_new_full_producer'],rows[-1]['ops_new_full_producer'])
    synth={'firstwave':[{k:x[k] for k in ('A','delta','L_add','L_coupled','first_dead_in_horizon','U_numeric','U_constructive')} for x in fi],'new_shell_floors':[{k:x[k] for k in ('N','R','pair_count','cap','floor','ops_new_full_producer')} for x in rows],'finite_exponent_brackets':exps,'new_full_producer_endpoint_ops_exponent':end,'same_task_transport':comp,'uniform_all_N_legendre_closed':False,'universal_obstruction_or_closure_isolated':False,'cosmic_scope':'sampled valuations and algebra, not physical traversal','strict_status':'No positive strict-only non-singleton floor at N1M, no all-scale compression claim. Graph cut is a finite producer from raw source margins.'};dump('SYNTHESIS_TAIL9.json',synth)
    native={'native_layer_omission_audit_passed':False,'steps':{'1_absorb':'full head_slots source mask (#165)','2_transport':'exact odd quotient clip with 2q > U-L guard; rerun original bilinear arcs separately','3_species_filter':'full head rough guard q0^2 > floor sqrt U, old factor/valuation cascade independently checked; firstwave uses ordered Pven set differences','4_exact_recombine':'live multi-modulus cut bound on raw margins, parallel physical edges retained; joint frame intersection on exact first-owner masks','5_bound_residual':'R.card - min(valid caps), first dead from exact frame intersection or contiguous prefix certificate'},'unjustified_omissions':['Complete non-singleton-only bilinear MacroStripCertificateV2 with sub-naive evaluator','Full upstream NFF/W_SET liveness harness and fully metered all five stages including bank cost','Lean elaboration'],'note':'Graph is now live on the floor; source scan cost is not removed.'};dump('NATIVE_LAYER_AUDIT.json',native)
    good=discrepancies==0;by={x['N']:x for x in old};r=by[1000000];small=by[10000];r100=by[100000]
    cross={'schema_id':'CROSSCHECK_R48A_S33A','native_layer_omission_audit_passed':False,'track1_shards_s1_to_s4_kurama_tail9':{'s1_micro_kurama_v2_cascade_0_viol':good,'s1_N10k_nonsingleton_floor':small['strict_only_floor'],'s2_challenger_N104300_and_zone3_N100k_126_0_viol':ctrl['challenger'] and zone['R']==1601 and zone['floor']>=126 and good,'s2_v17_M112707_strict_triprime_verified':ctrl['triprime'],'s3_N1M_nonzero_singleton_cells_counted':r['arc_stats']['nonzero_singleton_cells_counted'],'s3_N1M_kurama_v2_bilinear_cap_over_R':{'num':r['strict_only_cap'],'den':r['R']},'s3_N1M_kurama_v2_bilinear_certified_floor':r['strict_only_floor'],'s3_N1M_total_internal_ops':r['metered_strict_hybrid_full_ops'],'s3_N1M_breaks_pronic_saturation_sub9671_ops':False,'s3_macro_v2_concrete_physical_evaluator_subnaive':False,'s4_post_million_N2M_5M_10M_scaling_0_viol':good},'track1_modular_fiber_peeling_and_bilinear_analysis':{'fiber_multigraph_parallel_edges_preserved_0_viol':ctrl['parallel_1_22'] and ctrl['parallel_5_47'] and good,'fiber_N10k_peelable_fraction':small['graph_full']['peelable_fraction'],'fiber_N10k_cycle_rank_beta1':small['graph_full']['beta1'],'fiber_N100k_peelable_fraction':r100['graph_full']['peelable_fraction'],'fiber_N1M_subcurv_peelable_fraction':r['graph_subcurv']['peelable_fraction'],'fiber_N1M_subcurv_cycle_rank_beta1':r['graph_subcurv']['beta1'],'kur_guard_01_385_and_pf02_30_controls_0_viol':ctrl['385'] and ctrl['PF02'],'bilinear_2d_beats_single_arc_mur_ops_N1M':False},'track1_shard_s5_firstwave_and_wsynth_generalization':{'s5_translated_C13_30_8_eq_2_and_fi_guard_01_0_viol':ctrl['phase'] and ctrl['mean_guard'],'s5_shifted_wave_4WN_pven_horizon_checked':good,'s5_coupled_pven_strictly_improves_additive_L_pven':all(x['L_coupled']>x['L_add'] for x in fi),'s5_bracket_Lpven_le_J_le_Ucoset_all_tested_0_viol':all(not x['errors'] for x in fr),'wsynth_five_shard_scaling_fit_0_viol':good and all(x['new_ops']['defined'] for x in exps),'wsynth_ops_exponent_alpha_le_one':end['defined'] and end['upper']['num']<=end['upper']['den'],'wsynth_tail9_universal_obstruction_or_closure_isolated':False,'wsynth_uniform_all_N_legendre_closed':False},'track4_skill_g8_final_g2_gate':{k:g8[k] for k in ('g8_chiral_175_245_and_A24_pole_controls_0_viol','g8_live_carrier_fixed_point_law_found','g8_structural_obstruction_proved','g8_final_verdict_code','skill_g8_full_promotion_ready')},'track4_wset_keysensitive_liveness_and_audit':{'keysensitive_dict_and_augassign_liveness_passed':False,'coding_artifacts_remaining':len(a['forbidden_hits']),'runtime_gcd_calls_on_carriers':a['runtime_gcd_calls_on_carriers'],'independent_dynamic_reconstruction_0_discrepancies':good,'cosmic_intensional_lift_1e8_to_1e24_0_viol':all(x['pass'] for x in cs)}};dump('CROSSCHECK_R48A_S33A.json',cross)
    count=2+sum(len(v) for v in cross.values() if isinstance(v,dict));dump('GUARD_RECEIPT.json',{'mission_status':'PARTIAL_ACCEPTANCE','all_acceptance_gates_passed':False,'locked_field_count':count,'all_finite_checks_passed':good,'independent_discrepancies':discrepancies,'sentinels_used':0,'scope':'Phase A rerun; original strict gates not changed to match alternative evaluator','unresolved':['strict non-singleton sub-naive full evaluator','official NFF/W_SET gate','Lean elaboration','all-scale Tail9']})
    print('FINISHED',discrepancies,'discrepancies;',count,'fields',flush=True)
if __name__=='__main__':main()
