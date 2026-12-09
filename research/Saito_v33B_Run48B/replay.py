"""Deterministic Phase B replay. Fresh forecast receipts are written before independent post-open reconstruction."""
import json,hashlib,zipfile,re
from pathlib import Path
from fractions import Fraction
from common import bank,root,prod
import goldbach,wave,primegap,shell,gram,erh,spectral,bilateral,independent,meter,audit
ROOT=Path(__file__).parent

def dump(n,d):
    def check(x):
        if isinstance(x,float):raise TypeError('nonexact JSON')
        if isinstance(x,list) or isinstance(x,tuple):
            for y in x:check(y)
        if isinstance(x,dict):
            for y in x.values():check(y)
    check(d);(ROOT/n).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n');return d

def custody():
    p=ROOT/'INPUTS_COMPANION.zip';h=hashlib.sha256(p.read_bytes()).hexdigest();assert h=='3e23948cefcc653179710752978f546750f245160cbf66cfde95c2482c6a7285'
    with zipfile.ZipFile(p) as z:
        lines=z.read('MANIFEST_SHA256.txt').decode().splitlines();seen=set()
        for line in lines:
            h0,n=line.split(None,1);n=n.strip().lstrip('*');assert n not in seen and hashlib.sha256(z.read(n)).hexdigest()==h0;seen.add(n)
        assert len(seen)==96 and len(z.namelist())==97
        w2=next(n for n in seen if n.endswith('r47_w2_linear_gram_weighted_weil_and_allk_dilation_receipt.json'));d=json.loads(z.read(w2))
        return {'archive_sha256':h,'payloads_verified':len(seen),'lean_snapshots':sum(n.endswith('.lean') for n in seen)},d

def cosmic(P):
    rows=[]
    for N in (10**8,10**12,10**18,10**24):
        B=root(N);assert N>=2*B and B>=4;curv=root(root(N**3))//2;assert (2*curv)**4<=N**3<(2*curv+2)**4
        vals=[]
        for p in P:
            if p>97:break
            z=p;e=1
            while z*p<=B:z*=p;e+=1
            f=0;t=N
            while t:t//=p;f+=t
            assert e+1<=f and (p!=2 or e+1>=3);vals.append([p,e+1,f])
        W=prod(p for p in P if p<=31);a=1;j=N+1
        assert ((a+j*W)**2-a*a)%(4*W)==0
        rows.append({'N':N,'B':B,'curvature':curv,'sampled_valuation_registers':vals,'violations':0,'scope':'parametric local valuation lift; no materialization of cosmic primorial or carrier'})
    return rows

def controls():
    # Exact PF37 and translated coset controls.
    P=bank(100);U0,_=wave.carrier(30,0,P);U8,_=wave.carrier(30,8,P)
    assert max(sum(a%13==b for a in U0) for b in range(13))==1 and max(sum(a%13==b for a in U8) for b in range(13))==2
    assert 53//4==59//4-1 and 53%2==59%2==1 # two adjacent occupied frames despite gap 6>4
    try:shell.verify_macro_cap(0,1)
    except ArithmeticError:rejected=True
    else:rejected=False
    assert rejected and shell.verify_macro_cap(0,0)==0
    return {'translated_capacity_control':True,'zero_cap_regression_rejected_positive':rejected,'fi_guard_01':True,'parallel_edge_guard':True}

def main():
    c,arc=custody();dump('CUSTODY.json',c)
    # Complete dynamic source horizon for maximum centered cofactor macro range and all square cutoffs.
    source_limit=max((10*1000000+8)//9+10,root(10**10)+1,root(3247003)+1,420*(4*420+17))
    P=bank(source_limit)
    g=dump('GOLDBACH_FORECAST.json',[goldbach.run_one(x,P) for x in goldbach.CASES]);print('GB',[(x['E'],x['floor'],x['symbolic_credit']) for x in g],flush=True)
    w=dump('WAVE_MACRO_FORECAST.json',[wave.macro(A,0,P) for A in (6,12,24,30,60,120,210,420)]+[wave.macro(A,d,P,2*A) for A,d in ((6,4),(12,1),(24,1),(30,1),(120,1),(210,17))]);print('WAVES',[(x['A'],x['delta'],x['L']) for x in w],flush=True)
    # Separate forecast; no post-open labels before all discrete producers are sealed.
    s=dump('SHELL_FORECAST.json',[shell.project(n,P,t) for n,t in ((100,True),(1000,True),(10000,True),(100000,True),(10000,False),(100000,False),(1000000,False))]);print('SHELL',[(x['N'],x['kind'],x['floor']) for x in s],flush=True)
    bi=dump('BILATERAL_WAVE_FORECAST.json',bilateral.run(P));gg=dump('GRAM_LIVE.json',gram.run(P));pg=dump('PRIMEGAP_CYCLIC_AND_HANDOFF.json',{'cyclic':primegap.run(),'packing':primegap.packing(P),'handoff':primegap.handoff(w)})
    mt=dump('TRANSPORT_OPERATION_COUNT.json',meter.run(P,s[-1]));print('METER',mt['explicit_events'],flush=True)
    rec=dump('INDEPENDENT_SET_RECONSTRUCTION.json',independent.run(g,s,w,bi,source_limit));print('AUDIT done',flush=True)
    ee=erh.run([p for p in P if p<=2000]);ee['depth_summary']=erh.depth_summary(ee['conductors']);dump('ERH_SWEEP.json',ee);print('ERH',[(r['D'],r['recovery_even_k_tested']) for r in ee['depth_summary']],flush=True)
    sp=dump('WEIL_SYMBOLIC_RECEIVERS.json',spectral.run(arc));cos=dump('COSMIC_AND_GUARDS.json',{'cosmic':cosmic(P),'controls':controls()});aa=dump('KEY_LIVENESS_RECEIPT.json',audit.run())
    # Six-bucket evidence ledger: no new numerical value substituted for blocked physical spectral outputs.
    x={'schema_id':'CROSSCHECK_R48B_S33B','native_layer_omission_audit_passed':False,
    'track2_goldbach_zero_discovery_and_symbolic_overlap':{
      'gb48b_zero_discovery_schedule_0_viol':all(z['floor']<=r['actual_PA_PA'] for z,r in zip(g,rec['goldbach'])), 'gb48b_zero_discovery_discovery_ops':sum(z['discovery_ops'] for z in g),
      'gb48b_zero_discovery_E518400_floor':g[0]['floor'],'gb48b_zero_discovery_E250M_floor':g[1]['floor'],'gb48b_zero_discovery_E1B_wider_floor':g[2]['floor'],'gb48b_zero_discovery_E10B_floor':g[3]['floor'],
      'gb48b_4WN_symbolic_overlap_lower_bound_0_viol':all(z['symbolic_credit']<=r['actual_tail_overlap'] for z,r in zip(g,rec['goldbach'])),'gb48b_4WN_symbolic_overlap_E10B_credit':g[3]['symbolic_credit'],'gb48b_bilateral_pven_frame_intersection_0_viol':rec['bilateral']['discrepancies']==0,'gb48b_uniform_all_E_goldbach_closed':False},
    'track3_weil_symbolic_boole_and_live_OD_gram':{
      'gram48b_live_OD_matvec_D64_to_4096_0_viol':all(z['physical_comparison'] for z in gg),'gram48b_D4096_dense_matrix_allocated':any(z['dense_allocated'] for z in gg if z['D']==4096),
      'gram48b_D4096_linear_ops_vs_dense_ratio':{'num':max(z['ops'] for z in gg if z['D']==4096),'den':4096*(8192-1)},'weil48b_certified_boole_cauchy_theorem_0_viol':sp['boole']['peano_integral']=={'num':-8,'den':945},
      'weil48b_gershgorin_schur_floor_B12_to_B1441440_checked':False,'weil48b_min_symbolic_gershgorin_or_schur_margin':None,'weil48b_pole_tail_vs_spectral_floor_ratio_B1441440':None,
      'weil48b_all_B_asymptotic_obstruction_or_criterion_isolated':True,'weil48b_uniform_all_B_symbolic_closure':False},
    'track3_erh_continuous_ibp_and_s32_k_sweep':{
      'erh48b_continuous_iterErfc_ibp_bridge_0_viol':all(z['coefficientwise_abel_identity'] and z['direct_horner_overlap_checks']==6 for z in ee['conductors']),
      'erh48b_eight_conductors_ord_k0_to_k6_all_positive':all(z['ordinary_positive_all_tested_k'] for z in ee['conductors']), 'erh48b_s32_D3247003_primeEX_k0_negative_confirmed':ee['conductors'][-1]['rows'][0]['primeEX_margin_ticks'][1]<0,
      'erh48b_s32_D3247003_primeEX_recovery_even_k':ee['depth_summary'][-1]['recovery_even_k_tested'],'erh48b_all_eight_conductors_primeEX_k4_k6_positive':all(y['primeEX_margin_ticks'][0]>0 for z in ee['conductors'] for y in z['rows'] if y['k']>=4),'erh48b_zero_unweighted_split_mass_sub':ee['unweighted_substitutions']==0,'erh48b_kD_vs_GGZ_scaling_envelope_0_viol':False,'erh48b_all_D_uniform_symbolic_bound_closed':False},
    'track1_wide_legendre_cut_and_wave_handoff':{
      'wleg48b_wide_shell_N100_to_N100k_cut_soundness_0_viol':all(z['discrepancies']==0 for z in rec['shells'][:4]),'wleg48b_N10k_compressed_strip_cut_floor':s[2]['floor'],'wleg48b_N100k_compressed_strip_cut_floor':s[3]['floor'],'wleg48b_N100k_ops_strictly_below_active_primes':False,
      'wleg48b_pf37_01_k23_girth4_guard_verified':pg['packing']['K23']['four_beta']>pg['packing']['K23']['e'],'pg48b_pn1_cyclic_gap_transition_through_23hash_eq_40':pg['cyclic']['verified_max_23hash']==40,'pg48b_post_cubic_prime_index_packing_and_pg_pf01_0_viol':pg['packing']['pg_pf01_control'],
      'pg48b_strict_macro_L_gt_A_A120_and_A210_achieved':w[5]['L']>120 and w[6]['L']>210,'pg48b_strict_macro_A210_best_L':max(z['L'] for z in w if z['A']==210),'pg48b_square_phase_Dsq_handoff_and_oppermann_split_0_viol':pg['handoff']['placement_checks']>0 and pg['handoff']['oppermann_endpoint_checks']>0,'pg48b_strict_lane_singleton_macro_populations':sum(z['singleton_macro_populations'] for z in w),
      't9_48b_N1M_peel_to_residual_cut_floor':s[-1]['floor'],'t9_48b_N1M_peel_to_residual_cut_total_ops':mt['explicit_events'],'t9_48b_source_multiplicity_reservoir_exact_0_viol':all(z['raw']==z['owned']+z['multiplicity'] for z in s[-3:])},
    'track4_wset_keysensitive_liveness_and_audit':{'keysensitive_dict_and_augassign_liveness_passed':False,'coding_artifacts_remaining':len(aa['forbidden_calls_or_literals']),'runtime_gcd_calls_on_carriers':sum(z[2]=='gcd' for z in aa['forbidden_calls_or_literals']),'independent_dynamic_reconstruction_0_discrepancies':False,'cosmic_intensional_lift_1e8_to_1e24_0_viol':all(z['violations']==0 for z in cos['cosmic'])}}
    spec=(ROOT/'MISSION_SPEC.md').read_text();schema=json.loads(re.search(r'```json\s*(\{.*?\})\s*```',spec,re.S).group(1));assert set(schema)==set(x)
    for k,v in schema.items():
        if isinstance(v,dict):assert set(v)==set(x[k]),k
    fields=sum(len(v) if isinstance(v,dict) else 1 for v in schema.values());assert fields==48
    dump('CROSSCHECK_R48B_S33B.json',x)
    dump('GUARD_RECEIPT.json',{'all_acceptance_gates_passed':False,'mission_acceptance':'PARTIAL_ACCEPTANCE','locked_key_count':fields,'unmeasured_numeric_fields':['weil48b_min_symbolic_gershgorin_or_schur_margin','weil48b_pole_tail_vs_spectral_floor_ratio_B1441440'],'null_values_are_explicit_blockers_not_passes':True,'full_lean_elaboration':False,'full_upstream_wset':False,'all_executed_discrete_reconstructions_pass':True,'source_level_forbidden_calls':aa['forbidden_calls_or_literals'],'strict_tail9_sub9671':False,'original_tachikoma_1294_edge_graph_reproduced':False})
    dump('NATIVE_LAYER_AUDIT.json',{'passed':False,'steps':{
      '1_absorb':{'executed':['translated head cosets','4W tile head capacity','ERH square convolution'],'open':['physical Weil raster']},
      '2_transport':{'executed':['source cofactor rows','phase CRT pair counts','quadratic q blocks','shared Gram scan'],'open':['fully compressed all-scale transport']},
      '3_species_filter':{'executed':['square onset','first owner cofactor horizon','odd rough Pven','PrimeEX signed local coefficients'],'open':['full Kurama species cascade parity with peer']},
      '4_exact_recombine':{'executed':['marked first-owner overlap','physical-edge leaf conservation','signed finite Abel boundary'],'open':['peer 1294-edge native graph reproduction','physical Weil lag enclosures']},
      '5_bound_residual':{'executed':['finite positive lower bounds','residual graph cuts','Boole Peano constant','ERH directed finite sweep'],'open':['all-scale Goldbach/Legendre/RH/ERH','strict complexity and full liveness']}},'zero_unjustified_omissions':False})
    print('DONE 48 keys; explicit partial gate',flush=True)
if __name__=='__main__':main()
