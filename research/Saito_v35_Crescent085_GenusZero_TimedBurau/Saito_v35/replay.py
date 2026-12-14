"""Full deterministic replay. Forecast and post-open output retained separately in each C++ receipt.
Usage: python3 -B replay.py output_directory
"""
from pathlib import Path
import sys,subprocess,json,hashlib,tempfile,zipfile,time,os
from concurrent.futures import ThreadPoolExecutor
from exact_io import dump
ROOT=Path(__file__).resolve().parent
Avals=(30,60,120,210,420,840,1680,3360)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def reject(x):raise ValueError('noninteger JSON number: '+x)
def load(p):return json.loads(p.read_text(),parse_float=reject,parse_constant=reject)
def merge(ints):
    out=[]
    for l,h in sorted(ints):
        if l>h:continue
        if out and l<=out[-1][1]+1:out[-1][1]=max(out[-1][1],h)
        else:out.append([l,h])
    return out

def main(out):
    start=time.monotonic_ns();out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='s35-') as t:
        t=Path(t)
        with zipfile.ZipFile(ROOT/'INPUT_TOOLKIT.zip') as z:
            for f in z.infolist():assert not f.filename.startswith('/') and '..' not in Path(f.filename).parts
            z.extractall(t)
        kit=t/'Saito_v35_Toolkit';lines=(kit/'SHA256SUMS.txt').read_text().splitlines()
        for line in lines:
            h,p=line.split(maxsplit=1);assert sha(kit/p)==h
        original=subprocess.check_output([sys.executable,'-B',str(kit/'tools/eft_s35_crescent_bernstein_kq_tools.py')]);assert original==(kit/'s35_toolkit_selftest_receipt.json').read_bytes()
        (out/'TOOLKIT_SELFTEST.json').write_bytes(original)
        for name in ('quotient','high_macro','wave','wave_blocks'):
            subprocess.run(['g++','-O3','-std=c++17',str(ROOT/(name+'.cpp')),'-o',str(t/name)],check=True)
        jobs=[]
        for N in (10000,100000,500000,1000000):jobs.append((f'QUOTIENT_{N}.json',[str(t/'quotient'),str(N)]))
        for N in (10000,100000,1000000):jobs.append((f'HIGH_MACRO_{N}.json',[str(t/'high_macro'),str(N)]))
        for A in Avals:
            jobs.append((f'FRAME_BAND_{A}.json',[str(t/'wave'),str(A),'0']))
            jobs.append((f'DYADIC_BLOCK_{A}.json',[str(t/'wave_blocks'),str(A),'0','0']))
        jobs.append(('DYADIC_BLOCK_30_SHIFT4.json',[str(t/'wave_blocks'),'30','0','4']))
        for name,file,args in [('COMPLETED_XI_JETS','xi_directed.py',['96']),('XI_ALTERNATE_QUADRATURE','xi_directed.py',['80']),('ABEL_PATCH_GRID','patches.py',[]),('GAUSSIAN_TIMING_CLOCKS','gaussian.py',[]),('FOLDED_NEGATIVE_CONTROLS','v34_moments.py',[]),('WEIL_KERNEL_TRANSFER','weil_kernel.py',[])]:jobs.append((name+'.json',[sys.executable,'-B',str(ROOT/file),*args]))
        def execute(job):
            name,cmd=job;p=out/name
            with p.open('wb') as f:subprocess.run(cmd,check=True,stdout=f,cwd=ROOT)
            load(p);return name
        # Bounded parallel workers; no shared mutable output. Compilation serial.
        with ThreadPoolExecutor(max_workers=3) as pool:
            for name in pool.map(execute,jobs):print('PASS',name,flush=True)
    x,y=load(out/'COMPLETED_XI_JETS.json'),load(out/'XI_ALTERNATE_QUADRATURE.json');jetchecks=0
    for a,b in zip(x['rows'],y['rows']):
        assert a['D']==b['D'] and a['H_sign_counts']=={'1':325}
        for k in ('coeff_w0','coeff_w1','M_1_to_25','H_0_to_24'):
            pairs=zip(a[k],b[k]) if k!='H_0_to_24' else ((u,v) for i,j in zip(a[k],b[k]) for u,v in zip(i,j))
            for u,v in pairs:assert max(u[0],v[0])<=min(u[1],v[1]);jetchecks+=1
    waves=[]
    for A in Avals:
        base=load(out/f'DYADIC_BLOCK_{A}.json');parts=[base]
        if A==30:parts.append(load(out/'DYADIC_BLOCK_30_SHIFT4.json'))
        ci=merge([((l+A-1)//A,h//A) for p in parts for l,h in p['strict_start_cover_intervals']]);L=ci[0][1]+1 if ci and ci[0][0]==1 else 1
        frame=load(out/f'FRAME_BAND_{A}.json');waves.append({'A':A,'delta':0,'strict_frame_band_L':frame['L'],'strict_dyadic_aligned_L':L,'strict_dyadic_L_gt_A':L>A,'handoff_2A':A*(L-1)>=(2*A-1)**2+1,'aligned_intervals':ci,'strict_sliding_L_single_partition':base['L_sliding_min_two_head_slots'],'source_interval_rows':sum(p['source_interval_rows'] for p in parts),'independent_stage_checks':sum(p['independent_stage_checks'] for p in parts),'energy_pass_tiles':sum(p['energy_pass_tiles'] for p in parts),'energy_independent_gain_proved':False})
    assert all(w['strict_dyadic_L_gt_A'] and w['handoff_2A'] for w in waves)
    rows=[];h1=[]
    for N in (10000,100000,500000,1000000):
        q=load(out/f'QUOTIENT_{N}.json');r=q['reference'][-1];h1.append({'N':N,**r['h1_postopen']})
        if N==500000:continue
        m=load(out/f'HIGH_MACRO_{N}.json')
        for a,b in zip(q['forecasts'],q['reference']):
            assert a['high_mod12_exact']==m['high_cap'] and a['high_rail_debits']==m['rail_debits'] and a['prime_floor']<=b['prime_count']
            rows.append({'N':N,'z':a['z'],'floor':a['prime_floor'],'actual_prime_count':b['prime_count'],'rough_calls':a['rough_calls'],'internal_quotient_visits':a['internal_quotient_visits'],'grouped_interval_evals':a['grouped_interval_evals'],'high_macro_plateaus':m['rank_plateaus'],'high_macro_source_rows':m['high_sources'],'additional_cofactor_bank_visits':m['extra_bank_address_visits']})
    p=load(out/'ABEL_PATCH_GRID.json');g=load(out/'GAUSSIAN_TIMING_CLOCKS.json');f=load(out/'FOLDED_NEGATIVE_CONTROLS.json');w=load(out/'WEIL_KERNEL_TRANSFER.json')
    cross={'schema_id':'CROSSCHECK_S35_R50','schema_status':'Saito-authored provisional; peer field lock not supplied','acceptance':'PARTIAL_ACCEPTANCE','WP1':{'actual_completed_functions':len(x['rows']),'coefficient_max_degree':25,'bernstein_max_degree':24,'positive_bernstein_cells':sum(r['H_sign_counts'].get('1',0) for r in x['rows']),'independent_quadrature_intersections':jetchecks,'zero_table_queries':0,'weil_kernel_transform_checks':w['exact_transform_checks'],'all_degree_positivity_proved':False,'compact_basis_transfer_compiled':False,'primeex_moment_transfer_compiled':False,'patch_cells':p['count'],'old_positive':p['old_positive'],'new_positive':p['new_positive'],'patch_radius_improvements':p['improvements'],'patch_radius_regressions':p['regressions'],'max_radius_gain':p['max_improvement_factor'],'shear_alone_physical_enlargement_proved':False,'cosmic_finite_grid_negative_count':f['cases'][-1]['negative_count'],'cosmic_isolating_polynomial_degree':f['cases'][-1]['isolating_polynomial_witness']['degree']},'WP2':{'rows':rows,'h1_diagnostic':h1,'target_label_queries_in_forecasts':0,'target_destination_bitmap_in_forecasts':False,'v34_interval_eval_baseline_N100k':3888400,'strict_end_to_end_20x_proved':False,'uniform_all_N_closed':False},'WP3':{'waves':waves,'strict_aligned_2A_handoffs':sum(w['handoff_2A'] for w in waves),'frame_band_passes':sum(w['strict_frame_band_L']>w['A'] for w in waves),'search_budget_multiple':4,'energy_independent_gain_proved':False,'uniform_all_A_proved':False},'WP4':{'blueprints':4,'native_gaussian_clocks':len(g['clocks']),'gaussian_checks':g['checks'],'lean_compiled':False,'olean_size_verified':False},'audit':{'toolkit_sha256_verified':len(lines),'json_floats':0,'explicit_carrier_gcd_calls':0,'library_fraction_normalization_used':True,'full_native_five_step_liveness_certified':False,'zero_target_queries_scope':'forecast routines only; post-open reference sieves deliberately enumerate destinations','peer_parity_verified':False}}
    with (out/'CROSSCHECK_S35_R50.json').open('w') as f:dump(cross,f)
    for p in out.glob('*.json'):load(p)
    print('REPLAY_NS',time.monotonic_ns()-start,'JSON_FILES',len(list(out.glob('*.json'))),flush=True)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
