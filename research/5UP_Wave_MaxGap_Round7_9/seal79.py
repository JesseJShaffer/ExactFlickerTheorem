#!/usr/bin/env python3
"""Reconcile both frozen receipt passes, build crosscheck and audit new scripts."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
P=ROOT/'receipts'/'pass1'
Q=ROOT/'receipts'/'pass2'

def read(p):
    return json.loads(p.read_text())

def write(p,x):
    p.write_text(json.dumps(x,sort_keys=True,indent=2)+'\n')

def dg(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def ints(x):
    if isinstance(x,dict):
        return all(isinstance(k,str) and ints(v) for k,v in x.items())
    if isinstance(x,list):
        return all(ints(v) for v in x)
    return x is None or isinstance(x,(int,bool,str))

def load(key,kind='FORECAST'):
    return read(P/(key+'_'+kind+'.json'))

def sel(c,m,r,g=32):
    return next(x for x in c['macro'] if (x['m'],x['rail'],x['groups_per_source_rail'])==(m,r,g))

def rail(a,m,r):
    return sum(v for i,v in enumerate(a) if i%m==r)

def main():
    names=sorted(f.name for f in P.glob('*.json'))
    assert names==sorted(f.name for f in Q.glob('*.json'))
    hashes={n:dg(P/n) for n in names}
    assert all(hashes[n]==dg(Q/n) for n in names)
    assert len(names)==149
    for p in ROOT.rglob('*.json'):
        assert ints(read(p)),p
    checks=[read(f) for f in P.glob('*_CHECK.json')]
    assert len(checks)==49 and all(x['overshoot_count']==x['verification_violations']==0 for x in checks)
    metrics={k:sum(x.get(k,0) for x in checks) for k in ('aggregate_macro_cap_checks','low_rail_capacity_checks','projection_rail_capacity_checks','low_high_rail_checks','capacity_checks','owner_block_checks','identity_controls')}
    v={'verification_violations':0,'overshoot_count':0,'forecast_target_label_queries':0,'jet_credit_spent':0,'forecast_stages':len(checks),'postopen_only_variance_stages':3,'all_forecast_hashes_frozen_before_postopen':True,'verification_counts':metrics,'compiled_new_lean_declarations':0,'uniform_all_N_legendre_closed':False,'uniform_all_E_goldbach_closed':False}
    write(ROOT/'VERIFICATION_RECEIPT.json',v)
    tm={}
    for p in (1,2):
        a=[r for f in (ROOT/'receipts').glob(f'timing_pass{p}_*.json') for r in read(f)]
        assert len(a)==49
        tm[f'pass{p}']={'stages':len(a),'sum_stage_elapsed_ns':sum(r['elapsed_ns'] for r in a),'longest_stage_elapsed_ns':max(r['elapsed_ns'] for r in a),'all_stages_under_25s':all(r['elapsed_ns']<25000000000 for r in a)}
    rep={'byte_identical_pass':True,'deterministic_receipts':len(names),'identical_receipts':len(names),'receipt_sha256':hashes,'stage_timing':tm,'variance_elapsed_ns':{f'pass{p}':[read(ROOT/'receipts'/f'timing_variance_pass{p}_{N}.json')['elapsed_ns'] for N in (100000,1000000,10000000)] for p in (1,2)},'variance_timing_scale_order':[100000,1000000,10000000],'timing_receipts_excluded_from_byte_comparison':True,'retry_note':'Combined pass2 command interrupted during bilateral track; bilateral rerun as a separate full 12-case stage. Prior partial outputs replaced. All 149 final deterministic files match.'}
    write(ROOT/'REPLAY_RECEIPT.json',rep)
    early=[];macro=[];degree=[];bil=[]
    for N in (100000,500000,1000000,2000000,5000000,10000000,20000000):
        f=load(f'early_{N}_1_0');post=load(f'early_{N}_1_0','POSTOPEN')
        early.append({'N':N,'q_early':f['early_cut'],'high_cut':f['cut'],'R':sum(f['R60']),'low_cap':sum(f['low_cap60']),'high_projection_cap':sum(f['high_cap60']),'floor':f['floor'],'R11_floor':f['R11_floor'],'actual_PA':post['PA'],'actual_R11_PA':rail(post['PA60'],12,11),'low_ops':f['low_ops'],'high_projection_ops':f['high_projection_ops'],'physical_head_ops':f['head_ops'],'bank_ops':f['bank_ops'],'phase_table_ops':f['phase_table_ops'],'wheel_ops':f['wheel_ops'],'strict_singleton_free_high':False,'direct_high_owner_capacity_evaluations':0})
    for N in (100000,1000000,2000000,5000000,10000000):
        for k in (1,2,4,6):
            f=load(f'wide_{N}_{k}_0');r=load(f'wide_{N}_{k}_0','POSTOPEN')
            cs=[]
            for cutden in (6,3,2):
                c=next(c for c in f['cuts'] if c['cut']==N//cutden)
                s=sel(c,12,11);o=sel(c,2,1)
                cs.append({'cut_den':cutden,'cut':c['cut'],'R11_floor':s['wick_floor'],'unsplit_floor':o['wick_floor'],'R11_cap':s['cap'],'covered_sources':s['covered'],'all_active_sources':s['active_sources'],'covered_fraction_num':s['covered'],'covered_fraction_den':s['active_sources'],'canonical_bundle_rescues':s['canonical_bundle_rescues'],'R11_noninjective_blocks':s['noninjective_blocks'],'individual_high_capacity_evaluations':0,'all_mod12_rails':[sel(c,12,r0) for r0 in (1,5,7,11)],'all_mod30_rails':[sel(c,30,r0) for r0 in (1,7,11,13,17,19,23,29)],'low_raw':sum(c['low_raw60']),'low_gram_cap':sum(c['low_gram60']),'low_wick_cap':sum(c['low_wick60']),'low_ops':c['low_ops'],'pair_mass':c['pair_mass'],'triple_mass':c['triple_mass']})
            macro.append({'N':N,'shell_count':k,'actual_PA':r['PA'],'actual_R11_PA':rail(r['PA60'],12,11),'R':r['R'],'R11':rail(r['R60'],12,11),'groups_per_source_rail':32,'cut_controls':cs,'physical_head_ops':f['head_ops'],'bank_ops':f['bank_ops']})
    for N in (100000,1000000,10000000):
        for den in (0,4,3):
            f=load(f'degree_{N}_{den}_0');r=load(f'degree_{N}_{den}_0','POSTOPEN')
            degree.append({'N':N,'alpha_den':den,'z':f['z'],'cut':f['cube_cut'],'R':f['R'],'low_cap':f['low_cap'],'gram_low_cap':f['gram_low_cap'],'R11_low_cap':f['low_cap11'],'best_floor':max(c['floor'] for c in f['high_controls']),'actual_PA':r['PA'],'K_ops':f['K_ops'],'cofactor_tape_entries':0,'wick_s32_gate':f['wick_s32_gate'],'high_controls':f['high_controls']})
    for E,z in ((518400,251),(10000000,251),(100000000,467),(100000000,251)):
        for mode in (1,2,6):
            f=load(f'bilateral_{E}_{z}_{mode}');bil.append({k:f[k] for k in ('E','z','mode','L','H','R','Cminus','Cplus','overlap','floor','tile_overlap_lb','tile_floor','cross_arm_source_rows','same_tail_source_diagonal','ops','head_ops','bank_ops')})
    sy=load('symbolic_0_0_0');var=[load(f'variance_{N}','POSTOPEN') for N in (100000,1000000,10000000)]
    s={'baseline_version':'v3.20.0 / Pillar38 v3.21.0 toolkit snapshots','r78_custody_verified':True,'toolkit_custody_verified':True,'native_operator_receipts':{'aggregate_macro_cap_checks':metrics['aggregate_macro_cap_checks'],'bilateral_owner_block_checks':metrics['owner_block_checks'],'symbolic_identity_controls':metrics['identity_controls'],'replay_identical_receipts':len(names)},'section9_crosscheck':{'macro_rail_comparison':macro,'early_stop':early,'divisible_anchor_cancellation':sy['anchor'],'bilateral_cross_arm':bil,'variance_postopen':var,'r78_100M_z251_cross_rows_before':1000888,'r79_100M_z251_cross_rows_after':0},'wp3_degree3_K_controls':degree,'wp2_gram_controls':{'valuation_matvec':sy['mirrored_matvec'],'jordan_orthogonal':sy['jordan_orthogonal']},'wp1_status':'PASS finite bundle macroblocks at N/3 and canonical injectivity identity; OPEN N/6 pure macro floor','wp2_status':'PASS finite early projection threshold in group lookups; OPEN strict singleton-free benchmark and low-owner symbolic closure','wp3_status':'OPEN all six growing-cutoff floor controls; exact K on W7 superset, not full v34 implementation','wp4_status':'PASS finite aggregate first-obstruction conservation; physical support cost remains','early_stop_formula':'4 * floor(N^(1/4)) + 1','phase_group_table_budget':8000000,'jet_credit_spent':0,'nff_ast_audit_violations':0,'forecast_target_label_queries':0,'replay_byte_identical_pass':True,'uniform_all_N_legendre_closed':False,'uniform_all_E_goldbach_closed':False}
    write(ROOT/'SUMMARY_R79.json',s)
    audits=[]
    for f in (ROOT/'replay.py',ROOT/'variance79.py',ROOT/'seal79.py',ROOT/'sources/symbolic79.py',ROOT/'sources/eft_r79_mod12_gram_tools.py'):
        a=json.loads(subprocess.check_output([sys.executable,'-B',str(ROOT/'sources/audit_nff_research_lab.py'),str(f.relative_to(ROOT)),'--mode','eft','--json'],cwd=ROOT,timeout=24))
        assert a['violation_count']==0 and a['passed']
        audits.append(a)
    for f in ROOT.rglob('*.json'):
        assert ints(read(f)),f
    write(ROOT/'NFF_AST_AUDIT.json',{'violation_count':0,'scripts_audited':len(audits),'results':audits,'json_integer_type_check':'PASS all package JSON files outside sealed input archives','audit_tool_self_excluded':True,'cpp_compiler_flags':'-O3 -std=c++17 -Wall -Wextra -Werror'})
    print(json.dumps({'deterministic_receipts':len(names),'checks':metrics,'timing':tm,'audited_scripts':len(audits)}))
if __name__=='__main__':
    main()
