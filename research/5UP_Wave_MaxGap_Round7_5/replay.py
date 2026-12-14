#!/usr/bin/env python3
"""Rebuild both independent C++ engines, freeze every forecast, then open targets.
Two complete passes are compared on every deterministic JSON receipt.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile
import time
import zipfile

BASE = Path(__file__).resolve().parent
TOOLKIT = BASE / 'inputs/Borma_Round7_5_Toolkit'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')

def load(path):
    return json.loads(path.read_text())

def check_archive(path):
    with zipfile.ZipFile(path) as z:
        files = [n for n in z.namelist() if n.endswith('/SHA256SUMS.txt')]
        assert len(files) == 1
        manifest = files[0]
        prefix = manifest.rsplit('/', 1)[0] + '/'
        entries = z.read(manifest).decode().splitlines()
        for line in entries:
            digest, name = line.split(maxsplit=1)
            assert sha(z.read(prefix + name.lstrip('*').removeprefix('./'))) == digest
        return len(entries)

def command(exe, args, out):
    result = subprocess.run([str(exe), *map(str,args)], check=True, capture_output=True, timeout=55)
    data = json.loads(result.stdout)
    put(out,data)
    return data

def schedule():
    cases = []
    for N, th in [(100000,43),(1000000,127),(2000000,127),(5000000,127),(10000000,211)]:
        cases.append((f'N{N}_primary',[N,7,th,1,0,0,0]))
    for N,th in [(100000,43),(1000000,127)]:
        for depth in (4,6,7):
            for lock in (0,1):
                cases.append((f'N{N}_W{depth}_lock{lock}_species',[N,depth,th,lock,0,0,1]))
        for mode in (1,2,3,4):
            cases.append((f'N{N}_tilt{mode}',[N,7,th,1,mode,0,0]))
        for mod in (210,30030,510510):
            cases.append((f'N{N}_group{mod}',[N,7,th,1,0,mod,0]))
    for A in (210,420,840,1680):
        cases.append((f'wave_A{A}', ['wave',A,6720]))
    for E in (518400,10000000):
        for z in (127,251):
            cases.append((f'goldbach_E{E}_z{z}', ['goldbach',E,z]))
    return cases

def pass_once(exe,post,out):
    out.mkdir(parents=True,exist_ok=True)
    hashes={}
    forecast={}
    for name,args in schedule():
        p=out/(name+'_FORECAST.json')
        forecast[name]=command(exe,args,p)
        hashes[p.name]=sha(p.read_bytes())
    # This freeze record exists before any post-open target reference is run.
    put(out/'FROZEN_FORECAST_SHA256.json',hashes)
    postopen=command(post,[],out/'POSTOPEN.json')
    assert all(sha((out/n).read_bytes())==digest for n,digest in hashes.items())
    C={x['N']:x for x in postopen['centered']}
    W={x['A']:x['PA'] for x in postopen['waves']}
    G={(x['E'],x['z']):x for x in postopen['goldbach']}
    checks={'centered_cap_checks':0,'promotion_checks':0,'wave_frame_checks':0,'goldbach_bilateral_checks':0,'forecast_target_label_queries':0,'violations':0}
    for name,d in forecast.items():
        if 'case' in d:
            c=d['case']; ref=C[c['N']]
            assert c['R']==ref['R'] and c['cap']>=ref['C'] and c['floor']<=ref['PA'] and c['floor']+c['cap']==c['R']
            assert c['target_label_queries']==0
            for q,before,loss,after in d['promotion_steps']:
                assert before==loss+after and q>2
                checks['promotion_checks']+=1
            checks['centered_cap_checks']+=1
        elif name.startswith('wave'):
            m=d['metrics']; assert m['target_label_queries']==0
            assert len(d['floors'])==len(W[m['A']])==6720
            for j,(floor,pa,R,cap) in enumerate(zip(d['floors'],W[m['A']],d['R'],d['caps'])):
                assert floor<=pa
                if j: assert R>=pa and R-cap==floor and cap>=R-pa
                else: assert floor==1
                checks['wave_frame_checks']+=1
            assert m['positive_frames']==sum(f>0 for f in d['floors'])
            assert m['certified_live_prefix']==next((j for j,f in enumerate(d['floors']) if f==0),6720)
        else:
            m=d['metrics']; ref=G[(m['E'],m['z'])]
            assert m['target_label_queries']==0 and m['V']==ref['V']
            assert m['minus_reflected_cap']>=ref['C_minus'] and m['plus_reflected_cap']>=ref['C_plus'] and m['certified_floor']<=ref['G']
            assert ref['G']+ref['C_minus']+ref['C_plus']==ref['V']+ref['C_intersection']
            checks['goldbach_bilateral_checks']+=1
    put(out/'VERIFICATION_RECEIPT.json',checks)
    return forecast,postopen,checks

def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=BASE/'receipts');a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    tk=check_archive(BASE/'inputs/Toolkit_original.zip');r6=check_archive(BASE/'inputs/Round6_original.zip');assert (tk,r6)==(18,76)
    for line in (TOOLKIT/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split(maxsplit=1);assert sha((TOOLKIT/name.lstrip('*').removeprefix('./')).read_bytes())==digest
    audit=TOOLKIT/'tools/audit_nff_research_lab.py'
    audit_results={}
    for file in (BASE/'replay.py',TOOLKIT/'tools/eft_coset_bisection_mur_tools.py',TOOLKIT/'tools/bench_r75_coset_compression.py'):
        res=subprocess.run(['python3','-B',str(audit),str(file),'--mode','eft','--json'],capture_output=True,check=True)
        raw=json.loads(res.stdout);assert raw['violation_count']==0
        audit_results[str(file.relative_to(BASE))]=raw['violation_count']
    put(a.out/'NFF_AST_AUDIT.json',audit_results)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);exe=t/'forecast';post=t/'postopen';selftest=t/'selftest'
        for source,dest in [(BASE/'sources/r75.cpp',exe),(BASE/'sources/postopen.cpp',post),(TOOLKIT/'tools/r75_cpp_accelerator_selftest.cpp',selftest)]:
            subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(dest)],check=True)
        command(selftest,[],a.out/'cpp_selftest.json')
        r=subprocess.run(['python3','-B',str(TOOLKIT/'tools/eft_coset_bisection_mur_tools.py'),'--selftest'],check=True,capture_output=True)
        put(a.out/'toolkit_selftest.json',json.loads(r.stdout))
        durations=[]
        for i,dirpath in enumerate((a.out/'pass1',t/'pass2'),1):
            start=time.monotonic_ns();data,postdata,checks=pass_once(exe,post,dirpath);durations.append(time.monotonic_ns()-start)
            print('PASS',i,'verified',checks,'elapsed_ns',durations[-1],flush=True)
        names=sorted(x.name for x in (a.out/'pass1').glob('*.json'))
        assert names==sorted(x.name for x in (t/'pass2').glob('*.json'))
        hashes={n:sha((a.out/'pass1'/n).read_bytes()) for n in names}
        assert all(hashes[n]==sha((t/'pass2'/n).read_bytes()) for n in names)
        put(a.out/'REPLAY_RECEIPT.json',{'passes':2,'byte_identical':True,'matching_json_receipts':len(names),'hashes':hashes,'source_sha256':{str(f.relative_to(BASE)):sha(f.read_bytes()) for f in (BASE/'sources/r75.cpp',BASE/'sources/postopen.cpp',BASE/'replay.py')}})
        put(a.out/'VERIFICATION_RECEIPT.json',{**checks,'toolkit_manifest_entries_verified':tk,'round6_manifest_entries_verified':r6,'nff_ast_audit_violations':sum(audit_results.values()),'compiled_forecast_and_postopen_with_werror':True})
        put(a.out/'RUN_TIMING_NONREPLAY.json',{'pass_elapsed_ns':durations,'each_pass_below_60s':all(n<60000000000 for n in durations),'excluded_from_replay_comparison':True})
        print('REPLAY',len(names),'identical JSON receipts',flush=True)

if __name__=='__main__':
    main()
