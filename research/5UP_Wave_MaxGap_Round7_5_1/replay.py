#!/usr/bin/env python3
"""Round 7.5.1 deterministic replay. Forecast all cases, freeze bytes, then open.
Run --baseline separately, then --pass-id 1 and --pass-id 2, then --compare.
Compilation and prior-round validation are separately timed.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile
import time
import zipfile
import sys
import math
from peeling import run as peel_run, StageBankGenerator

BASE = Path(__file__).resolve().parent
TOOLKIT = BASE / 'inputs/Borma_Round7_5_Toolkit'
TOOLS = TOOLKIT / 'tools'
WIDTHS = (30,120,210,840,2310)
SCALES = (10000,100000,1000000)
TARGETS = (518400,10000000)
HEADS = (127,251)
COUNT = 6720

def sha(data):
    return hashlib.sha256(data).hexdigest()

def put(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, sort_keys=True, indent=2)+'\n')

def load(path):
    return json.loads(path.read_text())

def archive_check(path):
    with zipfile.ZipFile(path) as z:
        ms = [n for n in z.namelist() if n.endswith('/SHA256SUMS.txt') and n.count('/') == 1]
        assert len(ms)==1
        manifest=ms[0]
        prefix=manifest.rsplit('/',1)[0]+'/'
        entries=z.read(manifest).decode().splitlines()
        for line in entries:
            digest,name=line.split(maxsplit=1)
            assert sha(z.read(prefix+name.lstrip('*').removeprefix('./')))==digest
        return len(entries)

def validate_toolkit():
    n=archive_check(BASE/'inputs/Toolkit_updated.zip')
    assert n==18
    for line in (TOOLKIT/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split(maxsplit=1)
        assert sha((TOOLKIT/name.lstrip('*').removeprefix('./')).read_bytes())==digest
    return n

def audit():
    targets=[BASE/'replay.py',BASE/'peeling.py',TOOLS/'eft_coset_bisection_mur_tools.py',TOOLS/'bench_r75_coset_compression.py']
    result={}
    for path in targets:
        cp=subprocess.run(['python3','-B',str(TOOLS/'audit_nff_research_lab.py'),str(path),'--mode','eft','--json'],check=True,capture_output=True)
        a=json.loads(cp.stdout)
        assert a['violation_count']==0
        result[str(path.relative_to(BASE))]=a['violation_count']
    return result

def compile_source(path, dst):
    subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(path),'-o',str(dst)],check=True)

def call(exe,args,path):
    r=subprocess.run([str(exe),*map(str,args)],check=True,capture_output=True,timeout=55)
    x=json.loads(r.stdout)
    put(path,x)
    return x

def baseline(out):
    # Exactly the sealed prior schedule; source archive is never edited.
    assert archive_check(BASE/'inputs/Round7_5_original.zip')==84
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp)
        with zipfile.ZipFile(BASE/'inputs/Round7_5_original.zip') as z:
            z.extractall(t)
        root=t/'5UP_Wave_MaxGap_Round7_5'
        code='''import replay,sys,time,json\nfrom pathlib import Path\nt=Path(sys.argv[1]);start=time.monotonic_ns(); f,p,c=replay.pass_once(t/"forecast",t/"postopen",t/"pass"); old=Path("receipts/pass1"); names=sorted(x.name for x in old.glob("*.json")); assert len(names)==42 and all((old/n).read_bytes()==(t/"pass"/n).read_bytes() for n in names); print(json.dumps({"matching_json_receipts":len(names),"checks":c,"elapsed_ns":time.monotonic_ns()-start}))'''
        compile_source(root/'sources/r75.cpp',t/'forecast')
        compile_source(root/'sources/postopen.cpp',t/'postopen')
        cp=subprocess.run(['python3','-B','-c',code,str(t)],cwd=root,check=True,capture_output=True,timeout=55)
        data=json.loads(cp.stdout)
        put(out/'BASELINE_VALIDATION.json',data)
        return data

def verify(out,F,P):
    checks={'wave_cell_checks':0,'wave_frame_checks':0,'fallback_checks':0,'square_handoff_checks':0,'symbolic_frame_checks':0,'wide_shell_checks':0,'goldbach_checks':0,'overlap_witness_checks':0,'peeling_checks':0,'violations':0,'forecast_target_label_queries':0}
    bank=StageBankGenerator(4001)
    for A in WIDTHS:
        d=F[f'wave_{A}'];p=P[f'wave_{A}'];m=d['metrics'];B=A//3
        assert d['cell_R']==p['cell_R']
        assert len(d['floors'])==len(p['frame_PA'])==3*COUNT
        assert len(d['cell_floors'])==len(p['cell_PA'])==3*COUNT+2
        for i,(r,c,f,pa) in enumerate(zip(d['cell_R'],d['cell_caps'],d['cell_floors'],p['cell_PA'])):
            assert r==c+f and f<=pa
            if i*B>=64: assert r>=pa and c>=r-pa
            checks['wave_cell_checks']+=1
        rows=d['fallback_flat_i_z_R_cap']; fall={}
        for i,z,r,c in zip(rows[::4],rows[1::4],rows[2::4],rows[3::4]):
            L=i*B;H=L+A-1
            head=[q for q in bank.primes if q<=z]
            R=sum(all(x%q!=0 for q in head) for x in range(L+1,H+1,2))
            assert R==r and r>=p['frame_PA'][i] and c>=r-p['frame_PA'][i] and c<=r
            fall[i]=r-c
            checks['fallback_checks']+=1
        for i,(f,pa) in enumerate(zip(d['floors'],p['frame_PA'])):
            base=sum(d['cell_floors'][i:i+3]);assert f==max(base,fall.get(i,0)) and f<=pa
            checks['wave_frame_checks']+=1
        for a in range(3):
            seq=d['floors'][a::3];assert d['prefix'][a]==next((j for j,f in enumerate(seq) if f==0),COUNT)
            assert d['positive'][a]==sum(f>0 for f in seq)
        sq={n*n%A for n in range(A)}
        assert m['D_sq']==max(min(1+(s+A-1-r)%A for s in d['offsets']) for r in sq)
        assert m['D_cyclic']==B and m['D_sq']<=B
        hits=0;total=0
        for N in range(A, math.isqrt(A*COUNT)+1):
            if N*N+A+m['D_sq']>A*COUNT: continue
            d0,a=min((1+(s+A-1-N*N%A)%A,a) for a,s in enumerate(d['offsets']))
            j=(N*N+d0-d['offsets'][a])//A
            assert j*A+d['offsets'][a]==N*N+d0
            if A+d0<=2*N+1:
                total+=1;hits+=d['floors'][3*j+a]>0
        assert total==m.get('square_handoffs_checked',0) and hits==m.get('square_handoffs_certified',0)
        checks['square_handoff_checks']+=total
        s=d['symbolic_flat_R_raw_credit_floor'];t=p['symbolic_flat_R_C_raw_duplicate']
        assert len(s)==len(t)==4*768
        for i in range(0,len(s),4):
            R,raw,credit,f=s[i:i+4];R0,C0,raw0,dup=t[i:i+4]
            assert R==R0 and raw==raw0 and credit<=dup and raw0==C0+dup
            assert f==max(0,R-raw+credit) and f<=R0-C0
            checks['symbolic_frame_checks']+=1
    for N in SCALES:
        d=F[f'wide_{N}']['metrics'];p=P[f'wide_{N}']
        for k in ('R','raw_divisor_hits','raw_subcurved_hits','raw_curved_hits'):assert d[k]==p[k]
        credit=d['disjoint_pair_credit']+d['cross_band_disjoint_pair_credit']
        assert credit<=p['multiplicity_exact'] and d['cap']>=p['C'] and d['floor']<=p['PA']
        assert p['max_distinct_curved_divisors']<=1 and p['curved_LPF_owned_nonsemiprime']==0
        assert p['raw_curved_hits']==p['curved_LPF_owned']+p['cross_band_destinations']
        checks['wide_shell_checks']+=1
    assert P['wide_1000000']['cross_band_witness_confirmed']==1
    for E in TARGETS:
        for z in HEADS:
            p=P[f'goldbach_{E}_{z}'];ref=p['metrics'];old=F[f'm3table_{E}_{z}'];new=F[f'm3mask_{E}_{z}']
            for d in (old,new):
                m=d['metrics'];assert m['V']==ref['V'] and m['minus_reflected_cap']>=ref['C_minus'] and m['plus_reflected_cap']>=ref['C_plus']
                assert m['certified_floor']<=ref['G'] and m['overlap_credit']<=ref['C_intersection']
                assert d['overlap_addresses']==p['overlap_addresses'] and len(d['overlap_addresses'])==m['overlap_credit']
                assert m['certified_floor']==max(0,m['V']+m['overlap_credit']-m['minus_reflected_cap']-m['plus_reflected_cap'])
                checks['goldbach_checks']+=1;checks['overlap_witness_checks']+=m['overlap_credit']
            for k in ('V','minus_reflected_cap','plus_reflected_cap','minus_periodic_only_cap','plus_periodic_only_cap','certified_floor','overlap_credit'):assert old['metrics'][k]==new['metrics'][k]
    for d in F['peeling']['centered']:
        for row in d['rows']:
            assert row['res1']<=d['R'] and row['res2']<=row['res1'] and row['pass1_peeled']+row['pass2_peeled']+row['res2']==d['R']
            checks['peeling_checks']+=1
    assert F['peeling']['target_label_queries']==0
    for name,d in F.items():
        if name!='peeling':assert d['metrics']['target_label_queries']==0
    put(out/'VERIFICATION_RECEIPT.json',checks)
    return checks

def run_pass(out, pass_id):
    out.mkdir(parents=True,exist_ok=True)
    validate_toolkit();assert archive_check(BASE/'inputs/Round7_5_original.zip')==84
    audit_results=audit();put(out/'NFF_AST_AUDIT.json',audit_results)
    with tempfile.TemporaryDirectory() as tmp:
        t=Path(tmp);exe=t/'forecast';ref=t/'postopen'
        compile_source(BASE/'sources/r751.cpp',exe);compile_source(BASE/'sources/postopen751.cpp',ref)
        start=time.monotonic_ns()
        F={};P={};timings={}
        for A in WIDTHS:
            name=f'wave_{A}';s=time.monotonic_ns();F[name]=call(exe,['stagger',A,COUNT],out/(name+'_FORECAST.json'));timings[name]=time.monotonic_ns()-s
        for N in SCALES:
            name=f'wide_{N}';s=time.monotonic_ns();F[name]=call(exe,['wide',N],out/(name+'_FORECAST.json'));timings[name]=time.monotonic_ns()-s
        for E in TARGETS:
            for z in HEADS:
                for kind,mode in (('m3table','m3'),('m3mask','m3mask')):
                    name=f'{kind}_{E}_{z}';s=time.monotonic_ns();F[name]=call(exe,[mode,E,z],out/(name+'_FORECAST.json'));timings[name]=time.monotonic_ns()-s
        F['peeling']=peel_run();put(out/'peeling_FORECAST.json',F['peeling'])
        hashes={p.name:sha(p.read_bytes()) for p in sorted(out.glob('*_FORECAST.json'))}
        put(out/'FROZEN_FORECAST_SHA256.json',hashes)
        for A in WIDTHS:
            name=f'wave_{A}';P[name]=call(ref,['wave',A],out/(name+'_POSTOPEN.json'))
        for N in SCALES:
            name=f'wide_{N}';P[name]=call(ref,['wide',N],out/(name+'_POSTOPEN.json'))
        for E in TARGETS:
            for z in HEADS:
                name=f'goldbach_{E}_{z}';P[name]=call(ref,['goldbach',E,z],out/(name+'_POSTOPEN.json'))
        assert all(sha((out/n).read_bytes())==h for n,h in hashes.items())
        checks=verify(out,F,P)
        elapsed=time.monotonic_ns()-start
        timing={'pass_id':pass_id,'elapsed_ns':elapsed,'each_case_forecast_ns':timings,'elapsed_under_60s':elapsed<60000000000,'compilation_and_audit_excluded':True}
        put(out.parent/f'PASS{pass_id}_TIMING_NONREPLAY.json',timing)
        print(json.dumps({'checks':checks,'elapsed_ns':elapsed},sort_keys=True),flush=True)
        return checks

def compare(out):
    a=out/'pass1';b=out/'pass2';names=sorted(p.name for p in a.glob('*.json'))
    assert names==sorted(p.name for p in b.glob('*.json'))
    hashes={n:sha((a/n).read_bytes()) for n in names}
    assert all(sha((b/n).read_bytes())==h for n,h in hashes.items())
    x={'byte_identical':True,'passes':2,'matching_json_receipts':len(names),'hashes':hashes,'source_hashes':{str(p.relative_to(BASE)):sha(p.read_bytes()) for p in sorted([*BASE.glob('*.py'),* (BASE/'sources').glob('*')])}}
    put(out/'REPLAY_RECEIPT.json',x);print(json.dumps({'matched':len(names)},sort_keys=True))

def staged(out, pass_id, stage, bindir):
    """Same frozen schedule, in bounded external invocations. No case selection from labels."""
    dest=out/f'pass{pass_id}';dest.mkdir(parents=True,exist_ok=True)
    exe=bindir/'forecast';ref=bindir/'postopen'
    if stage=='build':
        validate_toolkit();assert archive_check(BASE/'inputs/Round7_5_original.zip')==84
        bindir.mkdir(parents=True,exist_ok=True)
        compile_source(BASE/'sources/r751.cpp',exe);compile_source(BASE/'sources/postopen751.cpp',ref)
        return
    timing_path=out/f'PASS{pass_id}_TIMING_NONREPLAY.json'
    timing=load(timing_path) if timing_path.exists() else {'pass_id':pass_id,'stages_ns':{},'compilation_and_audit_excluded':True}
    start=time.monotonic_ns()
    if stage=='start':
        put(dest/'NFF_AST_AUDIT.json',audit());return
    if stage.startswith('wave'):
        A=int(stage[4:]);assert A in WIDTHS
        name=f'wave_{A}';call(exe,['stagger',A,COUNT],dest/(name+'_FORECAST.json'))
    elif stage=='wide':
        for N in SCALES:
            name=f'wide_{N}';call(exe,['wide',N],dest/(name+'_FORECAST.json'))
    elif stage=='goldbach':
        for E in TARGETS:
            for z in HEADS:
                for kind,mode in (('m3table','m3'),('m3mask','m3mask')):
                    name=f'{kind}_{E}_{z}';call(exe,[mode,E,z],dest/(name+'_FORECAST.json'))
        put(dest/'peeling_FORECAST.json',peel_run())
    elif stage=='freeze':
        names=[f'wave_{A}' for A in WIDTHS]+[f'wide_{N}' for N in SCALES]+[f'{kind}_{E}_{z}' for E in TARGETS for z in HEADS for kind in ('m3table','m3mask')]+['peeling']
        hashes={n+'_FORECAST.json':sha((dest/(n+'_FORECAST.json')).read_bytes()) for n in names}
        assert len(hashes)==17
        put(dest/'FROZEN_FORECAST_SHA256.json',hashes)
    elif stage.startswith('postwave'):
        assert (dest/'FROZEN_FORECAST_SHA256.json').exists()
        A=int(stage[8:]);assert A in WIDTHS
        name=f'wave_{A}';call(ref,['wave',A],dest/(name+'_POSTOPEN.json'))
    elif stage=='postother':
        assert (dest/'FROZEN_FORECAST_SHA256.json').exists()
        for N in SCALES:
            name=f'wide_{N}';call(ref,['wide',N],dest/(name+'_POSTOPEN.json'))
        for E in TARGETS:
            for z in HEADS:
                name=f'goldbach_{E}_{z}';call(ref,['goldbach',E,z],dest/(name+'_POSTOPEN.json'))
    elif stage=='verify':
        hashes=load(dest/'FROZEN_FORECAST_SHA256.json');assert all(sha((dest/n).read_bytes())==h for n,h in hashes.items())
        F={p.name.removesuffix('_FORECAST.json'):load(p) for p in dest.glob('*_FORECAST.json')}
        P={p.name.removesuffix('_POSTOPEN.json'):load(p) for p in dest.glob('*_POSTOPEN.json')}
        assert len(F)==17 and len(P)==12
        print(json.dumps(verify(dest,F,P),sort_keys=True),flush=True)
    else:raise ValueError(stage)
    elapsed=time.monotonic_ns()-start
    timing['stages_ns'][stage]=elapsed
    timing['elapsed_ns']=sum(timing['stages_ns'].values())
    timing['elapsed_under_60s']=timing['elapsed_ns']<60000000000
    put(timing_path,timing)
    print(stage,elapsed,'total',timing['elapsed_ns'],flush=True)


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,default=BASE/'receipts');p.add_argument('--baseline',action='store_true');p.add_argument('--pass-id',type=int,choices=(1,2));p.add_argument('--compare',action='store_true');p.add_argument('--stage');p.add_argument('--bindir',type=Path,default=Path('/tmp/borma_r751_bin'));a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    if a.baseline:print(json.dumps(baseline(a.out),sort_keys=True))
    elif a.pass_id and a.stage:staged(a.out,a.pass_id,a.stage,a.bindir)
    elif a.pass_id:run_pass(a.out/f'pass{a.pass_id}',a.pass_id)
    elif a.compare:compare(a.out)
    else:p.error('choose --baseline, --pass-id or --compare')

if __name__=='__main__':main()
