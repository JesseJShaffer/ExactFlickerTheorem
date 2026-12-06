"""Reproduce the v16 artifact sweep from its pinned ZIP and signed-off certificate inputs."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
NAME = 'Saito_v16_PrimorialSelbergPillars_WickChains_FibonacciGears_Research'
PIN = '9af4b09e1ec88792755aec177238c522afa2dc16af4b8aceb66e71fe54ad0083'
SPEC = 'ce4ec7999afd17a0428c1aab66236d1cd4021dbc37e3f41961d34ae13093eb25'
BUNDLE = 'c91575490b09443d150d661f34c791d8fee96b9eeac790de2d21a168ecae2e94'
ENV = {**os.environ, 'PYTHONHASHSEED':'0','PYTHONOPTIMIZE':'0','PYTHONDONTWRITEBYTECODE':'1',
       'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','MKL_NUM_THREADS':'1'}
def ensure(ok, reason):
    if not ok:raise ValueError(reason)
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def records(data):
    out={}
    for line in data.splitlines():
        h,n=line.split(None,1)
        ensure(re.fullmatch('[a-f0-9]{64}',h) and n not in out,f'invalid or duplicate manifest record {n}')
        pn=PurePosixPath(n)
        ensure(not pn.is_absolute() and not set(pn.parts)&{'.','..'} and str(pn)==n and '\\' not in n,n)
        out[n]=h
    return out
def check_manifest(root):
    m=root/'SHA256SUMS.txt'
    expected=records(m.read_text())
    files=list(root.rglob('*'));ensure(not any(p.is_symlink()for p in files),'unexpected symlink')
    actual={p.relative_to(root).as_posix():digest(p)for p in files if p.is_file() and p!=m}
    ensure(expected==actual,f'incomplete manifest or a modified payload in {root.name}')
    return len(expected)
def intake(zip_path,stage):
    ensure(digest(zip_path)==PIN,'v16 ZIP digest mismatch')
    with ZipFile(zip_path)as z:
        items=z.infolist();pref=NAME+'/'
        ensure(len(items)==len(set(z.namelist()))==361 and z.testzip() is None,'v16 membership or CRC failure')
        for f in items:
            ensure(f.filename.startswith(pref) and '..' not in PurePosixPath(f.filename).parts,f.filename)
            dest=stage/f.filename;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(z.read(f))
    root=stage/NAME
    ensure(check_manifest(root)==360,'v16 manifest length')
    mission=root/'mission'
    ensure(digest(next(mission.glob('*.md')))==SPEC,'mission pin')
    bundle=next(mission.glob('*.zip'));ensure(digest(bundle)==BUNDLE,'companion pin')
    with ZipFile(bundle) as z:
        members=records(z.read('COMPANION_MANIFEST.txt').decode())
        ensure(len(members)==40 and len(z.namelist())==41 and set(z.namelist())==set(members)|{'COMPANION_MANIFEST.txt'},'companion membership')
        ensure(all(hashlib.sha256(z.read(n)).hexdigest()==h for n,h in members.items()),'companion hashes')
    forecast=records((root/'FORECAST_COMMITMENTS.txt').read_text());ensure(len(forecast)==8,'seal count')
    for n,h in forecast.items():
        p=root/n;ensure(digest(p)==h and json.loads(p.read_bytes()).get('target_label_queries')==0,'forecast seal or query count')
    banned=('sorry','admit','omega','lia','decide','native_decide','bv_decide','axiom','maxRecDepth','maxHeartbeats','Real','Complex','ℝ','ℂ')
    scan={}
    for p in sorted(root.rglob('*.lean')):
        s=p.read_text();ls=s.splitlines();imports=[l.split()[1:] for l in ls if l.startswith('import ')]
        hits=[k for k in banned if k.casefold() in s.casefold()]
        ensure(not hits and 0<len(ls)<150 and imports and all(len(l)==1 and l[0].startswith('Mathlib.')for l in imports),str(p))
        scan[p.name]=dict(lines=len(ls),theorems=len(re.findall('^theorem\\s',s,re.M)),forbidden_hits=hits)
    ensure(len(scan)==4 and sum(x['theorems']for x in scan.values())==22,'blueprint surface counts')
    return root,dict(original_sha256=PIN,original_manifest_members=360,companion_members=40,committed_zero_query_receipts=8,
                     static_lean_sources=scan,lean_compilation='not performed')
def call(stage,args):
    cmd=[sys.executable,'-B',*map(str,args)]
    p=subprocess.run(cmd,cwd=stage,env=ENV,text=True,capture_output=True)
    ensure(p.returncode==0,' '.join(cmd)+'\n'+p.stdout+p.stderr)
    return p.stdout
def run(a):
    ensure(not sys.flags.optimize,'Run without Python -O')
    ensure(a.workers>0,'workers must be positive')
    zpath=a.original_zip.resolve()
    if not a.skip_audit_manifest:
        count=check_manifest(HERE);print(f'Audit manifest verified ({count} payloads).',flush=True)
    with tempfile.TemporaryDirectory(prefix='saito_v16_limit_audit_') as tmp:
        stage=Path(tmp);root,intake_results=intake(zpath,stage);outdir=stage/'regenerated';outdir.mkdir()
        # Commands that consume the ZIP directly use the same original bytes.
        spec=[
            ('physical/boundaries.py','physical/boundaries.json',[root]),
            ('physical/census.py','physical/census.json',[root]),
            ('physical/packing.py','physical/packing.json',[root]),
            ('physical/dense.py','physical/dense.json',[]),
            ('physical/lucas_toggle.py','physical/lucas_toggle.json',[]),
            ('selberg/selberg_audit.py','selberg/selberg_audit.json',[zpath]),
            ('selberg/selberg_dual.py','selberg/selberg_dual.json',[zpath]),
            ('wick/wick_audit.py','wick/wick.json',[zpath]),
            ('pillars/pillar_gears_audit.py','pillars/pillar_gears_audit.json',[root]),
            ('pillars/cross_reprice.py','pillars/cross_reprice.json',[root]),
            ('pillars/mix_gears.py','pillars/mix_gears.json',[root,HERE/'pillars/mix_proposals.dat']),
            ('pillars/primary_finite_audit.py','pillars/primary_finite_audit.json',[root]),
            ('pillars/receiver_audit.py','pillars/receiver_audit.json',[root]),
            ('t2b/t2b_audit.py','t2b/t2b.json',[]),
        ]
        expected_payloads={p.relative_to(HERE).as_posix()for p in HERE.rglob('*.json')}
        ensure(expected_payloads=={name for _,name,_ in spec},'uncovered or missing derived audit JSON: '+str(expected_payloads.symmetric_difference({n for _,n,_ in spec})))
        print('Pinned original and nested inputs verified; eight forecast seals, four Lean sources and 22 theorem declarations checked.',flush=True)
        def receipt(job):
            script,name,prepend=job;target=outdir/name;target.parent.mkdir(parents=True,exist_ok=True)
            call(stage,[HERE/script,*prepend,target])
            ensure(target.read_bytes()==(HERE/name).read_bytes(),'receipt drift: '+name)
            print('MATCH '+name,flush=True)
        with ThreadPoolExecutor(max_workers=a.workers) as pool:
            list(pool.map(receipt,spec))
        if a.original_replay:
            text=call(root,[root/'verify_saito_v16.py'])
            ensure(text==(HERE/'input_check/ORIGINAL_GATE_REPLAY.txt').read_text(),'original gate transcript drift')
            rebuilt=stage/'rebuilt.zip';call(root,[root/'rebuild_zip.py',rebuilt])
            ensure(rebuilt.read_bytes()==zpath.read_bytes(),'original ZIP rebuild mismatch')
            print('Original seven-gate verifier and byte-identical ZIP reconstruction passed.',flush=True)
        ensure(check_manifest(root)==360,'original extraction changed')
    if not a.skip_audit_manifest:check_manifest(HERE)
    print(f'PASS: {len(spec)} independently regenerated audit JSON receipts matched byte for byte.',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('original_zip',type=Path)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--original-replay',action='store_true',help='also rerun the original seven gates and reconstruct its ZIP')
    p.add_argument('--skip-audit-manifest',action='store_true',help='build-stage check before sealing this audit directory')
    a=p.parse_args();start=time.monotonic();run(a);print(f'Elapsed seconds: {time.monotonic()-start:.2f}',flush=True)
