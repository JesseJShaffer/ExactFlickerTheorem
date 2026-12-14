"""Saito v25 integrity, source-only numerical replay, optional pinned Lean and peer comparison."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile

import assemble
import lean_check

ROOT=Path(__file__).resolve().parent
WORKSETS={
 'w1':(['w1/receipt.json'], ['w1/run.py','--write']),
 'w2':(['w2/'+f+'.json' for f in ('HARMONIC','NATIVE_MARGINS','OBSTRUCTION','BAND_BISECTION','PEER')], ['w2/run.py']),
 'w3':(['w3/'+n for n in ('charges.i32d.gz','medium.i32d.gz','SPECTRUM.json','JOINT.json','QUADRATIC_PHASE.json','HANDOFF.json','CONTROL.json')],['w3/replay.py','--generate']),
 'packets':(['packet_frames/results.json'],['packet_frames/run.py','--write']),
 'W4':(['validation/receiver_controls.json'],['validation/receivers.py']),
 'guards':(['GUARD_RECEIPT.json'], ['validation/source_status.py']),
 'assembly':(['CROSSCHECK_R40B_S25.json'],['assemble.py'])}
SEAL='d2450ad8dbf64a4eb09f63fd791a495a41bfa5f2927c0c620364cc4e513dc1c7'
def digest(path):
    with path.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def inventory(root,manifest):
    rows=manifest.read_text().splitlines()
    names=set()
    for line in rows:
        want,name=line.split('  ',1)
        if name in names or Path(name).is_absolute() or '..' in Path(name).parts:raise ValueError(name)
        if digest(root/name)!=want:raise ValueError(f'digest mismatch: {name}')
        names.add(name)
    return names
def files(folder):
    return sorted(p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file() and '__pycache__' not in p.parts)
def no_float(s):raise ValueError(f'expected integer or exact text, received {s}')
def verify():
    if not __debug__:raise ValueError('Python assertions must be enabled')
    if digest(ROOT/'FORECAST_COMMITMENTS.txt')!=SEAL:raise ValueError('initial forecast seal')
    assert len(inventory(ROOT,ROOT/'FORECAST_COMMITMENTS.txt'))==4
    comp=ROOT/'inputs/companion'
    inventory(comp,comp/'MANIFEST_SHA256.txt')
    names=inventory(ROOT,ROOT/'SHA256SUMS.txt')
    assert names==set(files(ROOT))-{'SHA256SUMS.txt'}
    for paths,_ in WORKSETS.values():
        for name in paths:
            if name.endswith('.json'):json.loads((ROOT/name).read_text(),parse_float=no_float,parse_constant=no_float)
    assert assemble.summarize()==assemble.load('CROSSCHECK_R40B_S25.json')
    lean_check.scan()
    return len(names)
def run_one(name,dest):
    products,command=WORKSETS[name]
    env=os.environ.copy()
    env.update(PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
    # The historical W2 pricer caches a source-derived shared object in TMPDIR.
    # Start every workstream with a private empty cache, including W2.
    with tempfile.TemporaryDirectory(prefix='saito25-build-', dir=dest) as build_dir:
        env['TMPDIR'] = build_dir
        subprocess.run([sys.executable,'-B',*command],cwd=dest,env=env,check=True)
    for f in products:
        if digest(ROOT/f)!=digest(dest/f):raise ValueError('fresh rebuild differs: '+f)
    print(name+': '+str(len(products))+' generated products byte-identical',flush=True)
def full():
    products={path for paths,_ in WORKSETS.values() for path in paths}
    with tempfile.TemporaryDirectory(prefix='saito25-fresh-') as td:
        dest=Path(td)
        for name in files(ROOT):
            if name in products or name in {'CLEAN_REPLAY.txt','SHA256SUMS.txt'} or name.endswith('.md') and not name.startswith('inputs/'):continue
            target=dest/name;target.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(ROOT/name,target)
        assert not any((dest/path).exists() for path in products)
        inventory(dest,dest/'FORECAST_COMMITMENTS.txt')
        with ThreadPoolExecutor(max_workers=3) as executor:
            jobs=[executor.submit(run_one,n,dest) for n in ['w1','w2','w3']]
            for j in jobs:j.result()
        for name in ('packets','W4','assembly','guards'):run_one(name,dest)
    return len(products)
def compare_peer(path):
    peer=json.loads(path.read_text(),parse_float=no_float,parse_constant=no_float)
    local=assemble.load('CROSSCHECK_R40B_S25.json')
    if assemble.shape(peer)!=assemble.shape(local):raise ValueError('peer key tree differs')
    def differences(a,b,k=''):
        if isinstance(a,dict):
            for i in a:yield from differences(a[i],b[i],(k+'.'+i).lstrip('.'))
        elif a!=b:yield k
    diff=list(differences(local,peer))
    print(json.dumps({'equal':not diff,'different_fields':diff},indent=2))
    return int(bool(diff))
def archive(target):
    if ROOT in target.resolve().parents:raise ValueError('ZIP belongs outside package')
    with zipfile.ZipFile(target,'w') as z:
        for name in files(ROOT):
            i=zipfile.ZipInfo(ROOT.name+'/'+name,(1980,1,1,0,0,0))
            i.create_system=3;i.external_attr=0o100644<<16
            i.compress_type=zipfile.ZIP_STORED if name.endswith('.gz') else zipfile.ZIP_DEFLATED
            with (ROOT/name).open('rb') as src,z.open(i,'w') as dst:shutil.copyfileobj(src,dst)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--full',action='store_true');p.add_argument('--lean-project',type=Path)
    p.add_argument('--peer',type=Path);p.add_argument('--zip',type=Path)
    a=p.parse_args()
    print(f'Inventory: {verify()} payloads; forecast seal, 32 companion inputs, exact peer keys and two blueprint sources verified.',flush=True)
    if a.full:print(f'Fresh replay: {full()} products byte-identical.')
    if a.lean_project:print(json.dumps(lean_check.build(a.lean_project),sort_keys=True,indent=2))
    if a.zip:archive(a.zip);print(digest(a.zip),a.zip.name)
    if a.peer:raise SystemExit(compare_peer(a.peer))
if __name__=='__main__':main()
