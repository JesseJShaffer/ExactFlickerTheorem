"""Fresh extraction, complete regeneration, and comparison of every archived byte."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from zipfile import ZipFile
from concurrent.futures import ThreadPoolExecutor
from archive import NAME,pack,manifest,digest
from seal import ROOT

def regenerate(work):
    from intake import run as intake
    from seal import seal
    from census.run import run as census
    from census.independent import run as independent
    from census.high_run import run as high
    from gates import run as mutations
    from assemble import run as assemble
    work.mkdir(exist_ok=True,parents=True)
    for d in ['forecasts','receipts']:
        p=ROOT/d;p.mkdir(exist_ok=True)
        for f in p.iterdir():
            assert f.is_file()
            f.unlink()
    (ROOT/'FORECAST_COMMITMENTS.txt').unlink(missing_ok=True)
    (ROOT/'CROSSCHECK_R39A_V21.json').unlink(missing_ok=True)
    (ROOT/'Saito_v21_CLEAN_REPLAY.txt').unlink(missing_ok=True)
    data=intake()
    (ROOT/'receipts/intake.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    print('Companion manifest 34/34; regenerating six forecasts in four read-only rooms.',flush=True)
    h=seal()
    print('Original six-file commitment verified: '+h+'; opening physical data.',flush=True)
    with ZipFile(ROOT/'inputs/Saito_v21_Companion_Resources_Bundle.zip') as z:
        k,=[p for p in z.namelist() if p.startswith('post_opening_data_only/') and p.endswith('.json')]
        event_file=work/'events.json';event_file.write_bytes(z.read(k))
    path=census(work)
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    def job(module,*args):subprocess.run([sys.executable,'-B','-m',module,*map(str,args)],cwd=ROOT,env=env,check=True)
    with ThreadPoolExecutor(3) as pool:
        runs=[pool.submit(independent,path),pool.submit(job,'w3_post.run',path),pool.submit(job,'w4_post.run',path)]
        for r in runs:r.result()
    job('w1_post.floor_check')
    high(path,event_file)
    with ThreadPoolExecutor(2) as pool:
        jobs=[pool.submit(job,'w2_post.run',path,event_file),pool.submit(job,'w3_post.extended',work)]
        for r in jobs:r.result()
    mutations();assemble()

def main():
    p=argparse.ArgumentParser();p.add_argument('--archive',type=Path);p.add_argument('--fresh-work',type=Path);p.add_argument('--integrity-only',action='store_true')
    args=p.parse_args()
    if args.fresh_work:
        regenerate(args.fresh_work);return
    if args.integrity_only:
        assert manifest(ROOT)==(ROOT/'SHA256SUMS.txt').read_text()
        print('All manifest entries matched.');return
    archive=args.archive or ROOT.parent/(NAME+'.zip')
    archive=archive.resolve()
    if not archive.exists():p.error('supply --archive PATH')
    start=time.monotonic()
    with tempfile.TemporaryDirectory() as temp:
        t=Path(temp);folder=t/NAME
        with ZipFile(archive) as z:
            names=z.namelist()
            assert len(names)==len(set(names)) and all(n.startswith(NAME+'/') and '..' not in Path(n).parts for n in names)
            z.extractall(t)
        m=(folder/'SHA256SUMS.txt').read_text();assert manifest(folder)==m
        subprocess.run([sys.executable,'-B',str(folder/'verify_saito_v21.py'),'--fresh-work',str(t/'work')],check=True,cwd=folder,
                       env=dict(os.environ,PYTHONHASHSEED='0',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1'))
        actual=manifest(folder)
        if actual!=m:raise RuntimeError('Differing manifest entries: '+str(sorted(set(m.splitlines())^set(actual.splitlines()))[:30]))
        new=t/'rebuilt.zip';pack(folder,new)
        assert archive.read_bytes()==new.read_bytes()
        print('G-V21-1 through G-V21-6 | PASS',flush=True)
        print('SHA256SUMS | '+str(len(m.splitlines()))+'/'+str(len(m.splitlines())),flush=True)
        print('BYTE-IDENTICAL ZIP | '+digest(new),flush=True)
        print('Full replay seconds | '+format(time.monotonic()-start,'.3f'),flush=True)
if __name__=='__main__':main()
