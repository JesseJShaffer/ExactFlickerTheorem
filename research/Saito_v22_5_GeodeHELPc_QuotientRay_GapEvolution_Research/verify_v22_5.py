"""Verify input custody, seals and full clean-room numerical replay. Run from any cwd."""
import sys
sys.dont_write_bytecode = True

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from release import MANIFEST, check_manifest, release_files, sha

ROOT = Path(__file__).resolve().parent
CROSS = 'CROSSCHECK_R39C_V22_5.json'
FST = 'FORECAST_COMMITMENTS.txt'
SUP = 'FORECAST_SUPPLEMENT.txt'
PINS = {
    FST:'b4d105ef290cf5491186e90f82c7f25a9e6ac77032a9e33a93278dc50748a8c4',
    SUP:'8394a07840c64aa7a39582b038b7d3c46dcdcb2e658f5e8d93a9a09fc2c6d56a',
}
EARLY = {'seal.py','width_seal.py'} | {f'w{i}_plan.txt' for i in range(1,5)}
FORECASTS = {f'forecasts/F{i}.json' for i in range(1,5)} | {'forecasts/F3_LIMBS.json'}
SOURCES = {
    'Saito_v21_5_Gap_Evolution_Research.zip': ('439a61c592e08794474b0af7ea17d8d7b9f2d218e78904220dbac54155cda337','SHA256SUMS.txt',43),
    'Saito_v22_Stage1_NativeEFT_Goldbach_Legendre_Twin_FTDM_Research.zip': ('d327bbb31d482124f89ad0b3d9e9ffb65b01c5b73469775391883866f01e0c4f','SHA256SUMS.txt',90),
    'Saito_v22_5_Companion_Resources_Bundle.zip': ('3cfb35006ac4d801bde0b7319e61783fdea25f2e384805a4e479811ce6818445','MANIFEST_SHA256.txt',67),
}
PREFLIGHT = 'Preflight_Draft_Spec_Run39C_And_Saito_v22_5_Geode_GapEvolution.md'

def insist(b,msg):
    if not b:raise ValueError(msg)

def intake(root):
    for filename,(pin,manifest,count) in SOURCES.items():
        path=root/'inputs'/filename
        insist(sha(path)==pin,'input hash '+filename)
        with ZipFile(path) as z:
            files={p for p in z.namelist() if not p.endswith('/')}
            insist(len(files)==sum(not p.endswith('/') for p in z.namelist()),'duplicate archive member')
            insist(all(not PurePosixPath(p).is_absolute() and '..' not in PurePosixPath(p).parts for p in files),'unsafe archive member')
            matches=[p for p in files if p.split('/')[-1]==manifest]
            insist(len(matches)==1,'input manifest ambiguity')
            key=matches[0];parent=key[:-len(manifest)]
            entries={}
            for line in z.read(key).decode().splitlines():
                h,n=line.split('  ',1)
                insist(parent+n not in entries,'repeated input hash')
                entries[parent+n]=h
            insist(len(entries)==count and entries.keys()==files-{key},'incomplete input inventory '+filename)
            for n,h in entries.items():
                insist(sha256(z.read(n)).hexdigest()==h,'bad input member '+n)
    insist(sha(root/'inputs'/PREFLIGHT)=='aef0d30a5a3be2ab1d495e210b3d78414a9cf2f3d6a7ca4c5b99270aec639fbd','loose peer supplement')
    print('Inputs verified: v21.5 43/43, v22 90/90, companion 67/67, standalone preflight pinned.',flush=True)

def validate_seals(root):
    for key,pin in PINS.items():
        insist(sha(root/key)==pin,'original forecast seal '+key)
        expected=FORECASTS-{'forecasts/F3_LIMBS.json'} if key==FST else {'forecasts/F3_LIMBS.json'}
        named=set()
        for line in (root/key).read_text().splitlines():
            h,p=line.split('  ',1)
            insist(p in expected and p not in named and sha(root/p)==h,'incorrect sealed forecast '+p)
            named.add(p)
        insist(named==expected,'wrong forecast membership')

def lean_static(root):
    mods=list((root/'blueprints').glob('*.lean'))
    insist(len(mods)==1,'expected one universal blueprint')
    source=mods[0].read_text()
    insist(len(source.splitlines())<150,'blueprint length')
    banned=('sor'+'ry','adm'+'it','dec'+'ide','ax'+'iom','Math'+'lib','ℝ','ℂ')
    insist(not any(t in source for t in banned),'forbidden blueprint token')
    insist(not re.search(r'\bFloat(?:16|32|64)?\b|(?<![.\w])[0-9]+\.[0-9]+(?![.\w])',source),'inexact blueprint constant')
    print('Universal blueprint static policy verified.',flush=True)

def cmd(root,script,*args,capture=False):
    env=os.environ.copy()
    for k in ('PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME'):env.pop(k,None)
    env.update(PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',LC_ALL='C',TZ='UTC')
    kwargs={'stdout':subprocess.PIPE,'stderr':subprocess.STDOUT} if capture else {}
    completed=subprocess.run([sys.executable,'-B',script,*args],cwd=root,env=env,**kwargs)
    if completed.returncode:
        if capture:sys.stderr.buffer.write(completed.stdout)
        completed.check_returncode()
    return completed.stdout

def copy(base,root,n):
    dest=root/n;dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(base/n,dest)

def same(root,dest,members):
    for n in members:
        if (root/n).stat().st_size!=(dest/n).stat().st_size:raise ValueError('byte length '+n)
        with (root/n).open('rb') as a,(dest/n).open('rb') as b:
            while True:
                u=a.read(1<<20);v=b.read(1<<20)
                if u!=v:raise ValueError('byte difference '+n)
                if not u:break

def generated(n):
    return n in PINS or n==CROSS or n.startswith(('forecasts/','receipts/','w1/data/'))

def replay(files):
    expected=set(files)
    with TemporaryDirectory(prefix='saito-v22_5-clean-') as d:
        clean=Path(d)
        for n in EARLY:copy(ROOT,clean,n)
        insist(set(release_files(clean))==EARLY,'initial prospective tree')
        cmd(clean,'seal.py');cmd(clean,'width_seal.py')
        early_products=set(PINS)|FORECASTS
        insist(set(release_files(clean))==EARLY|early_products,'pre-opening generated inventory')
        validate_seals(clean);same(ROOT,clean,early_products)
        print('Five prospective files and both pinned commitments reproduced before staging any post-opening code or data.',flush=True)
        for n in sorted(expected-EARLY):
            if not generated(n):copy(ROOT,clean,n)
        (clean/'receipts').mkdir()
        stages=[
            [('w1/run.py',)],
            [('w2/run.py',)],
            [('w3/run.py',),('w3/benchmark.py',),('w3/centered.py',),('w3/supplement/verify.py',)],
            [('w4/geode_parity.py',),('w4/control_census.py','--rebuild-certs'),('w4/law.py',),
             ('w4/audit_law.py',),('w4/cover.py','--build'),('w4/upper_species.py',),('w4/density.py',)],
        ]
        def run_stage(steps):
            return b''.join(cmd(clean,*step,capture=True) for step in steps)
        # Lane-private outputs let every receiver run after the same seal. The
        # transcript follows the prescribed lane order regardless of finishing time.
        with ThreadPoolExecutor(max_workers=4) as pool:
            for transcript in pool.map(run_stage,stages):
                sys.stdout.buffer.write(transcript);sys.stdout.flush()
        cmd(clean,'assemble.py')
        actual=set(release_files(clean))
        insist(actual==expected,f'replay inventory: missing {sorted(expected-actual)}, extra {sorted(actual-expected)}')
        same(ROOT,clean,[n for n in expected if generated(n)])
        check_manifest(clean)
        print(f'Byte-identical: {sum(n.startswith("w1/data/") for n in expected)} W1 tables/stream logs, '
              f'{sum(n.startswith("receipts/") for n in expected)} generated receipts, canonical crosscheck and both forecast seals.',flush=True)
        print('All measured CPU observations retained as archival inputs; no timing measured on replay enters these comparisons.',flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group()
    mode.add_argument('--quick',action='store_true',help='verify hash inventories, archived inputs, original seals, and static blueprint')
    mode.add_argument('--full',action='store_true',help='fresh byte-identical replay; default')
    args=ap.parse_args()
    insist(__debug__,'Python optimizations must be off')
    files=check_manifest(ROOT)
    print(f'Manifest: all {len(files)-1} listed files matched with complete membership.',flush=True)
    intake(ROOT);validate_seals(ROOT);lean_static(ROOT)
    if not args.quick:replay(files)
    print('PASS',flush=True)
if __name__=='__main__':main()
