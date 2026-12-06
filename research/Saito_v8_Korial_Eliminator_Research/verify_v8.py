"""Reproduce the locked v8 receipts from a fresh extraction (Python 3.10+, C++17)."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')

def verify_manifest():
    manifest=ROOT/'SHA256SUMS.txt'
    recorded={}
    for line in manifest.read_text().splitlines():
        checksum,name=line.split('  ',1)
        if name in recorded:raise ValueError(f'Duplicate manifest entry {name}')
        recorded[name]=checksum
    observed={p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest()
              for p in ROOT.rglob('*') if p.is_file() and p!=manifest and '__pycache__' not in p.parts}
    if observed!=recorded:raise ValueError('Manifest membership or checksum mismatch')
    return len(recorded)

def run(folder,name,*args):
    job=subprocess.run([sys.executable,'-B',str(ROOT/folder/name),*map(str,args)],
                       cwd=ROOT/folder,env=ENV,text=True,capture_output=True)
    if job.returncode:raise RuntimeError(f'{folder}/{name} failed\n{job.stdout}{job.stderr}')
    return job.stdout.strip()

def lane(folder):
    if folder=='tail':
        with TemporaryDirectory() as tmp:
            output=Path(tmp)/'receipt.json'
            message=run(folder,'run.py','--output',output)
            if output.read_bytes()!=(ROOT/folder/'receipt.json').read_bytes():
                raise ValueError('Tail receipt differs from fresh computation')
            return message
    scripts={'eliminator':['run.py','nonempty.py'],'savings':['verify.py','savings.py'],
             'spectrum':['run.py'],'goldbach':['run.py'],'density':['run.py','check.py'],
             'orientation':['run.py','check_small.py'],'receiver':['run.py','optimize.py']}
    return '\n'.join(run(folder,name) for name in scripts[folder])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use assertion-enabled Python.')
    print(f'{verify_manifest()} SHA-256 entries verified before replay.',flush=True)
    order=('eliminator','savings','tail','spectrum','goldbach','density','orientation','receiver')
    with ThreadPoolExecutor(max_workers=4) as pool:
        for folder,result in zip(order,pool.map(lane,order)):
            print(f'PASS {folder}\n{result}',flush=True)
    print(f'PASS all eight lanes. Rechecked {verify_manifest()} entries after replay.',flush=True)
