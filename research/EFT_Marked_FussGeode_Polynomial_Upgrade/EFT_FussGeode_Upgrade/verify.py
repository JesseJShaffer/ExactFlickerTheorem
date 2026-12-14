#!/usr/bin/env python3
import sys,subprocess,hashlib
from pathlib import Path
ROOT=Path(__file__).resolve().parent
if not sys.dont_write_bytecode:raise RuntimeError('run python3 -B')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
entries=[]
for line in ROOT.joinpath('SHA256SUMS.txt').read_text().splitlines():
    h,path=line.split('  ',1);p=ROOT.joinpath(path);assert digest(p)==h,path;entries.append(path)
print('Manifest PASS',len(entries),flush=True)
if '--full' in sys.argv:
    old={p.name:digest(p) for p in ROOT.joinpath('results').glob('*.json')}
    for args in [('run_tests.py','--full'),('support_tests.py',),('boundary_tests.py',),('recurrence_tests.py',)]:subprocess.run([sys.executable,'-B',*args],cwd=ROOT,check=True)
    new={p.name:digest(p) for p in ROOT.joinpath('results').glob('*.json')}
    assert old==new,[(k,old.get(k),new.get(k)) for k in old if old.get(k)!=new.get(k)]
    print('Byte-identical receipts PASS',len(old))
