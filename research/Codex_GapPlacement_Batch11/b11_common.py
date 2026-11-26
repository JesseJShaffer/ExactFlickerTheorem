"""Batch-local compilation and exact arithmetic plumbing."""
import sys, ctypes, hashlib, os, subprocess, uuid, functools
from pathlib import Path
D = Path(__file__).resolve().parent
B10 = D.parent / 'Codex_GapPlacement_Batch10'
sys.dont_write_bytecode = True
sys.path.insert(0, str(B10))
import b10_common as base
from b10_common import (B8, B9, np, array, i64, Fraction, isqrt, encoded, store,
                        ratio, sig, blob, unblob, owners, conductors, root, rail, band_geometry)
@functools.lru_cache(None)
def native(name):
    folder = {'b11':D,'b10':B10,'b9':B9,'b8':B8}[name.split('_')[0]]
    source = folder/(name+'.cpp')
    target = D/(name+'.so')
    dependencies = [source, *B8.glob('*.cpp')]
    if not target.exists() or target.stat().st_mtime_ns < max(p.stat().st_mtime_ns for p in dependencies):
        tmp = D/(name+'.'+uuid.uuid4().hex+'.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fPIC','-shared','-fopenmp',
                        '-I',str(B8),str(source),'-o',str(tmp),'-lgmp'],check=True,env={**os.environ,'TMPDIR':str(D)})
        tmp.replace(target)
    return ctypes.CDLL(str(target))
for module in (base,base.parent,base.b8_common,base.b8_goldbach,base.b8_fields):
    module.native=native
def verified_prior(folder,name):
    import json
    p=folder/(name+'_prospective.json')
    frozen=p.read_bytes()
    assert sig(frozen)==p.with_suffix('.sha256').read_text().strip()
    return json.loads(frozen)

