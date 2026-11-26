"""Batch-local compilation. Prior arithmetic producers and seals are read-only."""
import sys, os, ctypes, subprocess, functools, uuid
from pathlib import Path
D=Path(__file__).resolve().parent
B12=D.parent/'Codex_GapPlacement_Batch12'
sys.dont_write_bytecode=True
sys.path.insert(0,str(B12))
import b12_common as shared
from b12_common import (B11,B10,B9,B8,encoded,store,sig,ratio,root,rail,conductors,owners,
                        Fraction,isqrt,np,array,i64,U,B,I,W,blob,unblob,verified_prior,json)
@functools.lru_cache(None)
def native(name):
    folder={'b13':D,'b12':B12,'b11':B11,'b10':B10,'b9':B9,'b8':B8}[name.split('_')[0]]
    source=folder/(name+'.cpp')
    dest=D/(name+'.so')
    if not dest.exists() or dest.stat().st_mtime_ns<max(p.stat().st_mtime_ns for p in [source,*B8.glob('*.cpp')]):
        tmp=D/(name+'.'+uuid.uuid4().hex+'.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fPIC','-shared','-fopenmp','-I',str(B8),str(source),'-o',str(tmp),'-lgmp'],check=True,env={**os.environ,'TMPDIR':str(D)})
        tmp.replace(dest)
    return ctypes.CDLL(str(dest))
old=shared.previous
for mod in (shared,old,old.base,old.base.parent,old.base.b8_common,old.base.b8_goldbach,old.base.b8_fields):
    mod.native=native
from b8_t1 import setup,primes
from b10_gap import lattice
def sealed(folder,t):
    return verified_prior(folder,t)

