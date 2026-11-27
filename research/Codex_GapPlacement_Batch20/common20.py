"""Shared read-only upstream inputs and batch-local outputs."""
import os
import sys
from pathlib import Path
import json
import hashlib
import subprocess
from functools import lru_cache
from fractions import Fraction as F
import ctypes
import math

HERE = Path(__file__).resolve().parent
B19 = HERE.parent / 'Codex_GapPlacement_Batch19'
B18 = HERE.parent / 'Codex_GapPlacement_Batch18'
sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
os.environ.update(TMPDIR=str(HERE), OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='3')
sys.path.append(str(B19))
import common19 as history
# The historical imports set their scratch directory. Redirect before any producer runs.
history.D = history.base.D = HERE
os.environ['TMPDIR'] = str(HERE)
import numpy as np
def read(path):
    return json.loads(path.read_bytes())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def save(name, value):
    data=(json.dumps(value, sort_keys=True, separators=(',',':'),allow_nan=False)+'\n').encode()
    path=HERE/name
    if '--replay' in sys.argv:
        if path.read_bytes()!=data:
            raise AssertionError('nonidentical replay '+name)
    else:
        tmp=path.with_suffix('.part')
        tmp.write_bytes(data)
        tmp.replace(path)
    print(name, hashlib.sha256(data).hexdigest(),flush=True)
@lru_cache(None)
def kernel(name):
    src=HERE/(name+'.cpp')
    so=HERE/(name+'_'+digest(src)[:12]+'.so')
    if not so.exists():
        tmp=HERE/(so.name+str(os.getpid()))
        subprocess.run(['g++','-O3','-std=c++17','-fopenmp','-fPIC','-shared',str(src),'-o',str(tmp)],check=True)
        tmp.replace(so)
    return ctypes.CDLL(str(so))
def rat(a,b):
    return str(F(int(a),int(b))) if b else None
