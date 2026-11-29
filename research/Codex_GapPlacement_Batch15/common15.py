import ctypes, functools, hashlib, json, math, os, subprocess, sys
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
D=Path(__file__).resolve().parent
R=D.parents[1]
D14=D.parent/'Codex_GapPlacement_Batch14'
PROBES=R/'Python/grh_stage10_research'
sys.dont_write_bytecode=True
os.environ.update(TMPDIR=str(D),OMP_THREAD_LIMIT='4',OPENBLAS_NUM_THREADS='1')
sys.path[:0]=[str(D14),str(PROBES)]
import b14_common as common
from b14_common import root
@functools.lru_cache(None)
def native(name):
    # Existing producer binaries are read-only; builds for missing kernels stay here.
    src=next(s for s in D.parent.glob('Codex_GapPlacement_Batch*/'+name+'.cpp') if s.is_file())
    out=D/(name+'.so')
    subprocess.run(['g++','-O3','-march=native','-std=c++17','-fPIC','-shared','-fopenmp','-I',str(common.B8),str(src),'-o',str(out),'-lgmp'],check=True)
    return ctypes.CDLL(str(out))
for mod in list(sys.modules.values()):
    if getattr(mod,'__name__','').startswith(('b8_','b9_','b10_','b11_','b12_','b13_','b14_')) and hasattr(mod,'native'):
        mod.native=native

def sha(b): return hashlib.sha256(b).hexdigest()
def encode(x): return (json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def fraction(x,y): return str(Q(int(x),int(y))) if y else None
def fdata(n):
    from sympy import factorint
    return {int(p):int(e) for p,e in factorint(n).items()}
@functools.lru_cache(220000)
def certify(p):
    if p==2:return True
    fs=fdata(p-1)
    assert p>2 and math.prod(t**e for t,e in fs.items())==p-1 and all(certify(t) for t in fs)
    for t in fs:
        a=2
        while not(pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//t,p)-1,p)==1):
            a+=1
            if a==p: raise ValueError(('invalid factor',p))
    return True
def factors(n):
    fs=fdata(n)
    assert math.prod(p**e for p,e in fs.items())==n and all(certify(p) for p in fs)
    return fs
def pincer(num,den):
    if den==0:return None
    u=num*10**8
    return [fraction(u//den,10**8),fraction(-(-u//den),10**8)]
