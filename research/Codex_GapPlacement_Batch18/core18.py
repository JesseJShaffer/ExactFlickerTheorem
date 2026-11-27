"""Common physical source tables, immutable calibrations and batch-local kernel builds."""
import ctypes
import functools
import hashlib
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.dont_write_bytecode=True
D=Path(__file__).resolve().parent
R=D.parents[1]
P=D.parent/'Codex_GapPlacement_Batch15'
B14=D.parent/'Codex_GapPlacement_Batch14'
os.environ.update(TMPDIR=str(D),OPENBLAS_NUM_THREADS='1',OMP_THREAD_LIMIT='4')
sys.path.insert(0,str(B14))
import b14_common as shared
import numpy as np
from b14_common import root
from b13_budget import optimize,sweep
os.environ['OMP_THREAD_LIMIT']='4'

def enc(v):
    return (json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def sha(b):return hashlib.sha256(b).hexdigest()
def read(path):return json.loads(path.read_bytes())
def baseline(track):
    content=(P/(track+'.json')).read_bytes()
    assert sha(content)==read(P/'batch15_audit.json')['tracks'][track]['replay']['sha256']
    return json.loads(content)
def ratio(n,d):return str(Q(int(n),int(d))) if d else None
@functools.lru_cache(None)
def kernel(name):
    src=D/(name+'.cpp')
    if not src.exists():src=next(D.parent.glob('Codex_GapPlacement_Batch*/'+name+'.cpp'))
    out=D/(name+'.so')
    subprocess.run(['g++','-O3','-std=c++17','-march=native','-shared','-fPIC','-fopenmp',str(src),'-o',str(out),'-lgmp'],check=True)
    return ctypes.CDLL(str(out))
for mod in list(sys.modules.values()):
    if getattr(mod,'__name__','').startswith(tuple('b'+str(j)+'_' for j in range(8,15))) and hasattr(mod,'native'):
        mod.native=kernel

@functools.lru_cache(6)
def primes(limit):
    if limit<5:return np.asarray([p for p in (2,3) if p<=limit],np.uint32)
    lib=kernel('b8_t3_kernel')
    seed=np.asarray(shared.conductors(math.isqrt(limit),'native'),dtype=np.uint32)
    out=np.empty(max(50,8*(limit//30+1)+3),np.uint32)
    fn=lib.native_conductors
    fn.argtypes=[ctypes.c_int64,ctypes.c_void_p,ctypes.c_int64,ctypes.c_void_p];fn.restype=ctypes.c_int64
    n=fn(limit,seed.ctypes.data,len(seed),out.ctypes.data)
    assert 0<=n<=len(out)
    return out[:n].copy()

def odd_owners(first,length,sources):
    """LPF after square onset. A prime self-header survives."""
    out=np.zeros(length,np.int64)
    last=first+2*(length-1)
    for source in sources:
        p=int(source)
        if p==2:continue
        if p*p>last:break
        k=max(p,(first+p-1)//p)|1
        col=out[(p*k-first)//2::p]
        col[col==0]=p
    if first==1:out[0]=-1
    return out
B16=D.parent/'Codex_GapPlacement_Batch16'
sys.path.extend([str(B16),str(R/'Python/grh_stage10_research')])
# Prior pure Python routines use these batch-local native compilation destinations.
sys.modules['core16']=sys.modules[__name__]
def old16(track):
    content=(B16/(track+'.json')).read_bytes()
    assert sha(content)==read(B16/'batch16_audit.json')['tracks'][track]['first']['sha256']
    return json.loads(content)
B17=D.parent/'Codex_GapPlacement_Batch17'
sys.path.append(str(B17))
sys.modules['core17']=sys.modules[__name__]
def old(track):
    payload=(B17/(track+'.json')).read_bytes()
    assert sha(payload)==read(B17/'batch17_audit.json')['tracks'][track]['sha256']
    return json.loads(payload)
def past_module(name):
    import importlib.util
    spec=importlib.util.spec_from_file_location('historical_'+name,B17/(name+'.py'))
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
