"""Local compiler, exact receipt format, and read-only Batch 8/9 producers."""
import sys, os, ctypes, subprocess, functools, hashlib, json, zlib, base64, uuid
from pathlib import Path
from fractions import Fraction
from math import isqrt
if not __debug__: raise RuntimeError('Arithmetic checks require Python assertions.')
sys.dont_write_bytecode=True
sys.set_int_max_str_digits(0)
D=Path(__file__).resolve().parent
B9=D.parent/'Codex_GapPlacement_Batch9'
B8=D.parent/'Codex_GapPlacement_Batch8'
sys.path.insert(0,str(B9))
import b9_common as parent
import b8_common
import numpy as np
@functools.lru_cache(None)
def native(name):
    folder=D if name.startswith('b10_') else B9 if name.startswith('b9_') else B8
    src=folder/(name+'.cpp');dst=D/(name+'.so')
    newest=max(x.stat().st_mtime_ns for x in [src,*B8.glob('*.cpp')])
    if not dst.exists() or dst.stat().st_mtime_ns<newest:
        tmp=D/(name+'.'+uuid.uuid4().hex+'.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp','-fPIC','-shared','-I',str(B8),
                        str(src),'-o',str(tmp),'-lgmp'],env=dict(os.environ,TMPDIR=str(D)),check=True)
        tmp.replace(dst)
    return ctypes.CDLL(str(dst))
# Producers bind imports at module load time. Redirect each owning module before loading topics.
import b8_goldbach,b8_fields
for mod in (parent,b8_common,b8_goldbach,b8_fields):mod.native=native
from b9_common import packed,unpack,root,rail,array,i64,band_geometry,owners,conductors,ratio,encoded,store
def read(name):return json.loads((D/(name+'_prospective.json')).read_bytes())
def exact_median(values):
    a=sorted(Fraction(v) for v in values if v is not None)
    return str((a[(len(a)-1)//2]+a[len(a)//2])/2) if a else None
def sig(data):return hashlib.sha256(data).hexdigest()
def blob(arr):
    a=np.ascontiguousarray(arr)
    return dict(dtype=a.dtype.str,shape=list(a.shape),data=base64.b64encode(zlib.compress(memoryview(a),3)).decode(),
                sha256=hashlib.sha256(memoryview(a)).hexdigest())
def unblob(o):
    a=zlib.decompress(base64.b64decode(o['data']));assert sig(a)==o['sha256']
    return np.frombuffer(a,o['dtype']).reshape(o['shape'])
