"""Read-only producers with batch-local builds and exact receipts."""
import sys,os,ctypes,subprocess,functools,uuid
from pathlib import Path
os.environ["OMP_THREAD_LIMIT"]="6"
os.environ["OPENBLAS_NUM_THREADS"]="1"
D=Path(__file__).resolve().parent
B13=D.parent/'Codex_GapPlacement_Batch13'
sys.dont_write_bytecode=True
sys.path.insert(0,str(B13))
import b13_common as shared
from b13_common import (B12,B11,B10,B9,B8,encoded,store,sig,ratio,root,rail,conductors,owners,
                        Fraction,isqrt,np,array,i64,U,B,I,W,blob,unblob,sealed,json,lattice)
@functools.lru_cache(None)
def native(name):
    folders={'b14':D,'b13':B13,'b12':B12,'b11':B11,'b10':B10,'b9':B9,'b8':B8}
    src=folders[name.split('_')[0]]/(name+'.cpp')
    out=D/(name+'.so')
    deps=[src,*B8.glob('*.cpp'),*B13.glob('*.cpp')]
    if not out.exists() or out.stat().st_mtime_ns<max(p.stat().st_mtime_ns for p in deps):
        tmp=D/(name+'.'+uuid.uuid4().hex+'.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fPIC','-shared','-fopenmp','-I',str(B8),str(src),'-o',str(tmp),'-lgmp'],check=True,env={**os.environ,'TMPDIR':str(D)})
        tmp.replace(out)
    return ctypes.CDLL(str(out))
old=shared.old
for mod in (shared,shared.shared,old,old.base,old.base.parent,old.base.b8_common,old.base.b8_goldbach,old.base.b8_fields):
    mod.native=native
from b8_t1 import setup,primes as previous_primes
import b8_t1
b8_t1.native=native
def primes(n,mode):
    return previous_primes(n,mode,setup())
def path(t,kind):
    return D/f'{t}_{kind}.json'
def checked(folder,t):
    return sealed(folder,t)

