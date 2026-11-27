"""Isolated arithmetic imports and deterministic first/replay custody."""
import os,sys,json,hashlib,time,subprocess,ctypes,functools,resource
from pathlib import Path
D=Path(__file__).resolve().parent
R=D.parents[1];B18=D.parent/'Codex_GapPlacement_Batch18'
sys.dont_write_bytecode=True
os.environ.update(TMPDIR=str(D),OMP_NUM_THREADS='3',OPENBLAS_NUM_THREADS='1')
sys.path.append(str(B18))
import core18 as base
base.D=D
os.environ['TMPDIR']=str(D)
@functools.lru_cache(None)
def kernel(name):
    src=D/(name+'.cpp')
    if not src.exists():src=next(D.parent.glob('Codex_GapPlacement_Batch*/'+name+'.cpp'))
    tag=hashlib.sha256(src.read_bytes()).hexdigest()[:12]
    out=D/(name+'_'+tag+'.so')
    if not out.exists():
        tmp=D/(out.name+str(os.getpid()))
        subprocess.run(['g++','-O3','-std=c++17','-march=native','-fopenmp','-shared','-fPIC',str(src),'-o',str(tmp),'-lgmp'],check=True)
        tmp.replace(out)
    return ctypes.CDLL(str(out))
base.kernel=kernel
for mod in tuple(sys.modules.values()):
    if getattr(mod,'__name__','').startswith(tuple('b'+str(j)+'_' for j in range(8,15))) and hasattr(mod,'native'):
        mod.native=kernel
from core18 import *
def upstream(name):
    a=read(B18/'batch18_audit.json')
    dig=next(v['sha256'] for t in a['tracks'].values() for k,v in t['accepted_runs'].items() if k==name)
    b=(B18/(name+'.json')).read_bytes();assert sha(b)==dig
    return json.loads(b)
def run_mode(name,producer):
    mode=sys.argv[1];assert __debug__ and mode in ('first','replay')
    wall=time.monotonic();pc=time.process_time()
    v=enc(producer());path=D/(name+'.json')
    if mode=='first':path.write_bytes(v)
    else:assert path.read_bytes()==v
    rec=dict(sha256=sha(v),seconds=time.monotonic()-wall,cpu=time.process_time()-pc,mode=mode,pid=os.getpid(),bytes=len(v))
    (D/f'{name}_{mode}.json').write_bytes(enc(rec))
    print(name,mode,rec['sha256'],round(rec['seconds'],2),flush=True)

