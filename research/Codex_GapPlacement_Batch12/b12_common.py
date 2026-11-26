"""Batch-local exact arithmetic and read-only producer imports."""
import os,sys,ctypes,subprocess,functools,uuid,json
from pathlib import Path
D=Path(__file__).resolve().parent
B11=D.parent/'Codex_GapPlacement_Batch11'
sys.dont_write_bytecode=True
sys.path.insert(0,str(B11))
import b11_common as previous
from b11_common import (B8,B9,B10,np,array,i64,Fraction,isqrt,encoded,store,ratio,sig,
                        blob,unblob,owners,conductors,root,rail,band_geometry,verified_prior)
@functools.lru_cache(None)
def native(name):
    folder={'b8':B8,'b9':B9,'b10':B10,'b11':B11,'b12':D}[name.split('_')[0]]
    source=folder/(name+'.cpp');dest=D/(name+'.so')
    inputs=[source,*B8.glob('*.cpp')]
    if not dest.exists() or dest.stat().st_mtime_ns<max(p.stat().st_mtime_ns for p in inputs):
        temp=D/(name+'.'+uuid.uuid4().hex+'.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fPIC','-shared','-fopenmp',
                        '-I',str(B8),str(source),'-o',str(temp),'-lgmp'],check=True,env={**os.environ,'TMPDIR':str(D)})
        temp.replace(dest)
    return ctypes.CDLL(str(dest))
for src in (previous,previous.base,previous.base.parent,previous.base.b8_common,previous.base.b8_goldbach,previous.base.b8_fields):
    src.native=native
U=array(np.uint32); B=array(np.uint8); I=array(np.int64); W=array(np.uint64)
def prior_audit(folder,t):
    data=verified_prior(folder,t)
    audit=json.loads((folder/(t+'_audit.json')).read_bytes())
    assert audit['soundness_violations']==0 and audit['sha256']==(folder/(t+'_prospective.sha256')).read_text().strip()
    return data

