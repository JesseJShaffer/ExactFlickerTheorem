"""Batch-local package resolution and deterministic receipt custody."""
import ctypes
import functools
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from fractions import Fraction

if not __debug__:
    raise RuntimeError('Batch 9 requires Python assertions enabled for arithmetic and custody checks.')
sys.dont_write_bytecode = True
sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parent
B8 = ROOT.parent / 'Codex_GapPlacement_Batch8'
sys.path[:0] = [str(ROOT / '.deps/usr/lib/python3/dist-packages'), str(B8)]
import numpy as np
import b8_common as common

@functools.lru_cache(None)
def native(name):
    src = (ROOT if name.startswith('b9_') else B8) / (name + '.cpp')
    dst = ROOT / (name + '.so')
    deps = [src, *B8.glob('*.cpp')]
    if not dst.exists() or max(f.stat().st_mtime_ns for f in deps) > dst.stat().st_mtime_ns:
        tmp = ROOT / (name + '.' + __import__('uuid').uuid4().hex + '.so')
        subprocess.run(['g++','-O3','-march=native','-std=c++17','-fopenmp','-shared','-fPIC',
                        '-I',str(B8),str(src),'-o',str(tmp),'-lgmp'],check=True,
                       env={**os.environ,'TMPDIR':str(ROOT)})
        tmp.replace(dst)
    return ctypes.CDLL(str(dst))
common.native = native
from b8_common import packed,unpack,root,rail,array,i64,band_geometry
from b8_fields import owners
from b8_goldbach import conductors,OMC,digest

def ratio(x,y):
    return str(Fraction(int(x),int(y))) if y else None

def encoded(obj):
    return (json.dumps(obj,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()

def store(path,data):
    tmp=path.with_name(path.name+'.'+__import__('uuid').uuid4().hex+'.pending')
    tmp.write_bytes(data)
    tmp.replace(path)

_rebuilt = {}

def verified(name,stage):
    import importlib
    lib=importlib.import_module('b9_'+name)
    target=ROOT/(name+'_prospective.json')
    check=ROOT/(name+'_audit.json')
    if stage=='freeze':
        data=encoded(lib.build())
        if target.exists() and target.read_bytes()!=data:
            raise ValueError('Existing frozen receipt differs: '+name)
        store(target,data)
        store(target.with_suffix('.sha256'),(hashlib.sha256(data).hexdigest()+'\n').encode())
    elif stage=='rebuild':
        data=encoded(lib.build())
        assert target.read_bytes()==data
        assert target.with_suffix('.sha256').read_text().strip()==hashlib.sha256(data).hexdigest()
        _rebuilt[name]=hashlib.sha256(data).hexdigest()
    else:
        raise ValueError(stage)
    print(stage,name,hashlib.sha256(data).hexdigest(),flush=True)

def audit(name):
    import importlib
    target=ROOT/(name+'_prospective.json')
    data=target.read_bytes()
    sig=hashlib.sha256(data).hexdigest()
    assert _rebuilt.get(name)==sig, 'Run the byte-exact rebuild in this process before the independent audit.'
    assert target.with_suffix('.sha256').read_text().strip()==sig
    stats=importlib.import_module('b9_'+name).audit(json.loads(data))
    assert stats['soundness_violations']==0
    store(ROOT/(name+'_audit.json'),encoded({**stats,'byte_identical':True,'prospective_sha256':sig}))
    print('audit',name,stats,flush=True)
