"""Batch 5 local custody, exact arithmetic and read-only producer imports."""
import argparse
import ctypes
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time
import zlib

import numpy as np

sys.dont_write_bytecode = True
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'Codex_GapPlacement_Batch3'))
from b3_common import (FAMILIES, SOURCE, audit_sieve, band_geometry, bip, convolution, csv_write,
                       cube_root, donors, ls, m4, omc, packed, prefix, rail, ray, source_fields, unpack)

i64=ctypes.c_int64
ci=ctypes.c_int


def array(dtype):
    return np.ctypeslib.ndpointer(dtype=dtype,flags='C_CONTIGUOUS')


@lru_cache(maxsize=None)
def native(name):
    source=ROOT/f'{name}.cpp'
    binary=ROOT/f'{name}.so'
    if not binary.exists() or source.stat().st_mtime_ns>binary.stat().st_mtime_ns:
        staged=ROOT/f'{name}.{os.getpid()}.so'
        subprocess.run(['g++','-O3','-std=c++17','-fopenmp','-shared','-fPIC',str(source),'-o',str(staged)],
                       check=True,env=dict(os.environ,TMPDIR=str(ROOT)))
        staged.replace(binary)
    return ctypes.CDLL(str(binary))


def bytes_json(obj):
    return (json.dumps(obj,separators=(',',':'),sort_keys=True)+'\n').encode()


class Custody:
    """Freeze exact little-endian owner columns in streamed zlib sidecars."""
    def __init__(self,ticket,writing):
        self.ticket=ticket
        self.writing=writing
        self.files=[]

    def store(self,label,lo,columns):
        name=f'{self.ticket}_{label}.zlib'
        schema=[{'column':field,'dtype':np.dtype(arr.dtype).newbyteorder('<').str,'length':len(arr)}
                for field,arr in columns]
        path=ROOT/name
        temp=path.with_suffix('.pending')
        stream=temp.open('wb') if self.writing else None
        sha=hashlib.sha256()
        raw_sha=hashlib.sha256()
        try:
            for _,a in columns:
                compressor=zlib.compressobj(1)
                for piece in np.array_split(a,max(1,(len(a)+999999)//1000000)):
                    raw=np.ascontiguousarray(piece,dtype=a.dtype.newbyteorder('<')).tobytes()
                    raw_sha.update(raw)
                    chunk=compressor.compress(raw)
                    sha.update(chunk)
                    if stream: stream.write(chunk)
                tail=compressor.flush()
                sha.update(tail)
                if stream: stream.write(tail)
        finally:
            if stream: stream.close()
        if stream: temp.replace(path)
        data={'file':name,'physical_first_odd':lo,'stride':2,'columns':schema,
              'encoding':'concatenated zlib streams columnwise','sha256':sha.hexdigest(),
              'uncompressed_sha256':raw_sha.hexdigest()}
        self.files.append(data)
        return data

    def verify(self):
        for x in self.files:
            with (ROOT/x['file']).open('rb') as stream:
                assert hashlib.file_digest(stream,'sha256').hexdigest()==x['sha256']


def run(topic,build,audit,defaults,smoke):
    parser=argparse.ArgumentParser()
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--prospective-only',action='store_true')
    mode.add_argument('--audit',action='store_true')
    parser.add_argument('--smoke',action='store_true')
    opts=parser.parse_args()
    config=smoke if opts.smoke else defaults
    name=topic+('_smoke' if opts.smoke else '')
    frozen=ROOT/f'{name}_prospective.json'
    cust=Custody(name,opts.prospective_only)
    t=time.perf_counter()
    result,rows,state=build(config,cust)
    data=bytes_json({'configuration':config,'result':result})
    status={'prospective_sha256':hashlib.sha256(data).hexdigest(),
            'prospective_seconds':round(time.perf_counter()-t,3)}
    if opts.audit:
        if frozen.read_bytes()!=data:
            raise SystemExit(f'{name}: prospective bytes differ')
        cust.verify()
        status['byte_identical']=True
        t=time.perf_counter()
        status.update(audit(config,result,state),audit_seconds=round(time.perf_counter()-t,3))
        label='audit'
    else:
        staged=frozen.with_suffix('.pending')
        staged.write_bytes(data)
        staged.replace(frozen)
        csv_write(ROOT/f'{name}_summary.csv',rows)
        label='run'
    status['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (ROOT/f'{name}_{label}.json').write_text(json.dumps(status,indent=2,sort_keys=True)+'\n')
    print(name,label,status,flush=True)
    assert status.get('soundness_violations',0)==0


def root(n,k):
    lo,hi=0,1<<((n.bit_length()+k-1)//k)
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**k<=n: lo=mid
        else: hi=mid-1
    return lo


def write_unified_summary():
    """Merge topic CSV rows only after their frozen bytes have passed audit."""
    import csv
    rows=[]
    for k in (1,2,3):
        label=f'b5_t{k}'
        status=json.loads((ROOT/f'{label}_audit.json').read_bytes())
        with (ROOT/f'{label}_prospective.json').open('rb') as stream:
            digest=hashlib.file_digest(stream,'sha256').hexdigest()
        if digest!=status['prospective_sha256'] or not status['byte_identical'] or status['soundness_violations']:
            raise ValueError(f'{label}: matching zero-violation audit required')
        with (ROOT/f'{label}_summary.csv').open(newline='') as stream:
            rows.extend({**r,'topic':k,'soundness_violations':0} for r in csv.DictReader(stream))
    from fractions import Fraction
    from b5_exact_log import Q, lb, outward
    n=4096
    step=Fraction(1,12*n)
    low=high=Fraction()
    for j in range(n+1):
        a=Fraction(1,4)+j*step
        q=2-3*a
        u,v=lb(q.numerator,q.denominator)
        if j:
            low+=Fraction(u,Q)*step/a
        if j<n:
            high+=Fraction(v,Q)*step/a
    x,y=lb(4,3),lb(3,2)
    loss=(Fraction(x[0]*y[0],Q*Q)-high,Fraction(x[1]*y[1],Q*Q)-low)
    bands=json.loads((ROOT/'b5_t3_prospective.json').read_bytes())['result']['bands']
    for band in bands:
        debit=1-Fraction(band['ambient_ratio'])
        rows.append({'experiment':'B5-T3-continuous-comparison','topic':3,'S':band['S'],
                     'continuous_sparse_integral_bounds':outward(loss),
                     'effective_normalization_bounds':outward((debit/loss[1],debit/loss[0])),
                     'numeric_enclosure_scale':10**12,'soundness_violations':0})
    assert {(x['family'],x['coupling']) for x in rows if x.get('family')}=={
        (x['family'],x['coupling']) for x in map(rail,FAMILIES)}
    csv_write(ROOT/'batch5_summary.csv',rows)
    return len(rows)
