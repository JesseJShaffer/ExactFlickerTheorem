"""Batch 3 custody, packed receipts, and immutable Batch 1/2 imports."""
import argparse
import base64
import ctypes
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
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'Codex_GapPlacement_Batch2'))
from b2_common import (CARRIERS, FAMILIES, SOURCE, SUPPLEMENTS, RECORDS, audit_sieve, band_geometry,
                       bip, convolution, cube_root, csv_write, donors, lpf_table, ls, m4, omc,
                       prefix, rail, ray, slab_field, source_fields)


def packed(arr):
    a=np.ascontiguousarray(arr, dtype='<i8')
    data=a.tobytes()
    return {'shape':list(a.shape),'dtype':'<i8','raw_sha256':hashlib.sha256(data).hexdigest(),
            'codec':'base64+zlib','data':base64.b64encode(zlib.compress(data,1)).decode('ascii')}


def unpack(obj):
    data=zlib.decompress(base64.b64decode(obj['data']))
    assert hashlib.sha256(data).hexdigest()==obj['raw_sha256']
    return np.frombuffer(data,dtype=obj['dtype']).reshape(obj['shape'])


def native(name):
    source=ROOT/f'{name}.cpp'
    binary=ROOT/f'{name}.so'
    if not binary.exists() or binary.stat().st_mtime_ns<source.stat().st_mtime_ns:
        env=dict(os.environ,TMPDIR=str(ROOT))
        staged=binary.with_suffix('.building.so')
        subprocess.run(['g++','-std=c++17','-O3','-fopenmp','-fPIC','-shared',str(source),'-o',str(staged)],
                       check=True,env=env)
        staged.replace(binary)
    return ctypes.CDLL(str(binary))


def array_type(dtype):
    return np.ctypeslib.ndpointer(dtype=dtype, flags='C_CONTIGUOUS')


def run(topic, build, audit, defaults, smoke):
    parser=argparse.ArgumentParser()
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--prospective-only',action='store_true')
    group.add_argument('--audit',action='store_true')
    parser.add_argument('--smoke',action='store_true')
    if 'prefix' in defaults:
        parser.add_argument('--prefix',type=int,choices=(250_000_000,500_000_000))
    args=parser.parse_args()
    config=dict(smoke if args.smoke else defaults)
    if getattr(args,'prefix',None):
        config['prefix']=args.prefix
    stem=topic+('_smoke' if args.smoke else '')
    frozen=ROOT/f'{stem}_prospective.json'
    t=time.perf_counter()
    result,rows,state=build(config)
    receipt=(json.dumps({'configuration':config,'result':result},sort_keys=True,separators=(',',':'))+'\n').encode()
    meta={'receipt_sha256':hashlib.sha256(receipt).hexdigest(),'prospective_build_seconds':round(time.perf_counter()-t,3)}
    if args.audit:
        if frozen.read_bytes()!=receipt:
            raise SystemExit(f'{stem}: prospective replay differed from frozen bytes')
        meta['byte_identical']=True
        t=time.perf_counter()
        meta.update(audit(config,result,state),audit_seconds=round(time.perf_counter()-t,3))
        label='audit'
    else:
        frozen.write_bytes(receipt)
        csv_write(ROOT/f'{stem}_summary.csv',rows)
        label='run'
    meta['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (ROOT/f'{stem}_{label}.json').write_text(json.dumps(meta,indent=2,sort_keys=True)+'\n')
    print(stem,label,meta,flush=True)
    assert meta.get('soundness_violations',0)==0


def write_unified_summary():
    """Combine only receipts with matching independent audit hashes."""
    import csv
    rows=[]
    for topic in (1,2,3):
        stem=f'b3_t{topic}'
        audit=json.loads((ROOT/f'{stem}_audit.json').read_bytes())
        with (ROOT/f'{stem}_prospective.json').open('rb') as stream:
            sha=hashlib.file_digest(stream,'sha256').hexdigest()
        if sha!=audit['receipt_sha256'] or not audit['byte_identical'] or audit['soundness_violations']:
            raise ValueError(f'{stem} requires a successful audit of its current prospective bytes')
        with (ROOT/f'{stem}_summary.csv').open(newline='') as stream:
            rows.extend({**r,'topic':topic,'soundness_violations':0} for r in csv.DictReader(stream))
    scale=json.loads((ROOT/'b3_t2_prospective.json').read_bytes())['result']['legendre']
    rows.append({'experiment':'B3-T2-Legendre-block','topic':2,'pivot':scale['center'],'clip_width':scale['clip_width'],
                 'whole_shells':scale['whole_shells'],'exact_minimum':scale['exact_minimum'],
                 'LS2':scale['LS2'],'M4':scale['M4'],'dense_clip_fraction':scale['dense_clip_fraction'],
                 'dense_ambient_fraction':scale['dense_ambient_fraction'],'soundness_violations':0})
    catalogue=json.loads((ROOT/'b3_t3_prospective.json').read_bytes())['result']
    for record in catalogue['catalogue_thresholds']:
        rows.append({'experiment':'B3-T3-minimal-span','topic':3,**record,'soundness_violations':0})
    for k in (1,2):
        for alpha in ('1','3/2','2'):
            policies=[p for r in catalogue['stencils'] for p in r['policies'] if p['quota']==k and p['alpha']==alpha]
            rows.append({'experiment':'B3-T3-stencil-rollup','topic':3,'quota':k,'alpha':alpha,
                         'records_covered':sum(not p['holes'] for p in policies),
                         'uncovered_shifts':sum(p['holes'] for p in policies),'max_donors':max(p['size'] for p in policies),
                         'max_span':max(p['span'] for p in policies),
                         'positive_rcap_shifts':sum(p['rcap_positive_lags'] for p in policies),
                         'soundness_violations':0})
    assert {(r['family'],r['coupling']) for r in rows if r.get('family')}=={
        (r['family'],r['coupling']) for r in map(rail,FAMILIES)}
    csv_write(ROOT/'batch3_summary.csv',rows)
    return len(rows)
