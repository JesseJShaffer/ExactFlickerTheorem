"""Immutable upstream arithmetic, exact packing, and two-pass receipts."""
import ctypes as ct
from functools import lru_cache
import sys
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
UPSTREAM = ROOT.parent / 'Codex_GapPlacement_Batch1'
sys.path.insert(0, str(UPSTREAM))
from batch_common import (COUPLINGS, FAMILIES, SOURCE, audit_sieve, csv_write, cube_root,
                          donors, json_bytes, ls, m4, ray, source_fields)
from t1_wide_band_bipartite_scaling import CARRIERS, band_geometry, bip, prefix, slab_field
from t2_replay_stencil_and_clock_avoidance import RECORDS, SUPPLEMENTS

# This locally loaded implementation owns all Batch 2 outputs.
import argparse
import hashlib
import resource
import time


def rail(f):
    return {'family': f'E{f:02d}', 'coupling': COUPLINGS[f % 6]}


def run(topic, build, audit, config, smoke):
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--prospective-only', action='store_true')
    mode.add_argument('--audit', action='store_true')
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    if args.smoke:
        topic += '_smoke'
        config = smoke
    before = time.perf_counter()
    result, rows, inputs = build(config)
    receipt = json_bytes({'configuration': config, 'result': result})
    frozen = ROOT / f'{topic}_prospective.json'
    report = {'prospective_sha256': hashlib.sha256(receipt).hexdigest(),
              'build_seconds': round(time.perf_counter() - before, 3)}
    if args.audit:
        if frozen.read_bytes() != receipt:
            raise SystemExit(f'{topic}: prospective replay differs from the frozen bytes')
        report['byte_identical'] = True
        before = time.perf_counter()
        report.update(audit(inputs, result))
        report['audit_seconds'] = round(time.perf_counter() - before, 3)
        mode = 'audit'
    else:
        frozen.write_bytes(receipt)
        csv_write(ROOT / f'{topic}_summary.csv', rows)
        mode = 'run'
    report['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (ROOT / f'{topic}_{mode}.json').write_bytes(json_bytes(report))
    print(topic, report, flush=True)
    if report.get('soundness_violations', 0):
        raise SystemExit(1)


class Mpz(ct.Structure):
    _fields_ = [('allocated', ct.c_int), ('size', ct.c_int), ('limbs', ct.c_void_p)]


@lru_cache(maxsize=1)
def gmp():
    lib = ct.CDLL('libgmp.so.10')
    value = ct.POINTER(Mpz)
    for name, args in (
        ('init', [value]), ('clear', [value]), ('mul', [value, value, value]),
        ('import', [value, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, ct.c_void_p]),
        ('export', [ct.c_void_p, ct.POINTER(ct.c_size_t), ct.c_int, ct.c_size_t, ct.c_int, ct.c_size_t, value])
    ):
        f = getattr(lib, '__gmpz_' + name)
        f.argtypes = args
        f.restype = ct.c_void_p if name == 'export' else None
        setattr(lib, 'import_' if name == 'import' else name, f)
    return lib


def convolution(left, right, dtype=np.uint32):
    """Nonnegative exact convolution with a proved no-carry radix."""
    left = np.ascontiguousarray(left, dtype=dtype)
    right = np.ascontiguousarray(right, dtype=dtype)
    digits = left.itemsize
    max_coefficient = min(len(left), len(right)) * int(left.max()) * int(right.max())
    if max_coefficient >= 1 << (8 * digits):
        raise OverflowError('convolution coefficient exceeds the radix')
    lib = gmp()
    a, b, c = (Mpz() for _ in range(3))
    values = [ct.byref(x) for x in (a, b, c)]
    for x in values:
        lib.init(x)
    try:
        for x, arr in zip(values, (left, right)):
            lib.import_(x, len(arr), -1, digits, 0, 0, arr.ctypes.data)
        lib.mul(*[values[i] for i in (2, 0, 1)])
        out = np.zeros(len(left) + len(right) - 1, dtype=dtype)
        lib.export(out.ctypes.data, None, -1, digits, 0, 0, values[2])
    finally:
        for x in values:
            lib.clear(x)
    return out


def lpf_table(hi):
    """Arithmetic owner factors, including positive primes as their own factors."""
    table = np.arange(hi + 1, dtype=np.int32)
    for p in SOURCE(__import__('math').isqrt(hi)):
        v = table[p*p::p]
        unresolved = v == np.arange(p*p, hi+1, p)
        v[unresolved] = p
    return table


def omc(target, left, right, a0):
    """All six counts on one physical odd carrier, with chiral W."""
    overlap = left & right
    size, lower, upper, witness = len(left), int(left.sum()), int(right.sum()), int(overlap.sum())
    chirality = (1 if a0 % 4 == 1 else -1) * (int(overlap[::2].sum()) - int(overlap[1::2].sum()))
    return [target, size, lower, upper, lower-witness, size-lower-upper+witness, witness, chirality]


def write_unified_summary():
    """Build the cross-topic CSV only from frozen and independently audited inputs."""
    import csv
    import json
    from fractions import Fraction

    rows = []
    results = {}
    for topic in (1, 2, 3):
        stem = f'b2_t{topic}'
        receipt = (ROOT / f'{stem}_prospective.json').read_bytes()
        audit = json.loads((ROOT / f'{stem}_audit.json').read_bytes())
        if (not audit['byte_identical'] or audit['soundness_violations'] or
                hashlib.sha256(receipt).hexdigest() != audit['prospective_sha256']):
            raise ValueError(f'Topic {topic} requires a successful audit of its current frozen receipt')
        results[topic] = json.loads(receipt)['result']
        with (ROOT / f'{stem}_summary.csv').open(newline='') as stream:
            rows.extend({**r, 'topic': topic, 'soundness_violations': 0} for r in csv.DictReader(stream))
    for f in results[1]['frames']:
        for q,d in f['delta_max_tested_by_phase'].items():
            g, width = f['ordinary_g_through_anchor'], f['W_ext']
            rows.append({'experiment':'B2-T1-reset-comparator','topic':1,'factorial':f['factorial'],
                         'modulus':q,'delta_max_tested':d,'ordinary_g':g,'W_ext':width,'W_c':f['W_c'],
                         'delta_over_g':str(Fraction(d,g)),'delta_over_W_ext':str(Fraction(d,width)),
                         'soundness_violations':0})
    for r in results[1]['rails']:
        for p in r['projections']:
            rows.append({'experiment':'B2-T1-projection','topic':1,
                         **{k:r[k] for k in ('factorial','delta','family','coupling')},
                         **{k:p[k] for k in ('projection','cut','rho_display','D_B_over_D_M',
                                            'H4_pass','signed_M4_pass','second_transfer_pass')},
                         'soundness_violations':0})
    for d in results[2]['legendre']:
        for r in d['shells']:
            rows.append({'experiment':'B2-T2B-shell','topic':2,'center':d['center'],'pivot':r['S'],
                         'lo':r['lo'],'hi':r['hi'],'whole':r['whole'],'exact':r['H1'],'Tz_lo':r['rough'],
                         'S1_hi':r['raw_strikes'],'total_mass':r['bip_edges'],'soundness_violations':0})
    h = results[3]['harmonic']
    rows.append({'experiment':'B2-T3A-harmonic-law','topic':3,'pivot':h['M'],
                 **{k:h[k] for k in ('pairs','e1_count','e1_ordinary','e1_cancel_both','higher_exponent')},
                 'soundness_violations':0})
    assert {(r['family'],r['coupling']) for r in rows if r.get('family')} == {
        (f'E{f:02d}',COUPLINGS[f%6]) for f in FAMILIES}
    csv_write(ROOT / 'batch2_summary.csv',rows)
    return len(rows)
