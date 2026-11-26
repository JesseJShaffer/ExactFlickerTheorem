"""Shared discrete arithmetic and two-pass receipt handling. Requires NumPy."""
import argparse
import csv
import hashlib
import json
import resource
import time
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

import numpy as np

ROOT = Path(__file__).resolve().parent
FAMILIES = (0, 2, 4, 6, 8, 10)
COUPLINGS = {0: 'W-+', 2: 'W++', 4: 'W--'}
WHEELS = (210, 2310, 30030)
WHEEL = np.gcd(np.arange(30030), 30030) == 1
SOURCE = run_path(str(ROOT.parent / '5UP_FirstIncidence_ExactOwner_Research_v1.py'))['wave_primes_through']


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m**3 <= n:
            lo = m
        else:
            hi = m - 1
    return lo


def ray(lo, hi, step, onset):
    n = -(-max(lo, onset) // step) * step
    n += step * (n % 2 == 0)
    return slice((n - lo) // 2, (hi - lo) // 2 + 1, step)


def source_fields(lo, hi, early, split=None, owners=False):
    lo |= 1
    size = max(0, (hi - lo) // 2 + 1)
    rough = np.ones(size, dtype=bool)
    mid = np.zeros(size, dtype=np.int8)
    high = np.zeros_like(mid)
    owner = np.zeros(size, dtype=np.int32) if owners else None
    for p in SOURCE(isqrt(hi)):
        if p == 2:
            continue
        seg = ray(lo, hi, p, p*p)
        if owners:
            view = owner[seg]
            view[view == 0] = p
        if p <= early:
            rough[seg] = False
        elif split is None or p <= split:
            mid[seg] += 1
        else:
            high[seg] += 1
    return lo, rough, mid, high, owner


def donors(lo, hi, odd=True):
    # Native lower-arm source. For a stencil use the range only after declaring
    # that its upper membership is the guarded divisor exclusion certificate.
    lo, _, _, _, owner = source_fields(max(3, lo), hi, 0, owners=True)
    a = np.flatnonzero(owner == 0) * 2 + lo
    if not odd and lo <= 3 and hi >= 2:
        a = np.r_[2, a]
    return a


def audit_sieve(lo, hi):
    """Independent conventional Eratosthenes on a full-cardinal segment."""
    horizon = isqrt(hi)
    base = bytearray(b'\1') * (horizon + 1)
    base[:2] = b'\0\0'
    for p in range(2, isqrt(horizon) + 1):
        if base[p]:
            base[p*p::p] = b'\0' * ((horizon-p*p)//p + 1)
    out = np.ones(hi-lo+1, dtype=bool)
    if lo <= 1:
        out[:2-lo] = False
    for p, alive in enumerate(base):
        if alive:
            start = max(p*p, lo + (-lo % p))
            if start <= hi:
                out[start-lo::p] = False
    return out


def ls(values):
    n = len(values)
    if not n:
        return None
    s = sum(values)
    q = sum(x*x for x in values)
    d = isqrt((n-1)*(n*q-s*s))
    return -((d-s)//n)


def m4(values):
    n = len(values)
    if not n:
        return None
    total = sum(values)
    d = isqrt(isqrt(sum((n*x-total)**4 for x in values)))
    return -((d-total)//n)


def floor_summary(values):
    return {
        'minimum': min(values), 'count': len(values), 'sum': sum(values),
        'square_sum': sum(x*x for x in values), 'ls2': ls(values), 'm4': m4(values),
        **{f'mod{p}_{name}': min(fn(values[r::p]) for r in range(min(p, len(values))))
           for p in (5,7,11,35) for name, fn in (('ls2', ls), ('m4', m4))},
        **{f'mod{p}_minimum_cell': len(values)//min(p,len(values)) for p in (5,7,11,35)},
    }


def csv_write(path, rows):
    keys = list(dict.fromkeys(key for row in rows for key in row))
    with path.open('w', newline='') as file:
        writer = csv.DictWriter(file, fieldnames=keys)
        writer.writeheader()
        writer.writerows(rows)


def json_bytes(obj):
    return (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode()


def run_topic(topic, build, audit, defaults, small=None):
    parser = argparse.ArgumentParser()
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--prospective-only', action='store_true')
    modes.add_argument('--audit', action='store_true')
    parser.add_argument('--smoke', action='store_true')
    args = parser.parse_args()
    config = small if args.smoke else defaults
    name = topic + ('_smoke' if args.smoke else '')
    start = time.perf_counter()
    result, rows, inputs = build(config)
    receipt = json_bytes({'configuration': config, 'result': result})
    frozen = ROOT / f'{name}_prospective.json'
    sha = hashlib.sha256(receipt).hexdigest()
    build_time = time.perf_counter() - start
    status = {'command': Path(__import__('sys').argv[0]).name + (' --audit' if args.audit else ' --prospective-only') + (' --smoke' if args.smoke else ''),
              'prospective_sha256': sha, 'build_seconds': round(build_time,3)}
    if args.audit:
        assert frozen.read_bytes() == receipt, f'Prospective replay differs for {topic}'
        status['byte_identical'] = True
        verified = audit(inputs, result)
        status.update(verified, audit_seconds=round(time.perf_counter()-start-build_time,3))
        (ROOT / f'{name}_audit.json').write_bytes(json_bytes(status))
    else:
        frozen.write_bytes(receipt)
        csv_write(ROOT / f'{name}_summary.csv', rows)
        (ROOT / f'{name}_run.json').write_bytes(json_bytes(status))
    status['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (ROOT / f'{name}_{"audit" if args.audit else "run"}.json').write_bytes(json_bytes(status))
    print(topic, {k:v for k,v in status.items() if k!='yield_audit_rows'}, flush=True)
