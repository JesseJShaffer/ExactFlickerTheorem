#!/usr/bin/env python3
"""R77 deterministic staged replay. New forecast runs before separate reference."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile
import time
import zipfile

ROOT = Path(__file__).resolve().parent
STAGES = {
    'gold_small': [('gold', 518400, 127), ('gold', 518400, 251), ('gold', 10000000, 127), ('gold', 10000000, 251), ('gold', 9999870, 251)],
    'gold_large_251': [('gold', 100000000, 251)],
    'gold_large_467': [('gold', 100000000, 467)],
    'wide_small': [('wide', 100000, 5), ('wide', 100000, 6), ('wide', 100000, 7), ('wide', 1000000, 6), ('wide', 1000000, 7), ('wide', 2000000, 7)],
    'wide5m': [('wide', 5000000, 7)],
    'wide10m': [('wide', 10000000, 7)],
    'micro_domain': [('micro', 100000, 7), ('micro', 1000000, 7), ('micro', 10000000, 7)],
}

def sha(x):
    return hashlib.sha256(x).hexdigest()

def emit(p, d):
    p.write_text(json.dumps(d, sort_keys=True, indent=2) + '\n')

def read(p):
    return json.loads(p.read_text())

def custody():
    archive = ROOT / 'inputs/Round7_6_original.zip'
    with zipfile.ZipFile(archive) as z:
        prefix = '5UP_Wave_MaxGap_Round7_6/'
        manifest = z.read(prefix + 'SHA256SUMS.txt').decode()
        count = 0
        for line in manifest.splitlines():
            digest, path = line.split(maxsplit=1)
            assert sha(z.read(prefix + path.removeprefix('./'))) == digest
            count += 1
        assert count == 136
    kit = ROOT / 'inputs/Borma_Round7_5_Toolkit'
    k = 0
    for line in (kit / 'SHA256SUMS.txt').read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        assert sha((kit / path.removeprefix('./')).read_bytes()) == digest
        k += 1
    assert k == 18
    return {'round76_manifest_matches': count, 'toolkit_manifest_matches': k, 'round76_archive_sha256': sha(archive.read_bytes())}

def build(directory):
    directory.mkdir(parents=True, exist_ok=True)
    for name, src in [('r77', 'r77.cpp'), ('ref77', 'postopen77.cpp')]:
        subprocess.run(['g++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror', '-Wno-unused-function', str(ROOT / 'sources' / src), '-o', str(directory / name)], check=True, timeout=24)

def invoke(exe, args):
    return json.loads(subprocess.check_output([str(exe), *map(str, args)], timeout=24))

def key(c):
    return '_'.join(map(str, c))

def forecast(exe, c):
    mode, n, z = c
    if mode == 'micro':
        return None
    if mode == 'gold':
        f = invoke(exe, [mode, n, z, 16])
        if n <= 10000000 and z in (127, 251):
            f['packed'] = invoke(exe, ['packed', n, z, 16])
            if n != 9999870:
                f['ranktile'] = invoke(exe, ['ranktile', n, z, 16])
        return f
    if n >= 5000000:
        f = invoke(exe, [mode, n, z, 0])
        raw = invoke(exe, ['wideraw', n, z, 1])
        f['raw_stage'] = raw
        for k in ('R', 'raw', 'raw_curved'):
            f['metrics'][k] = raw['metrics'][k]
        f['metrics']['floor'] = f['metrics']['R'] + f['metrics']['star_credit'] - f['metrics']['raw']
        return f
    return invoke(exe, [mode, n, z, 1])

def compare(c, f, a):
    mode, n, z = c
    if mode == 'micro':
        vals = {100000: (64, 47), 1000000: (206, 144), 10000000: (517, 345)}
        actual = (a['R'] - a['raw_curved_hits'], a['R'] - a['raw_divisor_hits'])
        assert actual == vals[n]
        return {'bandII_clearance_matches_report': True, 'raw_floor_matches_report': True, 'actual_PA': a['actual_PA'], 'raw_bandII': a['raw_curved_hits'], 'full_report_definition_verified': False}
    m = f['metrics']
    assert m['target_label_queries'] == 0
    if mode == 'wide':
        for x, y in [('R', 'R'), ('raw', 'raw_divisor_hits'), ('raw_curved', 'raw_curved_hits'), ('star_credit', 'actual_duplicate_mass'), ('star_low_low', 'actual_star_low_low'), ('star_low_high', 'actual_star_low_high'), ('three_distinct', 'three_distinct_proper_sources'), ('floor', 'actual_PA')]:
            assert m[x] == a[y], (c, x, m[x], a[y])
        assert m['credit_destination_products_materialized'] == 0
        assert m['three_distinct'] + m['two_distinct_repeated'] == a['actual_disjoint_destination_credit']
        assert a['max_curved_sources'] <= 1
        return {'exact_PA': True, 'exact_star_credit': True, 'overcredit_count': 0}
    for x, y in [('V', 'V'), ('minus_raw', 'minus_raw_hits'), ('plus_raw', 'plus_raw_hits'), ('minus_owner_union', 'actual_minus_composites'), ('plus_owner_union', 'actual_plus_composites'), ('raw_pair_mass', 'pair_sum'), ('canonical_overlap', 'actual_overlap'), ('floor', 'actual_oncarrier_G')]:
        assert m[x] == a[y], (c, x, m[x], a[y])
    assert f['owner_block_mass'] == a['owner_block_mass']
    if m['semiprime_regime']:
        assert m['canonical_diagonal'] == a['diagonal_credit']
    assert m['physical_destination_products_materialized'] == 0
    for route in ('packed', 'ranktile'):
        if route not in f:
            continue
        q = f[route]
        for k in ('V', 'minus_owner_union', 'plus_owner_union'):
            assert q['metrics'][k] == m[k]
        for k, v in q['tile_pigeonhole'].items():
            if k.startswith('credit_odd_slots_'):
                assert a[k] == v <= m['canonical_overlap'], (c, route, k, v, a[k])
        if route == 'packed':
            assert q['owner_block_mass'] == a['owner_block_mass']
        else:
            for k, v in q['tile_pigeonhole'].items():
                if k.startswith('strict_multi_hit_source_credit_'):
                    assert v == 0
    return {'exact_G': True, 'exact_owner_block_histogram': True, 'overcredit_count': 0, 'packed_verified': 'packed' in f, 'ranktile_verified': 'ranktile' in f}

def stage(directory, passname, name):
    start = time.monotonic_ns()
    dest = ROOT / 'receipts' / passname
    dest.mkdir(parents=True, exist_ok=True)
    frozen = {}
    for c in STAGES[name]:
        f = forecast(directory / 'r77', c)
        if f is not None:
            p = dest / (key(c) + '_FORECAST.json')
            emit(p, f)
            frozen[key(c)] = sha(p.read_bytes())
    emit(dest / (name + '_FROZEN.json'), frozen)
    out = {}
    with tempfile.TemporaryDirectory() as d:
        for c in STAGES[name]:
            mode, n, z = c
            p = dest / (key(c) + '_FORECAST.json')
            f = None
            if mode != 'micro':
                assert sha(p.read_bytes()) == frozen[key(c)]
                f = read(p)
            args = [mode, n, z] if mode == 'gold' else [mode, n, z, 0]
            a = invoke(directory / 'ref77', [*args, str(Path(d) / 'postopen.ledger')])
            emit(dest / (key(c) + '_POSTOPEN.json'), a)
            out[key(c)] = compare(c, f, a)
    emit(dest / (name + '_VERIFIED.json'), out)
    elapsed = time.monotonic_ns() - start
    timing = ROOT / 'receipts/timing'
    timing.mkdir(exist_ok=True)
    emit(timing / (passname + '_' + name + '.json'), {'elapsed_nanoseconds': elapsed})
    print(passname, name, len(out), elapsed, flush=True)

def finish():
    a = ROOT / 'receipts/pass1'
    b = ROOT / 'receipts/pass2'
    names = sorted(p.name for p in a.glob('*.json'))
    assert names == sorted(p.name for p in b.glob('*.json'))
    expected = 2 * sum(len(c) for c in STAGES.values()) - len(STAGES['micro_domain']) + 2 * len(STAGES)
    assert len(names) == expected
    for name in names:
        assert (a / name).read_bytes() == (b / name).read_bytes(), name
    t = [read(p)['elapsed_nanoseconds'] for p in (ROOT / 'receipts/timing').glob('*.json')]
    assert len(t) == 2 * len(STAGES)
    emit(ROOT / 'REPLAY_RECEIPT.json', {'replay_byte_identical_pass': True, 'identical_json_receipts': len(names), 'max_stage_nanoseconds': max(t), 'all_stages_under_25s': max(t) < 25000000000, 'timings_excluded': True, 'hashes': {n: sha((a / n).read_bytes()) for n in names}})
    emit(ROOT / 'VERIFICATION_RECEIPT.json', {'custody': custody(), 'goldbach_cases': 7, 'wide_shell_cases': 8, 'micro_domain_cases': 3, 'independent_owner_block_histograms': 7, 'overcredit_violations': 0, 'forecast_target_label_queries': 0, 'uniform_all_N_legendre_closed': False, 'uniform_all_E_goldbach_closed': False, 'passed': True})
    print('identical deterministic receipts', len(names))

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'custody':
        print(json.dumps(custody(), sort_keys=True))
    elif mode == 'build':
        build(Path(sys.argv[2]).resolve())
    elif mode == 'finish':
        finish()
    else:
        assert mode in ('pass1', 'pass2')
        stage(Path(sys.argv[2]).resolve(), mode, sys.argv[3])
