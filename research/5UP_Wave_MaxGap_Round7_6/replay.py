#!/usr/bin/env python3
"""Deterministic staged R76 replay; only verifier opens physical source census."""
import hashlib
import json
import subprocess
import sys
import tempfile
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TOOL = ROOT / 'inputs/Borma_Round7_5_Toolkit'
STAGES = {
    'gold_small': [('gold', 518400, 127), ('gold', 518400, 251), ('gold', 10000000, 127), ('gold', 10000000, 251), ('gold', 9999870, 251)],
    'gold_large_251': [('gold', 100000000, 251)],
    'gold_large_467': [('gold', 100000000, 467)],
    'wide100k': [('wide', 100000, k, 1) for k in (5, 6, 7)],
    'wide1m': [('wide', 1000000, k, 1) for k in (5, 6, 7)],
    'wide2m': [('wide', 2000000, k, 1) for k in (5, 6, 7)],
}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def emit(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, indent=2) + '\n')

def read(path):
    return json.loads(path.read_text())

def custody():
    archive = ROOT / 'inputs/Round7_5_1_original.zip'
    with zipfile.ZipFile(archive) as z:
        prefix = '5UP_Wave_MaxGap_Round7_5_1/'
        manifest = z.read(prefix + 'SHA256SUMS.txt').decode()
        checked = 0
        for row in manifest.splitlines():
            h, name = row.split(maxsplit=1)
            assert digest(z.read(prefix + name.removeprefix('./'))) == h
            checked += 1
        assert checked == 107
        for source, dest in (
            ('sources/r75_carrier_generalized.inc', 'sources/r75_carrier_generalized.inc'),
            ('receipts/pass1/m3mask_10000000_251_FORECAST.json', 'inputs/R751_N10M_z251_M3_FORECAST.json'),
            ('receipts/pass1/wide_1000000_FORECAST.json', 'inputs/R751_N1M_WIDE_FORECAST.json'),
            ('receipts/pass1/wide_1000000_POSTOPEN.json', 'inputs/R751_N1M_WIDE_POSTOPEN.json'),
        ):
            assert z.read(prefix + source) == (ROOT / dest).read_bytes()
    count = 0
    for row in (TOOL / 'SHA256SUMS.txt').read_text().splitlines():
        h, name = row.split(maxsplit=1)
        assert digest((TOOL / name).read_bytes()) == h
        count += 1
    return {'r751_manifest_verified': checked, 'toolkit_manifest_verified': count,
            'archive_sha256': digest(archive.read_bytes()), 'copied_inputs_byte_identical': True}

def compile_sources(build):
    build.mkdir(parents=True, exist_ok=True)
    for source, output in [('r76.cpp', 'r76'), ('postopen76.cpp', 'ref76')]:
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        str(ROOT / 'sources' / source), '-o', str(build / output)], check=True)

def key(case):
    return '_'.join(str(i) for i in case[:3])

def compare(case, f, a):
    m = f['metrics']
    assert m['target_label_queries'] == 0
    if case[0] == 'gold':
        for x in ('V', 'minus_raw_hits', 'plus_raw_hits', 'minus_max_proper_sources', 'plus_max_proper_sources', 'pair_sum', 'D_same_left', 'D_same_right', 'D_both_change', 'diagonal_credit'):
            assert m[x] == a[x], (case, x, m[x], a[x])
        for x, y in [('minus_source_union', 'actual_minus_composites'), ('plus_source_union', 'actual_plus_composites'), ('grouped_exact_credit', 'actual_overlap'), ('D3_ub', 'D3_exact')]:
            assert m[x] == a[y], (case, x, m[x], a[y])
        assert m['minus_cap'] >= a['actual_minus_composites'] and m['plus_cap'] >= a['actual_plus_composites']
        assert m['credit_min'] <= a['actual_overlap'] and m['floor'] <= a['actual_oncarrier_G'] and m['grouped_exact_floor'] <= a['actual_oncarrier_G']
        if m['semiprime_regime']:
            assert m['D3_ub'] == 0 and m['credit_min'] == a['actual_overlap']
        if case[1:] == (10000000, 251):
            prev = read(ROOT / 'inputs/R751_N10M_z251_M3_FORECAST.json')
            assert f['ordinal_operations']['matched_R751_remaining_head_tests'] == prev['operations']['remaining_head_tests'] == 4474386
            assert m['minus_cap'] == prev['metrics']['minus_reflected_cap'] and m['plus_cap'] == prev['metrics']['plus_reflected_cap']
        return {'overcredit_count': 0, 'floor_overshoot': 0, 'exact_overlap': m['credit_min'] == a['actual_overlap'], 'grouped_overlap_exact': True, 'checks_passed': True}
    for x in ('R', 'raw_divisor_hits', 'raw_subcurved_hits', 'raw_curved_hits', 'three_distinct_proper_sources'):
        assert m[x] == a[x], (case, x, m[x], a[x])
    for x, y in [('D_min_disjoint_destination_pairs', 'actual_disjoint_destination_credit'), ('D_min_low_low', 'actual_canonical_low_low'), ('D_min_low_high', 'actual_canonical_low_high'), ('star_debit_credit', 'actual_duplicate_mass'), ('star_low_low', 'actual_star_low_low'), ('star_low_high', 'actual_star_low_high')]:
        assert m[x] == a[y], (case, x, m[x], a[y])
    assert m['floor_with_D_min'] <= a['actual_PA'] == m['floor_with_star']
    assert a['max_curved_sources'] <= 1
    assert bool(m['strict_non_aliasing']) == (m['W'] < m['U'] - m['L'])
    return {'overcredit_count': 0, 'floor_overshoot': 0, 'exact_star_credit': True, 'checks_passed': True}

def stage(build, pass_name, name):
    start = time.monotonic_ns()
    directory = ROOT / 'receipts' / pass_name
    directory.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        temp = Path(d)
        frozen = {}
        for c in STAGES[name]:
            k = key(c)
            path = temp / (k + '_forecast.ledger')
            out = subprocess.check_output([str(build / 'r76'), *map(str, c), str(path)], timeout=24)
            f = json.loads(out)
            f['forecast_ledger_sha256'] = digest(path.read_bytes())
            f['forecast_ledger_bytes'] = path.stat().st_size
            dest = directory / (k + '_FORECAST.json')
            emit(dest, f)
            frozen[k] = digest(dest.read_bytes())
        emit(directory / (name + '_FROZEN.json'), frozen)
        results = {}
        for c in STAGES[name]:
            k = key(c)
            dest = directory / (k + '_FORECAST.json')
            assert digest(dest.read_bytes()) == frozen[k]
            f = read(dest)
            path = temp / (k + '_postopen.ledger')
            a = json.loads(subprocess.check_output([str(build / 'ref76'), *map(str, c), str(path)], timeout=24))
            assert path.read_bytes() == (temp / (k + '_forecast.ledger')).read_bytes(), k
            assert digest(path.read_bytes()) == f['forecast_ledger_sha256']
            a['postopen_ledger_sha256'] = digest(path.read_bytes())
            a['postopen_ledger_bytes'] = path.stat().st_size
            emit(directory / (k + '_POSTOPEN.json'), a)
            results[k] = compare(c, f, a)
            results[k]['witness_ledger_byte_identical'] = True
        emit(directory / (name + '_VERIFIED.json'), results)
    elapsed = time.monotonic_ns() - start
    assert elapsed < 25000000000, (name, elapsed)
    timing = ROOT / 'receipts' / 'timing'
    timing.mkdir(exist_ok=True)
    emit(timing / (pass_name + '_' + name + '.json'), {'elapsed_nanoseconds': elapsed})
    print(pass_name, name, len(results), elapsed, flush=True)

def finish():
    a = ROOT / 'receipts/pass1'
    b = ROOT / 'receipts/pass2'
    names = sorted(p.name for p in a.glob('*.json'))
    assert names == sorted(p.name for p in b.glob('*.json'))
    expected = 2 * sum(len(v) for v in STAGES.values()) + 2 * len(STAGES)
    assert len(names) == expected
    for name in names:
        assert (a / name).read_bytes() == (b / name).read_bytes(), name
    timing = [read(p)['elapsed_nanoseconds'] for p in (ROOT / 'receipts/timing').glob('*.json')]
    assert len(timing) == 2 * len(STAGES) and max(timing) < 25000000000
    emit(ROOT / 'REPLAY_RECEIPT.json', {'replay_byte_identical_pass': True, 'identical_json_receipts': len(names), 'per_stage_limit_nanoseconds': 25000000000, 'stage_count_per_pass': len(STAGES), 'maximum_stage_nanoseconds': max(timing), 'timing_excluded_from_byte_identity': True, 'receipt_sha256': {n: digest((a / n).read_bytes()) for n in names}})
    emit(ROOT / 'VERIFICATION_RECEIPT.json', {'custody': custody(), 'goldbach_cases': 7, 'wide_shell_cases': 9, 'independent_address_ledger_matches': 16, 'overcredit_count': 0, 'floor_overshoot_count': 0, 'forecast_target_label_queries': 0, 'forecast_source_incidence_census_materialized': True, 'passed': True})
    print('verified identical receipts', len(names))

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'custody':
        print(json.dumps(custody(), sort_keys=True))
    elif mode == 'build':
        compile_sources(Path(sys.argv[2]).resolve())
    elif mode == 'finish':
        finish()
    else:
        assert mode in ('pass1', 'pass2')
        stage(Path(sys.argv[2]).resolve(), mode, sys.argv[3])
