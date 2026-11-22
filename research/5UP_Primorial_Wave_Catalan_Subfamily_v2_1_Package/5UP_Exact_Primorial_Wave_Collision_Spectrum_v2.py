#!/usr/bin/env python3
"""5UP exact two-source primorial-wave collision spectrum.

Given a known start p, width g, primorial W and two external source primes,
compute exact raw divisibility coverage across all CRT phases k modulo q1*q2.
No polynomial expansion, probabilistic primality, or numerical approximation is
used for coverage counts. Composite labeling requires the square-onset guard.

This tests source-wave arithmetic, not first-occurrence certification.
"""
from __future__ import annotations
import argparse
import csv
import json
import math
import statistics
from fractions import Fraction
from pathlib import Path


def phase_spectrum(p: int, g: int, W: int, q1: int, q2: int) -> dict:
    if not (p >= 2 and g >= 2 and W >= 2 and q1 > 1 and q2 > 1):
        raise ValueError('positive physical positions, gap, wheel and source moduli required')
    if q1 == q2 or math.gcd(q1 * q2, W) != 1 or math.gcd(q1, q2) != 1:
        raise ValueError('sources must be distinct, coprime, and external to W')
    a = p % W
    k = p // W
    mod = q1 * q2
    open_offsets = [a + t for t in range(1, g) if math.gcd(a + t, W) == 1]
    h1 = [0] * q1
    h2 = [0] * q2
    h12 = [0] * mod
    for u in open_offsets:
        h1[u % q1] += 1
        h2[u % q2] += 1
        h12[u % mod] += 1

    counts = [h1[-phase * W % q1] + h2[-phase * W % q2]
              - h12[-phase * W % mod] for phase in range(mod)]
    admissible = [(i, c) for i, c in enumerate(counts) if all(
        (i * W + a + off) % q != 0
        for q in (q1, q2) for off in (0, g))]
    phase = k % mod
    actual = counts[phase]
    expected = Fraction(len(open_offsets) * (q1 + q2 - 1), mod)
    assert sum(counts) == len(counts) * expected
    if admissible:
        cond_vals = [v for _, v in admissible]
        cond_mean = Fraction(sum(cond_vals), len(cond_vals))
        favorability = (sum(v < actual for v in cond_vals)
                        + Fraction(sum(v == actual for v in cond_vals), 2)) / len(cond_vals)
    else:
        cond_mean = None
        favorability = None
    return {
        'p_start': str(p), 'gap_g': g, 'W': W, 'q1': q1, 'q2': q2,
        'p_mod_W': a, 'wave_index_k_mod_q1q2': phase,
        'physical_q1_stride': q1, 'fixed_rail_q1_return': q1 * W,
        'physical_q2_stride': q2, 'fixed_rail_q2_return': q2 * W,
        'joint_phase_period_in_waves': mod, 'joint_phase_period_physical': mod * W,
        'W_open_interior': len(open_offsets), 'observed_new_q_strikes': actual,
        'observed_remaining': len(open_offsets) - actual,
        'unconditional_exact_mean': float(expected),
        'unconditional_exact_mean_fraction': str(expected),
        'unconditional_phase_std': statistics.pstdev(counts),
        'unconditional_phase_min': min(counts),
        'unconditional_phase_max': max(counts),
        'unconditional_z': ((actual - float(expected)) / statistics.pstdev(counts)) if len(set(counts)) > 1 else 0.0,
        'endpoint_admissible_phase_count': len(admissible),
        'endpoint_admissible_actual': any(i == phase for i, _ in admissible),
        'conditional_exact_mean': float(cond_mean) if cond_mean is not None else None,
        'conditional_exact_mean_fraction': str(cond_mean) if cond_mean is not None else None,
        'conditional_favorability': float(favorability) if favorability is not None else None,
        # Source q strikes can be promoted to composite first-owner hits on a
        # W-prefix-safe carrier only after the actual square-onset frontier.
        'whole_interior_beyond_both_square_onsets': p + 1 >= max(q1*q1, q2*q2),
    }


def run_data(input_files: list[Path], output: Path) -> None:
    output.mkdir(parents=True, exist_ok=True)
    records = []
    for file in input_files:
        with file.open(newline='') as f:
            for row in csv.DictReader(f):
                res = phase_spectrum(*(int(row[x]) for x in ('p_start','gap_g','W','q1','q2')))
                res['dataset'] = file.name
                assert res['W_open_interior'] == int(row['W_open_interior'])
                assert res['observed_new_q_strikes'] == int(row['new_q_placements'])
                assert res['observed_remaining'] == int(row['remaining_after_two_q'])
                assert res['endpoint_admissible_phase_count'] == int(row['admissible_joint_phases'])
                assert abs(res['conditional_exact_mean'] - float(row['joint_closure_mean_null'])) < 1e-6
                assert abs(res['conditional_favorability'] - float(row['joint_closure_favorability'])) < 1e-6
                assert res['endpoint_admissible_actual']
                records.append(res)
    dst = output/'exact_two_clock_spectrum.csv'
    with dst.open('w',newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(records[0].keys()))
        w.writeheader()
        w.writerows(records)
    # High-scale checkpoints intentionally repeat some of the archived first
    # occurrences. Do not count these as independent statistical observations.
    uniques = {}
    for row in records:
        uniques[(row['p_start'], row['gap_g'], row['W'])] = row
    unique_rows = list(uniques.values())
    summary = {
        'source_datasets': [str(p) for p in input_files],
        'exact_replays': len(records),
        'unique_gap_stage_records': len(unique_rows),
        'repeated_checkpoints': len(records) - len(unique_rows),
        'all_rows_matched': True,
        'per_wheel_unique': {
            str(W): {
                'records': len(rows),
                'mean_unconditional_z': statistics.mean(float(x['unconditional_z']) for x in rows),
                'mean_conditional_favorability': statistics.mean(float(x['conditional_favorability']) for x in rows),
            }
            for W in sorted({int(x['W']) for x in unique_rows})
            for rows in [[x for x in unique_rows if int(x['W']) == W]]
        },
        'meaning': 'Exact modular occupancy replay, not an exclusion or first-incidence certificate.',
    }
    (output/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
    print('CSV:',dst)


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--first-wave',type=Path)
    a.add_argument('--high-scale',type=Path)
    a.add_argument('--out-dir',type=Path,default=Path('wave_collision_spectrum_v2'))
    args=a.parse_args()
    files=[x for x in [args.first_wave,args.high_scale] if x is not None]
    if not files:a.error('pass --first-wave and/or --high-scale')
    run_data(files,args.out_dir)

if __name__=='__main__':main()
