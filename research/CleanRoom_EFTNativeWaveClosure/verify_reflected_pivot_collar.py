#!/usr/bin/env python3
"""Replay the reflected cutoff collar and certify its wider pivot schedule."""

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_axis_exchange import gain_floor, two_label_gain_floor
from verify_pivot_density_balance import (
    MESH, SCALE, buchstab_mass_enclosure, dickman_enclosure, small_pivot_ceiling,
)
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import describe_cell


HERE = Path(__file__).resolve().parent


def replay(N, Z, pivot_cap, bank):
    L, U, T = N * N, N * (N + 2), 99 * N // 100
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 6)
    checks, bins, cases = Counter(), Counter(), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        pivots = [q for q in raw if Z < q <= pivot_cap]
        if not pivots:
            continue
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        clear = labels[0] > Z
        for q in pivots:
            assert q * (T + 1) * (T + 1) > U
            remaining = tuple(p for p in labels if p != q)
            pairs = defaultdict(list)
            for d, rank in divisor_rotor_labels(remaining):
                e, rem = divmod(x, q * d)
                assert rem == 0
                if max(d, e) <= T or max(d, e) > N:
                    continue
                small, large = sorted((d, e))
                assert small <= T < large
                assert N < q * small <= U // (T + 1)
                assert small <= U // (q * (T + 1))
                assert divmod(x, q * small) == (large, 0) and pulse(q * small, x)
                sign = 1 - 2 * (rank % 2)
                pairs[(small, large)].append((d > T, sign))
                checks['orientations'] += 1
            for (small, large), reads in pairs.items():
                assert sorted(side for side, _ in reads) == [False, True]
                total = sum(sign for _, sign in reads)
                assert abs(total) <= 2 and (total == 0) == (len(labels) % 2 == 0)
                key = (clear, total, len(labels) % 4, x % 12, x % 4)
                bins[key] += 1
                checks['reflected_pairs'] += 1
                checks['head_clear_pairs' if clear else 'head_blocked_pairs'] += 1
                case_key = (clear, total)
                if case_key not in cases:
                    case = describe_cell(x, W, q, small, large, factors, clear, address_weight(x, L, H, axes))
                    case['read_signs_by_original_large_first'] = sorted(reads)
                    cases[case_key] = case
    return {'N': N, 'W': W, 'H': H, 'Z': Z, 'T': T, 'factorial_rung': ruler, 'checks': dict(checks),
            'head_score_rotor_mod12_mod4_bins': sorted(bins.items()),
            'addressed_cases': [[list(k), cases[k]] for k in sorted(cases)]}


def main():
    base_payload = (HERE / 'pivot_axis_exchange_receipt.json').read_bytes()
    base = json.loads(base_payload)['bounds']
    assert base['scale'] == SCALE and base['high'] == '14/15'
    cutoff = Fraction(11, 50)
    rho = dickman_enclosure(20 * MESH)
    mass = buchstab_mass_enclosure(20 * MESH)
    charge = small_pivot_ceiling(256, rho[1], cutoff)
    single = gain_floor(cutoff, 32, rho, mass)[0]
    pair = two_label_gain_floor(cutoff, 20, rho, mass)[0]
    reserve = base['reserve_ticks'] + base['three_source_arm_credit_ticks']
    limit = reserve - charge + single + pair
    assert limit > 23 * SCALE // 1000
    numbers = {'scale': SCALE, 'lower_cut': str(cutoff), 'upper_cut': base['high'],
               'unsigned_collar_limit_ticks': 0, 'reserve_ticks': reserve,
               'unswitched_charge_ticks': charge, 'one_label_gain_ticks': single,
               'two_label_gain_ticks': pair, 'residual_ceiling_ticks': limit}
    settings = ((19, 2, 7), (2350, 2, 31), (20887, 3, 37), (117091, 5, 53))
    bank = source_bank(settings[-1][0])
    shells = [replay(N, Z, cap, bank) for N, Z, cap in settings]
    totals = Counter()
    for shell in shells:
        totals.update(shell['checks'])
    assert totals['reflected_pairs'] > 0 and totals['head_clear_pairs'] > 0
    assert totals['orientations'] == 2 * totals['reflected_pairs']
    result = {'all_checks_ok': True, 'native_operator_receipts': dict(totals), 'bounds': numbers,
              'shells': shells, 'axis_exchange_receipt_sha256': hashlib.sha256(base_payload).hexdigest()}
    (HERE / 'reflected_pivot_collar_receipt.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(totals), 'bounds': numbers}, sort_keys=True))


if __name__ == '__main__':
    main()
