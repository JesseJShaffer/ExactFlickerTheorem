#!/usr/bin/env python3
"""Check the reciprocal pivot fold and enclose its placed pair allowance."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import (
    DENSITY_SCALE, HEAD_UPPER, MESH, SCALE, THETA, buchstab_mass_enclosure,
    dickman_enclosure, further_sector_floor, integer_power, level_bounds,
    modular_power, signed_density_floor, small_pivot_ceiling,
)
from verify_quintet_physical_debit import log_ratio_bounds
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import describe_cell


HERE = Path(__file__).resolve().parent


def truncated_short_credit(cap, panels, rho, mass):
    a = (1 - cap) / THETA
    assert 1 < a < 3
    step = (3 - a) / panels
    lower = 0
    for i in range(panels):
        t0 = a + i * step
        t1 = t0 + step
        for j in range(panels):
            r0 = a + (t0 - a) * j / panels
            r1 = a + (t1 - a) * (j + 1) / panels
            k0, k1 = level_bounds(1 - THETA * r1, 1 - THETA * r0)
            rate = signed_density_floor(t0, t1, k0 / THETA - t1, k1 / THETA - t0, rho, mass)
            box = rate * ((t0 if rate >= 0 else t1) - a) * step / panels
            lower += box.numerator * SCALE // box.denominator
    return lower


def short_pair_ceiling(cap, panels):
    assert 1 - 2 * THETA < cap < 1 - THETA
    step = (1 - THETA - cap) / panels
    upper = 0
    levels = []
    for i in range(panels):
        g0 = cap + i * step
        g1 = g0 + step
        k0, _ = level_bounds(g0, g1)
        level = (k0 - 2 * (1 - g0)) / THETA
        assert 1 < level <= 5
        pair_log = log_ratio_bounds((1 - g0) / THETA, Fraction(1))[1]
        extra = max(Fraction(0), level - 3)
        envelope = 2 * (1 + extra * extra / 4) / level
        box = step * pair_log * pair_log * envelope / THETA
        upper += -(-box.numerator * SCALE // box.denominator)
        levels.append(level)
    return upper, [(level.numerator, level.denominator) for level in (min(levels), max(levels))]


def directed_bounds(panels):
    rho = dickman_enclosure(8 * MESH)
    mass = buchstab_mass_enclosure(8 * MESH)
    routes = []
    for low, high in ((Fraction(9, 50), Fraction(14, 15)), (Fraction(4, 25), Fraction(23, 25))):
        first = truncated_short_credit(high, panels, rho, mass)
        further = further_sector_floor(high, panels, rho, mass)
        debit, levels = short_pair_ceiling(high, panels)
        lower_pivots = small_pivot_ceiling(panels, rho[1], low)
        budget = first + further - debit - lower_pivots - 2 * HEAD_UPPER
        assert budget > 0
        routes.append({'low': str(low), 'high': str(high), 'short_credit_lower_ticks': first,
                       'further_credit_lower_ticks': further, 'pair_debit_upper_ticks': debit,
                       'small_pivot_upper_ticks': lower_pivots, 'head_upper_ticks': 2 * HEAD_UPPER,
                       'receiver_budget_ticks': budget, 'pair_mask_levels': levels})
    return {'scale': SCALE, 'panels': panels, 'density_mesh': MESH,
            'density_scale': DENSITY_SCALE, 'routes': routes}


def pivot_reads(x, q, labels, N):
    A = tuple(p for p in labels if p != q)
    assert A and x == q * prod(A)
    balanced, low, omitted_left, omitted_right = 0, 0, 0, 0
    for d, rank in divisor_rotor_labels(A):
        m = q * d
        e, rem = divmod(x, m)
        assert rem == 0 and pulse(m, x)
        assert (e <= N) == (q * d > N) and (d <= N) == (q * e > N)
        sign = 1 - 2 * (rank % 2)
        left, right = q * d <= N, q * e <= N
        assert not (left and right)
        if left:
            omitted_left += 1
            low += sign
        elif right:
            omitted_right += 1
        else:
            balanced += sign
    phase = 1 - 2 * (len(A) % 2)
    short = tuple(p for p in A if p <= N // q)
    assert omitted_left == omitted_right and balanced == -(1 + phase) * low
    return balanced, low, phase, short, omitted_left


def pair_read(x, W, q, pair, factors, N, w):
    p, r = pair
    d = p * r
    e, rem = divmod(x, q * d)
    assert p != r and N < q * d and q * (q * d) <= N * N
    assert q < e <= N and rem == 0
    assert pulse(p, x // q) and pulse(r, x // (q * p))
    cell = describe_cell(x, W, q, d, e, factors, True, w)
    cell['ordered_short_pair'] = pair
    return cell


def replay(N, Z, bank):
    L = N * N
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 6)
    checks, bins, cases = Counter(), Counter(), {}
    birth = (Z + 1) * (Z + 1)
    for x, raw in proper_flicker_rows(N, bank).items():
        if raw[-1] * birth <= N:
            continue
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        cleared = labels[0] > Z
        direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
        for q in labels:
            if q * birth <= N or q * (Z + 1) >= N + 2:
                continue
            assert q in raw
            score, low, phase, short, omitted = pivot_reads(x, q, labels, N)
            assert score == direct
            checks['reciprocal_pivots'] += 1
            checks['omitted_faces_per_side'] += omitted
            if not cleared:
                if low != 1 - len(short):
                    checks['head_off_singleton_failures'] += 1
                    if 'head_off' not in cases:
                        case = describe_cell(x, W, q, 1, x // q, factors, False, address_weight(x, L, H, axes))
                        case.update({'low_score': low, 'singleton_score': 1 - len(short)})
                        cases['head_off'] = case
                continue
            r = len(short)
            assert low == 1 - r and score == (1 + phase) * (r - 1) <= r * (r - 1)
            checks['head_on_singleton_checks'] += 1
            checks['head_on_positive_pivots'] += int(score > 0)
            bins[(len(labels) % 4, x % 12, x % 4, r)] += 1
            for pair in permutations(short, 2):
                checks['placed_ordered_pairs'] += 1
                key = 'pair_positive' if score > 0 else 'pair_nonpositive'
                saved = pair_read(x, W, q, pair, factors, N, address_weight(x, L, H, axes) if key not in cases else 0)
                if key not in cases:
                    saved.update({'score': score, 'short_labels': short})
                    cases[key] = saved
    return {'N': N, 'Z': Z, 'W': W, 'H': H, 'factorial_ruler': ruler, 'shift_axes': axes,
            'checks': dict(checks), 'rotor_mod12_mod4_short_rank': sorted(bins.items()), 'cases': cases}


def positive_placed_control():
    exponents = (89, 521, 607, 1279)
    small_bank = source_bank(max(exponents))
    mersennes = []
    for r in exponents:
        assert r in small_bank
        p = (1 << r) - 1
        state = 4
        for _ in range(r - 2):
            state = (state * state - 2) % p
        assert state == 0
        mersennes.append(p)
    witnesses = ((261, 73, 5), (403, 74, 3), (261, 67, 7))
    proth = []
    for k, r, a in witnesses:
        p = (k << r) + 1
        assert k % 2 == 1 and k < 1 << r
        assert modular_power(a, (p - 1) // 2, p) == p - 1
        proth.append(p)
    labels = tuple(sorted(mersennes + proth))
    q = mersennes[-1]
    x = prod(labels)
    N = isqrt(x)
    target = integer_power(N, THETA.numerator)
    low, high = 0, 1 << ((THETA.numerator * N.bit_length() + THETA.denominator - 1) // THETA.denominator)
    while low + 1 < high:
        mid = (low + high) // 2
        if integer_power(mid, THETA.denominator) <= target:
            low = mid
        else:
            high = mid
    Z = low
    assert integer_power(Z, THETA.denominator) <= target < integer_power(Z + 1, THETA.denominator)
    assert len(set(labels)) == len(labels) == 7 and Z < labels[0] and q <= N
    assert N * N < x <= N * (N + 2)
    assert integer_power(q, 15) > integer_power(N, 14)
    assert q * (Z + 1) < N + 2 and q * (Z + 1) * (Z + 1) > N
    assert all(pulse(p, x) and not pulse(p * p, x) for p in labels)
    score, low, phase, short, omitted = pivot_reads(x, q, labels, N)
    assert score == 4 and low == -2 and phase == 1 and len(short) == 3
    W = 30030
    H = N // W * W
    axes = shift_axes(N, H, 6)
    w = address_weight(x, N * N, H, axes)
    assert w > 0
    pairs = [pair_read(x, W, q, pair, [(p, 1) for p in labels], N, w) for pair in permutations(short, 2)]
    for pair in pairs:
        del pair['address_weight']
    return {'N': N, 'N_bits': N.bit_length(), 'Z': Z, 'W': W, 'H': H, 'score': score,
            'short_labels': short, 'omitted_faces_per_side': omitted, 'positive_frame_weight': True,
            'factorial_ruler': factorial_ruler(N), 'mersenne_exponents': exponents,
            'proth_witnesses': witnesses, 'ordered_pair_receipts': pairs}


def main():
    settings = ((19, 2), (2350, 2), (20887, 5), (117091, 7), (510510, 11))
    bank = source_bank(settings[-1][0])
    shells = [replay(N, Z, bank) for N, Z in settings]
    counts = Counter()
    for shell in shells:
        counts.update(shell['checks'])
    assert all(counts[name] for name in ('head_on_singleton_checks', 'head_off_singleton_failures', 'placed_ordered_pairs'))
    control = positive_placed_control()
    counts['large_positive_control_pairs'] = len(control['ordered_pair_receipts'])
    bounds = directed_bounds(256)
    result = {'all_checks_ok': True, 'native_operator_receipts': dict(counts), 'bounds': bounds,
              'shells': shells, 'large_positive_control': control}
    (HERE / 'reciprocal_pivot_pairs_receipt.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(counts), 'bounds': bounds}, sort_keys=True))


if __name__ == '__main__':
    main()
