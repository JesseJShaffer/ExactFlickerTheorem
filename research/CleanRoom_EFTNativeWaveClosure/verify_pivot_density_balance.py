#!/usr/bin/env python3
"""Verify terminal pivots and signed density bounds for the remaining carrier."""

from collections import Counter
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, dickman_enclosure, integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, log_bracket
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import DELTA, HEAD_UPPER, SWITCH, THETA, describe_cell, mask_product_level


HERE = Path(__file__).resolve().parent


def buchstab_mass_enclosure(last):
    lower = [DENSITY_SCALE] * (2 * MESH + 1)
    upper = lower.copy()
    for i in range(2 * MESH + 1, last + 1):
        j = i - MESH
        lower.append(lower[-1] + lower[j - 1] // j)
        upper.append(upper[-1] + (upper[j] + j - 2) // (j - 1))
        assert lower[-1] <= upper[-1]
    log2_lo, log2_hi = log_bracket(2, 1)
    assert lower[3 * MESH] * SCALE <= (SCALE + log2_lo) * DENSITY_SCALE
    assert upper[3 * MESH] * SCALE >= (SCALE + log2_hi) * DENSITY_SCALE
    return lower, upper


def tick(t, upper):
    k = t * MESH
    return -(-k.numerator // k.denominator) if upper else k.numerator // k.denominator


def signed_density_floor(t0, t1, s0, s1, rho, mass):
    n = (mass[0][tick(s0, False)] * rho[0][tick(t1 - 1, True)]
         - mass[1][tick(t1, True)] * rho[1][tick(s0 - 1, False)])
    denominator = s1 * t1 if n >= 0 else s0 * t0
    return Fraction(n, DENSITY_SCALE * DENSITY_SCALE) / denominator


def level_bounds(g0, g1):
    return (mask_product_level(min(g1, max(g0, SWITCH))),
            max(mask_product_level(g0), mask_product_level(g1)))


def original_sector_floor(Q, panels, rho, mass):
    a = (1 - Q) / THETA
    assert 0 < a <= 1
    total = 0
    for i in range(2 * panels):
        t0, t1 = 1 + Fraction(i, panels), 1 + Fraction(i + 1, panels)
        for j in range(panels):
            r0 = a + (t0 - a) * Fraction(j, panels)
            r1 = a + (t1 - a) * Fraction(j + 1, panels)
            k0, k1 = level_bounds(1 - THETA * r1, 1 - THETA * r0)
            rate = signed_density_floor(t0, t1, k0 / THETA - t1, k1 / THETA - t0, rho, mass)
            value = rate * ((t0 if rate >= 0 else t1) - a)
            total += value.numerator * SCALE // (value.denominator * panels * panels)
    return total


def further_sector_floor(Q, panels, rho, mass):
    left, right = Fraction(499, 500), Fraction(253, 1500)
    start, bend, end = (2 - left) * Fraction(4, 5), 1 - 3 * THETA, (left - 6 * THETA) * Fraction(4, 3)
    regions = ((start, bend), (bend, end), (2 * (6 * THETA + right), Q))
    total = 0
    for bottom, top in regions:
        top = min(top, Q)
        if top <= bottom:
            continue
        dg = (top - bottom) / panels
        for i in range(panels):
            g0, g1 = bottom + i * dg, bottom + (i + 1) * dg
            lower = (max(3, (1 - g0) / THETA), max(3, (1 - g1) / THETA))
            upper = (mask_product_level(g0) / (2 * THETA), mask_product_level(g1) / (2 * THETA))
            span = min(b - a for a, b in zip(lower, upper))
            assert span >= 0
            k0, k1 = level_bounds(g0, g1)
            for j in range(panels):
                v0, v1 = Fraction(j, panels), Fraction(j + 1, panels)
                t0 = min(a + v0 * (b - a) for a, b in zip(lower, upper))
                t1 = max(a + v1 * (b - a) for a, b in zip(lower, upper))
                rate = signed_density_floor(t0, t1, k0 / THETA - t1, k1 / THETA - t0, rho, mass)
                value = dg * span * max(0, rate) / (panels * THETA)
                total += value.numerator * SCALE // value.denominator
    return total


def small_pivot_ceiling(panels, rho_hi, cutoff, levels=level_bounds):
    dg = (cutoff - THETA) / panels
    total = 0
    for i in range(panels):
        g0, g1 = THETA + i * dg, THETA + (i + 1) * dg
        for j in range(panels):
            b0 = 1 - g1 + g1 * Fraction(j, panels)
            b1 = 1 - g0 + g0 * Fraction(j + 1, panels)
            k0, _ = levels(b0, b1)
            s0 = (k0 - g1) / THETA
            value = Fraction(57, 100) * rho_hi[tick(s0 - 1, False)] * dg * g1
            value /= DENSITY_SCALE * THETA * THETA * s0 * panels
            total += -(-value.numerator * SCALE // value.denominator)
    return total


def rational_bounds(panels):
    rho = dickman_enclosure(8 * MESH)
    mass = buchstab_mass_enclosure(8 * MESH)
    small = small_pivot_ceiling(panels, rho[1], Fraction(1, 10))
    wide = small_pivot_ceiling(panels, rho[1], Fraction(9, 50))
    limits = {}
    for name, cutoff in (('prior_pivot_cap', 1 - DELTA), ('terminal_pivot_gate', 1 - THETA)):
        first = original_sector_floor(cutoff, panels, rho, mass)
        extra = further_sector_floor(cutoff, panels, rho, mass)
        reserve = first + extra - 2 * HEAD_UPPER
        limits[name] = {'base_credit_ticks': first, 'further_credit_ticks': extra,
                        'receiver_budget_ticks': reserve - small, 'wider_budget_ticks': reserve - wide}
    assert small < 5 * SCALE // 1000
    assert limits['prior_pivot_cap']['further_credit_ticks'] > 5 * SCALE // 1000
    assert limits['prior_pivot_cap']['receiver_budget_ticks'] > 797494742760
    assert limits['terminal_pivot_gate']['receiver_budget_ticks'] > 31 * SCALE // 100
    assert limits['terminal_pivot_gate']['wider_budget_ticks'] > 13 * SCALE // 100
    return {'mesh_per_unit': panels, 'density_mesh_per_unit': MESH, 'scale': SCALE,
            'small_pivot_upper_ticks': small, 'wider_pivot_upper_ticks': wide, 'routes': limits}


def verify_terminal(N, Z, bank):
    L, U = N * N, N * (N + 2)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 4)
    checks, cases = Counter(), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        if not any(q * (Z + 1) >= N + 2 for q in raw):
            continue
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(r != 1 for _, r in factors):
            continue
        cleared = factors[0][0] > Z
        labels = tuple(p for p, _ in factors)
        direct = sum(1 - 2 * (r % 2) for d, r in divisor_rotor_labels(labels) if d <= N)
        for q in labels:
            if q * (Z + 1) < N + 2:
                continue
            remaining = tuple(p for p in labels if p != q)
            inner, score = 0, 0
            for d, r in divisor_rotor_labels(remaining):
                m = q * d
                e, rem = divmod(x, m)
                assert rem == 0 and pulse(m, x) and L < x <= U
                active = d <= N and e <= N
                if active:
                    score += 1 - 2 * (r % 2)
                if active == (r != 0 and r != len(remaining)):
                    inner += 1
                else:
                    assert not cleared
                    checks['head_ablation_face_failures'] += 1
                key = (cleared, active, len(remaining) % 2, q * (Z + 1) == N + 2)
                if key not in cases:
                    cases[key] = describe_cell(x, W, q, d, e, factors, cleared, address_weight(x, L, H, axes))
            assert score == direct
            if cleared:
                assert inner == len(divisor_rotor_labels(remaining))
                assert score == -2 + 2 * (len(remaining) % 2)
                checks['terminal_pivots'] += 1
                checks['terminal_faces'] += inner
                checks['terminal_zero_scores' if score == 0 else 'terminal_negative_scores'] += 1
                if q * (Z + 1) == N + 2:
                    checks['terminal_at_equality'] += 1
    return {'N': N, 'head': Z, 'W': W, 'H': H, 'factorial_ruler': ruler, 'shift_axes': axes,
            'checks': dict(checks), 'addressed_cases': [[list(k), cases[k]] for k in sorted(cases)]}


def modular_power(a, n, m):
    v = 1
    while n:
        if n % 2:
            v = v * a % m
        a = a * a % m
        n //= 2
    return v


def placed_three_label_control():
    exponents = (89, 107, 127, 521, 607, 1279)
    bank = source_bank(max(exponents))
    mersennes = []
    for r in exponents:
        assert r in bank
        p = (1 << r) - 1
        state = 4
        for _ in range(r - 2):
            state = (state * state - 2) % p
        assert state == 0
        mersennes.append(p)
    witnesses = ((291, 77, 5), (397, 78, 3), (299, 79, 3))
    short_labels = []
    for k, r, a in witnesses:
        p = (k << r) + 1
        assert k % 2 == 1 and k < (1 << r)
        assert modular_power(a, (p - 1) // 2, p) == p - 1
        short_labels.append(p)
    q, d, e = mersennes[-1], prod(short_labels), prod(mersennes[:-1])
    x = q * d * e
    N = isqrt(x)
    all_labels = sorted(mersennes + short_labels)
    assert len(set(all_labels)) == len(all_labels)
    assert N * N < x <= N * (N + 2) and q <= N and d <= N and e <= N
    assert 500 * (all_labels[0].bit_length() - 1) > 27 * N.bit_length()
    assert all(pulse(p, x) and not pulse(p * p, x) for p in all_labels)
    assert integer_power(q, 1000) <= integer_power(N, 999)
    assert integer_power(q, 15) <= integer_power(N, 14)
    assert integer_power(d, 500) > integer_power(N, 81)
    assert integer_power(d, 4000) * integer_power(q, 1500) <= integer_power(N, 1996)
    W = 30030
    H = N // W * W
    axes = shift_axes(N, H, 6)
    assert address_weight(x, N * N, H, axes) > 0
    receipt = describe_cell(x, W, q, d, e, [(p, 1) for p in all_labels], True, 1)
    del receipt['address_weight']
    receipt.update({'N': N, 'W': W, 'H': H, 'factorial_ruler': factorial_ruler(N),
                    'signed_short_arm': -1, 'positive_frame_weight': True,
                    'proth_witnesses': witnesses, 'mersenne_exponents': exponents})
    return receipt


def main():
    cases = ((19, 2), (2350, 5), (20887, 7), (117091, 11), (510510, 13))
    bank = source_bank(cases[-1][0])
    replays = [verify_terminal(N, Z, bank) for N, Z in cases]
    totals = Counter()
    for replay in replays:
        totals.update(replay['checks'])
    assert all(totals[k] > 0 for k in ('terminal_pivots', 'terminal_faces', 'terminal_at_equality',
                                        'terminal_zero_scores', 'terminal_negative_scores', 'head_ablation_face_failures'))
    bounds = rational_bounds(256)
    result = {'all_checks_ok': True, 'native_operator_receipts': dict(totals), 'bounds': bounds,
              'shells': replays, 'additional_three_label_placement': placed_three_label_control()}
    (HERE / 'pivot_density_balance_receipt.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(totals), 'bounds': bounds}, sort_keys=True))


if __name__ == '__main__':
    main()
