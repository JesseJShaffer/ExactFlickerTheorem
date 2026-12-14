#!/usr/bin/env python3
"""Verify an LPF exchange on the physical pivot grid and bound its Euler gain."""

from collections import Counter
from fractions import Fraction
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
    dickman_enclosure, further_sector_floor, integer_power, level_bounds, modular_power,
    small_pivot_ceiling, tick,
)
from verify_quintet_physical_debit import log_ratio_bounds
from verify_reciprocal_pivot_pairs import short_pair_ceiling, truncated_short_credit
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import describe_cell, mask_product_level


HERE = Path(__file__).resolve().parent


def density_interval(t, rho, mass):
    lower, upper = tick(t, False), tick(t, True)
    rho_lower = rho[0][tick(t - 1, True)]
    rho_upper = rho[1][tick(t - 1, False)]
    plus = (mass[0][lower] + rho_lower, mass[1][upper] + rho_upper)
    minus = (max(0, mass[0][lower] - rho_upper), mass[1][upper] - rho_lower)
    return tuple(tuple(Fraction(y, DENSITY_SCALE) / t for y in channel) for channel in (plus, minus))


def gain_rate(s1, old_plus, old_minus, t0, t1, prefix_depth, rho, mass):
    new_plus, new_minus = density_interval(s1, rho, mass)
    even_gain = max(0, old_plus[0] - new_plus[1])
    odd_gain = max(0, new_minus[0] - old_minus[1])
    assert 1 < t0 <= t1
    mass_lower = mass[0][tick(t0, False)]
    plus_density = mass_lower + rho[0][tick(t1 - 1, True)]
    minus_density = max(0, mass_lower - rho[1][tick(t0 - 1, False)])
    if prefix_depth == 1:
        even_density, odd_density = plus_density, minus_density
    else:
        even_density, odd_density = minus_density, plus_density
    return (even_density * even_gain + odd_density * odd_gain) / (2 * DENSITY_SCALE * t1)


def gain_floor(cutoff, panels, rho, mass, levels=level_bounds, level=mask_product_level):
    dg = (cutoff - THETA) / panels
    saving = 0
    active = 0
    for i in range(panels):
        g0 = THETA + dg * i
        g1 = g0 + dg
        for j in range(panels):
            v0, v1 = Fraction(j, panels), Fraction(j + 1, panels)
            span = min(g0 - THETA, g0 * (1 - v1))
            if span == 0:
                continue
            w0, w1 = g0 * v0, g1 * v1
            h0, h1 = max(THETA, w0), max(THETA, w1)
            b0, b1 = 1 - g1 * (1 - v0), 1 - g0 * (1 - v1)
            s0 = (levels(b0, b1)[1] - g0) / THETA
            old_plus, old_minus = density_interval(s0, rho, mass)
            for k in range(panels):
                u0, u1 = Fraction(k, panels), Fraction(k + 1, panels)
                a0 = (1 - u0) * h0 + u0 * g0
                a1 = (1 - u1) * h1 + u1 * g1
                axis = max(b0, 1 + w0 - a1)
                s1 = (axis + level(axis) - 1 - w1) / THETA
                if s1 <= s0:
                    continue
                t0, t1 = b0 / a1 - 1, b1 / a0 - 1
                rate = gain_rate(s1, old_plus, old_minus, t0, t1, 1, rho, mass)
                box = rate * dg * g0 * span / (THETA * a1 * a1 * panels * panels)
                saving += box.numerator * SCALE // box.denominator
                active += 1
    return saving, active


def two_label_gain_floor(cutoff, panels, rho, mass, levels=level_bounds, level=mask_product_level):
    dg = (cutoff - 2 * THETA) / panels
    unit = Fraction(1, panels)
    saving = 0
    active = 0
    for i in range(panels):
        g0 = 2 * THETA + dg * i
        g1 = g0 + dg
        for j in range(panels):
            v0, v1 = j * unit, (j + 1) * unit
            w0, w1 = g0 * v0, g1 * v1
            width0, width1 = min(w0, g0 / 2) - THETA, min(w1, g1 / 2) - THETA
            if width0 <= 0:
                continue
            b0, b1 = 1 - g1 * (1 - v0), 1 - g0 * (1 - v1)
            s0 = (levels(b0, b1)[1] - g0) / THETA
            old_plus, old_minus = density_interval(s0, rho, mass)
            for k in range(panels):
                a0 = THETA + k * unit * width0
                a1 = THETA + (k + 1) * unit * width1
                least_sum0, least_sum1 = max(w0, 2 * a0), max(w1, 2 * a1)
                sum_width = g0 - least_sum1
                if sum_width <= 0:
                    continue
                for h in range(panels):
                    u0, u1 = h * unit, (h + 1) * unit
                    p0 = (1 - u0) * least_sum0 + u0 * g0
                    p1 = (1 - u1) * least_sum1 + u1 * g1
                    axis = max(b0, 1 + w0 - p1)
                    s1 = (axis + level(axis) - 1 - w1) / THETA
                    if s1 <= s0:
                        continue
                    second0, second1 = max(a0, p0 - a1), p1 - a0
                    t0, t1 = (b0 - p1) / second1, (b1 - p0) / second0
                    rate = gain_rate(s1, old_plus, old_minus, t0, t1, 2, rho, mass)
                    box = rate * dg * g0 * width0 * sum_width * unit * unit * unit
                    box /= THETA * a1 * second1 * second1
                    saving += box.numerator * SCALE // box.denominator
                    active += 1
    return saving, active


def three_source_arm_credit(panels):
    start, stop = Fraction(81, 100), Fraction(99, 100)
    step = (stop - start) / panels
    credit = 0
    for i in range(panels):
        long_lo, long_hi = start + i * step, start + (i + 1) * step
        level = level_bounds(long_lo, long_hi)[0]
        pair_floor = max(2 * THETA, long_hi - Fraction(4, 5))
        tail_floor = max(THETA, 1 - long_lo, pair_floor / 2)
        tail_cap = min(Fraction(1, 4), level - 2 * THETA)
        if tail_cap <= tail_floor:
            continue
        tail_step = (tail_cap - tail_floor) / panels
        for j in range(panels):
            tail_lo, tail_hi = tail_floor + j * tail_step, tail_floor + (j + 1) * tail_step
            s = (level - tail_hi) / THETA
            lower_mask = 2 * log_ratio_bounds(s - 1, Fraction(1))[0] / s
            pair_step = (2 * tail_lo - pair_floor) / panels
            for k in range(panels):
                pair_lo, pair_hi = pair_floor + k * pair_step, pair_floor + (k + 1) * pair_step
                first = max(THETA, pair_hi - tail_lo)
                if pair_lo <= 2 * first:
                    continue
                pair_density = log_ratio_bounds(pair_lo - first, first)[0] / pair_hi
                box = lower_mask * pair_density * step * tail_step * pair_step / (tail_hi * THETA)
                credit += box.numerator * SCALE // box.denominator
    assert credit > 382 * SCALE // 1000
    return credit


def certified_budgets(gain_panels, panels, small_panels):
    rho = dickman_enclosure(20 * MESH)
    mass = buchstab_mass_enclosure(20 * MESH)
    high = Fraction(14, 15)
    first = truncated_short_credit(high, panels, rho, mass)
    further = further_sector_floor(high, panels, rho, mass)
    tail = short_pair_ceiling(high, panels)[0]
    reserve = first + further - tail - 2 * HEAD_UPPER
    third = three_source_arm_credit(48)
    limits = []
    for low in (Fraction(9, 50), Fraction(19, 100)):
        original = small_pivot_ceiling(small_panels, rho[1], low)
        gain, active = gain_floor(low, gain_panels, rho, mass)
        pair_gain, pairs_active = two_label_gain_floor(low, 28, rho, mass)
        limit = reserve - original + gain + pair_gain
        assert gain > 0 and pair_gain > 0 and limit > 0
        limits.append({'low': str(low), 'unswitched_pivot_charge_ticks': original,
                       'switch_saving_ticks': gain, 'positive_gain_boxes': active,
                       'two_label_saving_ticks': pair_gain, 'positive_two_label_boxes': pairs_active,
                       'strict_residual_ceiling_ticks': limit,
                       'ceiling_after_three_source_arms_ticks': limit + third})
    return {'scale': SCALE, 'density_mesh': MESH, 'gain_panels_per_axis': gain_panels,
            'two_label_panels_per_axis': 28, 'baseline_panels_per_axis': panels,
            'small_band_panels_per_axis': small_panels, 'high': str(high), 'reserve_ticks': reserve,
            'three_source_panels_per_axis': 48, 'three_source_arm_credit_ticks': third,
            'routes': limits}


def read_exchange(x, lower, upper, W, q, d, e, prefix, b, factors, clear, width, axes):
    y = prod(prefix)
    tail, remainder = divmod(d, y)
    axis, other = q * tail, y * b
    original, modulus = q * d, q * d * b
    assert remainder == 0 and y < q and d < axis and axis * other == modulus
    assert lower < x <= upper and pulse(modulus, x) and pulse(b, e)
    assert axis * y == original and e == x // original
    clips = []
    for endpoint in (lower, x, upper):
        quotient, rem = divmod(endpoint, original)
        lift, carry = divmod(quotient, b)
        assert divmod(endpoint, modulus) == (lift, rem + original * carry)
        assert divmod(endpoint, axis * other) == (lift, rem + original * carry)
        clips.append([quotient, rem, lift, rem + original * carry])
    w = address_weight(x, lower, width, axes)
    result = describe_cell(x, W, q, d, e, factors, clear, w)
    result.update({'prefix': prefix, 'divisor_tail': tail, 'long_axis': axis,
                   'other_axis': other, 'mask_divisor': b, 'lifted_modulus': modulus,
                   'lifted_endpoints': clips, 'positive_frame_weight': w > 0})
    return result


def select_prefix(q, d, labels, ceiling):
    if len(labels) < 2 or labels[0] >= q:
        return ()
    if q * d < labels[0] * ceiling:
        return labels[:1]
    pair = prod(labels[:2])
    if pair < q and q * d < pair * ceiling and pair < d:
        return labels[:2]
    return ()


def replay(N, Z, pivot_cap, bank):
    lower, upper = N * N, N * (N + 2)
    ceiling = 31 * N // 32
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
        for q in pivots:
            remaining = tuple(p for p in labels if p != q)
            for d, rank in divisor_rotor_labels(remaining):
                if rank < 2 or d > N or q * d <= N:
                    continue
                e, rem = divmod(x, q * d)
                assert 1 < e <= N and rem == 0
                sources = tuple(p for p in remaining if pulse(p, d))
                assert len(sources) == rank and prod(sources) == d
                if sources[0] <= Z:
                    continue
                prefix = select_prefix(q, d, sources, ceiling)
                if not prefix:
                    checks['unswitched_orientations'] += 1
                    continue
                y = prod(prefix)
                axis = q * (d // y)
                assert d < axis < ceiling and axis * y == q * d
                if len(prefix) == 2:
                    assert q * d >= prefix[0] * ceiling
                b = prod(p for p in labels if p <= Z and pulse(p, e))
                m = q * d * b
                assert pulse(m, x) and axis * (y * b) == m
                assert divmod(x, m) == (e // b, 0)
                assert x % m == x % (q * d) + (q * d) * ((x // (q * d)) % b)
                key = (len(prefix), rank % 2, b == 1)
                checks['switched_orientations'] += 1
                checks['two_label_switches' if len(prefix) == 2 else 'one_label_switches'] += 1
                checks['head_clear_switches' if b == 1 else 'head_blocked_switches'] += 1
                bins[(len(prefix), rank % 2, len(labels) % 4, x % 12, x % 4, b == 1)] += 1
                if key not in cases:
                    case = read_exchange(x, lower, upper, W, q, d, e, prefix, b, factors, b == 1, H, axes)
                    case['original_divisor_sign'] = 1 - 2 * (rank % 2)
                    cases[key] = case
    return {'N': N, 'Z': Z, 'pivot_cap': pivot_cap, 'axis_cap': ceiling, 'W': W,
            'H': H, 'factorial_ruler': ruler, 'shift_axes': axes, 'checks': dict(checks),
            'prefix_sign_rotor_mod12_mod4_bins': sorted(bins.items()),
            'addressed_cases': [[list(k), cases[k]] for k in sorted(cases)]}


def carry_gates(N, axis, modulus):
    return (integer_power(modulus, 2000) <= integer_power(N, 1996) * integer_power(axis, 500),
            integer_power(modulus, 3000) * integer_power(N, 506) <= integer_power(axis, 4500))


def mersenne_labels(exponents):
    bank = source_bank(max(exponents))
    primes = []
    for r in exponents:
        assert r in bank
        p = (1 << r) - 1
        state = 4
        for _ in range(r - 2):
            state = (state * state - 2) % p
        assert state == 0
        primes.append(p)
    return primes


def proth_labels(witnesses):
    labels = []
    for k, r, a in witnesses:
        p = (k << r) + 1
        assert k % 2 == 1 and k < 1 << r
        assert modular_power(a, (p - 1) // 2, p) == p - 1
        labels.append(p)
    return labels


def large_controls():
    exponents = (89, 127, 521, 607)
    y, q, r, c = mersenne_labels(exponents)
    witnesses = ((35, 31, 3), (39, 31, 5), (51, 13, 5), (23, 13, 3),
                 (149, 35, 3), (179, 35, 3), (291, 39, 7))
    a, b, h, i, l, t, s = proth_labels(witnesses)
    small = (a, b, h, i)
    mask = prod(small)
    outcomes = []
    for prefix in ((y,), (l, t)):
        d, e = prod(prefix) * c, mask * r * s
        x = q * d * e
        N = isqrt(x)
        lower, upper = N * N, N * (N + 2)
        W = 30030
        H = N // W * W
        T = 31 * N // 32
        axes = shift_axes(N, H, 6)
        assert lower < x <= upper and q * d > N and d <= N and e <= N
        assert integer_power(q, 50) <= integer_power(N, 9)
        border = integer_power(N, THETA.numerator)
        assert all(integer_power(p, THETA.denominator) <= border for p in small)
        assert all(integer_power(p, THETA.denominator) > border for p in (q, *prefix, c, r, s))
        labels = tuple(sorted((q, *prefix, c, *small, r, s)))
        assert len(set(labels)) == len(labels) and prod(labels) == x
        assert all(p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
        assert select_prefix(q, d, (*prefix, c), T) == prefix
        factors = [(p, 1) for p in labels]
        cell = read_exchange(x, lower, upper, W, q, d, e, prefix, mask, factors, False, H, axes)
        assert cell['positive_frame_weight'] and cell['long_axis'] < T
        assert integer_power(cell['long_axis'], 100) < integer_power(N, 99)
        m = cell['lifted_modulus']
        before, after = carry_gates(N, d, m), carry_gates(N, cell['long_axis'], m)
        assert not any(before) and any(after)
        branch, retained = q * d, []
        parity = (len(prefix) + 1) % 2
        for depth, p in enumerate(sorted(small, reverse=True), 1):
            branch *= p
            if depth % 2 != parity:
                guards = carry_gates(N, cell['long_axis'], branch * p * p + q * d)
                assert any(guards)
                retained.append((depth, p, guards))
        del cell['address_weight']
        cell.update({'N': N, 'N_bits': N.bit_length(), 'W': W, 'H': H,
                     'factorial_rung': factorial_ruler(N), 'physical_axis_cap': T,
                     'unswitched_carry_gates': before, 'switched_carry_gates': after,
                     'original_divisor_sign': 1 - 2 * parity, 'retained_mask_guards': retained})
        outcomes.append(cell)
    return {'proth_witnesses': witnesses, 'mersenne_exponents': exponents, 'cells': outcomes}


def three_source_control():
    exponents = (1279, 107, 127, 607, 521)
    witnesses = ((717, 350, 7), (1213, 396, 3))
    q, first, second, a, b = mersenne_labels(exponents)
    third, c = proth_labels(witnesses)
    d, e = first * second * third, a * b * c
    x = q * d * e
    N = isqrt(x)
    lower, upper = N * N, N * (N + 2)
    axis = q * first * second
    assert lower < x <= upper and N < q * d and d <= N and e <= N
    assert first < second < third and integer_power(third, 4) <= N
    assert integer_power(N, 81) < integer_power(axis, 100) < integer_power(N, 99)
    assert integer_power(N, 19) < integer_power(q, 100)
    assert integer_power(q, 5) <= integer_power(N, 4)
    assert integer_power(d, 4000) * integer_power(q, 1500) > integer_power(N, 1996)
    labels = tuple(sorted((q, first, second, third, a, b, c)))
    assert len(set(labels)) == len(labels) == 7 and prod(labels) == x
    bank_cut = integer_power(N, THETA.numerator)
    assert all(integer_power(p, THETA.denominator) > bank_cut for p in labels)
    assert all(p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
    main_gate = integer_power(q * d, 2000) * integer_power(N, 216)
    assert integer_power(N, 1996) * integer_power(q, 500) < main_gate
    assert main_gate < integer_power(N, 1996) * integer_power(axis, 500)
    assert integer_power(q * d, 3000) * integer_power(N, 830) > integer_power(q, 4500)
    W = 30030
    H = N // W * W
    axes = shift_axes(N, H, 6)
    cell = read_exchange(x, lower, upper, W, q, d, e, (third,), 1, [(p, 1) for p in labels], True, H, axes)
    assert cell['positive_frame_weight'] and cell['long_axis'] == axis
    del cell['address_weight'], cell['prefix']
    cell.update({'N': N, 'N_bits': N.bit_length(), 'W': W, 'H': H,
                 'factorial_rung': factorial_ruler(N), 'attached_prefix': [first, second],
                 'third_label': third, 'original_divisor_sign': -1,
                 'unswitched_has_depth_above_two': False, 'switched_has_depth_above_two': True,
                 'mersenne_exponents': exponents, 'proth_witnesses': witnesses})
    return cell


def main():
    settings = ((2350, 2, 31), (20887, 3, 37), (117091, 5, 53), (510510, 5, 59))
    bank = source_bank(settings[-1][0])
    shells = [replay(N, Z, cap, bank) for N, Z, cap in settings]
    counts = Counter()
    for shell in shells:
        counts.update(shell['checks'])
    for key in ('one_label_switches', 'two_label_switches', 'head_clear_switches', 'head_blocked_switches'):
        assert counts[key] > 0
    controls = large_controls()
    counts['support_enlargement_controls'] = len(controls['cells'])
    three_source = three_source_control()
    counts['three_source_arm_controls'] = 1
    budgets = certified_budgets(64, 256, 480)
    result = {'all_checks_ok': True, 'native_operator_receipts': dict(counts),
              'bounds': budgets, 'shells': shells, 'large_controls': controls,
              'three_source_arm_control': three_source}
    (HERE / 'pivot_axis_exchange_receipt.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(counts), 'bounds': budgets}, sort_keys=True))


if __name__ == '__main__':
    main()
