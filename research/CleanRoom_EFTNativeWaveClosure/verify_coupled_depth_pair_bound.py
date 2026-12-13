#!/usr/bin/env python3
"""Enclose deep signed arms and the clipped whole-row quintet charge."""

from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from itertools import accumulate, combinations
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_axis_exchange import mersenne_labels, proth_labels
from verify_pivot_density_balance import THETA, integer_power, level_bounds
from verify_quintet_physical_debit import log_ratio_bounds, upper_ticks
from verify_prime_source_phase import SCALE, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, shift_axes
from verify_weighted_pivot_frontier import describe_cell, log_interval


HERE = Path(__file__).resolve().parent
XI = Fraction(11, 50)
LAM_LO = Fraction(2, 3)
LAM_HI = Fraction(997, 1000)
LAST_HI = Fraction(1, 3)
GRID = 500
PRIME_WEIGHT_SCALE = 100_000_000_000_000


def exponent_floor(ratio):
    return ratio.numerator * GRID // ratio.denominator


def prefix_weight_tables():
    """Count ordered exponent bins by rank and upper sum, with lower weights."""
    head = exponent_floor(THETA)
    highest = exponent_floor(LAST_HI)
    cap = exponent_floor(LAM_HI - XI)
    rank_cap = cap // (head + 1)
    counts = [[0] * (cap + 1) for _ in range(rank_cap + 1)]
    counts[0][0] = 1
    powers = tuple(integer_power(PRIME_WEIGHT_SCALE, rank) * factorial(rank)
                   for rank in range(rank_cap + 1))
    snapshots = {}
    for edge in range(head + 1, highest + 1):
        log_lo = log_ratio_bounds(Fraction(edge), Fraction(edge - 1))[0]
        mass = log_lo.numerator * PRIME_WEIGHT_SCALE // log_lo.denominator
        for rank in range(rank_cap, 0, -1):
            row = counts[rank]
            for new_count in range(1, min(rank, cap // edge) + 1):
                shift = edge * new_count
                ways = comb(rank, new_count) * integer_power(mass, new_count)
                prior = counts[rank - new_count]
                least = (rank - new_count) * (head + 1)
                for total in range(least, cap - shift + 1):
                    row[total + shift] += ways * prior[total]
        # The degree-two support fits in the table at every bin boundary.
        assert sum(counts[2]) == sum(counts[1]) * sum(counts[1])
        snapshots[edge] = {rank: tuple(accumulate(counts[rank])) for rank in range(4, rank_cap + 1, 2)}
    return snapshots, powers


def deep_arm_credit(panels, pivot_floor=XI):
    weights, denominators = prefix_weight_tables()
    step = (LAM_HI - LAM_LO) / panels
    gain = Counter()
    for i in range(panels):
        l0, l1 = LAM_LO + i * step, LAM_LO + (i + 1) * step
        k0 = level_bounds(l0, l1)[0]
        tail_lo, tail_hi = max(THETA, 1 - l0), min(LAST_HI, k0 - 2 * THETA)
        if tail_hi <= tail_lo:
            continue
        dt = (tail_hi - tail_lo) / panels
        prefix_cap = exponent_floor(l0 - pivot_floor)
        for h in range(panels):
            a, b = tail_lo + h * dt, tail_lo + (h + 1) * dt
            available = weights.get(exponent_floor(a), {})
            s = (k0 - b) / THETA
            f = 2 * log_ratio_bounds(s - 1, Fraction(1))[0] / s
            density_scale = f * step * dt / (THETA * b)
            for rank, cumulative in available.items():
                num = cumulative[prefix_cap]
                box = density_scale * Fraction(num, denominators[rank])
                gain[rank + 1] += box.numerator * SCALE // box.denominator
    return dict(sorted(gain.items()))


def weighted_quintet_ceiling(least, panels):
    start, mean = 2 * least, Fraction(4, 5)
    stop = Fraction(6, 5) - least
    step = (stop - start) / panels
    upper = 0
    for i in range(panels):
        left, right = start + i * step, start + (i + 1) * step
        level = level_bounds(left, right)[0]
        hinge = Fraction(3, 5) * (stop - left) / (stop - mean)
        label_density = log_ratio_bounds(right - least, least)[1] / left
        upper += upper_ticks(4 * step * hinge * label_density / level)
    return upper

def verified_ceiling():
    previous_path = HERE / 'reflected_pivot_collar_receipt.json'
    previous = previous_path.read_bytes()
    parent = json.loads(previous)['bounds']
    assert parent['lower_cut'] == str(XI) and parent['upper_cut'] == '14/15'
    arm_gains = deep_arm_credit(144)
    deep = sum(arm_gains.values())
    reserve = parent['residual_ceiling_ticks'] + deep
    candidates = []
    for least in (Fraction(73, 200), Fraction(183, 500), Fraction(46, 125), Fraction(37, 100)):
        charge = weighted_quintet_ceiling(least, 1024)
        candidates.append({'least_source_cut': str(least), 'whole_row_charge_ticks': charge,
                           'strict_remaining_ceiling_ticks': reserve - charge})
    chosen = next(row for row in candidates if row['strict_remaining_ceiling_ticks'] > 0)
    return {'scale': SCALE, 'prefix_mesh': GRID, 'arm_gains_ticks_by_depth': arm_gains,
            'total_deep_gain_ticks': deep, 'reserve_after_deep_arms_ticks': reserve,
            'candidates': candidates, 'chosen': chosen,
            'prior_receipt_sha256': hashlib.sha256(previous).hexdigest()}


def lower_mask_gate(N, axis, last):
    first = integer_power(axis, 75) * integer_power(last, 100) < integer_power(N, 89)
    second = integer_power(last, 300) * integer_power(N, 83) < integer_power(axis, 150)
    return first or second


def quintet_certificate(N, x, labels, least):
    pair_products = [a * b for a, b in combinations(labels, 2)]
    assert len(pair_products) == 10 and prod(pair_products) == integer_power(x, 4)
    assert all(m <= N and pulse(m, x) for m in pair_products)
    direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
    assert direct == 6
    cutoff = Fraction(6, 5) - least
    cutoff_value = integer_power(N, cutoff.numerator)
    values = [integer_power(m, cutoff.denominator) for m in pair_products]
    retained = [m for m, value in zip(pair_products, values) if value <= cutoff_value]
    for q in labels:
        remaining = tuple(p for p in labels if p != q)
        pair_score = 0
        for d, rank in divisor_rotor_labels(remaining):
            e, rem = divmod(x, q * d)
            assert rem == 0 and (e <= N) == (N < q * d)
            if d <= N and e <= N:
                pair_score += 1 - 2 * (rank % 2)
        assert pair_score == direct
    nl, nh = log_interval(N)
    xl, xh = log_interval(x)
    gap_hi = cutoff * nh - Fraction(2, 5) * xl
    assert cutoff * nl > Fraction(2, 5) * xh
    intervals = [log_interval(m) for m in pair_products]
    hinge_lo = sum(max(0, cutoff * nl - hi) for _, hi in intervals)
    hinge_hi = sum(max(0, cutoff * nh - lo) for lo, _ in intervals)
    assert hinge_hi >= 10 * (cutoff * nl - Fraction(2, 5) * xh)
    return {'plain_pair_count': 10, 'retained_pairs': retained, 'full_score': direct,
            'strict_hinge_charge_in_rational_logs': hinge_lo >= 10 * gap_hi}


def replay(N, bank, least):
    lower, upper = N * N, N * (N + 2)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, 6)
    Z = power_cutoff(N, THETA.numerator, THETA.denominator)
    q_floor = power_cutoff(N, XI.numerator, XI.denominator)
    y_floor = power_cutoff(N, least.numerator, least.denominator)
    long_lo = power_cutoff(N, LAM_LO.numerator, LAM_LO.denominator)
    long_hi = power_cutoff(N, LAM_HI.numerator, LAM_HI.denominator)
    last_hi = power_cutoff(N, LAST_HI.numerator, LAST_HI.denominator)
    checks, bins, cases = Counter(), defaultdict(Counter), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        if len(labels) == 5 and labels[0] > y_floor and all(a * b <= N for a, b in combinations(labels, 2)):
            checked = quintet_certificate(N, x, labels, least)
            checks['whole_quintets'] += 1
            checks['pairs_removed_by_hinge'] += 10 - len(checked['retained_pairs'])
            if 'whole_quintet' not in cases:
                t, slot = divmod(x, W)
                checked.update({'x': x, 't_wave': t, 'r_slot': slot, 'factor_depths': factors})
                cases['whole_quintet'] = checked
        if labels[0] <= Z or len(labels) < 7:
            continue
        for q in labels:
            if q <= q_floor:
                continue
            remaining = tuple(p for p in labels if p != q)
            for d, rank in divisor_rotor_labels(remaining):
                if rank < 5 or rank % 2 == 0 or d > N or q * d <= N:
                    continue
                sources = tuple(p for p in remaining if pulse(p, d))
                assert len(sources) == rank and prod(sources) == d
                last = sources[-1]
                axis = q * (d // last)
                if last > last_hi or not long_lo < axis <= long_hi:
                    continue
                if not lower_mask_gate(N, axis, last):
                    continue
                e, rem = divmod(x, axis * last)
                assert rem == 0 and e <= N and pulse(axis * last, x)
                assert axis * last == q * d
                relative_depth = len(remaining) - rank
                reflected_sign = 1 - 2 * (relative_depth % 2)
                assert relative_depth == sum(pulse(p, e) for p in remaining)
                assert -1 + reflected_sign == (0 if len(labels) % 2 == 0 else -2)
                key = 'opposite_sign' if reflected_sign == 1 else 'same_sign'
                checks['deep_oriented_arms'] += 1
                bins[(rank, len(labels) % 4, x % 12, x % 4)][key] += 1
                checks['deep_' + key] += 1
                if key not in cases:
                    case = describe_cell(x, W, q, d, e, factors, True, address_weight(x, lower, H, axes))
                    case.update({'attached_source_labels': sources[:-1], 'short_axis': last,
                                 'long_axis': axis, 'marked_sign': -1, 'companion_sign': reflected_sign})
                    cases[key] = case
    return {'N': N, 'W': W, 'H': H, 'Z': Z, 'factorial_rung': ruler, 'checks': dict(checks),
            'depth_rotor_mod12_mod4_bins': [[list(k), dict(v)] for k, v in sorted(bins.items())],
            'addressed_cases': cases}


def synthetic_depth_controls():
    exponents = (607, 521, 127, 107)
    witnesses = ((223, 44, 3), (243, 49, 5), (285, 55, 11), (387, 60, 5),
                 (295, 128, 3), (249, 50, 5), (251, 155, 3))
    wider_witnesses = ((233, 57, 3), (237, 59, 5), (363, 61, 5), (243, 64, 11),
                       (361, 312, 3), (273, 338, 5))
    q, a, b, c = mersenne_labels(exponents)
    p1, p2, p3, p4, p5, r, s = proth_labels(witnesses)
    small_marked = (p1, p2, p3, p4, p5)
    *wide_marked, v = proth_labels(wider_witnesses)
    specifications = ((small_marked, (a, b, c, r), False), (small_marked, (a, b, s), False),
                      (wide_marked, (a, b, c, v), True))
    cases = []
    for marked, tail, wider in specifications:
        d, axis = prod(marked), q * prod(marked[:-1])
        last = marked[-1]
        e = prod(tail)
        x = q * d * e
        N = isqrt(x)
        L, U = N * N, N * (N + 2)
        labels = sorted((q, *marked, *tail))
        assert len(set(labels)) == len(labels) and prod(labels) == x
        assert all(p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
        assert L < x <= U and d <= N and e <= N and N < q * d
        assert integer_power(axis, LAM_LO.denominator) > integer_power(N, LAM_LO.numerator)
        assert integer_power(axis, LAM_HI.denominator) < integer_power(N, LAM_HI.numerator)
        assert integer_power(last, 3) < N
        if wider:
            assert integer_power(axis, 100) < integer_power(N, 81) and integer_power(last, 4) > N
        assert integer_power(q, 50) > integer_power(N, 11)
        assert integer_power(q, 100) < integer_power(N, 80)
        assert all(integer_power(p, 500) > integer_power(N, 27) for p in labels)
        assert lower_mask_gate(N, axis, last) and not lower_mask_gate(N, q, d)
        assert axis * last == q * d and divmod(x, axis * last) == (e, 0)
        W = 30030
        H = N // W * W
        axes = shift_axes(N, H, 6)
        w = address_weight(x, L, H, axes)
        assert w > 0
        cell = describe_cell(x, W, q, d, e, [(p, 1) for p in labels], True, w)
        del cell['address_weight']
        reflected_sign = 1 - 2 * (len(tail) % 2)
        cell.update({'N': N, 'N_bits': N.bit_length(), 'W': W, 'H': H, 'factorial_rung': factorial_ruler(N),
                     'attached_source_labels': marked[:-1], 'short_axis': last, 'long_axis': axis,
                     'marked_sign': -1, 'companion_sign': reflected_sign, 'paired_sum': reflected_sign - 1,
                     'wider_axis_and_tail_window': wider,
                     'unattached_depth_above_two': False, 'attached_depth_above_two': True})
        cases.append(cell)
    return {'mersenne_exponents': exponents, 'proth_witnesses': witnesses,
            'wider_proth_witnesses': wider_witnesses, 'cases': cases}


def synthetic_quintet(least):
    witnesses = ((1043, 321, 3), (561, 324, 5), (261, 328, 5), (345, 360, 7), (423, 378, 5))
    labels = tuple(proth_labels(witnesses))
    x = prod(labels)
    N = isqrt(x)
    assert N * N < x <= N * (N + 2)
    floor_test = integer_power(N, least.numerator)
    assert all(integer_power(p, least.denominator) > floor_test for p in labels)
    assert all(p <= N and pulse(p, x) and not pulse(p * p, x) for p in labels)
    cert = quintet_certificate(N, x, labels, least)
    assert 0 < len(cert['retained_pairs']) < 10 and cert['strict_hinge_charge_in_rational_logs']
    W = 30030
    H = N // W * W
    axes = shift_axes(N, H, 6)
    assert address_weight(x, N * N, H, axes) > 0
    pairs = []
    for p, r in combinations(labels, 2):
        cell = describe_cell(x, W, p, r, x // (p * r), [(v, 1) for v in labels], True, 1)
        del cell['address_weight']
        cell['retained_by_hinge'] = p * r in cert['retained_pairs']
        pairs.append(cell)
    cert.update({'N': N, 'N_bits': N.bit_length(), 'W': W, 'H': H, 'proth_witnesses': witnesses,
                 'factorial_rung': factorial_ruler(N), 'pair_receipts': pairs})
    return cert


def main():
    bounds = verified_ceiling()
    least = Fraction(bounds['chosen']['least_source_cut'])
    indices = (2350, 20887, 117091, 510510)
    bank = source_bank(indices[-1])
    shells = [replay(N, bank, least) for N in indices]
    totals = Counter()
    for shell in shells:
        totals.update(shell['checks'])
    deep = synthetic_depth_controls()
    quintet = synthetic_quintet(least)
    assert totals['deep_oriented_arms'] > 0
    totals['synthetic_depth_controls'] = len(deep['cases'])
    totals['synthetic_quintet_controls'] = 1
    totals['pairs_removed_by_hinge'] += quintet['plain_pair_count'] - len(quintet['retained_pairs'])
    result = {'all_checks_ok': True, 'native_operator_receipts': dict(totals), 'bounds': bounds,
              'shells': shells, 'deep_controls': deep, 'quintet_control': quintet}
    (HERE / 'coupled_depth_pair_bound_receipt.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(totals), 'bounds': bounds}, sort_keys=True))


if __name__ == '__main__':
    main()
