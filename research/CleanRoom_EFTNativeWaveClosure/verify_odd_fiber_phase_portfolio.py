#!/usr/bin/env python3
"""Replay the signed endpoint fibers and their square-shell carriers."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, independently_prime, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_full_proper_source_fold import cutoff_wave, positive_log_bracket, sharp_complement, signed_moduli
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, directed_ratio, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_signed_reciprocal_wave import SHELLS
from verify_smoothed_shadow_pairing import ceil_div, log_ratio
from verify_triangular_high_modulus import address_weight, integer_carry, triangular_count


HERE = Path(__file__).resolve().parent


def bands(x, q, r, v):
    d = r * v
    e = q * d
    u, rem = divmod(x, e)
    assert rem == 0 and pulse(e, x)
    return (d, e), (u, q * u)


def cell_type(k):
    if k < 2:
        return k
    return 2 + k % 2


def cross_band_clip(x, q, r, v, bottom, top):
    lower = max(bottom, r * v, ceil_div(x, q * r))
    upper = min(top, q * r * v - 1, (x - 1) // r)
    return lower, upper


def fiber_read(x, N, labels, bottom, top, weight):
    q, s, r = labels[0], labels[1], labels[-1]
    odd = len(labels) % 2
    short = r * s * s * s > top
    sharp = [0, 0, 0, 0]
    smoothed = [(0, 0) for _ in sharp]
    at_top = prime_at_top = unit_at_top = 0
    positive_cells = cross_cells = 0
    for v, k in divisor_rotor_labels(labels[1:-1]):
        first, second = bands(x, q, r, v)
        if odd and k == 1:
            lower, upper = cross_band_clip(x, q, r, v, bottom, top)
            if lower <= upper:
                assert x <= lower * q * r and lower * r < x and first[0] <= lower < first[1]
                cross_cells += 1
        signs = (2 * (k % 2) - 1, (1 - 2 * odd) * (1 - 2 * (k % 2)))
        channel = cell_type(k)
        for (a, b), sign in zip((first, second), signs):
            is_top = a <= top < b
            sharp[channel] += sign * (a <= N < b)
            at_top += sign * is_top
            prime_at_top += int(k == 1 and is_top)
            unit_at_top += int(k == 0 and is_top)
            smoothed[channel] = add_interval(smoothed[channel], sign, *weight(b))
            smoothed[channel] = add_interval(smoothed[channel], -sign, *weight(a))
            if odd and k % 2 and b > bottom and a <= top:
                assert r * v <= top
                positive_cells += 1
                assert not short or k == 1
        assert (first[0] <= N < first[1]) == (second[0] <= N < second[1])
    total = sum(sharp)
    whole = tuple(sum(a[i] for a in smoothed) for i in range(2))
    divisors = divisor_rotor_labels(labels)
    assert at_top == sum(1 - 2 * (k % 2) for d, k in divisors if d <= top)
    direct, midpoint = sharp_complement(x, q, divisors, N, bottom, top, weight, len(labels), True)
    assert midpoint == total
    assert max(whole[0], direct[0]) <= min(whole[1], direct[1])
    if odd and short:
        assert at_top <= prime_at_top - unit_at_top
        assert total <= sharp[1] + sharp[0]
    if odd and q * r > N:
        assert sharp == [-2, 0, 0, 0]
    if not odd:
        assert sharp == [0, 0, 0, 0]
    enclosure = (max(whole[0], direct[0]), min(whole[1], direct[1]))
    return sharp, enclosure, short, positive_cells, cross_cells


def nearest_portfolio_start(p, W):
    j, a = divmod(p, W)
    if a < 2:
        return j, 2
    return j + 1, 0


def portfolio_replay(L, U, W, primes, N):
    assert W % 2 == 0
    for a in range(W):
        j, phase = nearest_portfolio_start(W + a, W)
        assert phase in (0, 2) and W + a < j * W + phase <= W + a + W - 2
    checks = max_gap = dead = 0
    for p, q in zip(primes, primes[1:]):
        j, phase = nearest_portfolio_start(p, W)
        start = j * W + phase
        if start + 2 * W > U + 1:
            continue
        assert L < start
        lo = bisect_left(primes, start)
        hi = bisect_left(primes, start + 2 * W)
        if hi > lo:
            assert p < q <= primes[lo] and q - p <= 3 * W - 4
            checks += 1
            max_gap = max(max_gap, q - p)
        else:
            dead += 1
    example = None
    j, phase = nearest_portfolio_start(L, W)
    start = j * W + phase
    if start + 2 * W <= U + 1:
        first = bisect_left(primes, start)
        if first < len(primes) and primes[first] < start + 2 * W:
            example = [start, j, phase, primes[first]]
    if N == 20887 and W == 210:
        pinned = 436273070
        assert pinned % W == (L + 1) % W
        assert bisect_left(primes, pinned) == bisect_left(primes, pinned + W)
        j, phase = nearest_portfolio_start(pinned - 1, W)
        adjacent_start = j * W + phase
        i = bisect_left(primes, adjacent_start)
        assert primes[i] < adjacent_start + 2 * W and independently_prime(primes[i])
        example = [adjacent_start, j, phase, primes[i]]
    return {'width': W, 'live_selected_pairs': checks, 'dead_selected_pairs': dead,
            'max_gap_with_verified_pair': max_gap, 'live_address_example': example}


def square_residue_read(N, p, a, offset):
    s = N - p
    quotient_seed, row = divmod(N + s, a)
    m = p * a
    shift, residue = divmod(row * p + s * s + offset, m)
    assert divmod(N * N + offset, m) == (quotient_seed + shift, residue)
    assert (s * s + offset) % p == (N * N + offset) % p
    return residue


def square_phase_carries(N, H, M, bank):
    L = N * N
    offsets = (0, N // 3)
    bins = []
    for c in (1185, 1199, 1215, 1235):
        scale = power_cutoff(N, c - 1000, 1000)
        limit = N * scale
        ds = bank[bisect_left(bank, scale):bisect_right(bank, 2 * scale)]
        ticks = [[0, 0] for _ in offsets]
        checks = 0
        for p in bank[bisect_left(bank, (7 * N) // 8):bisect_right(bank, N)]:
            for a in ds:
                m = p * a
                if not limit < m <= 2 * limit:
                    continue
                for i, offset in enumerate(offsets):
                    z = L + offset
                    square_residue_read(N, p, a, offset)
                    square_residue_read(N, p, a, offset + H + 2 * (M - 1))
                    carry = integer_carry(z, H, m, M)
                    enclosure = directed_ratio(carry, m * M * M)
                    ticks[i] = add_interval(tuple(ticks[i]), 1, *enclosure)
                checks += 1
        bins.append([c, limit, checks, ticks])
    return {'offsets': offsets, 'columns': ['exponent_milli', 'modulus_floor', 'cells', 'carry_ticks'],
            'bins': bins}


def prefix_low_transfer(bank, L, N, H, M, Y):
    small = tuple(p for p in bank if p <= Y)
    clear_primes = bank[bisect_right(bank, Y):bisect_right(bank, N)]
    masks = divisor_rotor_labels(small)
    eligible = list(signed_moduli(clear_primes, N))
    observed = sum(sign * (1 - 2 * (k % 2)) * triangular_count(L, L + H, d * e, M)
                   for d, sign in eligible for e, k in masks)
    return {'marks': len(eligible) * len(masks), 'value': observed}


def cross_band_control(bank):
    q, v, s, t = 101, 103, 107, 109
    r = bank[bisect_left(bank, s * t)]
    factors = (q, v, s, t, r)
    assert all(independently_prime(p) for p in factors)
    x = prod(factors)
    N = isqrt(x)
    assert N * N < x <= N * N + 2 * N
    assert all(pulse(p, x) and p * p <= x for p in factors)
    _, anchor, remainder = factorial_ruler(N)
    assert N == anchor + remainder
    log_ticks = add_interval(positive_log_bracket(anchor), 1, *log_ratio(N, anchor))
    bottom, top, _ = cutoff_wave(N, 1004, 1, 'asymmetric', log_ticks)
    lower, upper = cross_band_clip(x, q, r, v, bottom, top)
    assert lower <= upper and (r * v <= lower < q * r * v) and lower * r < x <= lower * q * r
    W = 30030
    t_wave, r_slot = divmod(x, W)
    u_cof, rem = divmod(x, q * r * v)
    assert rem == 0 and x == t_wave * W + r_slot
    return {'physical': x, 'N': N, 'W': W, 't_wave': t_wave, 'r_slot': r_slot,
            'divisor': q * r * v, 'u_cof': u_cof, 'rem': rem, 'profile': factors,
            'species': exact_species([(p, 1) for p in factors]), 'cutoffs': [lower, upper]}


def stage(N, W, step, bank, widths):
    L, U, H = N * N, N * N + 2 * N, W * step
    M = (2 * N - H) // 2 + 1
    T, fifth = power_cutoff(N, 999, 1000), power_cutoff(N, 350, 1000)
    rung, anchor, remainder = factorial_ruler(N)
    Y = min(prod([rung] * 8), power_cutoff(N, 1, 8))
    log_ticks = add_interval(positive_log_bracket(anchor), 1, *log_ratio(N, anchor))
    bottom, top, smooth = cutoff_wave(N, 1004, 1, 'asymmetric', log_ticks)
    rows = proper_flicker_rows(N, bank)
    primes = [x for x in range(L + 1, U + 1) if x not in rows]
    prime_mass = sum(address_weight(x, L, H, M) for x in primes)
    lanes = set(widths[W])
    full = defaultdict(int)
    channels = defaultdict(lambda: [0] * 10)
    counts = defaultdict(int)
    example = None
    pronic_change = 0
    cross_band_cells = 0
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        mirror = L + U - x
        assert address_weight(L + U + 1 - x, L, H, M) == w
        wr = address_weight(mirror, L, H, M)
        assert abs(w - wr) <= H
        pronic_change += abs(w - wr)
        raw = tuple(rows.get(x, ()))
        if not raw or (raw[0] <= Y and x % W not in lanes):
            continue
        factors = profile_from_flicker(x, raw)
        squarefree = all(e == 1 for _, e in factors)
        q, r = factors[0][0], factors[-1][0]
        depth = len(factors)
        if q > Y:
            if r > N:
                # The independent support read through N has no high divisor on this row.
                assert x // r <= N and sum(1 - 2 * (k % 2) for _, k in divisor_rotor_labels(raw)) == 0
                full['outside_bank_rows'] += 1
            else:
                value = sum(1 - 2 * (k % 2) for d, k in divisor_rotor_labels(raw) if d <= N)
                if not squarefree:
                    full['squareful_score'] += w * value
                elif depth % 2:
                    full['odd_score'] += w * value
                else:
                    assert value == 0
                    full['even_zero_rows'] += 1
        if x % W not in lanes or not squarefree or r > T:
            continue
        labels = tuple(p for p, _ in factors)
        sharp, interval, short, marked, cross_cells = fiber_read(x, N, labels, bottom, top, smooth)
        counts['checked_fibers'] += 1
        counts['active_odd_product_cells'] += marked if depth % 2 else 0
        counts['sharp_unit_only_rows'] += bool(depth % 2 and q * r > N)
        cross_band_cells += cross_cells
        counts['sharp_zero_behind_second_source_wall'] += bool(depth % 2 and r * labels[1] > N >= q * r)
        cell = channels[(depth, int(short), int(depth == 5 and q <= fifth), int(q * r > N))]
        cell[0] += 1
        cell[1] += w * sum(sharp)
        cell[2] += w * max(0, sum(sharp))
        cell[3] += w * sharp[0]
        cell[4] += w * sharp[1]
        cell[5] += w * sharp[3]
        cell[6] += w * max(0, interval[0])
        cell[7] += w * max(0, interval[1])
        cell[8] += w * interval[0]
        cell[9] += w * interval[1]
        if example is None and depth % 2 and short and sum(sharp) > 0:
            v = next(p for p in labels[1:-1] if r * p <= N < q * r * p)
            modulus = q * r * v
            u, rem = divmod(x, modulus)
            t_wave, r_slot = divmod(x, W)
            assert rem == 0 and x == W * t_wave + r_slot == modulus * u
            assert u <= N and all(p > labels[1] - 1 for p, _ in factors
                                  if p not in (q, r, v))
            example = {'physical': x, 't_wave': t_wave, 'r_slot': r_slot, 'divisor': modulus,
                       'u_cof': u, 'rem': rem, 'factor_profile': factors,
                       'species': exact_species(factors), 'pivots_and_mark': [q, r, v]}
    full['prime_weight'] = prime_mass
    full['combined'] = prime_mass + full['odd_score'] + full['squareful_score']
    if N <= 20887:
        transfer = prefix_low_transfer(bank, L, N, H, M, Y)
        assert transfer['value'] == full['combined']
        counts['head_modulus_checks'] += transfer['marks']
    delta = N // ((rung + 1) * (rung + 1))
    collar_mass = sum(triangular_count(L, L + H, d, M) for d in range(N + 1, N + delta + 1))
    assert collar_mass <= 2 * H * delta * M
    counts['additive_collar_moduli'] += delta
    portfolio = [portfolio_replay(L, U, A, primes, N) for A in widths if 4 <= A <= W]
    return {'N': N, 'W0': W, 'H': H, 'Y': Y, 'T': T, 'M': M, 'log_ticks': log_ticks,
            'factorial_ruler': [rung, anchor, remainder], 'smooth_cutoffs': [bottom, top],
            'whole_sharp_bank': dict(full), 'checks': dict(counts), 'portfolio': portfolio,
            'triple_cell_example': example, 'pronic_raw_change': [pronic_change, M * M],
            'additive_collar': [delta, collar_mass, 2 * H * delta * M],
            'cross_band_singleton_unit_cells': cross_band_cells,
            'bins': [[*key, *value] for key, value in sorted(channels.items())],
            'square_phase': square_phase_carries(N, H, M, bank)}


def main():
    bank = source_bank(SHELLS[-1][0])
    widths = prefix_waves()
    data = [stage(N, W, step, bank, widths) for N, W, step in SHELLS]
    checks = {key: sum(f['checks'].get(key, 0) for f in data)
              for key in sorted({k for f in data for k in f['checks']})}
    control = cross_band_control(bank)
    checks['cross_band_control_addresses'] = 1
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE,
               'evidence_class': 'finite EFT fiber and phase replay',
               'native_operator_receipts': checks, 'frames': data, 'cross_band_control': control,
               'bin_columns': ['depth', 'single_prime_cap', 'low_quintet', 'sharp_unit_branch',
                               'rows', 'sharp_total', 'sharp_positive', 'sharp_unit', 'sharp_singleton',
                               'sharp_higher_odd', 'smoothed_positive_lower', 'smoothed_positive_upper',
                               'smoothed_signed_lower', 'smoothed_signed_upper']}
    (HERE / 'odd_fiber_phase_portfolio_receipt.json').write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(checks, sort_keys=True))


if __name__ == '__main__':
    main()
