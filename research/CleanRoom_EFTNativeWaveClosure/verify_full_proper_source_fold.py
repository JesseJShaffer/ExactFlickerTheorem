#!/usr/bin/env python3
"""Replay the full proper-source mask and its complementary divisor cells."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import ceil_div, exponent_floor, five_uniform_cdf, log_ratio, with_mass
from verify_triangular_high_modulus import address_weight, triangular_count


HERE = Path(__file__).resolve().parent
CUTS = ((1004, 1, 'equal'), (1004, 1, 'asymmetric'), (1199, 50, 'equal'))
OWNER_EDGES = (100, 200, 284, 325, 350, 375)
ASYMMETRIC_TERMS = [(j, c) for j, c in enumerate((1, -4, 6, -4, 1))]
ASYMMETRIC_TERMS += [(j + 12, -c) for j, c in ASYMMETRIC_TERMS]
ASYMMETRIC_DENOMINATOR = 120 * 12 * prod([SCALE] * 4)


@lru_cache(maxsize=131072)
def positive_log_bracket(n):
    return log_ratio(n, 1)


def asymmetric_cdf(z):
    if z <= 0:
        return 0, 0
    if z >= 16 * SCALE:
        return SCALE, SCALE
    numerator = sum(c * prod([max(0, z - j * SCALE)] * 5) for j, c in ASYMMETRIC_TERMS)
    return numerator // ASYMMETRIC_DENOMINATOR, ceil_div(numerator, ASYMMETRIC_DENOMINATOR)


def cutoff_wave(N, center, width, profile, log_bounds):
    bottom, top = [exponent_floor(N, exponent) for exponent in (center - width, center)]
    log_lo, log_hi = log_bounds
    base = (center - width) * (SCALE // 1000)
    cdf, stretch = (asymmetric_cdf, 16000) if profile == 'asymmetric' else (five_uniform_cdf, 5000)

    @lru_cache(maxsize=65536)
    def weight(d):
        if d <= bottom:
            return 0, 0
        if d > top:
            return SCALE, SCALE
        lo, hi = positive_log_bracket(d)
        first = SCALE * lo // log_hi
        last = ceil_div(SCALE * hi, log_lo)
        return (cdf(stretch * (first - base) // width)[0],
                cdf(ceil_div(stretch * (last - base), width))[1])

    return bottom, top, weight


def low_weight(weight, d):
    lo, hi = weight(d)
    return SCALE - hi, SCALE - lo


def signed_moduli(primes, cap, modulus=1, sign=1, start=0):
    yield modulus, sign
    stop = bisect_right(primes, cap // modulus, start)
    for i in range(start, stop):
        yield from signed_moduli(primes, cap, modulus * primes[i], -sign, i + 1)


def low_transfer(L, H, M, cutoff_primes, a_top, weight):
    total = (0, 0)
    nmoduli = 0
    for modulus, sign in signed_moduli(cutoff_primes, a_top):
        nmoduli += 1
        count = triangular_count(L, L + H, modulus, M)
        total = add_interval(total, sign * count, *low_weight(weight, modulus))
    return total, nmoduli


def sharp_complement(x, least, signs, N, bottom, top, weight, depth, squarefree):
    high = (0, 0)
    mirrored = (0, 0)
    midpoint = delta_cells = 0
    larger_pairs = smaller_triplets = (0, 0)
    low_pairs = odd_peeled = 0
    y = x // least
    for d, order in signs:
        sign = 1 - 2 * (order % 2)
        if d > bottom:
            high = add_interval(high, -sign, *weight(d))
        if d <= N:
            midpoint += sign
            if depth == 5 and order == 2:
                low_pairs += 1
            if squarefree and depth % 2 == 1 and not pulse(least, d) and y // d <= N:
                assert d * (y // d) == y
                odd_peeled += sign
        elif d <= top:
            delta_cells += 1
        if squarefree and depth % 2 == 0:
            v = x // d
            if max(d, v) <= top:
                mirrored = add_interval(mirrored, sign, *low_weight(weight, max(d, v)))
        if squarefree and depth == 4:
            if order == 2 and N < d <= top:
                larger_pairs = add_interval(larger_pairs, 1, *low_weight(weight, d))
            if order == 3 and d <= top:
                smaller_triplets = add_interval(smaller_triplets, 1, *low_weight(weight, d))
    if squarefree and depth == 3:
        assert high[1] <= 0 and midpoint == -2
    if squarefree and depth == 5:
        assert midpoint == 2 * low_pairs - 14
    if squarefree and depth % 2 == 1:
        assert midpoint == odd_peeled
    if squarefree and depth % 2 == 0:
        assert midpoint == 0
        assert max(2 * high[0], mirrored[0]) <= min(2 * high[1], mirrored[1])
        if depth == 4:
            pair_fold = add_interval(larger_pairs, -1, *smaller_triplets)
            assert max(high[0], pair_fold[0]) <= min(high[1], pair_fold[1])
            assert high[1] <= 3 * SCALE
    assert -delta_cells * SCALE <= high[0] - midpoint * SCALE <= high[1] - midpoint * SCALE
    assert high[1] - midpoint * SCALE <= delta_cells * SCALE
    return high, midpoint


def check_quintet_pairs(audible, x, N, U, floor):
    assert all(p >= floor + 1 and p * p <= x and pulse(p, x) for p in audible)
    pairs = [p * q for p, q in combinations(audible, 2)]
    assert len(set(pairs)) == 10
    assert all(prod([floor + 1] * 2) <= d and d * prod([floor + 1] * 3) <= U
               and d * (x // d) == x and pulse(d, x) for d in pairs)
    return 6


def quintet_slab_pincer():
    """Outward rational upper sum for the adaptive quadratic cofactor room."""
    upper = 0
    for k in range(350, 375):
        width_numerator = 2000 - 5 * k
        room_numerator = 40 * (1199 - 3 * (k + 1))
        for j in range(1, 21):
            x_numerator = j * width_numerator
            den = k * k * k * (room_numerator - x_numerator)
            assert den > 0
            upper += ceil_div(50 * width_numerator * x_numerator * SCALE, den)
    assert 20 * upper < 3 * SCALE
    return upper


def replay_stage(N, W, step, bank, lanes, rows):
    H, L, U = W * step, N * N, N * N + 2 * N
    M = (2 * N - H) // 2 + 1
    T = power_cutoff(N, 999, 1000)
    quintet_floor = power_cutoff(N, 375, 1000)
    edge_labels = [power_cutoff(N, exponent, 1000) for exponent in OWNER_EDGES]
    assert H <= N and L + H + 2 * (M - 1) == U
    assert 1 < T < N
    rung, anchor, offset = factorial_ruler(N)
    log_bounds = add_interval(positive_log_bracket(anchor), 1, *log_ratio(N, anchor))
    waves = [cutoff_wave(N, c, delta, profile, log_bounds) for c, delta, profile in CUTS]
    assert all(U <= bottom * (T + 1) and T <= bottom for bottom, _, _ in waves)
    profiles = [defaultdict(lambda: [0, 0, 0, 0, 0]) for _ in CUTS]
    owner_strata = [defaultdict(lambda: [0, 0, 0]) for _ in CUTS]
    complete_high = [(0, 0) for _ in CUTS]
    unit_high = [(0, 0) for _ in CUTS]
    exact_clear = exact_prime = late = 0
    counts = defaultdict(int)
    sample = None
    unit_set = set(lanes)
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        raw = rows.get(x, ())
        audible = tuple(p for p in raw if p <= T)
        exact_clear += w * (not audible)
        exact_prime += w * (not raw)
        late += w * (bool(raw) and not audible)
        assert not raw or raw[0] * raw[0] <= L
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > T:
            assert prod(audible) * factors[-1][0] <= x
            assert all(prod(audible) <= bottom for bottom, _, _ in waves)
            counts['large_prime_cutoff'] += 1
            continue
        assert audible == tuple(p for p, _ in factors)
        depth = len(audible)
        squarefree = all(e == 1 for _, e in factors)
        assert not squarefree or depth >= 3
        terms = divisor_rotor_labels(audible)
        if squarefree and depth == 5 and audible[0] > quintet_floor:
            midpoint = sum(1 - 2 * (degree % 2) for d, degree in terms if d <= N)
            assert midpoint <= check_quintet_pairs(audible, x, N, U, quintet_floor)
            counts['covered_quintet_pair_cells'] += 10
        owner_index = bisect_left(edge_labels, audible[0])
        unit = x % W in unit_set
        assert not unit or tuple(p for p, _ in factors if p <= step) in ((), (step,))
        for i, (bottom, top, weight) in enumerate(waves):
            high, midpoint = sharp_complement(x, audible[0], terms, N, bottom, top, weight, depth, squarefree)
            complete_high[i] = add_interval(complete_high[i], w, *high)
            if unit:
                unit_high[i] = add_interval(unit_high[i], w, *high)
            counts['even_balanced_fold'] += int(squarefree and depth % 2 == 0)
            counts['odd_least_source_peel'] += int(squarefree and depth % 2 == 1)
            counts['triprime_sign'] += int(squarefree and depth == 3)
            counts['five_factor_midpoint'] += int(squarefree and depth == 5)
            values = profiles[i][(int(squarefree), depth, int(unit))]
            values[0] += w
            values[1] += w * high[0]
            values[2] += w * high[1]
            values[3] += w * max(0, high[1])
            values[4] += w * midpoint
            if squarefree:
                by_owner = owner_strata[i][(owner_index, depth)]
                by_owner[0] += w * high[0]
                by_owner[1] += w * high[1]
                by_owner[2] += w * max(0, high[1])
        if unit and squarefree and depth >= 4 and sample is None:
            d = audible[0] * audible[-1]
            u, rem = divmod(x, d)
            t, r = divmod(x, W)
            assert x == W * t + r == d * u + rem and rem == 0 and pulse(d, x)
            sample = {'physical': x, 't_wave': t, 'r_slot': r, 'd': d, 'u_cof': u, 'rem': rem,
                      'profile': factors, 'species': exact_species(factors), 'midpoint': N, 'W': W}

    assert exact_clear - exact_prime == late
    cutoff_primes = bank[:bisect_right(bank, T)]
    audits = []
    for i, (_, top, weight) in enumerate(waves):
        if top > 1000000:
            audits.append(None)
            continue
        totals, checks = low_transfer(L, H, M, cutoff_primes, top, weight)
        counts['triangular_low_fold'] += checks
        row_bounds = add_interval(complete_high[i], exact_clear, SCALE, SCALE)
        assert max(totals[0], row_bounds[0]) <= min(totals[1], row_bounds[1])
        audits.append(with_mass(totals, M * M))
    return {'N': N, 'W': W, 'H': H, 'M': M, 'T': T, 'log_pincer_ticks': log_bounds,
            'factorial_ruler': [rung, anchor, offset], 'cutoff_endpoints': [[b, a] for b, a, _ in waves],
            'native_clear_weight': [exact_clear, M * M], 'native_prime_weight': [exact_prime, M * M],
            'late_proper_weight': [late, M * M], 'low_transfer_ticks': audits,
            'complete_high_ticks': [with_mass(value, M * M) for value in complete_high],
            'unit_coset_high_ticks': [with_mass(value, M * M) for value in unit_high],
            'strata_raw_by_squarefree_distinct_depth_unit': [
                [[*key, *v] for key, v in sorted(table.items())] for table in profiles],
            'owner_edge_labels': edge_labels,
            'squarefree_owner_strata_raw': [
                [[*key, *v] for key, v in sorted(table.items())] for table in owner_strata],
            'placed_example': sample, 'checks': dict(counts)}


def main():
    calibration = (101, 103, 107, 109, 113)
    x = prod(calibration)
    calibration_N = isqrt(x)
    midpoint = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(calibration) if d <= calibration_N)
    assert midpoint == check_quintet_pairs(calibration, x, calibration_N,
                                            calibration_N * (calibration_N + 2),
                                            power_cutoff(calibration_N, 375, 1000))
    stages = ((210, 11, 2350), (210, 11, isqrt(436273009)), (2310, 13, 30030),
              (2310, 13, calibration_N), (30030, 17, 510510))
    bank = source_bank(stages[-1][2])
    assert set(calibration).issubset(bank)
    lanes = prefix_waves()
    frames = []
    for W, step, N in stages:
        frames.append(replay_stage(N, W, step, bank, lanes[W], proper_flicker_rows(N, bank)))
    counts = defaultdict(int)
    for f in frames:
        for mode, n in f['checks'].items():
            counts[mode] += n
    receipt = {'all_checks_ok': True, 'evidence_class': 'exact finite Flicker replay', 'tick_scale': SCALE,
               'quintet_calibration': {'N': calibration_N, 'x': x, 'support': calibration, 'midpoint': midpoint},
               'quintet_slab_upper_ticks': quintet_slab_pincer(),
               'cutoff_center_and_width_milli': CUTS, 'native_operator_receipts': counts,
               'owner_edge_exponents_milli': OWNER_EDGES,
               'owner_strata_raw_columns': ['band', 'depth', 'high_lower', 'high_upper', 'positive_upper'],
               'stratum_raw_columns': ['squarefree', 'distinct_depth', 'old_prefix_clear', 'mass',
                                       'high_lower', 'high_upper', 'positive_upper', 'sharp_midpoint'],
               'frames': frames}
    (HERE / 'full_proper_source_fold_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
