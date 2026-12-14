#!/usr/bin/env python3
"""Replay the smoothed cutoff on physical Flicker divisor labels."""

from collections import defaultdict
from functools import lru_cache
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows, signed_divisors
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, log_bracket, power_cutoff
from verify_triangular_high_modulus import address_weight, asymptotic_center_upper_ticks


HERE = Path(__file__).resolve().parent
LOG2 = log_bracket(2, 1)
CDF_COEFFICIENTS = (1, -5, 10, -10, 5)
CDF_DENOMINATOR = 120 * prod([SCALE] * 4)


def ceil_div(n, d):
    return -(-n // d)


def log_ratio(n, d):
    assert n >= d > 0
    beats = n.bit_length() - d.bit_length()
    if n < d << beats:
        beats -= 1
    low, high = log_bracket(n, d << beats)
    return low + beats * LOG2[0], high + beats * LOG2[1]


def exponent_floor(N, milli):
    if milli <= 1000:
        return power_cutoff(N, milli, 1000)
    lower = N * power_cutoff(N, milli - 1000, 1000)
    upper = lower + N
    value = prod([N] * milli)
    while lower + 1 < upper:
        mid = (lower + upper) // 2
        if prod([mid] * 1000) <= value:
            lower = mid
        else:
            upper = mid
    assert prod([lower] * 1000) <= value < prod([lower + 1] * 1000)
    return lower


def five_uniform_cdf(z):
    if z <= 0:
        return 0, 0
    if z >= 5 * SCALE:
        return SCALE, SCALE
    numerator = sum(coef * prod([max(0, z - j * SCALE)] * 5)
                    for j, coef in enumerate(CDF_COEFFICIENTS))
    return numerator // CDF_DENOMINATOR, ceil_div(numerator, CDF_DENOMINATOR)


def build_cutoff_weights(N, rung, anchor, remainder):
    assert N == anchor + remainder
    log_anchor = log_ratio(anchor, 1)
    log_within = log_ratio(anchor + remainder, anchor)
    log_lower, log_upper = add_interval(log_anchor, 1, *log_within)
    independent = log_ratio(N, 1)
    assert max(log_lower, independent[0]) <= min(log_upper, independent[1])
    source = (exponent_floor(N, 1149), exponent_floor(N, 1199), 1199)
    supply = (exponent_floor(N, 950), N, 1000)
    reads = [0, 0]

    @lru_cache(maxsize=131_072)
    def weight(d, block):
        reads[0] += 1
        lo, hi, center = source if block else supply
        modulus = d * (2 * block if block else rung)
        if modulus <= lo:
            return 0, 0
        if modulus > hi:
            return SCALE, SCALE
        reads[1] += 1
        ml, mu = log_ratio(modulus, 1)
        u_lo = SCALE * ml // log_upper
        u_hi = ceil_div(SCALE * mu, log_lower)
        offset = (center - 50) * (SCALE // 1000)
        return five_uniform_cdf(100 * (u_lo - offset))[0], five_uniform_cdf(100 * (u_hi - offset))[1]

    return weight, reads, [source[0], source[1]], [supply[0], supply[1]]


def subtract_interval(a, b):
    return a[0] - b[1], a[1] - b[0]


def build_shadow_evaluator(weight):
    checks = [0, 0, 0]

    @lru_cache(maxsize=65_536)
    def evaluate(bank_hits, block):
        value = (0, 0)
        for d, sign in signed_divisors(bank_hits, prod(bank_hits)):
            value = add_interval(value, sign, *weight(d, block))
        checks[0] += 1
        if not bank_hits:
            return value
        p, *rest = bank_hits
        paired = (0, 0)
        for d, sign in signed_divisors(rest, prod(rest)):
            paired = add_interval(paired, sign, *subtract_interval(weight(d, block), weight(p * d, block)))
        assert paired == value
        checks[1] += 1
        if rest:
            q, *others = rest
            mixed = (0, 0)
            for d, sign in signed_divisors(others, prod(others)):
                fd = subtract_interval(weight(d, block), weight(p * d, block))
                fq = subtract_interval(weight(q * d, block), weight(p * q * d, block))
                mixed = add_interval(mixed, sign, *subtract_interval(fd, fq))
            assert mixed == value
            checks[2] += 1
        return value

    return evaluate, checks


def upper_abs(bounds):
    return max(abs(bounds[0]), abs(bounds[1]))


def with_mass(bounds, mass):
    lower, upper = bounds
    return lower // mass, ceil_div(upper, mass)


def replay(N, W, q, exponent, bank, phase, rows):
    L, H = N * N, W * q
    assert H <= N
    M = (2 * N - H) // 2 + 1
    U = L + H + 2 * (M - 1)
    mass = M * M
    rung, anchor, remainder = factorial_ruler(N)
    weight, weight_reads, source_cuts, supply_cuts = build_cutoff_weights(N, rung, anchor, remainder)
    shadow, checks = build_shadow_evaluator(weight)
    K = max(q - 1, power_cutoff(N, exponent, 1000))
    a = max(K, power_cutoff(N, 510 if exponent == 500 else exponent + 5, 1000))
    b = power_cutoff(N, 995 if exponent == 500 else 999, 1000)
    small_cuts = [power_cutoff(N, 1, den) for den in (20, 10, 8)]
    assert small_cuts[-1] <= K
    small_stats = [[[0, 0, 0, 0] for _ in (1, 2)] for _ in small_cuts]
    square_split = power_cutoff(N, 2, 3)
    square_tallies = [[0, 0] for _ in small_cuts]
    large_square_cofactors = set()
    square_hits_checked = 0
    signed_by_rank = [(0, 0) for _ in range(5)]
    absolute_by_rank = [0 for _ in range(5)]
    addresses_by_rank = [0 for _ in range(5)]
    samples = {}
    unit_slots = set(phase)
    credit, total_weight = 0, 0
    single_bank_rows, double_supply_rows = 0, 0
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        assert w > 0
        total_weight += w
        raw = rows.get(x, ())
        bank_hits = tuple(p for p in raw if p <= K)
        kept = tuple(p for p in raw if a < p <= b)
        square_hit = False
        for p in raw:
            square = p * p
            if pulse(square, x):
                u, rem = divmod(x, square)
                assert rem == 0 and L < square * u <= U
                square_hit = True
                square_hits_checked += 1
                if p > square_split:
                    assert u <= U // ((square_split + 1) * (square_split + 1))
                    assert u not in large_square_cofactors
                    large_square_cofactors.add(u)
        rank = len(kept)
        assert rank < len(signed_by_rank)
        addresses_by_rank[rank] += 1
        if not bank_hits:
            assert x % W in unit_slots
            credit += w * max(0, len(raw) - 1)
            continue
        supply = shadow(bank_hits, 0)
        value = subtract_interval((0, 0), supply)
        for p in kept:
            P = 1 << (p.bit_length() - 1)
            value = add_interval(value, 1, *shadow(bank_hits, P))
        signed_by_rank[rank] = add_interval(signed_by_rank[rank], w, *value)
        size = upper_abs(value)
        absolute_by_rank[rank] += w * size
        if len(bank_hits) == 1 and rung * bank_hits[0] <= supply_cuts[0]:
            assert value[1] <= 0
            single_bank_rows += 1
        if len(bank_hits) == 2 and rung * bank_hits[1] <= supply_cuts[0]:
            assert supply[0] >= 0
            double_supply_rows += 1
        for y, tallies, square_tally in zip(small_cuts, small_stats, square_tallies):
            count = sum(p <= y for p in bank_hits)
            if square_hit and count == 0:
                square_tally[0] += 1
                square_tally[1] += w * size
            for required, tally in enumerate(tallies, start=1):
                if count >= required:
                    tally[0] += 1
                    tally[1] += w * size
                    tally[2] += w * value[0]
                    tally[3] += w * value[1]
        if size and rank not in samples and len(bank_hits) >= 2:
            factors = profile(x, bank)
            t, r = divmod(x, W)
            assert prod(p for p, power in factors for _ in range(power)) == x
            assert all(pulse(p, x) and x // p * p == x for p in (*bank_hits, *kept))
            samples[rank] = {'physical': x, 't_wave': t, 'r_slot': r, 'bank_pivots': bank_hits[:2],
                             'kept_sources': kept, 'kept_cofactors': [x // p for p in kept], 'rem': 0,
                             'full_profile': factors, 'species': exact_species(factors),
                             'row_smoothed_weight_ticks': value}
    assert total_weight == H * mass
    assert square_hits_checked == sum(U // (p * p) - L // (p * p) for p in bank if p <= N)
    large_square_cap = U // ((square_split + 1) * (square_split + 1))
    for y, (count, _) in zip(small_cuts, square_tallies):
        assert count <= (U - L) // y + square_split + large_square_cap
    physical = (0, 0)
    for bounds in signed_by_rank:
        physical = add_interval(physical, 1, *bounds)
    return {'N': N, 'W': W, 'q': q, 'K': K, 'H': H, 'M': M, 'U': U, 'band': [a, b],
            'rung': rung, 'factorial_anchor': anchor, 'within_rung': remainder,
            'source_cutoff_transition': source_cuts, 'supply_cutoff_transition': supply_cuts,
            'small_prime_cuts': small_cuts,
            'small_prime_envelopes': [[{'rows': c, 'absolute_upper_ticks': ceil_div(v, mass),
                                       'signed_ticks': with_mass((lo, hi), mass)}
                                      for c, v, lo, hi in tallies] for tallies in small_stats],
            'single_bank_nonpositive_rows': single_bank_rows, 'double_bank_nonnegative_supply_rows': double_supply_rows,
            'square_cutoff_split': square_split, 'square_pulses_checked': square_hits_checked,
            'large_square_distinct_cofactors': len(large_square_cofactors),
            'square_rows_above_small_cuts': [{'rows': c, 'absolute_upper_ticks': ceil_div(v, mass)}
                                            for c, v in square_tallies],
            'rank_addresses': addresses_by_rank, 'rank_signed_ticks': [with_mass(v, mass) for v in signed_by_rank],
            'rank_absolute_upper_ticks': [ceil_div(v, mass) for v in absolute_by_rank],
            'smoothed_physical_tail_ticks': with_mass(physical, mass),
            'smoothed_physical_tail_less_credit_ticks': with_mass(
                add_interval(physical, -1, SCALE * credit, SCALE * credit), mass),
            'cutoff_weights_and_transition_reads': weight_reads,
            'direct_and_pivot_shadow_reads': checks, 'examples': samples}


def main():
    stages = ((6, 5, 37, 500), (30, 7, 220, 450), (210, 11, 2350, 450),
              (2310, 13, 30030, 500), (30030, 17, 510510, 450))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    frames = [replay(N, W, q, a, bank, waves[W], proper_flicker_rows(N, bank))
              for W, q, N, a in stages]
    assert log_bracket(3, 1)[1] * 10 < 11 * SCALE
    assert 9 * 11 * 50 * 50 < 8 * 10 * 57 * 57
    assert 400 * 3 < 4 * 361
    center_limits = asymptotic_center_upper_ticks()
    mean_saving = SCALE * 61 // 10830
    averaged_limits = [limit - mean_saving for _, _, _, limit in center_limits]
    assert averaged_limits[0] < -SCALE // 10
    assert max(averaged_limits) < -96 * SCALE // 1000
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE, 'cutoff_width_denominator': 20,
               'centering_limit_upper_ticks': center_limits,
               'averaged_centering_limit_upper_ticks': averaged_limits, 'frames': frames,
               'native_operator_receipts': {
                   'recursive_prime_wave_bank_promotion': len(waves),
                   'shadow_divisor_weight_pivot': sum(f['direct_and_pivot_shadow_reads'][1] for f in frames),
                   'shadow_divisor_weight_two_pivots': sum(f['direct_and_pivot_shadow_reads'][2] for f in frames),
                   'waveset_depth_two_pulse': sum(f['square_pulses_checked'] for f in frames)}}
    (HERE / 'smoothed_shadow_pairing_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(receipt['native_operator_receipts'], sort_keys=True))


if __name__ == '__main__':
    main()
