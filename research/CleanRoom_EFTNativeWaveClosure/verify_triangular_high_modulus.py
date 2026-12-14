#!/usr/bin/env python3
"""Replay the triangular quotient carry and screened pair credit."""

from bisect import bisect_right
from collections import defaultdict
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import (
    choose_two,
    merge_mean,
    prime_blocks,
    proper_flicker_rows,
    signed_divisors,
    triangle_read,
)
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, directed_ratio, log_bracket, power_cutoff


HERE = Path(__file__).resolve().parent


def triangular_count(start, end, divisor, shifts):
    return triangle_read(end, divisor, shifts) - triangle_read(start, divisor, shifts)


def triangular_prefix(last, shifts):
    return (choose_two(max(0, last + 2)) - 2 * choose_two(max(0, last + 2 - shifts)) +
            choose_two(max(0, last + 2 - 2 * shifts)))


def address_weight(x, L, H, shifts):
    return triangular_prefix(x - L - 1, shifts) - triangular_prefix(x - L - H - 1, shifts)


def integer_carry(L, H, modulus, shifts):
    return modulus * triangular_count(L, L + H, modulus, shifts) - H * shifts * shifts


def test_period_cancellation():
    tested, sharp = 0, 0
    for d in range(1, 25):
        for L in range(d):
            for H in (1, d // 2, d, d + 1, 2 * d - 1):
                for M in (1, d, d + 1, 2 * d - 1, 3 * d + d // 2):
                    total = integer_carry(L, H, d, M)
                    direct = sum(min(j + 1, 2 * M - 1 - j) *
                                 (((L + j) % d) - ((L + H + j) % d)) for j in range(2 * M - 1))
                    assert total == direct == integer_carry(L, H, d, M % d)
                    cap = d * (M % d) * (H % d)
                    assert abs(total) <= cap
                    tested += 1
                    sharp += abs(total) == cap and cap > 0
    return tested, sharp


def test_bank_mobius_convolution(bank):
    checks = 0
    for K in (3, 7, 13, 31):
        small = bank[:bisect_right(bank, K)]
        for d in range(1, 601):
            factors = profile(d, bank)
            expected = 0
            if all(e == 1 and p <= K for p, e in factors):
                expected = -1 if len(factors) % 2 else 1
            actual = 0
            for v in range(1, d + 1):
                if not pulse(v, d) or any(pulse(p, v) for p in small):
                    continue
                factors = profile(d // v, bank)
                if all(e == 1 for _, e in factors):
                    actual += -1 if len(factors) % 2 else 1
            assert expected == actual
            checks += 1
    return checks


def asymptotic_center_upper_ticks():
    log65_hi = 6 * log_bracket(2, 1)[1] + log_bracket(65, 64)[1]
    gamma_lower = sum(SCALE // k for k in range(1, 65)) - log65_hi
    assert gamma_lower > log_bracket(100, 57)[1]
    bounds = []
    for alpha, a, b in ((450, 455, 999), (480, 485, 999), (500, 510, 995)):
        source_mass_lo = log_bracket(b, a)[0]
        first = -(-(570 * (SCALE - source_mass_lo)) // alpha)
        supply_lo = SCALE + log_bracket(1000 - alpha, alpha)[0]
        source_log_hi = log_bracket((1199 - alpha) * (1199 - a), alpha * a)[1]
        source_hi = -(-(1000 * source_log_hi) // 1199)
        upper = first - supply_lo + source_hi
        assert 100 * upper < -9 * SCALE
        bounds.append([alpha, a, b, upper])
    assert 2 * 400 * 9 * 10_000 > 7 * 121 * 65 * 29 * 30
    return bounds


def physical_modulus_cap(N):
    lower = N * power_cutoff(N, 199, 1000)
    upper = lower + N
    value = prod([N] * 1199)
    while lower + 1 < upper:
        mid = (lower + upper) // 2
        if prod([mid] * 1000) <= value:
            lower = mid
        else:
            upper = mid
    assert prod([lower] * 1000) <= value < prod([lower + 1] * 1000)
    return lower


def averaged_tail(N, W, q, num, bank, residues, rows):
    L, H = N * N, W * q
    M = (2 * N - H) // 2 + 1
    U = L + H + 2 * (M - 1)
    mass = M * M
    K = max(q - 1, power_cutoff(N, num, 1000))
    a = max(K, power_cutoff(N, 510 if num == 500 else num + 5, 1000))
    b = power_cutoff(N, 995 if num == 500 else 999, 1000)
    sources = bank[bisect_right(bank, a):bisect_right(bank, b)]
    small = bank[:bisect_right(bank, K)]
    r, anchor, offset = factorial_ruler(N)
    old_supply = power_cutoff(N, 999, 1000)
    supply_cut = max(old_supply, N // r)
    B = physical_modulus_cap(N)
    blocks = [(P, ps, old, max(old, B // (2 * P))) for P, ps, old in prime_blocks(N, sources, old_supply)]
    cut = {p: new for _, ps, _, new in blocks for p in ps}
    old_cut = {p: old for _, ps, old, _ in blocks for p in ps}
    active_units = set(residues)
    terms = signed_divisors(small, max([supply_cut, *cut.values()]))
    low_supply, low_debit, lifts = 0, 0, 0
    carry_supply, carry_source = (0, 0), (0, 0)
    supply_euler, source_euler = (0, 0), (0, 0)
    for d, sign in terms:
        if d <= supply_cut:
            amount = triangular_count(L, L + H, d, M)
            carry = d * amount - mass * H
            assert abs(carry) <= d * (M % d) * (H % d)
            carry_supply = add_interval(carry_supply, sign, *directed_ratio(carry, d * mass))
            supply_euler = add_interval(supply_euler, sign, *directed_ratio(H, d))
            low_supply += sign * amount
            lifts += 1
        for _, ps, _, limit in blocks:
            if d > limit:
                continue
            for p in ps:
                m = p * d
                amount = triangular_count(L, L + H, m, M)
                carry = m * amount - mass * H
                assert abs(carry) <= m * (M % m) * (H % m)
                carry_source = add_interval(carry_source, sign, *directed_ratio(carry, m * mass))
                source_euler = add_interval(source_euler, sign, *directed_ratio(H, m))
                low_debit += sign * amount
                lifts += 1
    full_supply, full_debit, credit, counted_weight = 0, 0, 0, 0
    high_supply, high_debit, count3 = 0, 0, 0
    max_old_v, max_new_v = 0, 0
    dual = defaultdict(int)
    for x in range(L + 1, U + 1):
        weight = address_weight(x, L, H, M)
        assert weight > 0
        counted_weight += weight
        proper = rows.get(x, ())
        early = [p for p in proper if p <= K]
        kept = [p for p in proper if p in cut]
        if not early:
            assert x % W in active_units
            full_supply += weight
            full_debit += weight * len(kept)
            credit += weight * max(0, len(proper) - 1)
        for d, sign in signed_divisors(early, x):
            if d > supply_cut:
                high_supply += sign * weight
            for p in kept:
                if d > old_cut[p]:
                    max_old_v = max(max_old_v, x // (p * d))
                if d <= cut[p]:
                    continue
                v, rem = divmod(x, p * d)
                assert rem == 0 and 0 < v <= U // (p * (cut[p] + 1))
                max_new_v = max(max_new_v, v)
                high_debit += sign * weight
                count3 += len(kept) >= 3
                dual[p, v] += sign * weight
    assert counted_weight == H * mass
    assert high_debit == sum(dual.values())
    assert full_debit - full_supply == low_debit - low_supply + high_debit - high_supply
    keys = sorted(dual)
    samples = min(37, len(keys))
    confirmed = 0
    for i in range(samples):
        p, v = keys[i * (len(keys) - 1) // max(1, samples - 1)]
        check = 0
        for d in range(max(cut[p], L // (p * v)) + 1, U // (p * v) + 1):
            factors = profile(d, bank)
            assert prod(f for f, e in factors for _ in range(e)) == d
            if all(e == 1 and f <= K for f, e in factors):
                sign = -1 if len(factors) % 2 else 1
                check += sign * address_weight(p * d * v, L, H, M)
        assert check == dual[p, v]
        confirmed += 1
    nominal = merge_mean(H, K, bank, sources)
    full = add_interval(nominal, 1, *directed_ratio(full_debit - full_supply, mass))
    low = add_interval(carry_source, -1, *carry_supply)
    exact_euler = add_interval(add_interval(nominal, -1, *supply_euler), 1, *source_euler)
    exact_tail = add_interval(exact_euler, 1, *directed_ratio(high_debit - high_supply, mass))
    remaining = add_interval(full, -1, *low)
    assert max(exact_tail[0], remaining[0]) <= min(exact_tail[1], remaining[1])
    return {'N': N, 'K': K, 'W': W, 'q': q, 'L': L, 'H': H, 'U': U, 'M': M,
            'factorial_rung': r, 'factorial_anchor': anchor, 'within_rung': offset,
            'new_physical_modulus_cut': B, 'supply_cut_old_new': [old_supply, supply_cut],
            'source_cuts': [[P, len(ps), old, new] for P, ps, old, new in blocks],
            'max_dual_quotient_old_new': [max_old_v, max_new_v],
            'dual_fibers': len(dual), 'independent_dual_checks': confirmed,
            'three_source_tail_placements': count3, 'weighted_lifted_remainders': lifts,
            'averaged_full_error_ticks': full, 'averaged_removed_error_ticks': low,
            'averaged_remaining_error_ticks': remaining,
            'remaining_physical_ticks': directed_ratio(high_debit - high_supply, mass),
            'remaining_euler_center_ticks': exact_euler,
            'averaged_repeat_credit_ticks': directed_ratio(credit, mass),
            'averaged_remainder_less_credit_ticks':
                add_interval(add_interval(full, -1, *low), -1, *directed_ratio(credit, mass))}


def lower_rosser_terms(bank, level):
    terms = [(1, 1)]
    descending = tuple(reversed(bank))

    def extend(start, current, depth):
        for j in range(start, len(descending)):
            p = descending[j]
            d = current * p
            if depth % 2 == 1 and d * p * p >= level:
                continue
            assert d < level
            terms.append((d, 1 if depth % 2 else -1))
            extend(j + 1, d, depth + 1)

    extend(0, 1, 0)
    return terms


def pair_credit(N, W, q, bank, exponent, rows):
    L, H = N * N, W * q
    M = (2 * N - H) // 2 + 1
    U = L + H + 2 * (M - 1)
    K = power_cutoff(N, exponent, 100)
    a, b = (29, 30) if exponent == 28 else (47, 49)
    P, Q = power_cutoff(N, a, 100), power_cutoff(N, b, 100)
    small = bank[:bisect_right(bank, K)]
    first = bank[bisect_right(bank, K):bisect_right(bank, P)]
    second = bank[bisect_right(bank, P):bisect_right(bank, Q)]
    catalog = [(p, s, p * s) for p in first for s in second]
    assert len(catalog) == len({d for _, _, d in catalog})
    level = power_cutoff(N, 121, 200) if exponent == 28 else 0
    rank_cap, onset = 0, K + 1
    while onset <= U:
        rank_cap += 1
        onset *= K + 1
    proper_weight = sum(address_weight(x, L, H, M) * max(len(ps) - 1, 0)
                        for x, ps in rows.items() if ps[0] > K and x <= U)
    total, lower, example = 0, 0, None
    for p, s, d in catalog:
        for v in range(L // d + 1, U // d + 1):
            x = d * v
            weight = address_weight(x, L, H, M)
            bank_hits = [f for f in small if pulse(f, v)]
            assert (not bank_hits) == (rows[x][0] > K)
            total += weight * (not bank_hits)
            if level:
                value = sum(sign for _, sign in lower_rosser_terms(bank_hits, level))
                assert value <= (not bank_hits)
                lower += weight * value
            if example is None and not bank_hits:
                quot, slot = divmod(x, W)
                factors = profile(x, bank)
                assert prod(f for f, e in factors for _ in range(e)) == x
                example = {'x': x, 't_wave': quot, 'r_slot': slot, 'sources': [p, s],
                           'product_cofactor': v, 'rem': x % d, 'weight': weight,
                           'species': exact_species(factors), 'factor_profile': factors}
    assert 2 * total <= rank_cap * proper_weight
    weighted_check = 0
    if level:
        terms = lower_rosser_terms(small, level)
        for e, sign in terms:
            for _, _, d in catalog:
                weighted_check += sign * triangular_count(L, L + H, d * e, M)
        assert lower == weighted_check <= total
    return {'N': N, 'K': K, 'K_exponent_hundredths': exponent, 'W': W,
            'H': H, 'M': M, 'pair_products': len(catalog), 'rank_cap': rank_cap,
            'weighted_pair_count': total, 'weighted_rosser_minorant': lower if level else None,
            'averaged_pair_credit_floor_ticks': directed_ratio(2 * total, rank_cap * M * M)[0],
            'averaged_repeat_credit_ticks': directed_ratio(proper_weight, M * M),
            'rosser_level': level, 'example': example}


def main():
    stages = ((6, 5, 37), (30, 7, 220), (210, 11, 2350), (2310, 13, 30030),
              (30030, 17, 510510))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    checks, sharp = test_period_cancellation()
    tails, credits = [], []
    for W, q, N in stages:
        rows = proper_flicker_rows(N, bank)
        for exponent in (500, 450):
            tails.append(averaged_tail(N, W, q, exponent, bank, waves[W], rows))
        if N >= 2350:
            for exponent in (28, 45):
                credits.append(pair_credit(N, W, q, bank, exponent, rows))
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE, 'tails': tails, 'credits': credits,
               'integer_carry_equality_cases': sharp,
               'asymptotic_center_upper_ticks': asymptotic_center_upper_ticks(),
               'native_operator_receipts': {
                   'triangular_carry_abs_le': checks,
                   'bank_mobius_prime_factor_convolution': test_bank_mobius_convolution(bank),
                   'prime_wave_prefixes': len(waves),
                   'lifted_large_divisor_dual_sum': sum(row['independent_dual_checks'] for row in tails),
                   'triangular_shift_second_difference': sum(row['weighted_lifted_remainders'] for row in tails)}}
    (HERE / 'triangular_high_modulus_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(receipt['native_operator_receipts'], sort_keys=True))


if __name__ == '__main__':
    main()
