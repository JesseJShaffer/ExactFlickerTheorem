#!/usr/bin/env python3
"""Check the prime-axis envelope, signed carry and trimmed-band budget."""

from bisect import bisect_right
from functools import lru_cache
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import clipped_residues, prefix_waves, source_bank
from verify_near_source_phase import factorial_ruler, supported_weights


HERE = Path(__file__).resolve().parent
SCALE = 1_000_000_000_000


def directed_ratio(num, den):
    lower, rem = divmod(SCALE * num, den)
    return lower, lower + int(rem != 0)


def add_interval(value, weight, lower, upper):
    a, b = value
    if weight < 0:
        lower, upper = upper, lower
    return a + weight * lower, b + weight * upper


def log_bracket(num, den):
    part, whole = num - den, num + den
    a, b = part, whole
    lower, upper = 0, 0
    for i in range(32):
        lo, hi = directed_ratio(2 * a, (2 * i + 1) * b)
        lower += lo
        upper += hi
        a *= part * part
        b *= whole * whole
    _, hi = directed_ratio(2 * a * whole * whole, 65 * b * (whole * whole - part * part))
    return lower, upper + hi


def power_cutoff(n, numerator, denominator):
    target = prod([n] * numerator)
    left, right = 0, n + 1
    while left + 1 < right:
        middle = (left + right) // 2
        if prod([middle] * denominator) <= target:
            left = middle
        else:
            right = middle
    assert prod([left] * denominator) <= target < prod([left + 1] * denominator)
    return left


def source_cofactor_envelope(L, U, primes, R, bank):
    common, total, weights, coefficients = supported_weights(R, bank)
    assert all(abs(c) <= total for c in weights.values())

    @lru_cache(maxsize=16_384)
    def square_weight(u):
        amplitude = sum(coef for d, coef in weights.items() if pulse(d, u))
        return amplitude * amplitude

    direct = sum(sum(square_weight(u) for u in range(L // p + 1, U // p + 1)) for p in primes)
    expanded = 0
    weighted_carry = (0, 0)
    for d, c in coefficients.items():
        placed = 0
        carry = (0, 0)
        for p in primes:
            modulus = p * d
            bottom, rl = divmod(L, modulus)
            top, ru = divmod(U, modulus)
            count = top - bottom
            assert rl - ru == modulus * count - (U - L)
            placed += count
            carry = add_interval(carry, 1, *directed_ratio(rl - ru, modulus))
        expanded += c * placed
        weighted_carry = add_interval(weighted_carry, c, *carry)
    assert direct == expanded
    reciprocal = (0, 0)
    for p in primes:
        reciprocal = add_interval(reciprocal, 1, *directed_ratio(1, p))
    numerator = (U - L) * common * total
    assert numerator * reciprocal[0] + weighted_carry[0] <= SCALE * direct
    assert SCALE * direct <= numerator * reciprocal[1] + weighted_carry[1]
    return {'exact_envelope': [direct, total * total], 'reciprocal_mass_ticks': reciprocal,
            'weighted_carry_ticks': weighted_carry, 'supported_unions': len(coefficients)}


def read_frame(W, q, N, H, offset, R, bank, residues):
    L = N * N + offset
    U = L + H
    assert H % W == 0 and N * N <= L < U <= N * N + 2 * N
    K = max(q - 1, isqrt(H), isqrt(isqrt(U)))
    lower = max(K, power_cutoff(N, 51, 100))
    upper = power_cutoff(N, 199, 200)
    assert R <= K <= lower <= upper <= N
    sources = bank[bisect_right(bank, K):bisect_right(bank, N)]
    bands = [(K, lower), (lower, upper), (upper, N)]
    counts = [0, 0, 0]
    examples = [None, None, None]
    rows, credit = set(), 0
    prefix_stop = bisect_right(bank, q - 1)
    for p in sources:
        band = 0 if p <= lower else (1 if p <= upper else 2)
        lo, hi = L // p + 1, U // p
        stop = bisect_right(bank, min(K, p - 1, isqrt(hi)))
        preceding = bank[prefix_stop:stop]
        for u in clipped_residues(residues, W, lo, hi):
            if any(pulse(d, u) for d in preceding):
                continue
            counts[band] += 1
            x = p * u
            credit += x in rows
            rows.add(x)
            if examples[band] is None:
                t, r = divmod(x, W)
                factors = profile(u, bank)
                assert L < x <= U and r in residues
                assert prod(d for d, m in factors for _ in range(m)) == u
                assert all(d > K and u % d == 0 for d, _ in factors)
                examples[band] = {'physical': x, 't_wave': t, 'r_slot': r, 'source': p,
                                  'u_cof': u, 'rem': 0, 'cofactor_species': exact_species(factors),
                                  'cofactor_profile': factors}
    early = bank[prefix_stop:bisect_right(bank, K)]
    supply = sum(all(not pulse(p, x) for p in early) for x in clipped_residues(residues, W, L + 1, U))
    assert sum(counts) - credit == len(rows) <= supply
    envelope_records = []
    for (a, b), debit in zip(bands, counts):
        selected = bank[bisect_right(bank, a):bisect_right(bank, b)]
        result = source_cofactor_envelope(L, U, selected, R, bank)
        num, den = result['exact_envelope']
        assert num >= debit * den
        result.update(source_interval=[a, b], source_count=len(selected), retained_debit=debit)
        envelope_records.append(result)
    low_n, low_d = envelope_records[0]['exact_envelope']
    hi_n, hi_d = envelope_records[2]['exact_envelope']
    total_lower = (supply + credit - counts[1]) * low_d * hi_d - low_n * hi_d - hi_n * low_d
    k, factorial, within = factorial_ruler(N)
    return {'N': N, 'W': W, 'q': q, 'L': L, 'U': U, 'K': K, 'H': H, 'support_limit': R,
            'factorial_rung': k, 'factorial_anchor': factorial, 'within_rung': within,
            'K_clear_supply': supply, 'repeat_credit': credit, 'source_bands': envelope_records,
            'trim_band_bound_margin': [total_lower, low_d * hi_d], 'examples': examples}


def check_budget(bank):
    initial = bank[:bisect_right(bank, 1024)]
    density_num, density_den = prod(p - 1 for p in initial), prod(initial)
    assert 25 * density_num > 2 * density_den
    l2, u2 = log_bracket(2, 1)
    assert 81 * l2 > 56 * SCALE and 10 * u2 < 7 * SCALE
    assert log_bracket(5, 3)[0] * 2 > SCALE
    ln3 = log_bracket(3, 1)
    l_edge = log_bracket(51, 49)
    u_edge = log_bracket(200, 199)
    ln_six_fifths = log_bracket(6, 5)
    ln_last = log_bracket(25, 9)
    # Intervals rescaled outward after integer multiplication.
    envelope_constant_lo = 2 * ln3[0] + 4 * ln_six_fifths[0] + 5 * ln_last[0] // 2
    envelope_constant_hi = 2 * ln3[1] + 4 * ln_six_fifths[1] + (5 * ln_last[1] + 1) // 2
    assert 1000 * envelope_constant_hi < 5481 * SCALE
    nominal_floor = directed_ratio(224, 1125)[0]
    trimmed_upper = 2 * l_edge[1] + (1000 * u_edge[1] + 48) // 49
    assert 100 * (nominal_floor - trimmed_upper) > SCALE
    return {'rho_1024': [density_num, density_den], 'cap_constant_ticks':
            [envelope_constant_lo, envelope_constant_hi], 'nominal_floor_ticks': nominal_floor,
            'trimmed_cap_upper_ticks': trimmed_upper, 'remaining_floor_ticks': nominal_floor - trimmed_upper}


def main():
    cases = [(6, 5, 18, 12, 0, 3), (30, 7, 210, 210, 29, 7), (210, 11, 2310, 2310, 209, 13),
             (2310, 13, 30030, 30030, 2309, 19), (30030, 17, 270270, 510510, 30029, 23),
             (30030, 17, 510510, 510510, 30029, 19)]
    bank = source_bank(max(args[2] for args in cases))
    waves = prefix_waves()
    frames = [read_frame(*args, bank, waves[args[0]]) for args in cases]
    budget = check_budget(bank)
    opened = sum(frame['trim_band_bound_margin'][0] > 0 for frame in frames)
    receipt = {'all_checks_ok': True, 'scale': SCALE, 'frames': frames, 'constant_budget': budget,
               'finite_strict_margins': opened, 'native_operator_receipts': {
                   'wave_source_band_debit_le_prime_envelope': 3 * len(frames),
                   'prime_source_phase_envelope_expansion': 3 * len(frames),
                   'prime_source_lifted_count_signed': sum(band['supported_unions'] * band['source_count']
                                                         for frame in frames for band in frame['source_bands'])}}
    (HERE / 'prime_source_phase_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps({'strict_frames': opened, **receipt['native_operator_receipts']}, sort_keys=True))


if __name__ == '__main__':
    main()
