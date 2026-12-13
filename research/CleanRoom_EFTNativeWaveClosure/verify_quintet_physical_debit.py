#!/usr/bin/env python3
"""Check the sharp quintet charge and enclose the two physical modulus bands."""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, power_cutoff
from verify_rotor_extended_pairs import profile_from_flicker
from verify_triangular_high_modulus import address_weight, triangular_count


HERE = Path(__file__).resolve().parent
CARRY = Fraction(999, 1000)
SWITCH = Fraction(39, 100)


def log_ratio_bounds(numerator, denominator):
    z = (numerator - denominator) / (numerator + denominator)
    assert 0 <= z < 1
    zz = z * z
    bound, term = 0, z
    for k in range(1, 12, 2):
        bound += term / k
        term *= zz
    return 2 * bound, 2 * (bound + term / (13 * (1 - zz)))


def upper_ticks(value):
    return -(-value.numerator * SCALE // value.denominator)


def ceiling():
    # Enlarge each exact clipped band by using its outer two endpoints.
    # The numerator is increasing in t and decreasing in gamma.
    outer, inner = 20000, 256
    switch = int(SWITCH * outer)
    starts = (2890, 2900, 3000, 3100, 3500)
    indices = {k: k * outer // 10000 for k in starts}
    slabs = {}
    for k in range(indices[starts[0]], switch):
        gamma_lo, gamma_hi = Fraction(k, outer), Fraction(k + 1, outer)
        t_lo = max(2 * gamma_lo, 1 - gamma_hi)
        t_hi = 1 - gamma_lo / 2
        step = (t_hi - t_lo) / inner
        bound = 0
        for j in range(1, inner + 1):
            left, right = t_lo + (j - 1) * step, t_lo + j * step
            room = CARRY - gamma_hi - 3 * right / 4
            assert room > 0 and right >= 2 * gamma_lo
            bound += upper_ticks(4 * step * log_ratio_bounds(right - gamma_lo, gamma_lo)[1]
                                 / (outer * gamma_lo * left * room))
        slabs[k] = bound

    # Charge the upper band to all ten physical short pairs, at 3/5 per pair.
    t_lo = 2 * SWITCH
    step = (2 - 3 * SWITCH - t_lo) / 1024
    tail = 0
    for j in range(1, 1025):
        left, right = t_lo + (j - 1) * step, t_lo + j * step
        room = CARRY - 3 * right / 4
        assert room > 0
        tail += upper_ticks(Fraction(6, 5) * step * log_ratio_bounds(right - SWITCH, SWITCH)[1] / (left * room))

    frontiers = {str(k): sum(slabs[i] for i in range(indices[k], switch)) for k in starts}
    combined = {k: value + tail for k, value in frontiers.items()}
    assert combined['2890'] < 689 * SCALE // 1000, combined
    assert combined['3100'] < 4513 * SCALE // 10000, combined
    assert tail < 117 * SCALE // 10000
    return {'outer_mesh': outer, 'inner_subdivisions': inner, 'tail_subdivisions': 1024,
            'scale': SCALE, 'middle_upper_ticks_by_start': frontiers,
            'tail_upper_ticks': tail, 'combined_upper_ticks_by_start': combined}


def triprime_model_floor():
    # Integrated middle-prime coordinate. These are Euler model cells,
    # with no inference about prime occupancy on a prescribed shell.
    mesh = 30000
    slabs = {}
    for k in range(9300, 20000):
        left, right = Fraction(k, mesh), Fraction(k + 1, mesh)
        log_lo = (log_ratio_bounds(1, 1 - left)[0] if right <= Fraction(1, 2)
                  else log_ratio_bounds(2 * (1 - right), right)[0])
        lo = 2 * log_lo / (mesh * right * (2 - right))
        slabs[k] = lo.numerator * SCALE // lo.denominator
    bounds = {name: sum(slabs[k] for k in range(start, 20000))
              for name, start in (('3100', 9300), ('3500', 10500), ('4000', 12000))}
    unit_lift = 0
    for k in range(12000, 16500):
        left, right = Fraction(k, mesh), Fraction(k + 1, mesh)
        lo = max(right, 1 - left)
        hi = min(1 - right / 2, Fraction(4, 3) * (Fraction(998, 1000) - right))
        assert lo < hi
        total = 2 - left
        log_lo = log_ratio_bounds(hi * (total - lo), lo * (total - hi))[0]
        cell = 2 * log_lo / (mesh * right * total)
        unit_lift += cell.numerator * SCALE // cell.denominator
    assert bounds['3100'] > 4541 * SCALE // 10000
    assert bounds['3500'] > 3959 * SCALE // 10000
    assert unit_lift > 178 * SCALE // 1000
    return {'scale': SCALE, 'mesh': mesh, 'negative_triprime_model_lower_ticks': bounds,
            'unit_lift_model_lower_ticks_4000_to_5500': unit_lift}


def largest_short_arm_lifts():
    rows = []
    assert integer_power(257, 1500) < 512 * integer_power(256, 1500)
    for N in (512, 2350, 20887, 510510, integer_power(10, 90), integer_power(10, 270)):
        q = power_cutoff(N, 39, 100)
        U = N * (N + 2)
        d = isqrt(U // q)
        j = power_cutoff(N, 4, 1000)
        assert q * d * d <= U < q * (d + 1) * (d + 1)
        assert integer_power(q * d * j, 4000) < integer_power(N, 3996) * integer_power(d, 1000)
        rows.append({'N': N, 'largest_q': q, 'largest_short_arm': d, 'largest_extra_modulus': j})
    assert rows[-1]['largest_extra_modulus'] > 1
    return rows


def check_fiber(x, L, U, modulus, W, H, M):
    t, r = divmod(x, W)
    u, rem = divmod(x, modulus)
    assert rem == 0 and pulse(modulus, x) and x == W * t + r == modulus * u
    for p in (3, 5, 7, 11, 13):
        assert x % (modulus * p) == rem + modulus * (u % p)
        assert bool(pulse(modulus * p, x)) == bool(pulse(p, u))
    expected = sum(address_weight(modulus * v, L, H, M) for v in range(L // modulus + 1, U // modulus + 1))
    assert triangular_count(L, L + H, modulus, M) == expected
    return {'x': x, 't_wave': t, 'r_slot': r, 'divisor': modulus, 'u_cof': u, 'rem': rem,
            'triangular_address_weight': address_weight(x, L, H, M), 'modulus_weight': expected}


def check_shell(N, bank):
    L, U = N * N, N * N + 2 * N
    W, H, M, ruler, _ = anchor_for_shell(N)
    checks, strata, examples = Counter(), defaultdict(Counter), {}
    low = power_cutoff(N, 289, 1000)
    high = power_cutoff(N, 39, 100)
    n_carry = integer_power(N, 999)
    for x, sources in proper_flicker_rows(N, bank).items():
        if len(sources) != 5:
            continue
        factors = profile_from_flicker(x, sources)
        if len(factors) != 5 or any(e != 1 for _, e in factors):
            continue
        q, a, b, c, r = sources
        assert prod(sources) == x and r <= N
        all_pairs = tuple(p * z for p, z in combinations(sources, 2))
        short_pairs = tuple(d for d in all_pairs if d <= N)
        score = 2 * len(short_pairs) - 14
        independent = sum(1 - 2 * (k % 2) for k in range(6) for subset in combinations(sources, k)
                          if prod(subset) <= N)
        assert score == independent
        cap = max(0, score)
        assert 5 * cap <= 3 * len(short_pairs) <= 30
        # The top three possible pair products in the componentwise order.
        assert cap == 2 * (int(max(a * r, b * c) <= N) + int(b * r <= N) + int(c * r <= N))
        read, pairs, off_pairs = 0, [], 0
        for size in range(1, 4):
            for subset in combinations((a, b, c, r), size):
                d = prod(subset)
                e, rem = divmod(x, q * d)
                assert rem == 0 and e > 1
                if d >= e:
                    continue
                assert (e <= N) == (q * d > N)
                if size == 2 and d <= N:
                    off_pairs += 1
                if e > N:
                    continue
                assert pulse(q * d, x) and q * d * d < x
                read += 2 * (1 - 2 * (size % 2))
                if size == 2:
                    pairs.append((q * d, d))
        assert score == read and cap == 2 * len(pairs) <= 2 * off_pairs
        if pairs:
            assert q * r <= N
        if q > high:
            assert all(d * q * q * q < x for d in all_pairs)
            # At finite N keep the upper square correction in the product test.
            assert all(d * q * q * q <= U for d in all_pairs)
        band = int(q > low) + int(q > high)
        w = address_weight(x, L, H, M)
        row = strata[(band, x % 12, 1 if x % 4 == 1 else -1, len(sources) % 4)]
        row['signed_numerator'] += w * score
        row['positive_numerator'] += w * cap
        row['short_pair_numerator_times_five'] += w * 3 * len(short_pairs)
        row['flat_numerator'] += 6 * w
        row['no_quotient_clip_numerator'] += 2 * w * off_pairs
        checks['proper_flicker_quintet_scores'] += 1
        checks['strict_charge_reductions'] += int(len(short_pairs) < 10)
        checks['unclipped_false_balanced_cells'] += off_pairs - len(pairs)
        checks['short_arm_lifts'] += len(pairs)
        checks['unit_arm_moduli_in_long_carry'] += sum(
            integer_power(m, 1000) < n_carry * integer_power(d, 250) for m, d in pairs)
        key = str(band) + ':' + str(score)
        if key not in examples:
            m = pairs[0][0] if pairs else all_pairs[0]
            example = check_fiber(x, L, U, m, W, H, M)
            example.update({'labels': sources, 'depths': factors, 'exact_species': exact_species(factors),
                            'phase_mod_12': x % 12, 'chi4': 1 if x % 4 == 1 else -1,
                            'rotor_im': 1, 'score': score, 'short_pairs': short_pairs})
            examples[key] = example
    return {'N': N, 'W': W, 'H': H, 'M': M, 'factorial_ruler': ruler,
            'checks': dict(checks), 'examples': examples,
            'strata_band_mod12_chiral_rotor': [[list(k), dict(v)] for k, v in sorted(strata.items())]}


def main():
    shells = (2350, 20887, 117091, 510510)
    bank = source_bank(shells[-1])
    # The same native source bank is clipped only at each shell's square horizon.
    results = [check_shell(N, bank[:bisect_right(bank, N)]) for N in shells]
    counts = Counter()
    for result in results:
        counts.update(result['checks'])
    assert all(counts[key] > 0 for key in ('short_arm_lifts', 'strict_charge_reductions',
                                          'unclipped_false_balanced_cells', 'unit_arm_moduli_in_long_carry'))
    report = {'all_checks_ok': True, 'native_operator_receipts': dict(counts),
              'quadrature': ceiling(), 'triprime_model': triprime_model_floor(),
              'arithmetic_boundary_controls': largest_short_arm_lifts(), 'shells': results}
    (HERE / 'quintet_physical_debit_receipt.json').write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(counts), 'quadrature': report['quadrature']}, sort_keys=True))


if __name__ == '__main__':
    main()
