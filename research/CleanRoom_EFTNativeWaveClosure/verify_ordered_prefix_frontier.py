#!/usr/bin/env python3
"""Exact replay of the ordered prefix envelope on the sharp EFT frontier."""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler, root_floor
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, directed_ratio, log_bracket, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_triangular_high_modulus import address_weight, triangular_count


HERE = Path(__file__).resolve().parent
MESH = 4096
DENSITY_SCALE = 10_000_000_000_000_000_000
KAPPA = Fraction(199, 1000)
LONG_KAPPA = Fraction(249, 1000)


@lru_cache(maxsize=8192)
def prefix_terms(labels, level, guard):
    """List all retained descending paths and the discarded-first stops."""
    terms = [(1, 1)]
    stops = []

    def extend(start, a, sign, gate):
        for i in range(start, len(labels)):
            p = labels[i]
            b = a * p
            if gate and b * p * p >= level:
                stops.append((i, b, -sign))
                continue
            assert b < level
            terms.append((b, -sign))
            extend(i + 1, b, -sign, not gate)

    extend(0, 1, 1, guard)
    return tuple(terms), tuple(stops)


def independent_prefix_terms(labels, level, upper):
    kept = []
    for count in range(len(labels) + 1):
        for choice in combinations(labels, count):
            head = 1
            for i, p in enumerate(choice, 1):
                head *= p
                if (i % 2 == 1) == upper and head * p * p >= level:
                    break
            else:
                kept.append((head, 1 - 2 * (count % 2)))
    return sorted(kept)


def mask_probe():
    labels = tuple(reversed(source_bank(37)))
    cases = omitted = 0
    for count in range(1, len(labels) + 1):
        bank = labels[-count:]
        for level in (43, 100, 210, 748, 2310, 30030, 100123):
            for up in (False, True):
                terms, stops = prefix_terms(bank, level, up)
                assert sorted(terms) == independent_prefix_terms(bank, level, up)
                assert len({d for d, _ in terms}) == len(terms)
                stopped_sum = sum(sign for index, _, sign in stops if index == len(bank) - 1)
                assert sum(sign for _, sign in terms) + stopped_sum == 0
                assert all(sign == (1 - 2 * up) for _, _, sign in stops)
                omitted += len(stops)
                cases += 1
    return {'catalogs': cases, 'prefix_stops': omitted}


def dickman_enclosure(last):
    """Use the integral recurrence, with outward rounding at integer knots."""
    scale = DENSITY_SCALE
    lo = [scale] * (MESH + 1)
    hi = lo.copy()
    low_sum, high_sum = (MESH - 1) * scale, MESH * scale
    for i in range(MESH + 1, last + 1):
        lo.append(low_sum // (i - 1))
        hi.append(-(-high_sum // i))
        assert lo[-1] <= hi[-1] <= hi[-2]
        low_sum += lo[-1] - lo[i - MESH + 1]
        high_sum += hi[-1] - hi[i - MESH]
    l2, u2 = log_bracket(2, 1)
    assert lo[2 * MESH] * SCALE <= (SCALE - u2) * scale
    assert hi[2 * MESH] * SCALE >= (SCALE - l2) * scale
    return lo, hi


def coefficient_enclosure(lo, hi, theta, kappa, rate, head):
    stop = kappa / theta - 1
    assert stop > 2
    left = stop * MESH
    j, rem = divmod(left.numerator, left.denominator)
    span = int(rate * MESH)
    lower_right = j + 1 + bool(rem)
    upper_mean = Fraction(sum(hi[j:j + span]), span * DENSITY_SCALE)
    lower_mean = Fraction(sum(lo[lower_right:lower_right + span]), span * DENSITY_SCALE)
    adaptive = head + Fraction(57, 100) * upper_mean / kappa
    flat = head + Fraction(57, 100) * Fraction(hi[j], DENSITY_SCALE) / kappa
    return {'least_source_exponent': [theta.numerator, theta.denominator],
            'mask_depth_lower': [stop.numerator, stop.denominator],
            'mean_dickman_ticks': [directed_ratio(lower_mean.numerator, lower_mean.denominator)[0],
                                   directed_ratio(upper_mean.numerator, upper_mean.denominator)[1]],
            'adaptive_upper_ticks': directed_ratio(adaptive.numerator, adaptive.denominator)[1],
            'flat_upper_ticks': directed_ratio(flat.numerator, flat.denominator)[1]}


def constant_budget():
    """Enclose the integrated Rosser gap and the small-source head."""
    w = Fraction(57, 100)
    assert 100 * log_bracket(100, 57)[1] < 57 * SCALE
    assert 100 * log_bracket(2, 1)[1] < 71 * SCALE
    head = 1800 * Fraction(160, 159) * prod(Fraction(3, 4 * k) for k in range(1, 19))
    assert head < Fraction(2, 1_000_000_000_000_000)
    lo, hi = dickman_enclosure(8 * MESH)
    fixed_cap = [coefficient_enclosure(lo, hi, Fraction(t, 1000), KAPPA, 1, head)
                 for t in (30, 33, 35, 36, 40, 45, 50, 55, 60, 65)]
    long_axis = [coefficient_enclosure(lo, hi, Fraction(t, 1000), LONG_KAPPA, Fraction(3, 4), head)
                 for t in (35, 40, 42, 44, 45, 50, 60, 65, 70, 75, 80)]
    by_exp = {Fraction(*row['least_source_exponent']): row['adaptive_upper_ticks'] for row in long_axis}
    assert by_exp[Fraction(44, 1000)] < 876 * (SCALE // 1_000_000) < SCALE // 1000
    assert by_exp[Fraction(1, 20)] < 5295 * (SCALE // 1_000_000)
    assert by_exp[Fraction(2, 25)] < 326 * (SCALE // 1000)
    return {'mesh': MESH, 'density_scale': DENSITY_SCALE, 'reported_scale': SCALE,
            'small_source_head_bound': [head.numerator, head.denominator],
            'fixed_modulus_cap': fixed_cap, 'long_cofactor_axis': long_axis}


def integer_power(base, exponent):
    value = 1
    while exponent:
        if exponent % 2:
            value *= base
        exponent //= 2
        if exponent:
            base *= base
    return value


def long_axis_mask_level(N, q, panel):
    # Four panels. The exponent of q is (3 * panel - 17) / 16.
    target = integer_power(N, 498) // integer_power(q, 125 * (17 - 3 * panel))
    order = 2000
    high = 1 << ((target.bit_length() + order - 1) // order)
    low = 0
    while low + 1 < high:
        mid = (low + high) // 2
        if integer_power(mid, order) <= target:
            low = mid
        else:
            high = mid
    assert integer_power(low, order) <= target < integer_power(low + 1, order)
    return low


def long_axis_control(bank, q, rank):
    """An actual lifted hit in the extra modulus range on a large square shell."""
    d_labels = bank[bisect_right(bank, q):bisect_right(bank, q) + rank]
    assert len(d_labels) == rank
    d = prod(d_labels)
    labels = tuple(reversed(bank[:bisect_right(bank, q)]))
    minimum_level = long_axis_mask_level(2 * d, q, 0)
    b, _ = max(term for guard in (False, True) for term in prefix_terms(labels, minimum_level, guard)[0])
    b_labels = tuple(p for p in labels if pulse(p, b))
    assert prod(b_labels) == b
    cofactor_prime = d_labels[0]
    cofactor, depth = 1, 0
    while q * b * cofactor < 4 * d:
        cofactor *= cofactor_prime
        depth += 1
    divisor = q * d * b
    x = divisor * cofactor
    N = root_floor(x, 2)
    assert N * N < x <= N * N + 2 * N
    assert q * d > N and 2 * d <= N
    assert integer_power(d, 1000) <= integer_power(N, 999)
    panel = max(i for i in range(4) if integer_power(d, 4) * integer_power(q, i) <= integer_power(N, 4))
    level = long_axis_mask_level(N, q, panel)
    kept = [int(any(a == b for a, _ in prefix_terms(labels, level, up)[0])) for up in (False, True)]
    assert any(kept) and b < level and integer_power(q, 1000) > N
    assert integer_power(q, 25) <= N * N
    assert integer_power(divisor, 5) > integer_power(N, 6)
    assert integer_power(divisor, 1000) < integer_power(N, 999) * integer_power(d, 250)
    W = 30030
    H = N // W * W
    M = (2 * N - H) // 2 + 1
    weight = address_weight(x, N * N, H, M)
    assert weight > 0 and triangular_count(N * N, N * N + H, divisor, M) == weight
    assert pulse(divisor, x) and divmod(x, divisor) == (cofactor, 0)
    profile = Counter((q, *d_labels, *b_labels, *([cofactor_prime] * depth)))
    factors = sorted(profile.items())
    assert prod(p for p, depth in factors for _ in range(depth)) == x
    return {'N': N, 'W': W, 'H': H, 'M': M, 'factorial_ruler': factorial_ruler(N),
            'q': q, 'd': d, 'mask_divisor': b, 'level': level, 'retained_lower_upper': kept,
            'physical': x, 'wave_coordinate': divmod(x, W), 'divisor': divisor,
            'cofactor_coordinate': divmod(x, divisor), 'panel': panel,
            'factor_profile': factors, 'species': exact_species(factors)}


def growing_head_control():
    """An addressed modulus mark inside the stated growing-head exponent band."""
    exponents = (89, 107, 127, 521, 607, 1279)
    base = source_bank(max(exponents))
    primes = []
    for exponent in exponents:
        assert exponent in base
        p = (1 << exponent) - 1
        state = 4
        for _ in range(exponent - 2):
            state = (state * state - 2) % p
        assert state == 0
        primes.append(p)
    q, *d_labels = primes
    d = prod(d_labels)
    # A binary lower bound for the level in every panel at N >= 2d.
    level_bits = (3984 * ((2 * d).bit_length() - 1) - 17000 * q.bit_length()) // 16000 - 1
    level_floor = 1 << level_bits
    b, b_labels = 1, []
    for p in base:
        if b * p * p * p >= level_floor:
            break
        b *= p
        b_labels.append(p)
    prefix = 1
    for p in reversed(b_labels):
        prefix *= p
        assert prefix * p * p < level_floor
    assert prefix == b and max(b_labels) < q
    cofactor, depth = 1, 0
    while q * b * cofactor < 4 * d:
        cofactor *= 2
        depth += 1
    modulus = q * d * b
    x = modulus * cofactor
    N = root_floor(x, 2)
    assert N * N < x <= N * N + 2 * N and 2 * d <= N < q * d
    ruler = factorial_ruler(N)
    assert integer_power(ruler[0], 8) < q < N
    assert integer_power(q, 1000) > N and integer_power(q, 250) <= integer_power(N, 11)
    # N <= 2^10000 and d <= N/2 also give d <= N^(1 - 1/10000).
    assert N.bit_length() < 10000
    assert integer_power(modulus, 5) > integer_power(N, 6)
    assert 1000 * modulus.bit_length() <= 999 * (N.bit_length() - 1) + 250 * (d.bit_length() - 1)
    W = 30030
    H = N // W * W
    M = (2 * N - H) // 2 + 1
    weight = address_weight(x, N * N, H, M)
    assert weight > 0 and triangular_count(N * N, N * N + H, modulus, M) == weight
    factors = sorted(Counter((q, *d_labels, *b_labels, *([2] * depth))).items())
    assert prod(integer_power(p, e) for p, e in factors) == x
    for prime, e in factors:
        assert prime * prime <= x and pulse(integer_power(prime, e), x)
        assert not pulse(integer_power(prime, e + 1), x)
    return {'N': N, 'W': W, 'factorial_ruler': ruler, 'q': q, 'd': d,
            'mask_divisor': b, 'lower_level_certificate': level_floor, 'mersenne_exponents': exponents,
            'physical': x, 'wave_coordinate': divmod(x, W), 'divisor': modulus,
            'cofactor_coordinate': divmod(x, modulus), 'weight': [weight, M * M],
            'factor_profile': factors, 'species': exact_species(factors)}


def panel_limits(N, q, panels, budget):
    n_power = prod([N] * panels)
    bounds = [root_floor(n_power // prod([q] * j), panels) for j in range(panels + 1)]
    assert bounds[0] == N and bounds[-1] == N // q
    return tuple((low, high, budget // (q * high) + 1) for high, low in zip(bounds, bounds[1:]))


def signed_read(N, pivots, ruling):
    L, U = N * N, N * N + 2 * N
    W, H, M, ruler, log_ticks = anchor_for_shell(N)
    bank = source_bank(N)
    rows = proper_flicker_rows(N, bank)
    levels = {q: panel_limits(N, q, 4, N * ruling) for q in pivots}
    small = {q: tuple(reversed(bank[:bisect_right(bank, q)])) for q in pivots}
    terms = defaultdict(set)
    observed = defaultdict(lambda: [0, 0, 0, 0, 0])
    checks = defaultdict(int)
    example = None
    for x, raw in rows.items():
        tagged = [q for q in raw if q in small]
        if not tagged:
            continue
        factors = profile_from_flicker(x, tuple(raw))
        squarefree = all(depth == 1 for _, depth in factors)
        weight = address_weight(x, L, H, M)
        if squarefree and factors[-1][0] <= N and raw[0] in small:
            score = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(tuple(raw)) if d <= N)
            observed[raw[0]][0] += weight * score
        for q in tagged:
            eligible = tuple(p for p in raw if q < p)
            for d, rank in divisor_rotor_labels(eligible):
                if d > N or q * d <= N:
                    continue
                modulus = q * d
                e, rem = divmod(x, modulus)
                assert rem == 0 and e <= N
                panel = next(i for i, (low, high, _) in enumerate(levels[q]) if low < d <= high)
                level = levels[q][panel][2]
                assert level > q
                terms[q].add((d, rank, panel))
                labels = tuple(p for p in small[q] if pulse(p, e))
                flag = int(not labels)
                sign = 1 - 2 * (rank % 2)
                upper, lower = (sum(s for _, s in prefix_terms(labels, level, flag_value)[0])
                                for flag_value in (True, False))
                assert lower <= flag <= upper
                center, gap = sign * (upper + lower), upper - lower
                assert center - gap <= 2 * sign * flag <= center + gap
                binned = observed[q]
                binned[1] += sign * flag * weight
                binned[2] += center * weight
                binned[3] += gap * weight
                if not squarefree:
                    binned[4] += flag * weight
                checks['paired_cells'] += 1
                checks['negative_marks'] += sign < 0
                checks['nonzero_mask_gaps'] += gap > 0
                if example is None and gap and weight and sign < 0:
                    t_wave, r_slot = divmod(x, W)
                    assert x == W * t_wave + r_slot == modulus * e
                    example = {'x': x, 'W': W, 't_wave': t_wave, 'r_slot': r_slot,
                               'q': q, 'd': d, 'divisor': modulus, 'u_cof': e, 'rem': rem,
                               'level': level, 'panel': panel, 'low': lower, 'high': upper,
                               'cofactor_strikes': labels, 'factor_profile': factors,
                               'species': exact_species(factors), 'sign': sign}
    compact = []
    for q in pivots:
        reference, placed, center, gap, squareful = observed[q]
        assert abs(reference - placed) <= squareful
        assert center - gap <= 2 * placed <= center + gap
        replay = [0, 0]
        exact_center = 0
        for d, rank, panel in sorted(terms[q]):
            level = levels[q][panel][2]
            sign = 1 - 2 * (rank % 2)
            for i, upper in enumerate((True, False)):
                catalog, _ = prefix_terms(small[q], level, upper)
                for b, coefficient in catalog:
                    lifted = q * d * b
                    assert lifted <= N * ruling
                    placed_mass = coefficient * triangular_count(L, L + H, lifted, M)
                    replay[i] += placed_mass
                    exact_center += sign * placed_mass
                    checks['lifted_moduli'] += 1
        direct_gap = replay[0] - replay[1]
        assert direct_gap == gap
        assert exact_center == center
        compact.append({'q': q, 'catalog': len(terms[q]), 'panel_limits': levels[q],
                        'sharp': reference, 'projected': placed, 'twice_center': center,
                        'twice_mask_gap': gap, 'squareful_bound': squareful})
    return {'N': N, 'W': W, 'H': H, 'M': M, 'ruler': ruler, 'log_ticks': log_ticks,
            'modulus_budget': N * ruling, 'measure_denominator': M * M, 'checks': dict(checks),
            'pivots': compact, 'placed_example': example}


def main():
    constants = constant_budget()
    masks = mask_probe()
    cases = ((2350, (2, 3, 5, 7), 210), (20887, (3, 5, 7, 11, 13), 210),
             (117091, (5, 7, 11, 13), 210), (510510, (7, 11, 13, 17), 420))
    runs = [signed_read(N, qs, ruling) for N, qs, ruling in cases]
    bank = source_bank(200)
    long_controls = [long_axis_control(bank, q, rank) for q, rank in ((23, 23), (31, 27), (43, 29))]
    head_control = growing_head_control()
    native = {key: sum(row['checks'].get(key, 0) for row in runs)
              for key in ('paired_cells', 'negative_marks', 'nonzero_mask_gaps', 'lifted_moduli')}
    native['finite_source_catalogs'] = masks['catalogs']
    native['actual_lifts_above_six_fifths'] = len(long_controls) + 1
    assert all(native.values())
    receipt = {'all_checks_ok': True, 'native_operator_receipts': native, 'constants': constants,
               'mask_probes': masks, 'square_shells': runs, 'long_axis_controls': long_controls,
               'growing_head_control': head_control}
    (HERE / 'ordered_prefix_frontier_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(native, sort_keys=True))


if __name__ == '__main__':
    main()
