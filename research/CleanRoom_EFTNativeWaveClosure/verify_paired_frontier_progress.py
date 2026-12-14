#!/usr/bin/env python3
"""Replay least-source pairing, rooted modulus carries and portfolio expiry."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, independently_prime, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_full_proper_source_fold import positive_log_bracket
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, directed_ratio, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import exponent_floor, log_ratio
from verify_triangular_high_modulus import address_weight, integer_carry


HERE = Path(__file__).resolve().parent
MODULUS_LIMIT = Fraction(11999, 10000)


def raw_ticks(value):
    return list(directed_ratio(value.numerator, value.denominator))


@lru_cache(maxsize=32768)
def log_upper(value):
    return log_ratio(value.numerator, value.denominator)[1]


def adaptive_integral(g0, g1, zeta, nu, subdivisions=96):
    """Upper Riemann sums with rho = 1 - nu - gamma + (gamma + 2 nu)t."""
    assert g0 > 0 or nu == 0
    assert 1 + nu + g1 < MODULUS_LIMIT
    step = (g1 - g0) / subdivisions
    numerator = 0
    for i in range(subdivisions):
        gl = g0 + i * step
        gu = gl + step
        beta = max(gl, zeta)
        jacobian = 1 + 2 * nu / gl if nu else 1
        for j in range(subdivisions):
            tl = Fraction(j, subdivisions)
            tu = Fraction(j + 1, subdivisions)
            rl = 1 - nu - gu + (gu + 2 * nu) * tl
            ru = 1 - nu - gl + (gl + 2 * nu) * tu
            mlo = 1 - nu + (gl + 2 * nu) * tl
            mhi = 1 - nu + (gu + 2 * nu) * tu
            if ru <= 2 * beta or 2 < mlo + 2 * beta:
                continue
            room = min(beta, (MODULUS_LIMIT - mhi) / 2)
            log_ticks = log_upper((ru - beta) / beta)
            bound = 2 * log_ticks * jacobian / (rl * room)
            numerator += -(-bound.numerator // bound.denominator)
    value = numerator * step / (subdivisions * SCALE)
    return raw_ticks(value)[1]


def mask_constants():
    def bonf(rank, order):
        return sum((1 - 2 * (k % 2)) * comb(rank, k) for k in range(order + 1))

    checks = 0
    for a in range(13):
        for b in range(13):
            for order in (2, 4, 6, 8, 10):
                U, V = bonf(a, order), bonf(b, order)
                err = comb(a, order) * V + comb(b, order) * U
                target = int(a == b == 0)
                assert 0 <= U * V - target <= err
                for mu in (-1, 0, 1):
                    assert mu * target <= mu * U * V + abs(mu) * err
                    checks += 1
    a8 = prod(Fraction(3, 4 * i) for i in range(1, 9))
    a9 = a8 / 12
    u_bound = 1 / (1 - 8 * Fraction(160, 159) * a9)
    assert u_bound < Fraction(101, 100)
    assert Fraction(101, 100) * 8 * Fraction(160, 159) < 9
    bound = 400 * Fraction(160, 159) * a8
    assert bound == Fraction(6075, 6078464) < Fraction(1, 1000)
    return {'row_checks': checks, 'constant': [bound.numerator, bound.denominator]}


def prime_source_window(low, high):
    base = source_bank(isqrt(high))
    return [x for x in range(low | 1, high + 1, 2)
            if all(not pulse(p, x) for p in base if p * p <= x)]


def anchor_for_shell(N):
    candidates = prefix_waves()
    W = max(w for w in candidates if w <= N)
    H = W * (N // W)
    M = (2 * N - H) // 2 + 1
    k, F, r = factorial_ruler(N)
    assert N == F + r and N < (k + 1) * F
    assert H % W == 0 and H + 2 * (M - 1) <= 2 * N
    logs = add_interval(positive_log_bracket(F), 1, *log_ratio(N, F))
    return W, H, M, [k, F, r], logs


def check_mirror(lower, upper, m):
    K, t = divmod(lower + upper, m)
    Q, r = divmod(lower, m)
    carry = int(t < r)
    ru = t - r + m * carry
    assert divmod(upper, m) == (K - Q - carry, ru)
    assert r - ru == 2 * r - t - m * carry


def check_square_remainder(N, p, a, b):
    j, s = divmod(N, p)
    k, rem = divmod(s * s + b, p)
    z = j * (N + s) + k
    q, row = divmod(z, a)
    assert divmod(N * N + b, p * a) == (q, p * row + rem)


def carry_sweep(N, critical=False):
    W, H, M, ruler, log_ticks = anchor_for_shell(N)
    L, B = N * N, H + 2 * (M - 1)
    offsets = [0, N // 3, 2 * N // 5]
    if critical:
        low = power_cutoff(N, 4, 5)
        high = 2 * low
        source_exponent = 800
        cutoffs = (1215, 1235)
    else:
        low, high = 7 * N // 8, N
        source_exponent = 1000
        cutoffs = (1205, 1215, 1235, 1250)
    sources = prime_source_window(low, high)
    small = source_bank(2 * power_cutoff(N, max(cutoffs) - source_exponent, 1000))
    output = []
    for c in cutoffs:
        cut = exponent_floor(N, c)
        scale = power_cutoff(N, c - source_exponent, 1000)
        cofactor_labels = small[bisect_left(small, scale):bisect_right(small, 2 * scale)]
        signed = [(0, 0) for _ in offsets]
        absolute = [(0, 0) for _ in offsets]
        hits = [0 for _ in offsets]
        read_example = None
        cells = 0
        for p in sources:
            for a in cofactor_labels:
                m = p * a
                if not cut < m <= 2 * cut:
                    continue
                assert m > B
                cells += 1
                for i, offset in enumerate(offsets):
                    z = L + offset
                    check_square_remainder(N, p, a, offset)
                    check_square_remainder(N, p, a, offset + B)
                    check_mirror(z, z + B, m)
                    check_mirror(z + M - 1, z + B - M + 1, m)
                    x = (z // m + 1) * m
                    placed = x <= z + B
                    w = address_weight(x, z, H, M) if placed else 0
                    num = integer_carry(z, H, m, M)
                    assert num == m * w - H * M * M
                    if placed:
                        assert pulse(m, x) and pulse(p, x) and pulse(a, x)
                        hits[i] += 1
                        if i == 0 and read_example is None:
                            u = x // p
                            A, B0 = 2, 3
                            D = isqrt(A * B0 * x)
                            delta = D - B0 * p
                            s = B0 * p + A * u - 2 * D
                            ray = A * B0 * x - D * D
                            assert delta * delta + s * delta - (D * s - ray) == 0
                            assert (s + 2 * D) * (s + 2 * D) - 4 * A * B0 * x == (A * u - B0 * p) * (A * u - B0 * p)
                            read_example = [x, *divmod(x, W), m, *divmod(x, m), p, a, delta, s, ray]
                    den = m * M * M
                    signed[i] = add_interval(signed[i], 1, *directed_ratio(num, den))
                    absolute[i] = add_interval(absolute[i], 1, *directed_ratio(abs(num), den))
        intervals = [[raw_ticks(Fraction(v * k, SCALE * SCALE * H)) for v, k in zip(b, log_ticks)] for b in absolute]
        signed_intervals = []
        for lo, hi in signed:
            endpoints = [Fraction(v * k, SCALE * SCALE * H) for v in (lo, hi) for k in log_ticks]
            signed_intervals.append([raw_ticks(min(endpoints))[0], raw_ticks(max(endpoints))[1]])
        output.append({'exponent_milli': c, 'cut': cut, 'cofactor_band': [scale, 2 * scale],
                       'cells': cells, 'hits': hits, 'signed_ticks': signed_intervals,
                       'absolute_ticks': [[v[0][0], v[1][1]] for v in intervals],
                       'square_example': read_example})
    return {'N': N, 'W': W, 'H': H, 'M': M, 'factorial_ruler': ruler, 'source_range': [low, high],
            'offsets': offsets, 'cuts': output}


def power_carry_checks(shells):
    checks = 0
    for N in shells:
        L, U = N * N, N * N + 2 * N
        for p in source_bank(100):
            a, b = L // p, U // p
            D = p
            for _ in range(5):
                strike = p * D
                depth = U // strike - L // strike
                assert D * depth + b % D == b - a + a % D
                assert abs(D * depth - (b - a)) < D
                assert strike <= U or depth == 0
                if depth:
                    assert pulse(strike, (L // strike + 1) * strike)
                checks += 1
                D *= p
    return checks


def signed_shell(N, bank, W0):
    L = N * N
    W, H, M, ruler, log_ticks = anchor_for_shell(N)
    lanes = set(prefix_waves()[W0])
    hits = proper_flicker_rows(N, bank)
    counts = defaultdict(int)
    masses = defaultdict(int)
    example = None
    low_s = power_cutoff(N, 1, 5)
    for x, raw in hits.items():
        if x % W0 not in lanes:
            continue
        factors = profile_from_flicker(x, tuple(raw))
        if factors[-1][0] > N or any(e != 1 for _, e in factors):
            continue
        labels = tuple(p for p, _ in factors)
        q, s, r = labels[0], labels[1], labels[-1]
        assert prod(labels) == x
        if q <= N // 2 + 1:
            u, rem = divmod(x, q)
            assert rem == 0 and divmod(L, u) == (q - 1, u - (x - L))
            counts['first_wall_rows'] += 1
        counts['paired_rows'] += 1
        y = x // q
        before = sum(1 - 2 * (k % 2) for d, k in divisor_rotor_labels(labels) if d <= N)
        paired = 0
        for d, k in divisor_rotor_labels(labels[1:]):
            e = y // d
            if d <= N and e <= N:
                assert d > 1 and e > 1 and q * d > N and q * e > N and q * d * e == x
                paired += 1 - 2 * (k % 2)
        assert before == paired
        if len(labels) % 2 == 0:
            assert paired == 0
            counts['even_cancelled'] += 1
            continue
        w = address_weight(x, L, H, M)
        if q * r > N:
            assert paired == -2
            masses['negative_unit'] += -2 * w
            counts['negative_unit'] += 1
            if len(labels) == 3:
                masses['negative_triprime'] += -2 * w
                counts['negative_triprime'] += 1
        if r * s * s * s <= N:
            counts['multi_label_corner'] += 1
            masses['corner_signed'] += w * paired
            corner_total = 0
            for d, rank in divisor_rotor_labels(labels[1:-1]):
                if r * d <= N < q * r * d:
                    coefficient = 2 * (2 * (rank % 2) - 1)
                    corner_total += coefficient
                    if rank >= 3 and coefficient > 0:
                        counts['corner_higher_positive_cells'] += 1
                        masses['corner_higher_positive'] += w * coefficient
            assert corner_total == paired
        if paired > 0:
            masses['positive'] += w * paired
            counts['positive'] += 1
            if s <= low_s:
                masses['positive_below_fifth'] += w * paired
            if r * s * s * s <= N:
                masses['positive_outside_power_cap'] += w * paired
            korial = prod(bank[bisect_left(bank, s):bisect_left(bank, s) + 3])
            if N < r * korial:
                masses['positive_inside_korial_cap'] += w * paired
                if example is None:
                    d = next(p for p in labels[1:-1] if r * p <= N < q * r * p)
                    modulus = q * r * d
                    example = {'x': x, 'W': W, 'grid': divmod(x, W),
                               'modulus': modulus, 'cofactor': divmod(x, modulus),
                               'profile': factors, 'species': exact_species(factors), 'three_label_birth': korial}
        masses['all_odd'] += w * paired
    normalized = {}
    for key, value in sorted(masses.items()):
        endpoints = [Fraction(value * k, H * M * M * SCALE) for k in log_ticks]
        normalized[key] = [raw_ticks(min(endpoints))[0], raw_ticks(max(endpoints))[1]]
    return {'N': N, 'W0': W0, 'width': W, 'H': H, 'M': M, 'factorial_ruler': ruler,
            'rows': dict(counts), 'mass_ticks': normalized, 'marked_cell': example}


def portfolio_expiry(bank, limit, W, lanes):
    first_zero = first_joint = None
    checks = 0
    for j in range(1, (limit - 1) // W - 1):
        left, right = j * W, (j + 2) * W
        a, b, c, d = (bisect_left(bank, x) for x in (left, left + 2, right, right + 2))
        zero_dead = a == c
        joint_dead = zero_dead and b == d
        exit_live = bank[c] == right + 1
        assert joint_dead == (a == d) == (zero_dead and not exit_live)
        checks += 1
        if zero_dead and first_zero is None:
            first_zero = [j, left, right + 1, exit_live]
        if joint_dead:
            first_joint = [j, left, right + 2]
            owners = []
            sources = bank[:bisect_right(bank, isqrt(right + 1))]
            for x in range(left, right + 2):
                row = profile(x, sources)
                assert len(row) != 1 or row[0][1] != 1
                if x % W == 1:
                    owners.append([x, *divmod(x, W), row[0][0], *divmod(x, row[0][0]), exact_species(row), row])
            assert 1 in lanes and len(owners) == 3 and len({row[3] for row in owners}) == 3
            break
    else:
        owners = []
    return {'W': W, 'clip_hi': limit, 'indices': checks, 'first_phase0': first_zero,
            'first_joint': first_joint, 'lane_one_owners': owners}


def main():
    data = {}
    data['mask_bound'] = mask_constants()
    schedules = [(0, 20, 200, 0), (10, 30, 200, 0), (10, 90, 200, 0),
                 (10, 150, 150, 0), (10, 150, 120, 0), (10, 180, 120, 0),
                 (10, 20, 200, 4), (10, 30, 200, 4), (10, 150, 150, 4)]
    data['adaptive_upper_ticks'] = [{'milli': list(row), 'upper': adaptive_integral(*(Fraction(x, 1000) for x in row))}
                                    for row in schedules]
    data['carry_sweep'] = [carry_sweep(N) for N in (100003, 510510, 2000003)]
    data['critical_axis_carry_sweep'] = [carry_sweep(N, critical=True) for N in (100003, 510510, 2000003)]
    bank = source_bank(510510)
    data['signed_shells'] = [signed_shell(N, bank, 30030) for N in (100003, 262147, 510510)]
    data['smaller_head_corners'] = [signed_shell(510510, bank, W) for W in (6, 30)]
    lanes = prefix_waves()
    data['portfolio'] = [portfolio_expiry(bank, 420000, W, lanes[W]) for W in (6, 30, 210)]
    assert independently_prime(523) and independently_prime(541)
    index = bisect_left(bank, 523)
    assert bank[index:index + 2] == [523, 541]
    assert bank[bisect_left(bank, 528):bisect_left(bank, 542)] == [541]
    data['joint_liveness_gap_control'] = [6, 523, 541]
    data['native_operator_receipts'] = {
        'square_onset_first_incidence_rows': sum(row['rows']['paired_rows'] for row in data['signed_shells']),
        'small_head_paired_rows': sum(row['rows']['paired_rows'] for row in data['smaller_head_corners']),
        'shared_square_and_cofactor_remainders': sum(cell['cells'] for key in ('carry_sweep', 'critical_axis_carry_sweep')
                                                   for row in data[key] for cell in row['cuts']),
        'conditioned_prime_power_carries': power_carry_checks((100003, 510510, 2000003)),
        'portfolio_full_physical_clips': sum(row['indices'] for row in data['portfolio']),
        'native_flicker_pulse_and_species_examples': sum(row['marked_cell'] is not None for row in data['signed_shells']),
    }
    assert all(data['native_operator_receipts'].values())
    data['all_checks_ok'] = True
    receipt = json.dumps(data, indent=2, sort_keys=True) + '\n'
    (HERE / 'paired_frontier_progress_receipt.json').write_text(receipt)
    print(json.dumps(data['native_operator_receipts'], sort_keys=True))


if __name__ == '__main__':
    main()
