#!/usr/bin/env python3
"""Replay the near-source V3 cap and the lifted two-axis pulse sums."""

from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import clipped_residues, prefix_waves, source_bank


HERE = Path(__file__).resolve().parent
SCALE = 1_000_000_000_000


def factorial_ruler(n):
    k, anchor = 1, 1
    while anchor * (k + 1) <= n:
        k += 1
        anchor *= k
    assert anchor <= n < anchor * (k + 1)
    return k, anchor, n - anchor


def root_floor(n, order):
    left, right = 0, n + 1
    while left + 1 < right:
        middle = (left + right) // 2
        if prod([middle] * order) <= n:
            left = middle
        else:
            right = middle
    return left


def supported_weights(R, bank):
    # Squarefree support expressed by prime subsets. Each phi divides
    # the common Euler denominator, so every weight numerator is integral.
    support = [(1, 1, ())]
    for p in bank[:bisect_right(bank, R)]:
        support.extend([(p * d, (p - 1) * phi, (*labels, p))
                        for d, phi, labels in support if d * p <= R])
    common = prod(phi for _, phi, _ in support)
    total = sum(common // phi for _, phi, _ in support)
    labels_by_divisor = {d: labels for d, _, labels in support}
    weights = {}
    for d, _, labels in support:
        sign = -1 if len(labels) % 2 else 1
        weights[d] = sign * d * sum(common // phi for _, phi, other in support
                                    if set(labels).issubset(other))
    assert weights[1] == total
    assert sum(abs(w) for w in weights.values()) <= 3 * R * total
    union_weights = defaultdict(int)
    for d, coef_d in weights.items():
        for e, coef_e in weights.items():
            joint = prod(set(labels_by_divisor[d]) | set(labels_by_divisor[e]))
            union_weights[joint] += coef_d * coef_e
    coefficients = {d: c for d, c in sorted(union_weights.items()) if c}
    conductor = prod(coefficients)
    assert sum(c * (conductor // d) for d, c in coefficients.items()) == common * total * conductor
    return common, total, weights, coefficients


def read_source_debits(W, q, N, L, U, K, Y, bank, residues):
    early = middle = near = repeat = 0
    late_addresses = set()
    example = prime_example = None
    start = bisect_right(bank, q - 1)
    for p in bank[start:bisect_right(bank, N)]:
        lo, hi = L // p + 1, U // p
        assert N * N <= L and p <= lo
        stop = bisect_right(bank, min(K, p - 1, isqrt(hi)))
        predecessors = bank[start:stop]
        for u in clipped_residues(residues, W, lo, hi):
            retained = all(not pulse(d, u) for d in predecessors)
            if not retained:
                continue
            if p <= K:
                early += 1
                continue
            physical = p * u
            repeat += physical in late_addresses
            late_addresses.add(physical)
            if p <= Y:
                middle += 1
                continue
            near += 1
            if example is not None and prime_example is not None:
                continue
            t_wave, r_slot = divmod(physical, W)
            assert L < physical <= U and r_slot in residues
            factors = profile(u, bank)
            assert all(d > K for d, _ in factors)
            data = {'t_wave': t_wave, 'r_slot': r_slot, 'physical': physical,
                    'source': p, 'u_cof': u, 'remainder': 0,
                    'cofactor_profile': factors, 'cofactor_species': exact_species(factors)}
            if any(depth > 1 for _, depth in factors) or len(factors) > 1:
                if example is None:
                    assert any(u % r == 0 for r in bank if r * r <= u)
                    example = data
            elif prime_example is None:
                prime_example = data
    return early, middle, near, repeat, prime_example, example


def direct_phase_envelope(L, U, Y, N, weights):
    @lru_cache(maxsize=16_384)
    def square_weight(v):
        weight = sum(coef for d, coef in weights.items() if pulse(d, v))
        return weight * weight

    return sum(square_weight(p) * sum(square_weight(u) for u in range(L // p + 1, U // p + 1))
               for p in range(Y + 1, N + 1))


def lifted_phase_envelope(L, U, Y, N, coefficients):
    total = 0
    for d, weight_d in coefficients.items():
        for e, weight_e in coefficients.items():
            stride = d * e
            lifted = sum(U // (stride * v) - L // (stride * v)
                         for v in range(Y // d + 1, N // d + 1))
            total += weight_d * weight_e * lifted
    return total


def cyclic_block_receipt(Z, stride, v, length, limit):
    curvature_denom = stride * v * v
    for b in range(1, limit + 1):
        a = (-2 * Z * b + curvature_denom) // (2 * curvature_denom)
        slope_error = abs(a * curvature_denom + Z * b)
        if limit * slope_error <= curvature_denom:
            break
    else:
        raise AssertionError('A rational phase approximation must exist')
    step = stride * v
    affine_denom = step * b
    cyclic_residues = [(Z * b + a * step * j) % affine_denom for j in range(b)]
    common_remainder = Z * b % step
    assert sorted(cyclic_residues) == [common_remainder + j * step for j in range(b)]
    eps_num = Z * (length - 1) * (length - 1) * b + (length - 1) * v * slope_error
    eps_den = curvature_denom * v * b
    wraps = 0
    for j in range(length):
        exact_den = stride * (v + j)
        affine_num = Z * b + a * step * j
        assert abs(Z * affine_denom - affine_num * exact_den) * eps_den <= (
            eps_num * exact_den * affine_denom)
        if (Z // exact_den) != (affine_num // affine_denom):
            wraps += 1
            mod = affine_num % affine_denom
            assert min(mod, affine_denom - mod) * eps_den <= eps_num * affine_denom
    assert wraps <= 2 * (length // b + 1) * (b * eps_num // eps_den + 1)
    return {'start': v, 'length': length, 'stride': stride, 'endpoint': Z,
            'slope': [a, b], 'error_bound': [eps_num, eps_den], 'wrapped_phases': wraps}


def replay_frame(W, q, N, H, offset, R, bank, residues):
    L = N * N + offset
    U = L + H
    assert N * N <= L < U <= N * N + 2 * N
    k, factorial, rest = factorial_ruler(N)
    height = 1 + isqrt(k)
    Y = N // height
    K = max(q - 1, isqrt(H), isqrt(isqrt(U)))
    assert q <= Y and R <= K <= Y < N and H % W == 0
    early, middle, near, credit, prime_example, composite_example = read_source_debits(
        W, q, N, L, U, K, Y, bank, residues)
    early_bank = bank[bisect_right(bank, q - 1):bisect_right(bank, K)]
    rough = sum(all(not pulse(d, x) for d in early_bank) for x in clipped_residues(residues, W, L + 1, U))
    assert rough + early == H // W * len(residues)
    assert middle + near - credit <= rough
    common, total, weights, coefficients = supported_weights(R, bank)
    den = total * total * total * total
    direct = direct_phase_envelope(L, U, Y, N, weights)
    lifted = lifted_phase_envelope(L, U, Y, N, coefficients)
    assert near * den <= direct == lifted
    harmonic_floor = sum(SCALE // j for j in range(Y + 1, N + 1))
    # Bounds for the centered grid envelope in units of one part per SCALE.
    main_lower = H * common * common * harmonic_floor // (total * total)
    main_upper = -((-H * common * common * (harmonic_floor + N - Y)) // (total * total))
    envelope_lower, rem = divmod(SCALE * direct, den)
    B = root_floor(N * N, 5)
    J = max(1, root_floor(N * N * N, 10))
    blocks = []
    for d, e in ((1, 1), (2, 3), (5, 2)):
        first, end = Y // d + 1, N // d + 1
        for v in dict.fromkeys((first, (first + end) // 2, max(first, end - B))):
            if v < end:
                for Z in (L, U):
                    blocks.append(cyclic_block_receipt(Z, d * e, v, min(B, end - v), J))
    return {'W': W, 'q': q, 'N': N, 'L': L, 'U': U, 'H': H, 'K': K, 'Y': Y,
            'factorial_rung': k, 'factorial_anchor': factorial, 'within_rung': rest,
            'support_limit': R, 'paper_support_limit': root_floor(N, 200),
            'early_source_debit': early, 'K_clear_supply': rough, 'middle_source_debit': middle,
            'near_source_debit': near, 'retained_repeat_credit': credit,
            'exact_envelope': [direct, den],
            'envelope_margin_numerator': den * (rough + credit - middle) - direct,
            'scaled_centered_envelope': [envelope_lower - main_upper,
                                        envelope_lower + int(rem != 0) - main_lower],
            'prime_cofactor_example': prime_example, 'composite_cofactor_example': composite_example,
            'phase_blocks': blocks}


def main():
    # Each clip is selected by the generated width and shell geometry.
    cases = [(6, 5, 18, 12, 0, 3), (30, 7, 210, 210, 29, 7),
             (210, 11, 2310, 2310, 209, 13), (2310, 13, 30030, 30030, 2309, 13),
             (30030, 17, 270270, 510510, 30029, 11),
             (30030, 17, 510510, 510510, 30029, 7)]
    bank = source_bank(max(args[2] for args in cases))
    waves = prefix_waves()
    rows = [replay_frame(*args, bank, waves[args[0]]) for args in cases]
    assert any(row['composite_cofactor_example'] for row in rows)
    receipt = {'all_checks_ok': True, 'native_operator_receipts': {
        'wave_near_source_debit_le_phase_envelope': len(rows),
        'wave_early_source_cancellation': len(rows),
        'near_source_wave_strike_count': len(rows),
        'reciprocal_phase_block_error': sum(len(row['phase_blocks']) for row in rows)},
        'centering_scale': SCALE, 'frames': rows}
    (HERE / 'near_source_phase_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(receipt['native_operator_receipts'], sort_keys=True))


if __name__ == '__main__':
    main()
