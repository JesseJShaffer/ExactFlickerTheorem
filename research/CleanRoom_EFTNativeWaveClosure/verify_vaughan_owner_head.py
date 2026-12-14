#!/usr/bin/env python3
"""Replay the two signed masks across first-owner crossings."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_joint_prime_placement import (
    NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR, NEGATIVE_PIVOT_TOP,
    SHORT_AXIS_CAP, VAUGHAN_CUTS, XI, interval,
)
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SCALE, SHELLS, lifted_address
from verify_reciprocal_least_pair_balance import rotor
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff
from verify_vaughan_factor_axes import finite_gates, largest_axis
from verify_vaughan_type_two_carry import LONG, TRIANGULAR, marks, placed_axes


HERE = Path(__file__).resolve().parent
MASK_LEVEL = Fraction(1, 1250)
OWNER_LEVEL = Fraction(1, 40000)
FACTORIAL_LEVEL = Fraction(1, 10000)
FINITE_OWNER_CAP = 37
MIN_HALF_DEGREE = (MASK_LEVEL / OWNER_LEVEL - 2) // 4


def mask_structure(p, head, primes, h):
    small = tuple(r for r in primes if r <= head and r < p)
    blocks = {}
    for r in primes:
        if not head < r < p:
            continue
        idx, test = 0, r * r
        while test <= p:
            idx += 1
            test *= test
        blocks.setdefault(idx, []).append(r)
    return small, tuple((idx, 2 * h + 2 * (idx // 2), tuple(block)) for idx, block in sorted(blocks.items()))


def mask_values(v, structure):
    head, blocks = structure
    if any(pulse(r, v) for r in head):
        return 0, 0, 0
    upper, gap, clear = 1, 0, 1
    for _, degree, block in blocks:
        rank = sum(pulse(p, v) for p in block)
        value = sum(rotor(j) * comb(rank, j) for j in range(min(rank, degree) + 1))
        gap = gap * value + upper * comb(rank, degree)
        upper *= value
        clear *= int(rank == 0)
    assert 0 <= upper - clear <= gap
    return clear, upper, gap


def constants():
    h = MIN_HALF_DEGREE
    level = OWNER_LEVEL + MASK_LEVEL + FACTORIAL_LEVEL
    assert level == Fraction(37, 40000)
    assert Fraction(1, 1000) - level == Fraction(3, 40000)
    assert LONG + level == 1 - Fraction(3, 40000)
    assert SHORT_AXIS_CAP + level == Fraction(298, 1000) - Fraction(3, 40000)
    assert TRIANGULAR + level == Fraction(998, 1000) - Fraction(3, 40000)
    assert h == 7
    tail_ratio = Fraction(160, 159)
    alpha = prod(Fraction(3, 4 * j) for j in range(1, 2 * h + 1))
    assert Fraction(9, 16 * (2 * h + 1) * (2 * h + 2)) <= Fraction(1, 160)
    assert 1 / (1 - 8 * tail_ratio * alpha * Fraction(3, 4 * (2 * h + 1))) < Fraction(101, 100)
    assert 8 * tail_ratio * Fraction(101, 100) < 9
    debit = 18 * Fraction(3, 25) * (4 / MASK_LEVEL) * tail_ratio * alpha
    assert debit == Fraction(885735, 398756574920704) < Fraction(1, 400_000_000)
    for y in range(1, 51):
        assert factorial(y * y) % integer_power(factorial(y), y) == 0
    return {'debit': str(debit), 'strict_upper': '1/400000000', 'rise': str(level),
            'minimum_half_degree': h, 'factorial_product_checks': 50}


def mask_support_controls():
    # The logarithmic ruler is exact at this anchor. The head budget itself
    # is checked by the factorial product inequality at the higher rung.
    N = 1 << 400000
    ruler, _, _ = factorial_ruler(N)
    Y = isqrt(ruler)
    primes = source_bank(1024)
    controls = []
    for p in (401, 509, 1021):
        assert p in primes and Y < p and integer_power(p, 40000) <= N
        h = MIN_HALF_DEGREE
        while integer_power(p, 1250 * (4 * h + 6)) <= N:
            h += 1
        assert integer_power(p, 1250 * (4 * h + 2)) <= N
        structure = mask_structure(p, Y, primes, h)
        _, blocks = structure
        exponent = sum(Fraction(degree, 1 << idx) for idx, degree, _ in blocks)
        assert exponent <= 4 * h + Fraction(4, 3)
        support = prod(prod(block[-degree:]) for _, degree, block in blocks)
        assert integer_power(support, 1250) <= N
        v = prod(blocks[0][2][:blocks[0][1] + 1])
        clear, upper, gap = mask_values(v, structure)
        assert clear == 0 < upper <= gap
        controls.append({'p': p, 'rung': ruler, 'head': Y, 'h': h, 'block_exponent': str(exponent),
                         'max_nonhead_divisor': support, 'v': v, 'upper': upper, 'gap': gap})
    return controls


def trial_address(W, x, axis, p, d):
    label, P, Q = axis
    long_side = label in ('B*a', 'B*a*c')
    if long_side:
        P *= p * d
    else:
        Q *= p * d
    reads = [lifted_address(W, P, Q, 1, y) for y in (x - P, x)]
    assert [pulse(P * Q, row['x']) for row in reads] == [0, 1]
    assert reads[0]['lifted_face'][1] == P * (Q - 1) and reads[1]['lifted_face'][1] == 0
    return {'long': P, 'attached': Q, 'mask_prime': d, 'p': p, 'on_long_axis': long_side, 'reads': reads}


def replay(N, bank, wider=False):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head = isqrt(ruler[0])
    L = N * N
    short_bank = tuple(p for p in bank if p <= FINITE_OWNER_CAP)
    structures = {p: mask_structure(p, head, short_bank, MIN_HALF_DEGREE)
                  for p in short_bank if p > head}
    axes = shift_axes(N, H, ruler[0])
    cumulative = [0]
    for w in convolve_shifts(axes):
        cumulative.append(cumulative[-1] + w)
    end = len(cumulative) - 1
    start, qcap, bcap, floor = (cutoff(N, e) for e in
        (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR))
    caps = tuple(cutoff(N, e) for e in (LONG, SHORT_AXIS_CAP, 4 * TRIANGULAR))
    if wider:
        same_caps, axis_low, accepts = finite_gates(N)
        assert caps == same_caps
    else:
        axis_low, accepts = 0, None

    @lru_cache(maxsize=65536)
    def fixed_axis(quad, c):
        return largest_axis((*quad, c), caps[0], axis_low)[0]

    def placed(quad, B, a, c):
        q = quad[0]
        axis = placed_axes(N, B, q, a, c, caps, 0)
        if axis or not wider:
            return axis
        P, M = fixed_axis(quad, c), B * q * a * c
        return ('fixed', P, M // P) if accepts(P, M, owner_safe=True) else None

    cuts = (tuple(cutoff(N, exponent) for exponent in VAUGHAN_CUTS), (2, 3))
    ledgers = [Counter() for _ in cuts]
    weights = [{tag: Counter() for tag in ('plain', 'folded', 'mask_lower', 'mask_off')} for _ in cuts]
    example = None
    for x, raw in proper_flicker_rows(N, bank).items():
        if len(raw) < 4 or not any(start < p <= qcap for p in raw[:-3]):
            continue
        z0 = x - L
        w = cumulative[min(end, z0)] - cumulative[min(end, max(0, z0 - H))]
        if not w:
            continue
        factors = profile_from_flicker(x, raw)
        for quad in combinations(raw, 4):
            q, r, s, t = quad
            B = r * s * t
            K = B * q
            if not start < q <= qcap or B > bcap or K <= floor:
                continue
            u = x // K
            cofactor = tuple((p, d - (p in quad)) for p, d in factors if d > (p in quad))
            for (A, C), count, score in zip(cuts, ledgers, weights, strict=True):
                for a, c, _, rank, power in marks(cofactor, A, C):
                    if power != 1 or pulse(c * c, x) or placed(quad, B, a, c):
                        continue
                    if not placed(quad, B, A, c):
                        continue
                    support = tuple(p for p, _ in cofactor if p != c)
                    signed = w * rotor(rank)
                    owner = support[0]
                    if owner in structures:
                        score['plain'][c] += signed
                        count['plain'] += 1
                    p = next(p for p in support if pulse(p, a))
                    if p not in structures:
                        continue
                    j = a // p
                    axis = placed(quad, B, j, c)
                    if not axis:
                        continue
                    z = u // c
                    v = z // a
                    assert x == K * c * p * j * v
                    clear, upper, gap = mask_values(v, structures[p])
                    assert clear == int(p == owner)
                    score['mask_off'][c] += signed
                    score['folded'][c] += signed * clear
                    score['mask_lower'][c] += signed * upper - w * gap
                    count['candidate'] += 1
                    if axis[0] == 'fixed':
                        count['new_prefix_candidate'] += 1
                        count['new_prefix_owner'] += clear
                    count['folded'] += clear
                    count['false_without_clear'] += 1 - clear
                    if not clear and example is None:
                        d = next(r for r in short_bank if r < p and pulse(r, v))
                        example = {'x': x, 'bank': quad, 'c': c, 'j': j, 'v': v,
                                   'source': trial_address(W, x, axis, p, d)}
    rows = []
    for count, score in zip(ledgers, weights, strict=True):
        assert score['plain'] == score['folded']
        assert all(score['mask_lower'][c] <= score['folded'][c] for c in score['folded'].keys() | score['mask_lower'].keys())
        rows.append({'counts': count, 'signed': {k: interval(v) for k, v in score.items()}})
    return {'N': N, 'W': W, 'H': H, 'factorial_ruler': ruler, 'owner_head': head,
            'denominator': H * prod(axes) * SCALE, 'cutoffs': cuts, 'rows': rows, 'masked_out': example}


def main():
    budget = constants()
    controls = mask_support_controls()
    bank = source_bank(SHELLS[-1])
    shells = [replay(N, bank) for N in SHELLS]
    wider_shells = [replay(N, bank, wider=True) for N in SHELLS]
    totals = Counter()
    for shell in shells:
        for row in shell['rows']:
            totals.update(row['counts'])
    totals['support_controls'] = len(controls)
    totals['factorial_product_checks'] = budget['factorial_product_checks']
    for k in ('new_prefix_candidate', 'new_prefix_owner'):
        totals[k] = sum(r['counts'].get(k, 0) for s in wider_shells for r in s['rows'])
    assert totals['new_prefix_candidate'] > 0 and totals['new_prefix_owner'] > 0
    out = {'all_checks_ok': True, 'native_operator_receipts': totals,
           'mask_level': str(MASK_LEVEL), 'owner_level': str(OWNER_LEVEL),
           'finite_owner_cap': FINITE_OWNER_CAP, 'budget': budget, 'shells': shells,
           'wider_prefix_shells': wider_shells, 'controls': controls}
    (HERE / 'vaughan_owner_head_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps(totals, sort_keys=True))


if __name__ == '__main__':
    main()
