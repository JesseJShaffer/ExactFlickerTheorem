#!/usr/bin/env python3
"""Replay the full-shell Type II sum with the marked factors on either axis."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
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
from verify_pivot_density_balance import modular_power
from verify_reciprocal_depth_moment import SCALE, SHELLS, lifted_address
from verify_reciprocal_least_pair_balance import rotor
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
LONG = Fraction(999, 1000)
TRIANGULAR = Fraction(997, 1000)
COVERED = Fraction(6069, 5000)
AXIS_NAMES = ('B', 'B*a', 'B*c', 'B*a*c')
PLACEMENT_CLASSES = ('original', 'same_axis', 'changed_axis')
RESIDUAL_CLASSES = ('retained_prime', 'retained_shared', 'retained_power')


def axes_for(B, q, a, c):
    return ((B, q * a * c), (B * a, q * c), (B * c, q * a), (B * a * c, q))


def placed_axes(N, B, q, a, c, caps, covered):
    first, second, triangular = caps
    modulus = B * q * a * c
    axis = None
    triangular_hit = False
    for label, (P, Q) in zip(AXIS_NAMES, axes_for(B, q, a, c), strict=True):
        if P > first:
            continue
        short = Q * Q
        triangle = P * P * P * short * short <= triangular
        triangular_hit |= triangle
        if axis is None and (Q <= second or triangle):
            axis = (label, P, Q)
    assert modulus > covered or triangular_hit, (N, B, q, a, c)
    return axis


def packing_grid():
    """Use integer exponent panels, including the exact power-cutoff boundaries."""
    ruler = 5000
    limit = 6069
    long = 4995
    tests = Counter()
    for B in range(4010, 4976, 7):
        for q in range(max(400, 5010 - B), 1001, 11):
            for a in range(200, limit - B - q - 250 + 1, 13):
                high = limit - B - q - a
                for c in sorted({250, high, min(high, max(250, long - B)),
                                 min(high, max(250, long - B + 1))}):
                    total = B + q + a + c
                    choices = [name for name, P in zip(AXIS_NAMES, (B, B + a, B + c, B + a + c), strict=True)
                               if P <= long and 4 * total <= 3988 * ruler // 1000 + P]
                    # In exponent ticks 4 * 0.997 is exactly 19,940.
                    assert choices, (B, q, a, c)
                    tests[choices[0]] += 1
    return dict(tests)


def marks(profile, first, second):
    sources = tuple(p for p, _ in profile)
    for a, rank in divisor_rotor_labels(sources):
        if a <= first:
            continue
        for p, depth in profile:
            c = p
            for e in range(1, depth + 1 - pulse(p, a)):
                if second < c:
                    yield a, c, p, rank, e
                c *= p


def address(W, B, q, a, c, x, axis):
    label, P, Q = axis
    modulus = B * q * a * c
    assert P * Q == modulus
    reads = [lifted_address(W, P, Q, 1, y) for y in (x - P, x)]
    for row in reads:
        assert pulse(modulus, row['x']) == int(row['lifted_face'][1] == 0)
    assert reads[0]['m_quotient_remainder'][1] == reads[1]['m_quotient_remainder'][1] == 0
    assert reads[0]['lifted_face'][1] == modulus - P and reads[1]['lifted_face'][1] == 0
    return {'axis': label, 'long': P, 'attached': Q, 'v': x // modulus, 'read': reads}


def replay(N, bank, prior):
    W, H, _, ruler, _ = anchor_for_shell(N)
    L = N * N
    axes = shift_axes(N, H, ruler[0])
    cumulative = [0]
    for w in convolve_shifts(axes):
        cumulative.append(cumulative[-1] + w)
    end = len(cumulative) - 1
    head, qcap, bcap, floor, covered = (
        cutoff(N, exponent) for exponent in
        (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR, COVERED)
    )
    caps = tuple(cutoff(N, exponent) for exponent in (LONG, SHORT_AXIS_CAP, 4 * TRIANGULAR))
    cuts = (tuple(cutoff(N, exponent) for exponent in VAUGHAN_CUTS), (2, 3))
    owner_cut = isqrt(ruler[0])
    profiles = [{k: Counter() for k in (*PLACEMENT_CLASSES, *RESIDUAL_CLASSES)} for _ in cuts]
    counts = [Counter() for _ in cuts]
    lanes = [Counter() for _ in cuts]
    owner_folds = [(Counter(), Counter()) for _ in cuts]
    fold_counts = [[0, 0] for _ in cuts]
    examples = {}
    total = 0
    for x, raw in proper_flicker_rows(N, bank).items():
        if len(raw) < 4 or not any(head < p <= qcap for p in raw[:-3]):
            continue
        z = x - L
        w = cumulative[min(end, z)] - cumulative[min(end, max(0, z - H))]
        if not w:
            continue
        factors = profile_from_flicker(x, raw)
        for quad in combinations(raw, 4):
            q, r, s, t = quad
            B = r * s * t
            K = B * q
            if not head < q <= qcap or B > bcap or K <= floor:
                continue
            u, remainder = divmod(x, K)
            assert remainder == 0 and t < u <= N
            cofactor = tuple((p, d - (p in quad)) for p, d in factors if d > (p in quad))
            assert prod(p for p, d in cofactor for _ in range(d)) == u
            total += 1
            for index, ((alpha, gamma), profile, ledger, chiral) in enumerate(
                    zip(cuts, profiles, counts, lanes, strict=True)):
                for a, c, p, rank, power in marks(cofactor, alpha, gamma):
                    assert x % (K * a * c) == 0
                    axis = placed_axes(N, B, q, a, c, caps, covered)
                    if q * a * c <= caps[1]:
                        assert axis and axis[0] == 'B'
                        part = 'original'
                    elif axis:
                        part = 'same_axis' if axis[0] == 'B' else 'changed_axis'
                        if part == 'changed_axis' and part not in examples:
                            examples[part] = {'four_sources': quad, 'a': a, 'c': c, 'depth': power,
                                              'address': address(W, B, q, a, c, x, axis)}
                    elif power > 1:
                        part = 'retained_power'
                    elif pulse(p * p, x):
                        part = 'retained_shared'
                    else:
                        part = 'retained_prime'
                        assert p not in quad and not pulse(p, a) and not pulse(p, u // (a * c))
                        chiral[(rank + 1, x % 12, x % 4)] += 1
                        owner = next(s for s, _ in cofactor if s != p)
                        if owner <= owner_cut and placed_axes(N, B, q, alpha, c, caps, 0):
                            full, boundary = owner_folds[index]
                            full[p] += w * rotor(rank)
                            fold_counts[index][0] += 1
                            if pulse(owner, a) and placed_axes(N, B, q, a // owner, c, caps, 0):
                                boundary[p] += w * rotor(rank)
                                fold_counts[index][1] += 1
                    profile[part][p] += w * rotor(rank)
                    ledger[part] += 1
    assert total == prior['counts']['type_one_addresses']
    rows = []
    for index, (profile, ledger, chiral, old) in enumerate(
            zip(profiles, counts, lanes, prior['vaughan'], strict=True)):
        tail = Counter()
        for key in ('same_axis', 'changed_axis', *RESIDUAL_CLASSES):
            tail.update(profile[key])
        assert interval(profile['original']) == old.get('placed_bilinear', [0, 0])
        assert interval(tail) == old.get('retained_bilinear', [0, 0])
        full, boundary = owner_folds[index]
        assert all(full[p] == boundary[p] for p in full.keys() | boundary.keys())
        rows.append({'counts': ledger, 'log_intervals': {k: interval(v) for k, v in profile.items()},
                     'fold_marks_and_boundary': fold_counts[index], 'fold_log_interval': interval(full),
                     'retained_depth_mod12_chiral': [[*tag, n] for tag, n in sorted(chiral.items())]})
    return {'N': N, 'H': H, 'W': W, 'factorial_ruler': ruler, 'cutoffs': cuts,
            'owner_cut': owner_cut, 'denominator': H * prod(axes) * SCALE,
            'examples': examples, 'rows': rows}


def power_le(base, value, exponent):
    return integer_power(value, exponent.denominator) <= integer_power(base, exponent.numerator)


def large_controls():
    requests = (
        ((99, 100, 146, 157, 21, 83, 394), 'B*c', True),
        ((70, 118, 154, 175, 29, 73, 381), 'B*a', False),
        ((52, 149, 150, 152, 54, 56, 387), None, False),
    )
    primes = {bits: proth_near(1 << bits) for bits in sorted({i for widths, _, _ in requests for i in widths})}
    for p, (lead, shift, base) in primes.values():
        assert p == (lead << shift) + 1 and lead % 2 and 0 < lead < 1 << shift
        assert modular_power(base, (p - 1) // 2, p) == p - 1
    output = []
    W = 30030
    for widths, expected, inside in requests:
        q, r, s, t, a, c, v = (primes[bits][0] for bits in widths)
        B = r * s * t
        M = B * q * a * c
        x = M * v
        N = isqrt(x)
        assert q < r < s < t and N * N < x < (N + 1) * (N + 1)
        assert t < a * c * v <= N < q * a * c * v
        assert power_le(N, q, NEGATIVE_PIVOT_TOP) and not power_le(N, q, XI)
        assert power_le(N, B, NEGATIVE_AXIS_TOP) and not power_le(N, B * q, NEGATIVE_MODULUS_FLOOR)
        assert not power_le(N, a, VAUGHAN_CUTS[0]) and not power_le(N, c, VAUGHAN_CUTS[1])
        assert power_le(N, M, COVERED) == inside
        accepted = [(name, P, Q) for name, (P, Q) in zip(AXIS_NAMES, axes_for(B, q, a, c), strict=True)
                    if power_le(N, P, LONG)
                    and (power_le(N, Q, SHORT_AXIS_CAP)
                         or power_le(N, P * P * P * Q * Q * Q * Q, 4 * TRIANGULAR))]
        assert (accepted[0][0] if accepted else None) == expected, (widths, expected, accepted)
        assert pulse(M, x) and not pulse(M, x - B)
        output.append({'N': N, 'W': W, 'ruler': factorial_ruler(N), 'sources': (q, r, s, t),
                       'a': a, 'c': c, 'v': v, 'accepts_through_uniform_cut': inside,
                       'placement': address(W, B, q, a, c, x, accepted[0]) if accepted
                       else lifted_address(W, B, q, a * c, x)})
    return {'examples': output, 'proth_witnesses': primes}


def main():
    grid = packing_grid()
    controls = large_controls()
    previous = json.loads((HERE / 'joint_prime_placement_receipt.json').read_text())
    bank = source_bank(SHELLS[-1])
    shells = [replay(N, bank, row) for N, row in zip(SHELLS, previous['shells'], strict=True)]
    native = {'packing_panels': sum(grid.values()), 'large_controls': len(controls['examples']),
              'addressed_ablation_pairs': sum(len(shell['examples']) for shell in shells),
              'first_owner_fold_marks': sum(row['fold_marks_and_boundary'][0]
                                            for shell in shells for row in shell['rows'])}
    for shell in shells:
        for row in shell['rows']:
            for kind, n in row['counts'].items():
                native[kind] = native.get(kind, 0) + n
    out = {'all_checks_ok': True, 'native_operator_receipts': native, 'scale': SCALE,
           'packing_panels': grid, 'long_cap': str(LONG), 'triangular_cap': str(TRIANGULAR),
           'covered_exponent': str(COVERED), 'shells': shells, 'controls': controls}
    (HERE / 'vaughan_type_two_carry_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps(native, sort_keys=True))


if __name__ == '__main__':
    main()
