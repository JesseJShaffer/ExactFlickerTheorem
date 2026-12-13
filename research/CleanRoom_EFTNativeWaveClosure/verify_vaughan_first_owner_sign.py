#!/usr/bin/env python3
"""Separate the unit, singleton and higher-rank signs of the first-owner tail."""

from collections import Counter, defaultdict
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
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SCALE, SHELLS, lifted_address
from verify_reciprocal_least_pair_balance import rotor
from verify_pivot_density_balance import modular_power
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes
from verify_vaughan_factor_axes import cutoff
from verify_vaughan_type_two_carry import LONG, TRIANGULAR, axes_for, placed_axes, power_le


HERE = Path(__file__).resolve().parent


def signed_divisors(labels):
    return [(prod(subset), rotor(k)) for k in range(len(labels) + 1)
            for subset in combinations(labels, k)]


def replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    L = N * N
    axes = shift_axes(N, H, ruler[0])
    prefix = [0]
    for v in convolve_shifts(axes):
        prefix.append(prefix[-1] + v)
    end = len(prefix) - 1
    qlo, qhi, bcap, kfloor = (cutoff(N, level) for level in
        (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR))
    caps = tuple(cutoff(N, level) for level in (LONG, SHORT_AXIS_CAP, 4 * TRIANGULAR))
    cutoffs = (tuple(cutoff(N, e) for e in VAUGHAN_CUTS), (2, 3))
    ledgers, scores, examples = [Counter() for _ in cutoffs], [defaultdict(Counter) for _ in cutoffs], {}
    for x, raw in proper_flicker_rows(N, bank).items():
        if len(raw) < 4 or not any(qlo < p <= qhi for p in raw[:-3]):
            continue
        z0 = x - L
        weight = prefix[min(end, z0)] - prefix[min(end, max(0, z0 - H))]
        if not weight:
            continue
        profile = profile_from_flicker(x, raw)
        for quad in combinations(raw, 4):
            q, r, a, b = quad
            B = r * a * b
            K = q * B
            if not qlo < q <= qhi or B > bcap or K <= kfloor:
                continue
            cof = tuple((p, e - (p in quad)) for p, e in profile if e > (p in quad))
            for c, depth in cof:
                if depth != 1 or pulse(c * c, x):
                    continue
                divisor = K * c
                z = x // divisor
                assert 2 * N < divisor and divisor * z == x and z <= N
                labels = tuple(p for p, _ in cof if p != c)
                assert prod(p for p, e in cof if p != c for _ in range(e)) == z
                for (A, C), counts, led in zip(cutoffs, ledgers, scores, strict=True):
                    if c <= C or z <= A:
                        continue
                    p, *later = labels
                    # The old carry gate is a union of initial intervals in
                    # j. Recover its last point on the actual cofactor range.
                    lo, hi = A, z + 1
                    while lo + 1 < hi:
                        j = (lo + hi) // 2
                        if placed_axes(N, B, q, j, c, caps, 0):
                            lo = j
                        else:
                            hi = j
                    T = lo
                    exact = sum(sign for j, sign in signed_divisors(labels)
                                if A < j and not placed_axes(N, B, q, j, c, caps, 0))
                    unit = -int(T < p)
                    singleton = sum(1 for j in later if j <= T < p * j)
                    deep_pos = deep_neg = 0
                    for k in range(2, len(later) + 1):
                        for subset in combinations(later, k):
                            j = prod(subset)
                            if j <= T < p * j:
                                if k % 2:
                                    deep_pos += 1
                                else:
                                    deep_neg += 1
                    pair_wall = len(later) < 2 or T < later[0] * later[1]
                    if pair_wall:
                        assert deep_pos == deep_neg == 0
                        assert exact == unit + singleton
                    assert exact == unit + singleton + deep_pos - deep_neg
                    if unit:
                        assert p > A and p > T and exact == -1 and not singleton and not deep_neg
                        assert sum(e for r, e in cof if r != c) < 25
                    for key, score in (('complete', exact), ('unit', unit), ('singleton', singleton),
                                       ('deep_positive', deep_pos), ('deep_negative', -deep_neg)):
                        led[key][c] += score * weight
                    counts['rows'] += 1
                    counts['pair_wall_rows'] += int(pair_wall)
                    counts['unit_negative'] -= unit
                    counts['singleton_credits'] += singleton
                    counts['deep_positive'] += deep_pos
                    counts['deep_negative'] += deep_neg
                    for kind, hit in (('unit', unit), ('singleton', singleton), ('deep', deep_neg)):
                        if hit and kind not in examples:
                            j, rank = next((prod(subset), k) for k in range(len(later) + 1)
                                           for subset in combinations(later, k)
                                           if j_in_channel(kind, k) and prod(subset) <= T < p * prod(subset))
                            assert weight == address_weight(x, L, H, axes)
                            # Keep the source and the attached cofactor as
                            # separate coordinates of the same physical row.
                            read = [lifted_address(W, divisor * j, p, 1, y) for y in (x - divisor * j, x)]
                            assert [pulse(divisor * j * p, y['x']) for y in read] == [0, 1]
                            examples[kind] = {'x': x, 'bank': quad, 'c': c, 'z': z, 'T': T,
                                              'owner': p, 'j': j, 'rank': rank, 'read': read}
    return {'N': N, 'W': W, 'H': H, 'factorial_ruler': ruler, 'cutoffs': cutoffs,
            'denominator': H * prod(axes) * SCALE, 'examples': examples,
            'replays': [{'counts': k, 'signed': {p: interval(v) for p, v in sorted(l.items())}}
                        for k, l in zip(ledgers, scores, strict=True)]}


def j_in_channel(kind, rank):
    return (kind == 'unit' and rank == 0 or kind == 'singleton' and rank == 1
            or kind == 'deep' and rank >= 2 and rank % 2 == 0)


def high_rank_controls():
    result = {}
    for name, lengths, expected in (
        ('negative', (42, 61, 64, 743), -1),
        ('positive', (35, 42, 44, 48, 741), 1),
    ):
        records = [proth_near(1 << bits) for bits in (170, 180, 275, 405, 60, *lengths)]
        values = tuple(prime for prime, _ in records)
        assert len(set(values)) == len(values)
        for prime, (lead, step, witness) in records:
            assert prime == (lead << step) + 1 and lead % 2 and 0 < lead < (1 << step)
            assert modular_power(witness, (prime - 1) // 2, prime) == prime - 1
        q, r, a, b, c, p, *later = values
        B, K, z = r * a * b, q * r * a * b, p * prod(later)
        C = K * c
        x, j = C * z, prod(later[:-1])
        N, W = isqrt(x), 30030
        assert N * N < x < (N + 1) * (N + 1) and q < r < a < b and p < min(later)
        assert z <= N and not power_le(N, q, XI) and power_le(N, q, NEGATIVE_PIVOT_TOP)
        assert power_le(N, B, NEGATIVE_AXIS_TOP) and not power_le(N, K, NEGATIVE_MODULUS_FLOOR)
        assert not power_le(N, j, VAUGHAN_CUTS[0]) and not power_le(N, c, VAUGHAN_CUTS[1])

        def carried(d):
            return any(power_le(N, P, LONG) and (power_le(N, Q, SHORT_AXIS_CAP)
                       or power_le(N, P * P * P * Q * Q * Q * Q, 4 * TRIANGULAR))
                       for P, Q in axes_for(B, q, d, c))

        assert carried(j) and not carried(p * j)
        exact = sum(sign for d, sign in signed_divisors((p, *later)) if not carried(d))
        folded = -sum(sign for d, sign in signed_divisors(later) if carried(d) and not carried(p * d))
        assert exact == folded
        assert -rotor(len(later) - 1) == expected
        rows = [lifted_address(W, C * j, p, 1, y) for y in (x - C * j, x)]
        assert [row['lifted_face'][1] for row in rows] == [C * j * (p - 1), 0]
        result[name] = {'N': N, 'W': W, 'labels': values, 'proth_witnesses': records, 'first_owner': p,
                        'j': j, 'rank': len(later) - 1, 'signed_crossing': expected, 'row_sum': exact,
                        'read': rows}
    return result


def main():
    controls = high_rank_controls()
    bank = source_bank(SHELLS[-1])
    shell_rows = [replay(N, bank) for N in SHELLS]
    native = Counter()
    for shell in shell_rows:
        for row in shell['replays']:
            native.update(row['counts'])
    assert 0 < native['pair_wall_rows'] <= native['rows'] and native['singleton_credits'] > 0
    out = {'all_checks_ok': True, 'native_operator_receipts': {
        'first_owner_rows': native['rows'], 'pair_wall_rows': native['pair_wall_rows'],
        'singleton_credits': native['singleton_credits'], 'high_rank_controls': len(controls),
    }, 'sample_totals': native, 'controls': controls, 'shells': shell_rows}
    (HERE / 'vaughan_first_owner_sign_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps(native, sort_keys=True))


if __name__ == '__main__':
    main()

