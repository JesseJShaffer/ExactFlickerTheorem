#!/usr/bin/env python3
"""Replay the two least-source quotient arms on the placed Flicker frames."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as Q
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import THETA, modular_power
from verify_reciprocal_depth_moment import RESERVE, SCALE, SHELLS, XI, lifted_address, upper_ticks
from verify_reciprocal_signed_credit import improved_levels
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
PIVOT_CUTS = (XI, Q(1, 10), Q(3, 25), Q(7, 50))
LATE_CUTS = (Q(19, 50), Q(39, 100), Q(79, 200))
SECOND_CUTS = (Q(23, 50), Q(47, 100), Q(12, 25), Q(97, 200))
SOURCE_EDGES = tuple(sorted(set(PIVOT_CUTS + LATE_CUTS + SECOND_CUTS
                                + (Q(1, 8), Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2)))))


def late_quintet_bound(start, steps):
    """Enclose the quadratic upper Euler debit on the shared q*r axis."""
    debit = 0
    da = (Q(2, 5) - start) / steps
    for i in range(steps):
        a0, a1 = start + i * da, start + (i + 1) * da
        width = (2 - 5 * a0) / 4
        width_end = (2 - 5 * a1) / 4
        for j in range(steps):
            g0 = min(a0 + width * Q(j, steps), a1 + width_end * Q(j, steps))
            g1 = max(a0 + width * Q(j + 1, steps), a1 + width_end * Q(j + 1, steps))
            room = Q(499, 500) - 3 * (a1 + g1) / 4 - RESERVE
            assert 0 < room < 3 * g0 and a1 + g1 < 1
            debit += upper_ticks(12 * da * width * (2 / room) / (steps * a0 * g0))
    return {'least_exponent': str(start), 'steps': steps, 'upper_shadow_ticks': debit}


def high_second_source_bound(start, steps):
    """Enclose the positive shadow on the r*e arm with the least source attached."""
    da = (2 - 4 * start - THETA) / steps
    debit = 0
    for i in range(steps):
        a0, a1 = THETA + i * da, THETA + (i + 1) * da
        width, width_end = (2 - a0) / 4 - start, (2 - a1) / 4 - start
        for j in range(steps):
            g0 = start + width_end * Q(j, steps)
            g1 = start + width * Q(j + 1, steps)
            e0 = max(g0, 1 - a1 - g1)
            e1 = min(1 - g0, 2 - a0 - 3 * g0)
            if e1 <= e0:
                continue
            db = (e1 - e0) / steps
            for k in range(steps):
                t0, t1 = e0 + k * db, e0 + (k + 1) * db
                p0, p1 = max(1 - a1, g0 + t0), min(1, g1 + t1)
                if p1 < p0:
                    continue
                room = improved_levels(p0, p1)[0] - a1 - RESERVE
                assert 0 < room < 3 * g0
                weight = 4 - 2 * a0 if a1 <= XI else 4
                debit += upper_ticks(weight * da * width * db * (2 / room) / (steps * a0 * g0 * t0))
    return {'second_exponent': str(start), 'least_exponent_cap': str(2 - 4 * start),
            'steps': steps, 'upper_shadow_ticks': debit}


def rotor(rank):
    return 1 - 2 * (rank % 2)


def original_shadow(N, labels, pivot_floor):
    """Independent short-divisor A and C reads per active pivot."""
    result = Counter()
    pivots = [p for p in labels if pivot_floor < p <= N]
    for m, rank in divisor_rotor_labels(labels):
        if m > N:
            continue
        score = rotor(rank) - rotor(len(labels) - rank)
        if score:
            for p in pivots:
                if pulse(p, m):
                    result[p] += score
    return result


def paired_faces(N, labels):
    q, r, *rest = labels
    T = prod(rest)
    x = q * r * T
    assert N * N < x < (N + 1) * (N + 1)
    for d, rank in divisor_rotor_labels(tuple(rest)):
        if not d <= N < q * d:
            continue
        e = T // d
        assert pulse(d, T) and r * e <= N and e < d and q * e <= N < r * d
        other = len(rest) - rank
        score = rotor(rank) - rotor(other)
        if score > 0 and N < r * r * r * r:
            assert (rank, other) == (2, 1) and len(labels) == 5
        if q * labels[-1] > N:
            assert d == labels[-1] and rank == 1 and score <= 0
        assert labels[-1] <= N
        yield d, e, rank, other, score


def addressed_pair(W, N, labels, face):
    q, r, *_ = labels
    d, e, j, k, sign = face
    x = prod(labels)
    assert pulse(q * d, x) and pulse(r * e, x)
    channels = []
    for axis, source, cofactor in ((d, q, r * e), (e, r, q * d)):
        reads = [lifted_address(W, axis, source, 2, y) for y in (x - 1, x)]
        assert reads[1]['lifted_face'] == [cofactor, 0]
        assert reads[0]['lifted_face'][1] == axis * source - 1
        assert reads[0]['lifted_face'][1] != reads[0]['m_quotient_remainder'][1]
        channels.append({'first_axis': axis, 'attached_source': source, 'reads': reads})
    return {'N': N, 'W': W, 'x': x, 'labels': labels, 'q': q, 'r': r, 'd': d, 'e': e,
            'rank_pair': [j, k], 'shadow_sign': sign, 'mod12': x % 12, 'chiral': x % 4,
            'factorial_ruler': factorial_ruler(N), 'lifted_pairs': channels}


def shell_replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, ruler[0])
    prefix = [0]
    for value in convolve_shifts(axes):
        prefix.append(prefix[-1] + value)
    head = replay_head(N)
    pivot_floors = tuple(cutoff(N, p) for p in PIVOT_CUTS)
    source_edges = tuple(cutoff(N, p) for p in SOURCE_EDGES)
    late_edges = tuple(cutoff(N, p) for p in LATE_CUTS)
    row_counts, faces_by_bin = Counter(), Counter()
    scores_by_bin = defaultdict(Counter)
    packets_by_bin = defaultdict(Counter)
    picked = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        profile = profile_from_flicker(x, raw)
        if profile[0][0] <= head or any(k != 1 for _, k in profile):
            continue
        labels = tuple(p for p, _ in profile)
        if len(labels) < 2:
            continue
        offset = x - N * N
        last = len(prefix) - 1
        weight = prefix[min(last, offset)] - prefix[min(last, max(0, offset - H))]
        if not weight:
            continue
        q, r, *_ = labels
        faces = tuple(paired_faces(N, labels))
        score = sum(face[-1] for face in faces)
        expected = original_shadow(N, labels, pivot_floors[0])
        assert all(expected[p] == score for p in labels if pivot_floors[0] < p <= N)
        if r > N and len(labels) == 2:
            assert not faces and not score
            row_counts['singleton_semiprime'] += 1
        if len(labels) % 2 == 0:
            assert not any(face[-1] for face in faces)
            row_counts['even_depth'] += 1
        row_counts['all'] += 1
        row_counts['proper'] += labels[-1] <= N
        row_counts['exact_packets'] += len(faces)
        row_counts['nonzero_packets'] += sum(face[-1] != 0 for face in faces)
        if q > late_edges[0] and any(face[-1] > 0 for face in faces):
            row_counts['late_quintet_debit'] += 1
        if N < r * r * r * r and any(face[-1] > 0 for face in faces):
            i = bisect_left(bank, r)
            floors = bank[i:i + 4]
            assert len(floors) == 4 and floors[0] == r and q * prod(floors) <= x
            row_counts['fourth_source_birth_checks'] += 1
        ranks = Counter((j, k) for _, _, j, k, _ in faces)
        for j, k in ranks:
            faces_by_bin[(j, k)] += ranks[j, k]
        qb, rb = bisect_left(source_edges, q), bisect_left(source_edges, r)
        marked = [p for p in labels if pivot_floors[0] < p <= N]
        if score:
            row_bin = (len(labels), qb, rb, x % 12, x % 4, 1 if score > 0 else -1)
            for p in marked:
                scores_by_bin[row_bin][p] += weight * score
        for (j, k), count in ranks.items():
            sign = rotor(j) - rotor(k)
            if sign:
                for p in marked:
                    packets_by_bin[(j, k, qb, rb)][p] += weight * count * sign
        for face in faces:
            tag = face[2], face[3], N < r * r * r * r, q > late_edges[0]
            if tag not in picked:
                picked[tag] = addressed_pair(W, N, labels, face)

    scales = [[0, 0] for _ in PIVOT_CUTS]
    selected = [[0, 0] for _ in PIVOT_CUTS]
    unselected = [[0, 0] for _ in PIVOT_CUTS]
    first_cap, second_cap = (SOURCE_EDGES.index(p) for p in (LATE_CUTS[0], Q(12, 25)))
    packed = []
    for tag, coeffs in sorted(scores_by_bin.items()):
        ticks = [0, 0]
        for p, value in coeffs.items():
            score_ticks(value, p, 1, ticks)
            for floor, bounds, retained, inside in zip(pivot_floors, scales, selected, unselected):
                if p > floor:
                    score_ticks(value, p, 1, bounds)
                    interior = tag[1] <= first_cap and tag[2] <= second_cap
                    if interior or tag[-1] < 0:
                        score_ticks(value, p, 1, retained)
                    if interior:
                        score_ticks(value, p, 1, inside)
        packed.append([*tag, *ticks])
    packets = []
    for tag, coeffs in sorted(packets_by_bin.items()):
        ticks = [0, 0]
        for p, value in coeffs.items():
            score_ticks(value, p, 1, ticks)
        packets.append([*tag, *ticks])
    return {'N': N, 'W': W, 'H': H, 'ruler': ruler, 'row_counts': dict(row_counts),
            'arms_by_depth': [[*pair, count] for pair, count in sorted(faces_by_bin.items())],
            'marked_source_floors': pivot_floors, 'least_source_band_ends': source_edges,
            'shadow_ticks_for_pivot_cuts': scales, 'normalized_denominator': H * prod(axes) * SCALE,
            'retained_ticks_for_pivot_cuts': selected, 'interior_ticks_for_pivot_cuts': unselected,
            'shadow_bins': packed, 'signed_packet_bins': packets,
            'placed_examples': [picked[tag] for tag in sorted(picked)]}


def controls():
    recipes = (
        ('triprime', (550, 580, 870), (1, 0), -2),
        ('quintet', (230, 300, 420, 460, 590), (2, 1), 2),
        ('even_quartet', (230, 360, 420, 990), (1, 1), 0),
        ('septet', (180, 254, 261, 265, 275, 320, 445), (3, 2), -2),
        ('large_factor_semiprime', (400, 1600), None, 0),
    )
    result = []
    for name, sizes, ranks, sign in recipes:
        witnesses = [proth_near(1 << b) for b in sizes]
        labels = tuple(p for p, _ in witnesses)
        x = prod(labels)
        N = isqrt(x)
        assert len(set(labels)) == len(labels)
        assert all(replay_head(N) < p and pulse(p, x) and not pulse(p * p, x) for p in labels)
        for p, (lead, step, base) in witnesses:
            assert lead % 2 and lead < (1 << step) and p == lead * (1 << step) + 1
            assert modular_power(base, (p - 1) // 2, p) == p - 1
        faces = tuple(paired_faces(N, labels))
        old = original_shadow(N, labels, cutoff(N, XI))
        new = sum(f[-1] for f in faces)
        assert all(old[p] == new for p in labels if p <= N)
        if ranks is None:
            assert not faces and labels[-1] > N and not new
            sample = {'N': N, 'x': x, 'labels': labels}
        else:
            face = next(f for f in faces if f[2:4] == ranks and f[-1] == sign)
            sample = addressed_pair(30030, N, labels, face)
        result.append({'case': name, 'proofs': witnesses, 'sample': sample, 'paired_score': new})
    return result


def main():
    bank = source_bank(SHELLS[-1])
    shells = [shell_replay(n, bank) for n in SHELLS]
    examples = controls()
    late_bounds = [late_quintet_bound(start, 120) for start in LATE_CUTS]
    second_bounds = [high_second_source_bound(start, 30) for start in SECOND_CUTS]
    assert late_bounds[0]['upper_shadow_ticks'] < 105_000_000_000
    old = json.loads((HERE / 'high_pivot_short_reciprocal_receipt.json').read_text())['shells']
    for current, previous in zip(shells, old, strict=True):
        assert current['N'] == previous['N'] and current['normalized_denominator'] == previous['denominator']
        old_lo, old_hi = previous['interval_numerators']['full']
        lo, hi = current['shadow_ticks_for_pivot_cuts'][0]
        assert old_lo <= lo <= hi <= old_hi
    receipt = {'all_checks_ok': True, 'scale': SCALE, 'pivot_exponents': [str(p) for p in PIVOT_CUTS],
               'source_exponents': [str(p) for p in SOURCE_EDGES], 'late_quintet_bounds': late_bounds,
               'high_second_source_bounds': second_bounds,
               'native_operator_receipts': {
                   'placed_composite_rows': sum(s['row_counts']['all'] for s in shells),
                   'two_arm_packets': sum(s['row_counts']['exact_packets'] for s in shells),
                   'full_valuation_controls': len(examples),
                   'preceding_slot_ablation_differences':
                       2 * (len(examples) - 1 + sum(len(s['placed_examples']) for s in shells)),
               },
               'shells': shells, 'growing_head_controls': examples}
    (HERE / 'reciprocal_least_pair_balance_receipt.json').write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'native_operator_receipts': receipt['native_operator_receipts'],
                      'late_quintet_bounds': late_bounds, 'high_second_source_bounds': second_bounds},
                     sort_keys=True))


if __name__ == '__main__':
    main()
