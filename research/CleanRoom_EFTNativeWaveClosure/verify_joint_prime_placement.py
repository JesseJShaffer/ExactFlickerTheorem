#!/usr/bin/env python3
"""Replay the two signed quintet bands with their common four-source axis."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import DENSITY_SCALE, modular_power, tick
from verify_quintet_physical_debit import log_ratio_bounds
from verify_reciprocal_depth_moment import RESERVE, SCALE, SHELLS, XI, lifted_address, upper_ticks
from verify_reciprocal_hybrid import HEAD_EDGES, ROW_FIRST_CUT
from verify_reciprocal_least_pair_balance import paired_faces, rotor
from verify_reciprocal_short_axis_tail import rank_mass_bounds
from verify_reciprocal_signed_credit import improved_levels
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes
from verify_transferable_peel_capacity import THETA, cutoff


HERE = Path(__file__).resolve().parent
HIGH_SECONDS = tuple(map(Q, ('17/50', '2/5', '11/25', '23/50', '231/500', '12/25')))
MODULUS_EXPONENT = Q(13957, 10000)
NEGATIVE_PIVOT_TOP = Q(1, 5)
NEGATIVE_AXIS_TOP = Q(199, 200)
NEGATIVE_MODULUS_FLOOR = Q(501, 500)
TYPE_ONE_CUTS = (Q(9, 100), Q(7, 50), Q(1, 5))
VAUGHAN_CUTS = (Q(1, 25), Q(1, 20))
SHORT_AXIS_CAP = Q(297, 1000)
SOURCE_EDGES = (*HEAD_EDGES[:8], Q(1, 3), ROW_FIRST_CUT)


def outer_sign(N, q, r, a, b):
    return (int(q * a * b > N and a * b <= N) + int(q * r * b > N)
            + int(q * r * a > N) - int(r * a * b <= N))


def transposed_pair_bound(start, steps):
    end = min(ROW_FIRST_CUT, 2 - 4 * start)
    width = (end - THETA) / steps
    choices = Counter()
    smaller, both = 0, 0
    for i in range(steps):
        a0, a1 = THETA + i * width, THETA + (i + 1) * width
        head = max(start, a0)
        t0, t1 = max(2 * head, 1 - a1), 1 - a0 / 2
        dt = (t1 - t0) / steps
        if dt <= 0:
            continue
        weight = 8 - 4 * a0 if a1 <= XI else 8
        for j in range(steps):
            p0, p1 = t0 + j * dt, t0 + (j + 1) * dt
            c0, c1 = max(p0, 2 - a1 - p1), min(1, 2 - a0 - p0)
            if c1 < c0:
                continue
            options = []
            for name, lo, hi in (('smaller', p0, p1), ('larger', c0, c1)):
                room = improved_levels(lo, hi)[0] - a1 - RESERVE
                if room > 0:
                    assert room < 3 * head
                    density = log_ratio_bounds(hi - head, head)[1] / lo
                    options.append((density / room, name))
            assert options and options[0][1] == 'smaller'
            price, axis = min(options)
            measure = weight * width * dt / a0
            smaller += upper_ticks(measure * options[0][0])
            both += upper_ticks(measure * price)
            choices[axis] += 1
    return {'cut': str(start), 'steps': steps, 'smaller_ticks': smaller,
            'either_ticks': both, 'boxes_by_axis': dict(choices)}


def type_one_main(steps):
    lower, upper = rank_mass_bounds()
    da = (NEGATIVE_PIVOT_TOP - XI) / steps
    low_ticks = high_ticks = 0
    for i in range(steps):
        a, b = XI + i * da, XI + (i + 1) * da
        for outward in (False, True):
            low = max(3 * a, NEGATIVE_MODULUS_FLOOR - b) if outward else max(3 * b, NEGATIVE_MODULUS_FLOOR - a)
            dt = (NEGATIVE_AXIS_TOP - low) / steps
            for j in range(steps):
                t, u = low + j * dt, low + (j + 1) * dt
                if outward:
                    high_ticks += upper_ticks(da * dt * upper[3][tick(u / a, True)] / (a * t * DENSITY_SCALE))
                else:
                    low_ticks += int(SCALE * da * dt * lower[3][tick(t / b, False)] / (b * u * DENSITY_SCALE))
    target = 101 * SCALE // 4000
    assert low_ticks > target
    return {'steps': steps, 'lower_ticks': low_ticks, 'upper_ticks': high_ticks,
            'sufficient_prime_side_ticks': target, 'allowed_tail_loss_ticks': low_ticks - target}


def prime_side_reads(u, factors, cuts):
    """Calculate the short-divisor terms and their complementary signed tail."""
    labels = tuple(p for p, _ in factors)
    rad = prod(labels)
    assert rad * (u // rad) == u
    channel = [(Counter(), Counter()) for _ in cuts]
    for divisor, rank in divisor_rotor_labels(labels):
        sign = rotor(rank)
        for cut, (short, tail) in zip(cuts, channel, strict=True):
            if divisor <= cut:
                for p, depth in factors:
                    short[p] += sign * (depth - pulse(p, divisor))
            if rad // divisor > cut:
                for p, depth in factors:
                    tail[p] += rotor(len(labels)) * sign * (depth - 1 + pulse(p, divisor))
    exact = Counter({labels[0]: 1}) if len(labels) == 1 else Counter()
    for short, tail in channel:
        assert all(short[p] + tail[p] == exact[p] for p in labels)
    return exact, channel


def vaughan_reads(u, factors, first_cut, second_cut, product_cut):
    exact, ((initial, _),) = prime_side_reads(u, factors, (first_cut,))
    second, placed, retained = Counter(), Counter(), Counter()
    for a, rank in divisor_rotor_labels(tuple(p for p, _ in factors)):
        for p, depth in factors:
            power = p
            for _ in range(depth - pulse(p, a)):
                if a <= first_cut and power <= second_cut:
                    second[p] += rotor(rank)
                elif first_cut < a and second_cut < power:
                    if a * power <= product_cut:
                        placed[p] += rotor(rank)
                    else:
                        retained[p] += rotor(rank)
                power *= p
    assert u > second_cut
    assert all(initial[p] - second[p] + placed[p] + retained[p] == exact[p] for p, _ in factors)
    return {'first': initial, 'second': second,
            'placed_bilinear': placed, 'retained_bilinear': retained}


def interval(counter):
    bounds = [0, 0]
    for p, w in counter.items():
        score_ticks(w, p, 1, bounds)
    return bounds


def add_logs(out, labels, start, w):
    for p in labels:
        if p > start:
            out[p] += w


def replay(N, bank):
    W, H, _, ruler, _ = anchor_for_shell(N)
    L = N * N
    axes = shift_axes(N, H, ruler[0])
    cumulative = [0]
    for n in convolve_shifts(axes):
        cumulative.append(cumulative[-1] + n)
    end = len(cumulative) - 1
    Z = replay_head(N)
    xigate, atop, btop, kfloor, qcap, modtop = (
        cutoff(N, power) for power in (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP,
                                       NEGATIVE_MODULUS_FLOOR, ROW_FIRST_CUT, MODULUS_EXPONENT))
    seconds = tuple(cutoff(N, b) for b in HIGH_SECONDS)
    qedges = tuple(cutoff(N, b) for b in SOURCE_EDGES)
    cuts = tuple(cutoff(N, c) for c in TYPE_ONE_CUTS)
    vaughan_cuts = (tuple(cutoff(N, b) for b in VAUGHAN_CUTS), (2, 3))
    room = cutoff(N, SHORT_AXIS_CAP)
    counts = Counter()
    signs_by_lane = defaultdict(Counter)
    positives = [defaultdict(Counter) for _ in seconds]
    type_one = [defaultdict(Counter) for _ in cuts]
    adaptive_one = defaultdict(Counter)
    type_two = [defaultdict(Counter) for _ in vaughan_cuts]
    hold = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        offset = x - L
        w = cumulative[min(end, offset)] - cumulative[min(end, max(0, offset - H))]
        if not w:
            continue
        factors = profile_from_flicker(x, raw)
        labels = tuple(p for p, _ in factors)
        if factors[0][0] > Z and labels[-1] <= N and all(e == 1 for _, e in factors):
            if len(labels) == 5:
                q, r, a, b, p = labels
                coeff = outer_sign(N, q, r, a, b)
                rank_pairs = Counter((j, k) for _, _, j, k, sign in paired_faces(N, labels) if sign)
                assert coeff == rank_pairs[2, 1] - rank_pairs[1, 2]
                assert not rank_pairs[2, 1] or not rank_pairs[1, 2]
                counts['proper_quintet_rows'] += 1
                if coeff:
                    lane = (bisect_left(qedges, q), bisect_left(qedges, r), x % 12, x % 4)
                    add_logs(signs_by_lane[(1, 2) if coeff < 0 else (2, 1), lane], labels, xigate, 2 * coeff * w)
                if coeff > 0 and q <= qcap:
                    K = q * r * a * b
                    assert p * r <= N and K > N * r
                    for gate, sums in zip(seconds, positives, strict=True):
                        if gate < r:
                            add_logs(sums['exact_pairs'], labels, xigate, 2 * coeff * w)
                            if K <= modtop:
                                add_logs(sums['under_full_modulus_ceiling'], labels, xigate, 2 * coeff * w)
                if coeff < 0:
                    assert r * r * r < N + 1 and N < q * p and r * a * b <= N
            if len(labels) == 4 and labels[0] <= qcap:
                q, r, a, p = labels
                if r * a < p <= N < q * r * a:
                    assert sum(f[-1] for f in paired_faces(N, labels)) == 0
                    counts['projected_prime_arm_rows'] += 1
                    for gate, sums in zip(seconds, positives, strict=True):
                        if gate < r:
                            add_logs(sums['prime_arm_leak'], labels, xigate, 2 * w)
        proper = tuple(p for p in labels if p <= N)
        if len(proper) < 4 or not any(xigate < p <= atop for p in proper[:len(proper)-3]):
            continue
        for quad in combinations(proper, 4):
            q, r, a, b = quad
            if not xigate < q <= atop:
                continue
            B = r * a * b
            K = q * B
            if B > btop or K <= kfloor:
                continue
            u, rem = divmod(x, K)
            assert rem == 0 and N < q * u and b < u <= N
            other = tuple((p, e - (p in quad)) for p, e in factors if e > (p in quad))
            assert prod(p for p, e in other for _ in range(e)) == u
            product_cut = room // q
            assert product_cut >= cuts[0]
            exact, reads = prime_side_reads(u, other, (*cuts, product_cut))
            if len(other) == 1 and other[0][1] == 1:
                assert tuple((*quad, u)) == labels and outer_sign(N, *quad) == -1
                counts['type_one_prime_rows'] += 1
            elif len(other) == 1:
                counts['type_one_power_rows'] += 1
            else:
                counts['type_one_composite_rows'] += 1
            counts['type_one_addresses'] += 1
            for (short, tail), sums in zip(reads, (*type_one, adaptive_one), strict=True):
                for name, values in (('exact', exact), ('type_one', short), ('reciprocal_tail', tail)):
                    for p, value in values.items():
                        sums[name][p] += w * value
            for (lower_a, lower_b), sums in zip(vaughan_cuts, type_two, strict=True):
                components = vaughan_reads(u, other, lower_a, lower_b, product_cut)
                for name, values in components.items():
                    for p, value in values.items():
                        sums[name][p] += w * value
            kind = 'prime' if len(other) == 1 and other[0][1] == 1 else 'nonprime'
            if kind not in hold and offset > B:
                placed = [lifted_address(W, B, q, 2, y) for y in (x - B, x)]
                assert [rec['lifted_face'][1] == 0 for rec in placed] == [False, True]
                assert [rec['m_quotient_remainder'][1] == 0 for rec in placed] == [True, True]
                assert w == address_weight(x, L, H, axes)
                hold[kind] = {'sources': quad, 'remaining': other, 'read': placed}
    for sums in type_one:
        assert all(sums['type_one'][p] + sums['reciprocal_tail'][p] == sums['exact'][p]
                   for p in (sums['type_one'].keys() | sums['reciprocal_tail'].keys() | sums['exact'].keys()))
    return {'N': N, 'H': H, 'W': W, 'factorial_ruler': ruler, 'denominator': H * prod(axes) * SCALE,
            'counts': dict(counts), 'physical_reads': hold, 'type_one_cutoffs': cuts,
            'type_one': [{k: interval(v) for k, v in score.items()} for score in type_one],
            'adaptive_type_one': {k: interval(v) for k, v in adaptive_one.items()},
            'short_axis_cap': room,
            'vaughan_cutoffs': vaughan_cuts,
            'vaughan': [{k: interval(v) for k, v in score.items()} for score in type_two],
            'positive_carriers': [{k: interval(v) for k, v in score.items()} for score in positives],
            'signed_qr_mod12_chiral': [[list(k[0]), list(k[1]), interval(v)]
                                      for k, v in sorted(signs_by_lane.items())]}


def large_prime_side_examples():
    def control_cutoff(n, exponent):
        # A bit-length bracket avoids scanning the discarded leading bits.
        order = exponent.denominator
        target = integer_power(n, exponent.numerator)
        low, high = 0, 1 << ((target.bit_length() + order - 1) // order)
        while low + 1 < high:
            mid = (low + high) // 2
            if integer_power(mid, order) <= target:
                low = mid
            else:
                high = mid
        assert integer_power(low, order) <= target < integer_power(high, order)
        return low

    witnesses = {bits: proth_near(1 << bits) for bits in (30, 45, 75, 140, 260, 310, 360, 420,
                                                        425, 430, 465, 510, 810, 885, 930)}
    for p, (lead, shift, base) in witnesses.values():
        assert p == (lead << shift) + 1 and lead % 2 and 0 < lead < 1 << shift
        assert modular_power(base, (p - 1) // 2, p) == p - 1
    quad = tuple(witnesses[b][0] for b in (140, 260, 310, 360))
    q, r, a, b = quad
    B = r * a * b
    K = q * B
    cases = (((930, 1),), ((45, 1), (885, 1)), ((420, 1), (510, 1)), ((465, 2),),
             ((30, 1), (45, 1), (425, 1), (430, 1)), ((45, 1), (75, 1), (810, 1)))
    rows = []
    for case in cases:
        factors = tuple((witnesses[bits][0], depth) for bits, depth in case)
        u = prod(p for p, e in factors for _ in range(e))
        x, W = K * u, 30030
        N = isqrt(x)
        assert control_cutoff(N, XI) < q <= control_cutoff(N, NEGATIVE_PIVOT_TOP)
        assert B <= control_cutoff(N, NEGATIVE_AXIS_TOP) and K > control_cutoff(N, NEGATIVE_MODULUS_FLOOR)
        assert u <= N and N < q * u and outer_sign(N, *quad) == -1
        cuts = tuple(control_cutoff(N, cut) for cut in TYPE_ONE_CUTS)
        exact, channels = prime_side_reads(u, factors, cuts)
        vcuts = tuple(control_cutoff(N, b) for b in VAUGHAN_CUTS)
        room = control_cutoff(N, SHORT_AXIS_CAP)
        vaughan = vaughan_reads(u, factors, *vcuts, room // q)
        lift = [lifted_address(W, B, q, 2, y) for y in (x - B, x)]
        assert lift[0]['lifted_face'][1] != lift[0]['m_quotient_remainder'][1]
        assert lift[1]['lifted_face'] == [u, 0]
        row = {'N': N, 'W': W, 'factorial_ruler': factorial_ruler(N), 'quad': quad, 'remaining': factors,
               'cuts': cuts, 'axis': B, 'attach': q, 'placed': lift, 'lambda': exact,
               'channels': channels, 'vaughan_cuts': vcuts, 'vaughan': vaughan,
               'short_axis_cap': room}
        if len(case) == 4:
            a0, a1 = factors[0][0], factors[1][0]
            assert a0 <= vcuts[0] < a1 <= vcuts[1] and any(vaughan['second'].values())
            full_pulse = [lifted_address(W, K, a0, a1, y) for y in (x - K, x)]
            assert full_pulse[1]['lifted_mask'] == [u // (a0 * a1), 0]
            assert full_pulse[0]['lifted_mask'][1] != 0
            row['both_small_factors'] = full_pulse
        if len(case) == 3:
            a0, a1 = (p for p, _ in factors[:2])
            assert vcuts[0] < a0 and vcuts[1] < a1 and q * a0 * a1 <= room
            assert any(vaughan['placed_bilinear'].values()) and any(vaughan['retained_bilinear'].values())
            row['short_bilinear_pulse'] = lifted_address(W, K, a0, a1, x)
            assert row['short_bilinear_pulse']['lifted_mask'] == [u // (a0 * a1), 0]
        rows.append(row)
    return {'witnesses': witnesses, 'examples': rows}


def main():
    bounds = [transposed_pair_bound(b, 112) for b in HIGH_SECONDS]
    main_term = type_one_main(128)
    bank = source_bank(SHELLS[-1])
    rows = [replay(N, bank) for N in SHELLS]
    controls = large_prime_side_examples()
    native = Counter()
    for row in rows:
        native.update(row['counts'])
        native['same_address_phase_ablations'] += len(row['physical_reads'])
    native['large_source_controls'] = len(controls['examples'])
    out = {'all_checks_ok': True, 'scale': SCALE, 'native_operator_receipts': native,
           'second_source_cuts': [str(b) for b in HIGH_SECONDS], 'upper_bounds': bounds,
           'source_band_exponents': [str(b) for b in SOURCE_EDGES],
           'type_one_exponents': [str(b) for b in TYPE_ONE_CUTS], 'type_one_main': main_term,
           'short_axis_exponent': str(SHORT_AXIS_CAP),
           'vaughan_exponents': [str(b) for b in VAUGHAN_CUTS],
           'shells': rows, 'controls': controls}
    (HERE / 'joint_prime_placement_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'type_one_main': main_term, 'checks': native}, sort_keys=True))


if __name__ == '__main__':
    main()

