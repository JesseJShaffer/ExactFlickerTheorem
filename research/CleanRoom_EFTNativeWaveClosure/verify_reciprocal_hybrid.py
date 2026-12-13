#!/usr/bin/env python3
"""Price marked-pivot splits with the two reciprocal signs on one address."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_guarded_mask_carry import GUARDED_INTERCEPT, GUARDED_PIVOT_SLOPE, guarded_low_charge
from verify_high_pivot_short_reciprocal import unsigned_primitive
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import (
    DENSITY_SCALE, MESH, THETA, buchstab_mass_enclosure, dickman_enclosure, modular_power, tick,
)
from verify_reciprocal_depth_balance import singleton_debit
from verify_reciprocal_depth_moment import RESERVE, SCALE, SHELLS, XI, lifted_address, upper_ticks
from verify_reciprocal_least_pair_balance import late_quintet_bound, paired_faces, rotor
from verify_reciprocal_phase_pair_carry import pair_level_range
from verify_reciprocal_short_axis_tail import carry_price, directed_debit, tail_density_upper
from verify_reciprocal_signed_credit import (
    bourgain_axis, improved_levels, positive_credits, short_main_upgrade, sieve_means,
)
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_quintet_physical_debit import log_ratio_bounds
from verify_stationary_shift_frontier import address_weight, constant_budget, convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
POSITIVE_CEILING = Q(13, 100)
SINGLETON_CEILING = Q(3, 20)
HEAD_LOW, HEAD_HIGH = XI, Q(1, 10)
LOW_SWITCHES = tuple(map(Q, ('2/25', '9/100', '1/10', '11/100', '3/25', '7/50', '3/20')))
SECOND_CUTS = tuple(map(Q, ('17/50', '2/5', '11/25', '23/50', '47/100', '12/25')))
ROW_FIRST_CUT = Q(19, 50)
HEAD_EDGES = tuple(sorted(set(LOW_SWITCHES + SECOND_CUTS +
                              tuple(map(Q, ('1/4', '1/3', '7/20', '19/50', '1/2', '3/5', '3/4'))))))


@lru_cache(maxsize=1)
def density_banks():
    return dickman_enclosure(20 * MESH), buchstab_mass_enclosure(20 * MESH)


@lru_cache(maxsize=65536)
def half_gap(depth):
    rho = density_banks()[0][1]
    return Q(rho[max(0, tick(depth - 1, False))], DENSITY_SCALE) / depth


def upper_center_and_gap(b0, b1, attached, head):
    """Upper center and half-gap on an interval using the same placed mask."""
    direct = improved_levels(b0, b1)[0] - attached - RESERVE
    prefix_cap = max(Q(499, 500) + (1 - head) / 4,
                     Q(9, 4) * (1 - head) - Q(877, 1000))
    prefix = prefix_cap - attached - b1 - RESERVE
    common = max(direct, 1 - b1 - RESERVE, prefix if prefix > head else Q(0))
    assert common > 0
    depth = common / head
    gap, center = half_gap(depth), max(1, 1 / depth)
    guarded = GUARDED_INTERCEPT - GUARDED_PIVOT_SLOPE * attached - b1 - RESERVE
    if guarded > max(common, head):
        lower = sieve_means(depth, Q(1))[0]
        upper = sieve_means(guarded / head, Q(1))[3]
        gap = min(gap, max(0, (upper - lower) / 2))
    return center, gap


def low_head_bound(pivot_floor, source_ceiling, steps):
    """Directed form of the signed head, with the new pivot threshold."""
    smooth, correction, least = 0, 0, 0
    for left, right in ((THETA, min(pivot_floor, source_ceiling)), (pivot_floor, source_ceiling)):
        if not left < right:
            continue
        width = (right - left) / steps
        for i in range(steps):
            g0, g1 = left + i * width, left + (i + 1) * width
            for j in range(steps):
                b0 = 1 - g1 * (1 - Q(j, steps))
                b1 = 1 - g0 * (1 - Q(j + 1, steps))
                weight = width / (steps * g0 * g0)
                _, spread = upper_center_and_gap(b0, b1, g1, g1)
                smooth += upper_ticks(weight * (1 - g0 * Q(j, steps)) * Q(57, 100) * spread)
                if left < pivot_floor:
                    extra_width = (pivot_floor - g0) / steps
                    for k in range(steps):
                        a1 = g1 + (pivot_floor - g1) * Q(k + 1, steps)
                        center, spread = upper_center_and_gap(b0, b1, g1 + a1, g1)
                        debit = Q(57, 100) * spread + center * half_gap(b0 / g1)
                        correction += upper_ticks(weight * extra_width * debit)
                else:
                    extra_width = (g1 - pivot_floor) / steps
                    for k in range(steps):
                        a1 = pivot_floor + (g1 - pivot_floor) * Q(k + 1, steps)
                        _, spread = upper_center_and_gap(b0, b1, g1 + a1, g1)
                        least += upper_ticks(weight * extra_width * Q(57, 100) * spread)
    return {'smooth_ticks': smooth, 'unmarked_label_ticks': correction, 'least_pivot_ticks': least,
            'upper_ticks': smooth + correction + least}


@lru_cache(maxsize=None)
def available_short_main(pivot_floor, steps):
    (rho_lo, rho_hi), mass = density_banks()
    depth = Q(11, 2)
    t = (1 - pivot_floor) / THETA
    last = tick(t, False)
    w_lower = Q(mass[0][tick(depth, False)], DENSITY_SCALE) / depth
    center = w_lower * Q(sum(rho_lo[1:last + 1]), MESH * DENSITY_SCALE)
    gap = Q(rho_hi[tick(depth - 1, False)], DENSITY_SCALE) / depth * unsigned_primitive(t)
    lower = int(center * SCALE) - upper_ticks(gap)
    upgrade = short_main_upgrade(steps, pivot_floor)['lower_ticks']
    joint_debit, _, _ = guarded_low_charge(2 * steps, pivot_floor, rho_hi, mass)
    return lower, upgrade, joint_debit


@lru_cache(maxsize=1)
def small_least_source_upper():
    head = constant_budget()
    key = THETA * 1000
    assert head['scale'] == SCALE and key.denominator == 1
    return 2 * head['ticks'][str(key.numerator)]


def bounds_for(pivot_floor, source_ceiling, steps):
    lower, upgrade, joint_debit = available_short_main(pivot_floor, 2 * steps)
    head = low_head_bound(pivot_floor, source_ceiling, steps)
    tail = directed_debit(5, steps, source_start=source_ceiling,
                          levels=improved_levels, pivot_floor=pivot_floor)['upper_ticks']
    credit = positive_credits(source_ceiling, POSITIVE_CEILING, steps, pivot_floor)['lower_ticks']
    singleton = singleton_debit(SINGLETON_CEILING, pivot_floor=pivot_floor)
    small = small_least_source_upper()
    allowance = lower + upgrade - joint_debit - small - head['upper_ticks'] - tail + credit
    result = {'middle_pivot': str(pivot_floor), 'signed_head': str(source_ceiling), 'steps': steps,
            'short_main_lower_ticks': lower, 'short_main_upgrade_ticks': upgrade,
            'joint_low_pivot_upper_ticks': joint_debit, 'small_least_source_upper_ticks': small,
            'head': head, 'odd_tail_upper_ticks': tail, 'retained_even_credit_ticks': credit,
            'singleton_upper_ticks': singleton, 'allowance_before_small_singletons': allowance,
            'retained_loss_allowance_ticks': allowance - singleton}
    for f in (carry_price, tail_density_upper, improved_levels, pair_level_range, bourgain_axis, sieve_means):
        f.cache_clear()
    return result


def second_source_bound(start, steps):
    """Price quintet packets on the best available physical first axis."""
    a_end = min(ROW_FIRST_CUT, 2 - 4 * start)
    da = (a_end - THETA) / steps
    total = 0
    choices = Counter()
    for i in range(steps):
        a0, a1 = THETA + i * da, THETA + (i + 1) * da
        floor_lo, floor_hi = max(start, a0), max(start, a1)
        width = (2 - a0) / 4 - floor_lo
        width_end = max(0, (2 - a1) / 4 - floor_hi)
        for j in range(steps):
            g0 = min(floor_lo + width * Q(j, steps), floor_hi + width_end * Q(j, steps))
            g1 = max(floor_lo + width * Q(j + 1, steps), floor_hi + width_end * Q(j + 1, steps))
            room = improved_levels(a0 + g0, a1 + g1)[0] - RESERVE
            assert 0 < room < 3 * g0
            best = [(24 / room, 'qr')]
            late_top = (2 - a0 - g0) / 3
            if late_top > g0:
                ds = (late_top - g0) / steps
                debit = Q(0)
                for k in range(steps):
                    s0, s1 = g0 + k * ds, g0 + (k + 1) * ds
                    m1 = min(g1 + s1, 1 - a0 / 2)
                    if m1 < g0 + s0:
                        continue
                    budget = max(Q(499, 500) - a1 - 3 * m1 / 4, Q(31, 125) - 5 * a1 / 8)
                    budget -= RESERVE
                    assert 0 < budget < 3 * s0
                    debit += 24 * ds / (s0 * budget)
                best.append((debit, 'rs'))
            e0, e1 = max(g0, 1 - a1 - g1), min(1 - g0, 2 - a0 - 3 * g0)
            if e1 > e0:
                de = (e1 - e0) / steps
                debit = Q(0)
                for k in range(steps):
                    t0, t1 = e0 + k * de, e0 + (k + 1) * de
                    m0, m1 = max(1 - a1, g0 + t0), min(1, g1 + t1)
                    if m1 < m0:
                        continue
                    budget = improved_levels(m0, m1)[0] - a1 - RESERVE
                    if budget <= 0:
                        break
                    assert budget < 3 * g0
                    coefficient = 4 - 2 * a0 if a1 <= XI else 4
                    debit += coefficient * 2 * de / (t0 * budget)
                else:
                    best.append((debit, 're'))
            else:
                # The packet coordinate interval is empty over this whole q,r box.
                best.append((0, 'empty'))
            price, axis = min(best)
            choices[axis] += 1
            total += upper_ticks(da * width * price / (steps * a0 * g0))
    return {'start': str(start), 'steps': steps, 'axes': dict(choices), 'upper_ticks': total}


def least_source_bound(start, steps):
    """Carry the smaller balanced two-prime arm and the attached least source."""
    stop = Q(39, 100)
    width = (stop - start) / steps
    debit = 0
    for i in range(steps):
        a0, a1 = start + i * width, start + (i + 1) * width
        t0, t1 = max(2 * a0, 1 - a1), 1 - a0 / 2
        step = (t1 - t0) / steps
        assert step > 0
        for j in range(steps):
            lo, hi = t0 + j * step, t0 + (j + 1) * step
            room = improved_levels(lo, hi)[0] - a1 - RESERVE
            assert 0 < room < 3 * a0
            pair_density = log_ratio_bounds(hi - a0, a0)[1] / lo
            debit += upper_ticks(8 * width * step * pair_density / (a0 * room))
    tail = late_quintet_bound(stop, 160)['upper_shadow_ticks']
    return {'start': str(start), 'steps': steps, 'middle_ticks': debit,
            'tail_ticks': tail, 'upper_ticks': debit + tail}


def triprime_reciprocal_model(steps):
    """Enclose the nominal proper-triprime mass on a full exponent band."""
    left, right = Q(1, 5), Q(2, 5)
    width = (right - left) / steps
    lo, hi = 0, 0
    for i in range(steps):
        a, b = left + i * width, left + (i + 1) * width
        lo += int(4 * width * SCALE * log_ratio_bounds(Q(1), 1 - a)[0] / (b * (2 - a)))
        hi += upper_ticks(4 * width * log_ratio_bounds(Q(1), 1 - b)[1] / (a * (2 - b)))
    target = Q(101, 1000)
    return {'least_source_exponents': [str(left), str(right)], 'steps': steps,
            'model_shadow_magnitude_ticks': [lo, hi],
            'sufficient_model_fraction_if_uniform': str(target * SCALE / lo)}


def crossing_group(sign, depth, source, pivot, signed_head, pos_end, singleton_end):
    if source <= signed_head:
        return 'head'
    if sign < 0 and depth >= 5:
        return 'odd_tail'
    if sign > 0 and depth in (2, 4, 6) and source <= pos_end:
        return 'even_credit'
    if depth == 1 and pivot <= singleton_end:
        return 'small_singleton'
    return 'retained'


def interval_for(counter):
    ticks = [0, 0]
    for p, value in counter.items():
        score_ticks(value, p, 1, ticks)
    return ticks


def replay_shell(N, bank, schedules):
    W, H, _, ruler, _ = anchor_for_shell(N)
    source_head = replay_head(N)
    base_floor, pos_end, singleton_end = (cutoff(N, p) for p in (XI, POSITIVE_CEILING, SINGLETON_CEILING))
    edges = tuple(cutoff(N, e) for e in HEAD_EDGES)
    plan = [(cutoff(N, p), cutoff(N, r)) for p, r in schedules]
    axes = shift_axes(N, H, ruler[0])
    prefix = [0]
    for amount in convolve_shifts(axes):
        prefix.append(prefix[-1] + amount)
    last = len(prefix) - 1
    counts = Counter()
    lane_tallies = defaultdict(Counter)
    high_marks = defaultdict(Counter)
    ledgers = [defaultdict(Counter) for _ in plan]
    phase_ablation = None
    for x, raw in proper_flicker_rows(N, bank).items():
        source_profile = profile_from_flicker(x, raw)
        if source_profile[0][0] <= source_head or any(e != 1 for _, e in source_profile):
            continue
        labels = tuple(p for p, _ in source_profile)
        active = tuple(p for p in labels if base_floor < p <= N)
        if len(labels) < 2 or not active:
            continue
        slot = x - N * N
        w = prefix[min(last, slot)] - prefix[min(last, max(0, slot - H))]
        if not w:
            continue
        q, r, *_ = labels
        first_band, second_band = bisect_left(edges, q), bisect_left(edges, r)
        faces = tuple(paired_faces(N, labels))
        F = sum(packet[-1] for packet in faces)
        if F:
            for _, _, j, k, sign in faces:
                if sign and (j, k) in ((1, 0), (1, 2), (2, 1)):
                    lane = (j, k, first_band, second_band, x % 12, x % 4)
                    for p in active:
                        lane_tallies[lane][p] += sign * w
        counts['addressed_rows'] += 1
        A, C, reflected = (Counter() for _ in range(3))
        direct_shadow = 0
        for m, rank in divisor_rotor_labels(labels):
            if m <= N:
                direct_shadow += rotor(rank)
            if not base_floor < m <= N:
                continue
            depth = len(labels) - rank
            sign = rotor(depth)
            assert pulse(m, x)
            for p in active:
                if not pulse(p, m):
                    continue
                A[p] -= rotor(rank)
                C[p] += sign
                source = r if p == q else q
                if m == p and m * m > N:
                    high_marks['A'][p] += w
                    high_marks['C'][p] += w * sign
                    assert 1 + sign >= 0
                if pulse(source, m) or m * source <= N:
                    continue
                assert pulse(m * source, x)
                if phase_ablation is None and slot > m:
                    addresses = (x - m, x)
                    reads = [lifted_address(W, m, source, 2, y) for y in addresses]
                    positions = [y - N * N for y in addresses]
                    weights = [prefix[min(last, pos)] - prefix[min(last, max(0, pos - H))]
                               for pos in positions]
                    assert weights == [address_weight(y, N * N, H, axes) for y in addresses]
                    on = [int(rec['lifted_face'][1] == 0) for rec in reads]
                    off = [int(rec['m_quotient_remainder'][1] == 0) for rec in reads]
                    assert on == [pulse(m * source, y) for y in addresses] == [0, 1]
                    assert off == [1, 1] and weights[0] > 0
                    phase_ablation = {'mark': p, 'axis': m, 'attached_source': source,
                                      'reads': reads, 'weights': weights, 'on': on, 'off': off}
                reflected[p] += sign
                counts['crossings'] += 1
                for (pivot_gate, source_gate), sums in zip(plan, ledgers, strict=True):
                    if p <= pivot_gate:
                        if depth == 1:
                            sums['singleton_moved'][p] += w
                        continue
                    group = crossing_group(sign, depth, source, p, source_gate, pos_end, singleton_end)
                    sums[group][p] += sign * w
                    if group == 'retained':
                        sums[f'retained_depth_{depth}'][p] += sign * w
        assert F == direct_shadow
        for p in active:
            assert C[p] == reflected[p] and A[p] + C[p] == -F
            for (pivot_gate, _), sums in zip(plan, ledgers, strict=True):
                if p <= pivot_gate:
                    sums['joint_moved'][p] += w * F
                    sums['short_moved'][p] += w * A[p]
                    sums['reciprocal_moved'][p] += w * C[p]
                else:
                    sums['short_kept'][p] += w * A[p]
                    sums['reciprocal_kept'][p] += w * C[p]
    assert phase_ablation is not None
    results = []
    for (p, r), sums in zip(schedules, ledgers, strict=True):
        for marker in set(sums['joint_moved']) | set(sums['short_moved']) | set(sums['reciprocal_moved']):
            assert sums['joint_moved'][marker] == -sums['short_moved'][marker] - sums['reciprocal_moved'][marker]
        assert all(sum(sums[g][marker] for g in ('head', 'odd_tail', 'even_credit', 'small_singleton',
                                                'retained')) == value
                   for marker, value in sums['reciprocal_kept'].items())
        results.append({'pivot': str(p), 'source_head': str(r),
                        'ticks': {name: interval_for(counter) for name, counter in sorted(sums.items())}})
    return {'N': N, 'W': W, 'H': H, 'ruler': ruler, 'counts': dict(counts),
            'denominator': H * prod(axes) * SCALE, 'schemes': results,
            'high_prime_unit_marks': {name: interval_for(counter) for name, counter in sorted(high_marks.items())},
            'phase_ablation': phase_ablation,
            'source_band_edges': edges,
            'rank_lane_ticks': [[*lane, *interval_for(values)] for lane, values in sorted(lane_tallies.items())]}


def addressed_controls():
    designs = (
        ('moved_singleton', (120, 1880)),
        ('moved_proper_triprime', (110, 930, 960)),
        ('retained_ordinary_even', (90, 110, 230, 630, 940)),
        ('retained_high_second_quintet', (120, 350, 485, 505, 540)),
    )
    controls = []
    for name, sizes in designs:
        certificates = [proth_near(1 << b) for b in sizes]
        labels = tuple(p for p, _ in certificates)
        x = prod(labels)
        N = isqrt(x)
        q, r, *_ = labels
        switch = cutoff(N, Q(7, 50))
        assert replay_head(N) < q and cutoff(N, XI) < q <= switch
        for p, (lead, step, base) in certificates:
            assert lead % 2 and lead < (1 << step) and p == lead * (1 << step) + 1
            assert modular_power(base, (p - 1) // 2, p) == p - 1
            assert pulse(p, x) and not pulse(p * p, x)
        arms = tuple(paired_faces(N, labels))
        F = sum(p[-1] for p in arms)
        for p in labels:
            if p > N:
                continue
            balance = sum(-rotor(k) + rotor(len(labels) - k)
                          for d, k in divisor_rotor_labels(labels) if d <= N and pulse(p, d))
            assert balance == -F
        if name == 'moved_singleton':
            assert labels[-1] > N and not arms and F == 0
            m, attach = q, r
        elif name == 'moved_proper_triprime':
            assert F == -2 and labels[-1] <= N
            m, attach = labels[-1], q
        elif name == 'retained_ordinary_even':
            m, attach = prod(labels[1:4]), q
            assert m <= N < m * q and labels[1] <= switch < labels[2] and pulse(m * q, x)
        else:
            s, u, v = labels[2:]
            m, attach = r * s, q
            assert m <= N and q * m * m <= x and x // (q * m) == u * v
            assert N < r * r * r and F > 0
        W = 30030
        reads = [lifted_address(W, m, attach, 2, y) for y in (x - 1, x)]
        assert reads[1]['lifted_face'] == [x // (m * attach), 0]
        assert reads[0]['lifted_face'][1] != reads[0]['m_quotient_remainder'][1]
        controls.append({'case': name, 'N': N, 'W': W, 'x': x, 'labels': labels, 'axis': m,
                         'attached_source': attach, 'joint_shadow': F, 'ruler': factorial_ruler(N),
                         'source_witnesses': certificates, 'reads': reads})
    return controls


def main():
    coarse = [bounds_for(p, h, 18) for p in LOW_SWITCHES for h in (HEAD_LOW, HEAD_HIGH)]
    schemes = [(XI, HEAD_LOW), (XI, HEAD_HIGH), (Q(3, 25), HEAD_LOW),
               (Q(7, 50), HEAD_LOW), (Q(3, 20), HEAD_LOW), (Q(7, 50), HEAD_HIGH)]
    directed = [bounds_for(p, h, 60) for p, h in schemes]
    best = max(directed, key=lambda result: result['retained_loss_allowance_ticks'])
    second = [second_source_bound(start, 28) for start in SECOND_CUTS]
    first = [least_source_bound(start, 160) for start in (Q(7, 20), Q(9, 25), ROW_FIRST_CUT)]
    bank = source_bank(SHELLS[-1])
    shells = [replay_shell(N, bank, schemes) for N in SHELLS]
    controls = addressed_controls()
    out = {'all_checks_ok': True, 'scale': SCALE, 'native_operator_receipts': {
               'addressed_rows': sum(s['counts']['addressed_rows'] for s in shells),
               'reciprocal_crossings': sum(s['counts']['crossings'] for s in shells),
               'growing_head_controls': len(controls),
               'preceding_slot_lift_differences': len(controls),
               'same_shell_ablation_false_hits': len(shells),
           }, 'coarse_schedules': coarse, 'analytic_schedules': directed, 'best': best,
           'positive_second_source_bounds': second, 'positive_least_source_bounds': first,
           'triprime_model': triprime_reciprocal_model(1024), 'ranks': ['1,0', '1,2', '2,1'],
           'source_exponents': [str(a) for a in HEAD_EDGES], 'shells': shells, 'controls': controls}
    (HERE / 'reciprocal_hybrid_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'best': best, 'checks': out['native_operator_receipts']}, sort_keys=True))


if __name__ == '__main__':
    main()
