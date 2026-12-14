#!/usr/bin/env python3
"""Directed Euler charges and exact sign reads on the crossed Flicker bank."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import comb, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, dickman_enclosure, integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import buchstab_mass_enclosure, modular_power, tick
from verify_reciprocal_depth_moment import (
    AXIS_CAP, RESERVE, SCALE, SHELLS, THETA, XI, below_power, lifted_address,
    next_width, upper_ticks,
)
from verify_reciprocal_source_crossing import build_control, face_integral, toggle_at_mark
from verify_reciprocal_stationary_carry import level_range, proth_near, short_level
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
PANELS = 200
SOURCE_PANELS = 100
TEST_RANKS = (5, 7, 9)
CUTOFFS = tuple(sorted({Q(i, 200) for i in range(1, 121)} | {Q(297, 1000), Q(347, 1000)}))
REPLAY_SCHEDULES = (
    ('depth_nine', Q(0), Q(0), Q(0)),
    ('adaptive', Q(39, 50), Q(7, 8), Q(0)),
    ('adaptive_singleton_clip', Q(39, 50), Q(7, 8), Q(1, 5)),
    ('wider_adaptive', Q(4, 5), Q(9, 10), Q(0)),
)


@lru_cache(maxsize=1)
def densities():
    return buchstab_mass_enclosure(12 * MESH), dickman_enclosure(12 * MESH)


@lru_cache(maxsize=None)
def upper_euler(level, bank):
    """Majorant mean in units of 1/log N at an admissible fixed level."""
    assert level > 0 and bank > 0
    s = level / bank
    if s <= 3:
        return 2 / level
    mass, rho = densities()
    return Q(mass[1][tick(s, True)] + rho[1][tick(s - 1, False)],
             DENSITY_SCALE) / level


@lru_cache(maxsize=None)
def full_level(axis):
    return axis + short_level(axis)


@lru_cache(maxsize=None)
def mask_room(left, right, limit, size, head, mask, fixed):
    """Compare exact carry placements after marking the cofactor product."""
    options = [(level_range(left, right)[0] - limit, 'short_divisor', 0),
               (1 - right - limit, 'complete_periods', 0),
               (Q(499, 500) - right - 3 * limit / 4, 'marked_product', 0)]
    for length in range(size + 1):
        least_attached = length * head
        most_attached = length * limit / size
        if fixed and length:
            most_attached = fixed + Q(length - 1, size - 1) * (limit - fixed) if size > 1 else fixed
        if right + most_attached > AXIS_CAP:
            break
        if length:
            options.append((full_level(left + least_attached) - right - limit,
                            'placed_source_prefix', length))
        if left + least_attached < Q(2, 3) or limit - least_attached > Q(297, 1000):
            continue
        options.append((AXIS_CAP - right - most_attached, 'whole_mask_prefix', length))
        crossing = full_level(AXIS_CAP - mask) - right - limit
        guard = (18 * AXIS_CAP - Q(877, 250) - 4 * limit - 9 * most_attached) / 13 - right
        guard_axis = 2 * AXIS_CAP - right - most_attached - guard
        if crossing > mask + RESERVE and AXIS_CAP - mask > Q(2, 3):
            options.append((crossing, 'mask_prefix_crossing', length))
        if guard > mask + RESERVE and guard_axis > Q(2, 3):
            options.append((guard, 'tested_mask_guard', length))
    level, branch, length = max(options)
    return level - RESERVE, branch, length


@lru_cache(maxsize=None)
def best_mask(left, right, limit, size, head, fixed, raised=None, cap=False):
    choices = []
    for bank in (THETA, head if raised is None else raised):
        level, branch, attached = mask_room(left, right, limit, size, head, bank, fixed)
        if level > 0:
            if cap:
                level = min(level, 3 * bank)
            choices.append((upper_euler(level, bank), level, bank, branch, attached))
    return min(choices) if choices else None


def face_bound(left, right, rank, head, fixed=Q(0), cap=False):
    """Bound one high-depth panel, with or without its forced least label."""
    height = 2 + RESERVE - left
    added = int(fixed > 0)
    available = rank - added
    best = None
    for size in range(max(1, added), rank + 1):
        variable = size - added
        mean = size * height / rank
        if added:
            mean = fixed + variable * (height - fixed) / available
        for limit in CUTOFFS:
            if limit <= max(mean, size * head):
                continue
            mask = best_mask(left, right, limit, size, head, fixed, cap=cap)
            if mask is None:
                continue
            integral = face_integral(head, limit - added * head, variable)
            cost = mask[0] * integral / (comb(available, variable) * (limit - mean))
            choice = (cost, limit, size, mask)
            if best is None or choice < best:
                best = choice
    assert best is not None, (left, right, rank, head, fixed)
    return best


def pack_face(choice):
    value, cutoff_exponent, size, (euler, level, bank, branch, attached) = choice
    return [upper_ticks(value), str(cutoff_exponent), size, str(level), str(bank), branch,
            attached, upper_ticks(euler)]


def two_source_area(r0, r1, s0, s1, height, rank):
    """Area of r <= s and r + (rank - 1) s <= height in one box."""
    knots = {r0, r1}
    for value in (s0, s1, height - (rank - 1) * s0, height - (rank - 1) * s1, height / rank):
        if r0 < value < r1:
            knots.add(value)
    ordered = sorted(knots)
    def width(r):
        return max(Q(0), min(s1, (height - r) / (rank - 1)) - max(s0, r))
    return sum((b - a) * (width(a) + width(b)) / 2 for a, b in zip(ordered, ordered[1:]))


def second_source_bound(a0, a1, rank, r0, r1):
    """Refine a fixed least-source bin by the next actual cofactor label."""
    height = 2 + RESERVE - a0
    top = (height - r0) / (rank - 1)
    out = []
    total = Q(0)
    for j in range(int(r0 * SOURCE_PANELS), int(top * SOURCE_PANELS) + 1):
        s0, s1 = max(r0, Q(j, SOURCE_PANELS)), min(top, Q(j + 1, SOURCE_PANELS))
        if s0 >= s1:
            continue
        area = two_source_area(r0, r1, s0, s1, height, rank)
        if area == 0:
            continue
        cost = best_mask(a0, a1, r1 + s1, 2, r0, r1, s0)
        if cost is None:
            return None, []
        best = (cost[0], r1 + s1, 2, cost)
        # The third selected label can be a face of the remaining bank.
        mean = r1 + s1 + (height - r1 - s1) / (rank - 2)
        for limit in CUTOFFS:
            if limit <= mean:
                continue
            mask = best_mask(a0, a1, limit, 3, r0, r1, s0)
            if mask is not None:
                integral = face_integral(s0, limit - r0 - s0, 1)
                value = mask[0] * integral / ((rank - 2) * (limit - mean))
                best = min(best, (value, limit, 3, mask))
        weighted = area * best[0] / (r0 * s0)
        total += weighted
        out.append([str(s0), str(s1), str(area), pack_face(best), upper_ticks(weighted)])
    assert out
    return total, out


def bound_panels(ranks=TEST_RANKS, inherited_head=XI, refine_second=False, cap=False):
    """Outward bounds after integrating over the placed least-source bins."""
    ledger = {}
    for rank in ranks:
        onset = 1 - Q(1, rank - 1)
        for j in range(int(PANELS * onset), PANELS):
            a0, a1 = max(onset, Q(j, PANELS)), Q(j + 1, PANELS)
            head = max(inherited_head, 1 - a1)
            top = (2 + RESERVE - a0) / rank
            if head >= top:
                continue
            bank = Q(57, 100) * (a1 + inherited_head - XI) / inherited_head
            unconditioned = face_bound(a0, a1, rank, head, cap=cap)
            bins = []
            conditioned = Q(0)
            for b in range(int(head * SOURCE_PANELS), int(top * SOURCE_PANELS) + 1):
                r0, r1 = max(head, Q(b, SOURCE_PANELS)), min(top, Q(b + 1, SOURCE_PANELS))
                if r0 >= r1:
                    continue
                choice = face_bound(a0, a1, rank, r0, r1, cap=cap)
                extra_density = Q(57, 100) if a0 - r1 >= 2 * r0 else 1
                conditioned_bank = (Q(57, 100) * a1 + extra_density * (r1 - XI)) / r0
                one_source = (r1 - r0) * choice[0] / r0
                selected_second = []
                if refine_second:
                    second, second_bins = second_source_bound(a0, a1, rank, r0, r1)
                    if second is not None and second < one_source:
                        one_source, selected_second = second, second_bins
                cost = conditioned_bank * one_source
                conditioned += cost
                bins.append([str(r0), str(r1), pack_face(choice), upper_ticks((a1 - a0) * cost),
                             selected_second])
            assert bins and Q(bins[0][0]) == head and Q(bins[-1][1]) == top
            cost = min(bank * unconditioned[0], conditioned)
            ledger[rank, j] = {
                'panel': [str(a0), str(a1)], 'upper_ticks': upper_ticks((a1 - a0) * cost),
                'unconditioned_ticks': upper_ticks((a1 - a0) * bank * unconditioned[0]),
                'conditioned_ticks': upper_ticks((a1 - a0) * conditioned),
                'unconditioned_support': pack_face(unconditioned), 'conditioned_support': bins,
            }
    return ledger


def local_rank_control():
    checks = 0
    for n in range(1, 301):
        for m in range(1, n + 1):
            if m * m > n:
                break
            r = n // m + 1
            assert m * r >= n + 1 and r >= m
            assert m * r * r * r >= (n + 1) * (n + 1)
            checks += 1
    return checks


def terminal_supply():
    """Lower the full proper terminal supply while keeping its parity open."""
    mass, rho = densities()
    full = proper = naive_even = 0
    panels = []
    for i in range(800, 997):
        a0, a1 = Q(i, 1000), Q(i + 1, 1000)
        head = max(XI, 1 - a0)
        room, ceiling = level_range(a0, a1)
        room -= RESERVE
        s = room / head
        low = Q(0)
        if s > 2:
            numerator = mass[0][tick(s, False)] - rho[1][tick(s - 1, False)]
            low = max(Q(0), Q(numerator, DENSITY_SCALE) / room)
        # A head that forces at most two cofactor sources needs three heads
        # above the cofactor height. Its depth cannot reach the lower regime.
        assert 3 * ceiling < 2 * (2 - a1)
        proper_low = max(Q(0), low - 2 / room)
        full += int(SCALE * (a1 - a0) * low)
        proper += int(SCALE * (a1 - a0) * proper_low)
        naive_even += int(2 < s)
        panels.append([str(a0), str(a1), str(head), str(room), str(s),
                       int(SCALE * (a1 - a0) * low),
                       int(SCALE * (a1 - a0) * proper_low)])
    assert 0 < proper < full and naive_even > 0
    return {'clear_lower_ticks': full, 'proper_lower_ticks': proper,
            'panels_with_positive_lower_level': naive_even,
            'panels_forced_depth_two_with_positive_lower_level': 0, 'panels': panels}


def positive_low_rank(N, x, labels):
    """Certificate for the complete reciprocal sign at proper ranks 3 and 4."""
    assert labels[-1] <= N
    short_pairs = {a * b for a, b in combinations(labels, 2)
                   if a * b <= N and pulse(a * b, x)}
    if len(labels) == 3:
        assert not short_pairs
        return 'triprime', x, 1
    a, b, c, d = labels
    assert len(short_pairs) == 3
    third = a * d if a * d <= N else b * c
    assert short_pairs == {a * b, a * c, third}
    ratio = prod(short_pairs)
    kind = 'quartet_star' if third == a * d else 'quartet_triangle'
    assert ratio > x and ratio == (x * a * a if kind == 'quartet_star' else (a * b * c) * (a * b * c))
    return kind, ratio, x


def shell_replay(N, bank, prior):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head, pivot_floor = replay_head(N), cutoff(N, XI)
    square = N * N
    shifts = convolve_shifts(shift_axes(N, H, ruler[0]))
    prefix = [0]
    for value in shifts:
        prefix.append(prefix[-1] + value)
    counts, phase = Counter(), Counter()
    totals = defaultdict(lambda: [0, 0])
    cuts = [(name, *(cutoff(N, exponent) for exponent in exponents))
            for name, *exponents in REPLAY_SCHEDULES]
    residual = {name: [0, 0] for name, *_ in cuts}
    other_residual = {name: [0, 0] for name, *_ in cuts}
    samples = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        profile = profile_from_flicker(x, raw)
        if profile[0][0] <= head or any(depth != 1 for _, depth in profile):
            continue
        labels = tuple(p for p, _ in profile)
        pivots = tuple(p for p in labels if pivot_floor < p <= N)
        if len(labels) < 2 or not pivots:
            continue
        i = x - square
        weight = prefix[min(len(shifts), i)] - prefix[max(0, min(len(shifts), i - H))]
        if not weight:
            continue
        direct, crossed = defaultdict(int), defaultdict(int)
        retained = defaultdict(int)
        low_rank = len(labels) in (3, 4) and labels[0] > pivot_floor and labels[-1] <= N
        if low_rank:
            kind, numerator, denominator = positive_low_rank(N, x, labels)
            counts[kind + '_rows'] += 1
        for m, depth in divisor_rotor_labels(labels):
            if m <= pivot_floor or m > N:
                continue
            u, rem = divmod(x, m)
            assert rem == 0 and u > N and pulse(m, x)
            rank = len(labels) - depth
            sign = 1 - 2 * (rank % 2)
            for q in pivots:
                if not pulse(q, m):
                    continue
                direct[q] += sign
                r = labels[1] if q == labels[0] else labels[0]
                partner, crossing = toggle_at_mark(N, x, m, r)
                if not crossing:
                    if m * m <= N and depth > 1:
                        assert pulse(partner, x) and partner <= N
                        counts['small_nonunit_cancelled'] += 1
                        if 'small_nonunit_cancelled' not in samples:
                            base = min(m, partner)
                            samples['small_nonunit_cancelled'] = {
                                'x': x, 'm': m, 'q': q, 'r': r, 'partner': partner, 'profile': profile,
                                'reads': [lifted_address(W, base, r, 2, y) for y in (x - 1, x)],
                            }
                    continue
                crossed[q] += sign
                counts['crossings'] += 1
                assert m * r == partner and pulse(partner, x) and x // partner <= N
                if rank >= 2:
                    assert integer_power(N + 1, rank - 2) < integer_power(m, rank - 1)
                if depth > 1:
                    assert q * N < m * m
                if r > pivot_floor:
                    phase[(rank, x % 12, x % 4)] += 1
                    score_ticks(sign, q, weight, totals['high_depth_' + str(rank)])
                    for name, five, seven, singleton in cuts:
                        omitted = 5 if m <= five else 7 if m <= seven else 9
                        if (rank % 2 == 0 or rank < omitted) and (rank != 1 or q > singleton):
                            retained[name, q] += sign
                if m * m <= N:
                    assert m == q and depth == 1 and rank in (1, 2)
                    assert r > N // m >= m
                    if rank == 1:
                        assert u == r and r > N
                    else:
                        assert x // partner in labels and N < r * r and N < (x // partner) * (x // partner)
                    assert (1 + sign) == 2 * (rank == 2)
                    counts['small_pivot_rank_' + str(rank)] += 1
                    score_ticks(sign, q, weight, totals['small_pivot_rank_' + str(rank)])
                    example = 'small_pivot_rank_' + str(rank)
                    if example not in samples:
                        reads = [lifted_address(W, m, r, 2, y) for y in (x - 1, x)]
                        assert reads[0]['lifted_face'][1] == partner - 1 != reads[0]['m_quotient_remainder'][1]
                        samples[example] = {'x': x, 'm': m, 'q': q, 'r': r, 'u': u, 'profile': profile,
                                            'reads': reads, 'phase_off_remainder': reads[0]['m_quotient_remainder'][1]}
        assert all(direct[q] == crossed[q] for q in pivots)
        for q in pivots:
            score_ticks(crossed[q], q, weight, totals['crossed'])
            for name, *_ in cuts:
                read = retained[name, q]
                if read:
                    score_ticks(read, q, weight, residual[name])
                    if not low_rank:
                        score_ticks(read, q, weight, other_residual[name])
            if low_rank:
                coeff = int(len(labels) == 3)
                if len(labels) == 4:
                    coeff = -1 + sum(q * p <= N and pulse(q * p, x) for p in labels if p != q)
                assert coeff == crossed[q] and all(coeff == retained[name, q] for name, *_ in cuts)
                score_ticks(coeff, q, weight, totals[kind])
        if low_rank and kind not in samples:
            samples[kind] = {'x': x, 'profile': profile, 'positive_product_ratio': [numerator, denominator],
                             'wave': dict(zip(('t_wave', 'r_slot'), divmod(x, W), strict=True))}
    assert totals['crossed'] == prior['signed_log_ticks']['crossed']
    assert counts['crossings'] == prior['counts']['crossing_reads']
    assert counts['small_pivot_rank_1'] and counts['small_pivot_rank_2']
    for kind in ('triprime', 'quartet_triangle', 'quartet_star'):
        if counts[kind + '_rows']:
            assert totals[kind][0] > 0
    return {'N': N, 'W': W, 'H': H, 'counts': dict(counts), 'signed_ticks': dict(totals),
            'denominator': prior['denominator'], 'samples': samples, 'retained_ticks': residual,
            'retained_without_low_rank_credit_ticks': other_residual,
            'high_source_depth_and_phase': [[*key, v] for key, v in sorted(phase.items())]}


def small_prime_control(bit_sizes):
    witnesses = [proth_near(1 << bits) for bits in bit_sizes]
    q, r, *tail = [p for p, _ in witnesses]
    x, u = q * r * prod(tail), r * prod(tail)
    N = isqrt(x)
    W, next_prime = next_width(N)
    assert q * q <= N < q * r and N * N < x <= N * (N + 2)
    assert q < r and not below_power(q, N, XI) and not below_power(r, N, XI)
    for p, (coefficient, shift, base) in witnesses:
        assert coefficient % 2 == 1 and 1 <= coefficient < (1 << shift)
        assert p == coefficient * (1 << shift) + 1
        assert modular_power(base, (p - 1) // 2, p) == p - 1
        assert pulse(p, x) and not pulse(p * p, x)
    reads = [lifted_address(W, q, r, 2, y) for y in (x - 1, x)]
    assert reads[0]['lifted_face'][1] == q * r - 1 != reads[0]['m_quotient_remainder'][1]
    assert reads[1]['lifted_face'] == [prod(tail), 0]
    if tail:
        assert r < tail[0] <= N
    else:
        assert N < r
    sign = 1 if tail else -1
    return {'N': N, 'N_bits': N.bit_length(), 'W': W, 'next_prime': next_prime,
            'q': q, 'r': r, 'u': u, 'v': prod(tail), 'signed_pair': [1, sign],
            'cofactor_rotor_mod12_mod4': [(len(bit_sizes) - 1) % 4, u % 12, u % 4],
            'factorial_ruler': factorial_ruler(N), 'reads': reads, 'prime_certificates': witnesses}


def run_schedules(panels, low_source, initial):
    choices = []
    for switches in ((), ((7, Q(7, 8)),), ((7, Q(9, 10)),),
                     ((5, Q(39, 50)), (7, Q(7, 8))),
                     ((5, Q(4, 5)), (7, Q(9, 10))),
                     ((5, Q(41, 50)), (7, Q(9, 10)))):
        profile = (*switches, (9, Q(1)))
        low = Q(0)
        tally = 0
        for rank, high in profile:
            tally += sum(entry['upper_ticks'] for (k, i), entry in panels.items()
                         if k == rank and low * PANELS <= i < high * PANELS)
            low = high
        choices.append({'first_omitted_odd_ranks': [[rank, str(hi)] for rank, hi in profile],
                        'high_upper_ticks': tally,
                        'allowed_retained_loss_ticks': initial - low_source - tally})
    return choices


def singleton_debit(pivot_top, *, pivot_floor=XI):
    """Charge prime reciprocals above the square cutoff on the low pivot band."""
    assert XI <= pivot_floor <= pivot_top <= Q(1, 2)
    mesh = 1000
    assert (pivot_floor * mesh).denominator == (pivot_top * mesh).denominator == 1
    return sum(upper_ticks(2 / (Q(499, 500) - 3 * Q(i + 1, mesh) / 4 - RESERVE) / mesh)
               for i in range(int(pivot_floor * mesh), int(pivot_top * mesh)))


def main():
    prior = json.loads((HERE / 'reciprocal_source_crossing_receipt.json').read_text())
    joint = prior['joint_budgets'][0]
    assert Q(joint['head']) == XI
    low_source = joint['low_source']['combined_upper_ticks']
    initial = joint['high_crossings']['initial_loss_allowance_ticks']
    panels = bound_panels(refine_second=True)
    capped = bound_panels((7,), cap=True)
    ranks = {str(k): sum(data['upper_ticks'] for (j, _), data in panels.items() if j == k)
             for k in TEST_RANKS}
    capped_seven = sum(data['upper_ticks'] for data in capped.values())
    schedules = run_schedules(panels, low_source, initial)
    assert ranks['7'] <= capped_seven and ranks['7'] + low_source > initial
    assert all(schedule['allowed_retained_loss_ticks'] > 0 for schedule in schedules)
    singleton = []
    for cap in (Q(3, 20), Q(1, 5), Q(1, 4), Q(1, 2)):
        cost = singleton_debit(cap)
        singleton.append({'pivot_upper_exponent': str(cap), 'upper_ticks': cost,
                          'allowed_loss_with_5_7_9_schedule': schedules[-2]['allowed_retained_loss_ticks'] - cost})
    assert singleton[1]['allowed_loss_with_5_7_9_schedule'] > 0
    print(json.dumps({'upper_depth_ticks': ranks, 'capped_seven_ticks': capped_seven,
                      'schedules': schedules, 'singleton': singleton}, sort_keys=True), flush=True)
    adapters = {}
    for key, entry in panels.items():
        price, limit, size, level, bank, branch, attached, _ = entry['unconditioned_support']
        choice = (Q(price, SCALE), Q(limit), size, Q(level), branch, attached, Q(bank))
        adapters[key] = (*map(Q, entry['panel']), choice, [], entry['unconditioned_ticks'])
    controls = [build_control(k, a, bits, adapters, XI) for k, a, bits in (
        (5, Q(79, 100), (85, 92, 95, 98, 102)),
        (7, Q(86, 100), (87, 90, 93, 95, 97, 99, 101)),
        (9, Q(19, 20), (82,) * 6 + (98,) * 3),
    )]
    assert all(case['crossing'] for case in controls)
    small = [small_prime_control(bits) for bits in ((70, 240), (70, 140, 142))]
    bank = source_bank(SHELLS[-1])
    shells = [shell_replay(n, bank, row) for n, row in zip(SHELLS, prior['finite_shells'], strict=True)]
    native = Counter()
    for row in shells:
        native.update(row['counts'])
    native['rank_wall_controls'] = local_rank_control()
    native['raised_source_exact_controls'] = len(small) + len(controls)
    native['placed_subset_pulses'] = sum(case['checked_faces'] for case in controls)
    native['phase_off_mismatches'] = native['raised_source_exact_controls'] + sum(
        sum(key.startswith('small_pivot_rank_') for key in row['samples']) for row in shells)
    improved_bins = sum(bool(b[4]) for entry in panels.values() for b in entry['conditioned_support'])
    chosen_conditioned = sum(entry['conditioned_ticks'] < entry['unconditioned_ticks']
                             for entry in panels.values())
    receipt = {
        'all_checks_ok': True, 'scale': SCALE, 'native_operator_receipts': dict(native),
        'directed': {'initial_loss_allowance_ticks': initial, 'low_source_upper_ticks': low_source,
                     'high_depth_ticks': ranks, 'depth_seven_level_three_ticks': capped_seven,
                     'second_source_improved_bins': improved_bins, 'chosen_conditioned_panels': chosen_conditioned,
                     'schedules': schedules, 'singleton_band': singleton, 'terminal_supply': terminal_supply(),
                     'panels': [[*key, entry] for key, entry in panels.items()]},
        'finite_shells': shells, 'high_depth_controls': controls, 'small_mark_controls': small,
    }
    (HERE / 'reciprocal_depth_balance_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(dict(native), sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
