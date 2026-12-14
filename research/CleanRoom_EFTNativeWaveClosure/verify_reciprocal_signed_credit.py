#!/usr/bin/env python3
"""Bound disjoint signed crossings on the original shifted Flicker frames."""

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
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import THETA, modular_power, tick
from verify_reciprocal_depth_moment import RESERVE, SCALE, SHELLS, XI, lifted_address, next_width, upper_ticks
from verify_reciprocal_phase_pair_carry import POSITIVE_CEILING, R, SIGNED_HEAD, pair_level_range
from verify_reciprocal_short_axis_tail import MAX_DEPTH, directed_debit, rank_mass_bounds
from verify_reciprocal_source_crossing import low_source_debit
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
BASE_LEVEL = Q(297, 1000)
SINGLETON_CAP = Q(3, 20)
EVEN_FLOOR = Q(1, 4)
BOURGAIN_START = Q(4, 5)
CREDIT_RANKS = (1, 3, 5)


def bourgain_pairs():
    k, l = Q(13, 84), Q(55, 84)
    pairs = {'original': (k, l)}
    for j in range(1, 7):
        k, l = k / (2 * k + 2), Q(1, 2) + l / (2 * k + 2)
        pairs[f'A{j}'] = k, l
        pairs[f'BA{j}'] = l - Q(1, 2), k + Q(1, 2)
    assert pairs['A1'] == (Q(13, 194), Q(76, 97))
    assert pairs['BA1'] == (Q(55, 194), Q(55, 97))
    assert pairs['BA2'] == (Q(76, 207), Q(110, 207))
    return pairs


BOURGAIN = bourgain_pairs()
BOURGAIN_LINES = {name: (1 - R - (Q(1, 2) + l) / (2 * (l - k)), (1 / (l - k) - 1) / 2)
                  for name, (k, l) in BOURGAIN.items()}


@lru_cache(maxsize=None)
def bourgain_axis(a):
    return max(intercept + slope * a for intercept, slope in BOURGAIN_LINES.values())


@lru_cache(maxsize=None)
def improved_levels(lo, hi):
    old_lo, old_hi = pair_level_range(lo, hi)
    if lo >= BOURGAIN_START:
        old_lo = max(old_lo, bourgain_axis(lo))
    if hi >= BOURGAIN_START:
        old_hi = max(old_hi, bourgain_axis(hi))
    return old_lo, old_hi


def phase_reserves():
    for name, (k, l) in BOURGAIN.items():
        assert 0 <= k < l <= 1
        intercept, slope = BOURGAIN_LINES[name]
        assert slope >= 0
        for a in (BOURGAIN_START, Q(9, 10), Q(97, 100), Q(99, 100), Q(1)):
            b = intercept + slope * a
            phi = 2 - a - 2 * b
            assert phi > 0 and 1 - phi - 2 * a < 0
            assert Q(1, 2) + l - a - (l - k) * phi == -2 * R * (l - k) < 0
    rows = []
    for a in map(Q, ('3/4', '4/5', '9/10', '47/50', '97/100', '99/100', '997/1000')):
        old = pair_level_range(a, a)[0]
        new = improved_levels(a, a)[0]
        rows.append({'axis_exponent': str(a), 'old_level': str(old), 'bourgain_level': str(new),
                     'gain': str(new - old)})
    return rows


@lru_cache(maxsize=None)
def sieve_means(level, head):
    """Outward linear means after absorbing the Mertens factor."""
    if level <= 0:
        return Q(0), Q(0), None, None
    lo, hi = rank_mass_bounds()
    s = level / head
    if s < 1:
        return Q(0), Q(0), Q(0), 2 / level
    lower_i = tick(min(s, 13), False)
    upper_i = tick(min(s, 13), True)
    unit = 2 / (DENSITY_SCALE * level)
    even_lo = sum(lo[j][lower_i] for j in range(2, MAX_DEPTH + 1, 2)) * unit
    odd_hi = sum(hi[j][upper_i] for j in range(1, MAX_DEPTH + 1, 2)) * unit
    if s > 13:
        # At larger levels use the valid monotone bounds at the endpoint.
        fixed = sieve_means(13 * head, head)
        return fixed[0], None, None, fixed[3]
    even_hi = sum(hi[j][upper_i] for j in range(2, MAX_DEPTH + 1, 2)) * unit
    odd_lo = sum(lo[j][lower_i] for j in range(1, MAX_DEPTH + 1, 2)) * unit
    return even_lo, even_hi, odd_lo, odd_hi


def rank_density_bounds(b0, b1, head_lo, head_hi, ranks):
    lo, hi = rank_mass_bounds()
    low = Q(sum(lo[j][tick(b0 / head_hi, False)] for j in ranks), b1 * DENSITY_SCALE)
    high = Q(sum(hi[j][tick(b1 / head_lo, True)] for j in ranks), b0 * DENSITY_SCALE)
    return low, high


def short_main_upgrade(steps, pivot_floor=XI):
    # Use both rank signs and keep the original level on boxes with no gain.
    _, old_f_hi, old_F_lo, _ = sieve_means(BASE_LEVEL, THETA)
    unit, nonunit_pos, nonunit_neg = 0, 0, 0
    dg = (1 - pivot_floor) / steps
    for i in range(steps):
        g0, g1 = pivot_floor + i * dg, pivot_floor + (i + 1) * dg
        room = improved_levels(g0, g1)[0] - RESERVE
        if BASE_LEVEL < room:
            low, _, _, _ = sieve_means(room, THETA)
            unit += int(SCALE * dg * max(0, low - old_f_hi))
        stop = min(1 - g1, 13 * THETA)
        if stop <= THETA:
            continue
        db = (stop - THETA) / steps
        for j in range(steps):
            b0, b1 = THETA + j * db, THETA + (j + 1) * db
            room = improved_levels(g0 + b0, g1 + b1)[0] - RESERVE
            if room <= BASE_LEVEL:
                continue
            low, _, _, up = sieve_means(room, THETA)
            even, _ = rank_density_bounds(b0, b1, THETA, THETA, range(2, MAX_DEPTH + 1, 2))
            odd, _ = rank_density_bounds(b0, b1, THETA, THETA, range(1, MAX_DEPTH + 1, 2))
            nonunit_pos += int(SCALE * dg * db * even * max(0, low - old_f_hi))
            nonunit_neg += int(SCALE * dg * db * odd * max(0, old_F_lo - up))
    return {'steps': steps, 'unit_lower_ticks': unit, 'nonunit_positive_lower_ticks': nonunit_pos,
            'nonunit_negative_lower_ticks': nonunit_neg, 'lower_ticks': unit + nonunit_pos + nonunit_neg}


def positive_credits(start, stop, steps, pivot_floor=XI):
    """Count exact positive v ranks and a lower weight on the clear partner."""
    ordinary = [0, 0, 0]
    least = {name: [0, 0, 0] for name in ('qv_short', 'rd_short_keep_v')}
    cuts = (start, POSITIVE_CEILING, stop) if start < POSITIVE_CEILING < stop else (start, stop)
    for left, right in zip(cuts, cuts[1:]):
        dg = (right - left) / steps
        for i in range(steps):
            g0, g1 = left + i * dg, left + (i + 1) * dg
            db = g0 / steps
            for j in range(steps):
                b0, b1 = 1 - g0 + j * db, 1 - g0 + (j + 1) * db
                base = improved_levels(b0, b1)[0] - g1 - RESERVE
                base_measure = SCALE * dg * db / g1
                densities = [rank_density_bounds(b0, b1, g0, g1, (rank,))[0] for rank in CREDIT_RANKS]
                factor = sieve_means(base, g1)[0] * (2 - g1 - b1)
                if factor > 0 and g1 < pivot_floor:
                    # The stronger head on m already removes every source through g1.
                    # Price only the missing logarithmic marks above that same head.
                    da = (pivot_floor - g1) / (steps // 3)
                    for k in range(steps // 3):
                        room = base - (g1 + (k + 1) * da)
                        if room <= 0:
                            factor = 0
                            break
                        factor -= da * sieve_means(room, g1)[3]
                    factor = max(0, factor)
                for index, density in enumerate(densities):
                    ordinary[index] += int(base_measure * density * factor)
                ranges = (('qv_short', pivot_floor, min(g0, 1 - b1)),
                          ('rd_short_keep_v', max(pivot_floor, 1 - b0), g0))
                for name, a_start, a_stop in ranges:
                    if a_start >= a_stop:
                        continue
                    da = (a_stop - a_start) / (steps // 3)
                    density_factor = Q(0)
                    for k in range(steps // 3):
                        a0, a1 = a_start + k * da, a_start + (k + 1) * da
                        room = base - a1
                        if name == 'qv_short':
                            room = max(room, improved_levels(a0 + b0, a1 + b1)[0] - g1 - RESERVE)
                        density_factor += da * sieve_means(room, g1)[0]
                    for index, density in enumerate(densities):
                        least[name][index] += int(base_measure * density * density_factor)
    return {'from': str(start), 'to': str(stop), 'steps': steps, 'depths': [k + 1 for k in CREDIT_RANKS],
            'ordinary_lower_ticks': ordinary, 'least_lower_ticks': least,
            'lower_ticks': sum(ordinary) + sum(map(sum, least.values()))}


@lru_cache(maxsize=None)
def mask_upper(a0, a1, attached, head):
    room = improved_levels(a0, a1)[0] - attached - RESERVE
    assert room > 0 and a0 <= a1
    return sieve_means(room, head)[3]


def high_even_debit(steps):
    """Pay higher least-source even rows using both physical short arms."""
    ordinary = short = fused = 0
    dg = (Q(1, 3) - EVEN_FLOOR) / steps
    for i in range(steps):
        g0, g1 = EVEN_FLOOR + i * dg, EVEN_FLOOR + (i + 1) * dg
        bot = max(2 * g0, 1 - g1)
        top = min(1 - g0 / 2, 2 - 4 * g0)
        db = (top - bot) / steps
        for j in range(steps):
            b0, b1 = bot + j * db, bot + (j + 1) * db
            t0, t1 = max(3 * g0, 2 - g1 - b1), min(1, 2 - g0 - b0)
            if b0 >= b1 or t0 > t1:
                continue
            _, small = rank_density_bounds(b0, b1, g0, g0, (2,))
            _, large = rank_density_bounds(t0, t1, g0, g0, (3,))
            price = small * mask_upper(b0, b1, g1, g0)
            if g1 + RESERVE < improved_levels(t0, t1)[0]:
                price = min(price, large * mask_upper(t0, t1, g1, g0))
            log_loss = max(0, 2 - g0 - 2 * b0)
            ordinary += upper_ticks(dg * db * log_loss * price / g0)
    db = (1 - EVEN_FLOOR - Q(2, 3)) / steps
    for i in range(steps):
        b0, b1 = Q(2, 3) + i * db, Q(2, 3) + (i + 1) * db
        head = 1 - b1
        da = (1 - b0 - EVEN_FLOOR) / steps
        _, rank_two = rank_density_bounds(b0, b1, head, head, (2,))
        for j in range(steps):
            a0, a1 = EVEN_FLOOR + j * da, EVEN_FLOOR + (j + 1) * da
            up = mask_upper(a0 + b0, min(1, a1 + b1), 0, head)
            short += upper_ticks(db * da * rank_two * up)
    dt = (1 - 3 * EVEN_FLOOR) / steps
    for i in range(steps):
        t0, t1 = 3 * EVEN_FLOOR + i * dt, 3 * EVEN_FLOOR + (i + 1) * dt
        _, rank_three = rank_density_bounds(t0, t1, EVEN_FLOOR, EVEN_FLOOR, (3,))
        fused += upper_ticks(dt * max(0, 8 * t1 / 3 - 2) * rank_three
                            * mask_upper(t0, t1, 0, EVEN_FLOOR))
    whole = 0
    dt = Q(1, 5) / steps
    for i in range(steps):
        t0, t1 = Q(4, 5) + i * dt, Q(4, 5) + (i + 1) * dt
        _, rank_three = rank_density_bounds(t0, t1, EVEN_FLOOR, EVEN_FLOOR, (3,))
        whole += upper_ticks(dt * (t1 - Q(4, 5)) * rank_three * mask_upper(t0, t1, 0, EVEN_FLOOR))
    return {'steps': steps, 'ordinary_mixed_upper_ticks': ordinary, 'least_short_upper_ticks': short,
            'least_long_fused_upper_ticks': fused, 'crossing_partition_upper_ticks': ordinary + short + fused,
            'whole_short_triple_upper_ticks': whole}


def sextet_examples():
    variants = ((260, 300, 350, 355, 360, 375), (260, 285, 310, 350, 390, 405))
    records = []
    for sizes in variants:
        witnesses = [proth_near((1 << bits) + ((i + 1) << (bits - 11))) for i, bits in enumerate(sizes)]
        a, b, c, d, e, f = sorted(p for p, _ in witnesses)
        labels = (a, b, c, d, e, f)
        x = prod(labels)
        N = isqrt(x)
        assert len(set(labels)) == 6 and a * a * a * a > N and f <= N
        assert N * N < x <= N * (N + 2)
        raw = Counter()
        ordinary = {}
        arms = tuple(divisor_rotor_labels(labels))
        for m, depth in arms:
            for q in labels:
                if not pulse(q, m) or m > N:
                    continue
                r = b if q == a else a
                if pulse(r, m) or m * r <= N:
                    continue
                assert pulse(r * m, x)
                raw[q] += 1 - 2 * ((6 - depth) % 2)
        # Each ordinary unordered pair carries the sum of its original pivot labels.
        for m, rank in arms:
            if m > N or pulse(a, m):
                continue
            v = x // (a * m)
            if not m < v <= N:
                continue
            weights = Counter({q: 2 * ((5 - rank) % 2) - 1 for q in labels if pulse(q, m)})
            weights.update({q: 2 * (rank % 2) - 1 for q in labels if pulse(q, v)})
            ordinary[m, v] = weights
        short, fused = Counter(), Counter()
        for pair, rank in arms:
            if pulse(a, pair) or pulse(b, pair):
                continue
            mark = a * pair
            if not mark <= N < mark * b:
                continue
            v = x // (mark * b)
            assert v <= N and pulse(mark * b, x)
            sign = 1 - 2 * ((5 - rank) % 2)
            if rank != 2:
                # At an even sextet a surviving least negative must have rank two.
                assert sign > 0
                short[a] += sign
                continue
            if a * v <= N:
                assert N < b * pair
                short[a] -= 1
            else:
                assert b * pair <= N < a * v
                weights = ordinary.pop(tuple(sorted((b * pair, v))))
                weights[a] -= 1
                fused.update(weights)
        reconstructed = short.copy()
        reconstructed.update(fused)
        for values in ordinary.values():
            reconstructed.update(values)
        assert raw == reconstructed
        triples = [m for m, rank in arms if rank == 3 and m <= N]
        assert len(triples) == 10 and all(m <= N for m, rank in arms if rank == 2)
        whole_row = Counter({p: 4 for p in labels})
        for t in triples:
            whole_row.subtract(p for p in labels if pulse(p, t))
        assert raw == whole_row
        for p, (lead, step, base) in witnesses:
            assert lead % 2 and lead < (1 << step) and p == lead * (1 << step) + 1
            assert modular_power(base, (p - 1) // 2, p) == p - 1
            assert pulse(p, x) and not pulse(p * p, x)
        if sizes == variants[0]:
            v, partner = c * d, e * f
            assert a * v <= N < b * partner
            first, attach, quotient = a * v, b, partner
        else:
            v, partner = e * f, c * d
            assert b * partner <= N < a * v
            first, attach, quotient = b * partner, a, v
        W, next_prime = next_width(N)
        reads = [lifted_address(W, first, attach, 2, y) for y in (x - 1, x)]
        assert reads[1]['lifted_face'] == [quotient, 0] and pulse(first * attach, x)
        assert reads[0]['lifted_face'][1] != reads[0]['m_quotient_remainder'][1]
        records.append({'N': N, 'W': W, 'next_prime': next_prime, 'reads': reads, 'proofs': witnesses,
                        'source_coefficients': dict(raw), 'short_counts': dict(short),
                        'fused_counts': dict(fused), 'short_triples': triples})
    return records


def placed_credit_examples():
    cases = (
        ('qv_short', (84, 115, 896, 905)),
        ('rd_short_keep_v', (84, 102, 816, 998)),
        ('ordinary_depth_six', (102, 460, 485, 179, 188, 193, 195, 198)),
    )
    examples = {}
    for mode, sizes in cases:
        witnesses = [proth_near((1 << bits) + ((i + 1) << (bits - 11))) for i, bits in enumerate(sizes)]
        labels = tuple(p for p, _ in witnesses)
        q, r = (labels[0], labels[1]) if len(labels) == 4 else (labels[1], labels[0])
        d = labels[2]
        v = prod(labels[3:])
        m = q * d
        x = m * r * v
        N = isqrt(x)
        assert len(set(labels)) == len(labels)
        assert N * N < x <= N * (N + 2)
        assert m <= N < m * r and v <= N < r * v
        assert min(d, *labels[3:]) > r
        for p, (lead, step, base) in witnesses:
            assert lead % 2 and lead < (1 << step) and p == lead * (1 << step) + 1
            assert modular_power(base, (p - 1) // 2, p) == p - 1
            assert pulse(p, x) and not pulse(p * p, x)
        if mode == 'qv_short':
            assert q < r and q * v <= N < r * d
            first, attached, other = q * v, r, d
        elif mode == 'rd_short_keep_v':
            assert q < r and r * d <= N < q * v
            first, attached, other = v, q * r, d
        else:
            assert q > r and len(labels[3:]) == 5
            first, attached, other = v, r, m
        W, next_prime = next_width(N)
        reads = [lifted_address(W, first, attached, 2, y) for y in (x - 1, x)]
        assert reads[1]['lifted_face'] == [other, 0] and pulse(first * attached, x)
        assert reads[0]['lifted_face'][1] == first * attached - 1 != reads[0]['m_quotient_remainder'][1]
        rung, factorial, rem = factorial_ruler(N)
        n0, n1 = log_ratio(factorial, 1)
        t0, t1 = log_ratio(N, factorial)
        p0, p1 = log_ratio(first, 1)
        z0, z1 = log_ratio(attached, 1)
        axis_lo, axis_hi = Q(p0, n1 + t1), Q(p1, n0 + t0)
        ceiling = improved_levels(axis_lo, axis_hi)[0]
        r0, r1 = log_ratio(r, 1)
        q0, _ = log_ratio(q, 1)
        assert Q(q0, n1 + t1) > XI and Q(r0, n1 + t1) > SIGNED_HEAD
        assert Q(z1 + 2 * r1, n0 + t0) + RESERVE < ceiling
        examples[mode] = {'N': N, 'W': W, 'next_prime': next_prime, 'q': q, 'r': r, 'm': m, 'v': v,
                          'reads': reads, 'witnesses': witnesses, 'ruler': [rung, factorial, rem]}
    return examples


def finite_split(N, bank, prior):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head = replay_head(N)
    q_floor, g_floor, g_end, q_clip, even_floor = (
        cutoff(N, a) for a in (XI, SIGNED_HEAD, POSITIVE_CEILING, SINGLETON_CAP, EVEN_FLOOR)
    )
    source_edges = [cutoff(N, a) for a in (*map(Q, ('1/10', '13/100', '4/25', '1/4', '2/5')), Q(1))]
    pivot_edges = [cutoff(N, a) for a in map(Q, ('3/20', '1/4', '1/2', '3/4', '1'))]
    prefix = [0]
    for w in convolve_shifts(shift_axes(N, H, ruler[0])):
        prefix.append(prefix[-1] + w)
    counts = Counter()
    sums = defaultdict(lambda: [0, 0])
    bins = defaultdict(lambda: [0, 0])
    for x, raw in proper_flicker_rows(N, bank).items():
        profile = profile_from_flicker(x, raw)
        if len(profile) < 2 or profile[0][0] <= head or any(e != 1 for _, e in profile):
            continue
        labels = tuple(p for p, _ in profile)
        pivots = [q for q in labels if q_floor < q <= N]
        if not pivots:
            continue
        i = x - N * N
        edge = len(prefix) - 1
        w = prefix[min(edge, i)] - prefix[min(edge, max(0, i - H))]
        if not w:
            continue
        scores = defaultdict(Counter)
        for m, k in divisor_rotor_labels(labels):
            if not q_floor < m <= N:
                continue
            depth = len(labels) - k
            sign = 1 - 2 * (depth % 2)
            for q in pivots:
                if not pulse(q, m):
                    continue
                r = labels[1] if q == labels[0] else labels[0]
                if m * r <= N or pulse(r, m):
                    continue
                assert pulse(m * r, x)
                counts['full'] += 1
                scores[q]['full'] += sign
                if r <= g_floor:
                    group = 'signed_head'
                elif sign < 0 and depth >= 5:
                    group = 'odd_tail'
                elif sign > 0 and depth in (2, 4, 6) and r <= g_end:
                    group = ('ordinary' if q > r else 'least') + '_' + str(depth)
                elif depth == 1 and q <= q_clip:
                    group = 'small_singleton'
                else:
                    group = 'retained'
                    r_bin = sum(e < r for e in source_edges)
                    q_bin = sum(e < q for e in pivot_edges)
                    score_ticks(sign, q, w, bins[(depth, r_bin, q_bin, x % 12, x % 4)])
                    if labels[0] > even_floor and labels[-1] <= N and len(labels) % 2 == 0:
                        assert len(labels) in (4, 6)
                        scores[q]['high_even'] += sign
                        counts['high_even'] += 1
                counts[group] += 1
                scores[q][group] += sign
        for q, groups in scores.items():
            assert groups['full'] == sum(v for key, v in groups.items() if key not in ('full', 'high_even'))
            score_ticks(groups['retained'] - groups['high_even'], q, w, sums['retained_after_high_even'])
            for group, value in groups.items():
                score_ticks(value, q, w, sums[group])
    assert sums['full'] == prior['signed_log_ticks']['crossed']
    assert counts['full'] == prior['counts']['crossing_reads']
    return {'N': N, 'W': W, 'H': H, 'counts': dict(counts), 'signed_ticks': dict(sums),
            'r_band_upper_endpoints': source_edges, 'q_band_upper_endpoints': pivot_edges,
            'normalized_denominator': prior['denominator'],
            'retained_bins': [[*tag, *interval] for tag, interval in sorted(bins.items())]}


def main():
    former = json.loads((HERE / 'reciprocal_phase_pair_carry_receipt.json').read_text())
    base = json.loads((HERE / 'reciprocal_short_axis_tail_receipt.json').read_text())['directed']
    prior = json.loads((HERE / 'reciprocal_source_crossing_receipt.json').read_text())
    initial = base['initial_loss_allowance_ticks']
    upgrade = short_main_upgrade(128)
    credits = positive_credits(SIGNED_HEAD, POSITIVE_CEILING, 60)
    ordinary = positive_credits(XI, POSITIVE_CEILING, 60)
    tail = directed_debit(5, 60, source_start=SIGNED_HEAD, levels=improved_levels)
    full_tail = directed_debit(5, 48, levels=improved_levels)
    signed_head = low_source_debit(SIGNED_HEAD, levels=improved_levels, keep_log_weight=True)
    wide_head = low_source_debit(XI, levels=improved_levels, keep_log_weight=True)
    allowance = (initial + upgrade['lower_ticks'] - signed_head['combined_upper_ticks']
                 - tail['upper_ticks'] + credits['lower_ticks'])
    wide_allowance = initial + upgrade['lower_ticks'] - wide_head['combined_upper_ticks']
    wide_allowance += ordinary['lower_ticks'] - full_tail['upper_ticks']
    even_upper = high_even_debit(72)
    assert even_upper['whole_short_triple_upper_ticks'] < even_upper['crossing_partition_upper_ticks']
    refined = {'full_signed_head': allowance, 'after_small_singleton': allowance - base['singleton_upper_ticks'],
               'wide': wide_allowance,
               'also_pay_high_even_rows': allowance - even_upper['whole_short_triple_upper_ticks']}
    assert allowance > former['loss_allowances']['whole_signed_head']
    assert wide_allowance > former['loss_allowances']['bank_even_cofactors']
    examples = placed_credit_examples()
    sextets = sextet_examples()
    bank = source_bank(SHELLS[-1])
    replays = [finite_split(n, bank, row) for n, row in zip(SHELLS, prior['finite_shells'], strict=True)]
    packet = {'all_checks_ok': True, 'native_operator_receipts': {'crossings': sum(r['counts']['full'] for r in replays),
              'placed_credit_examples': len(examples), 'placed_sextet_examples': len(sextets),
              'phase_off_differences': len(examples) + len(sextets)},
              'scale': SCALE, 'pair_reserves': phase_reserves(), 'short_main_upgrade': upgrade,
              'signed_head_positive_credits': credits, 'wide_positive_credits': ordinary,
              'signed_head_debit': signed_head, 'wide_head_debit': wide_head,
              'signed_head_tail': tail, 'wide_tail': full_tail, 'loss_allowances': refined,
              'positive_controls': examples, 'high_even_debit': even_upper, 'sextet_controls': sextets,
              'shells': replays}
    output = HERE / 'reciprocal_signed_credit_receipt.json'
    output.write_text(json.dumps(packet, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'loss_allowances': refined, 'short_main_upgrade': upgrade,
                      'signed_head_positive_credits': credits, 'wide_positive_credits': ordinary}, sort_keys=True))


if __name__ == '__main__':
    main()
