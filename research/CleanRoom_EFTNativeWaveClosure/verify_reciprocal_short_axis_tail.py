#!/usr/bin/env python3
"""Count high-depth reciprocal tails with the full short quotient fixed."""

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
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import modular_power, tick
from verify_reciprocal_depth_balance import singleton_debit, upper_euler
from verify_reciprocal_depth_moment import (
    RESERVE, SCALE, SHELLS, XI, below_power, lifted_address, next_width, upper_ticks,
)
from verify_reciprocal_source_crossing import toggle_at_mark
from verify_reciprocal_stationary_carry import level_range, proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_near_source_phase import factorial_ruler
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
TOP_GRID = 13 * MESH
MAX_DEPTH = 12
RANKS = (5, 7, 9)
CREDIT_CAP = Q(3, 25)
DEPTH_THREE_CAP = Q(1, 10)
SINGLETON_CAP = Q(3, 20)


@lru_cache(maxsize=1)
def rank_mass_bounds():
    """Endpoint enclosures of U_j(t)=t G_j(t) by depth."""
    lower = [[0] * (TOP_GRID + 1) for _ in range(MAX_DEPTH + 1)]
    upper = [[0] * (TOP_GRID + 1) for _ in range(MAX_DEPTH + 1)]
    for bank in (lower, upper):
        bank[1][MESH:] = [DENSITY_SCALE] * (TOP_GRID + 1 - MESH)
    for rank in range(2, MAX_DEPTH + 1):
        lo, prev_lo = lower[rank], lower[rank - 1]
        hi, prev_hi = upper[rank], upper[rank - 1]
        for i in range(rank * MESH + 1, TOP_GRID + 1):
            j = i - MESH
            lo[i] = lo[i - 1] + prev_lo[j - 1] // j
            hi[i] = hi[i - 1] + (prev_hi[j] + j - 2) // (j - 1)
    for t in (3, 5, 8, 12):
        a, b = log_ratio(t - 1, 1)
        assert lower[2][t * MESH] * SCALE <= a * DENSITY_SCALE
        assert upper[2][t * MESH] * SCALE >= b * DENSITY_SCALE
    return lower, upper


@lru_cache(maxsize=None)
def tail_density_upper(first, last, left, right):
    assert 0 < left <= right <= 13
    _, upper = rank_mass_bounds()
    edge = tick(right, True)
    return Q(sum(upper[rank][edge] for rank in range(first, last + 1, 2)),
             DENSITY_SCALE) / left


@lru_cache(maxsize=None)
def carry_price(axis_low, axis_high, short_high, head, levels):
    """Use the direct checked carry, with slack for the finite exponent boxes."""
    if axis_low > axis_high:
        return None
    room = levels(axis_low, axis_high)[0] - short_high - RESERVE
    return upper_euler(room, head) if room > 0 else None


def ordered_pivot_cost(k, g0, g1, b0, b1, density, steps, levels, pivot_floor=XI):
    """Integrate q<r on either side of the physical q*v cutoff."""
    hinge_low = max(pivot_floor, min(g0, 1 - b1))
    hinge_high = max(pivot_floor, min(g1, 1 - b0))
    below, above, direct = Q(0), Q(0), Q(0)
    chosen = Counter()
    for short_qv, a0lo, a0hi, a1lo, a1hi, width in (
        (True, pivot_floor, pivot_floor, hinge_low, hinge_high, hinge_high - pivot_floor),
        (False, hinge_low, hinge_high, g0, g1, g1 - max(pivot_floor, min(g1, 1 - b1))),
    ):
        if width <= 0:
            continue
        for j in range(steps):
            p0 = a0lo + (a1lo - a0lo) * Q(j, steps)
            p1 = a0hi + (a1hi - a0hi) * Q(j + 1, steps)
            candidates = []
            unpromoted = carry_price(b0, b1, g1 + p1, g0, levels)
            if unpromoted is not None:
                candidates.append((density * unpromoted, 'v'))
            if short_qv:
                axis = carry_price(b0 + p0, min(1, b1 + p1), g1, g0, levels)
                if axis is not None:
                    candidates.append((density * axis, 'qv'))
            else:
                axis = carry_price(2 - b1 - p1, min(1, 2 - b0 - p0), p1, g0, levels)
                if axis is not None:
                    # beta <= 1 and alpha <= gamma <= 1/4 imply depth >= 2
                    # for d on the harmonic scale used by the rd read.
                    assert g1 <= Q(1, 4) and p1 <= g1
                    candidates.append((Q(57, 100) * axis, 'rd'))
            assert candidates, (k, g0, g1, b0, b1, p0, p1)
            price, placement = min(candidates)
            chosen[placement] += 1
            value = width * price / steps
            if placement == 'v':
                direct += value
            elif short_qv:
                below += value
            else:
                above += value
    return (direct, below, above), chosen


def directed_debit(k, steps, source_cap=None, *, source_start=XI, levels=level_range, pivot_floor=XI):
    """Bound the full high-source tail of odd cofactor depths at least k."""
    assert (k in RANKS and source_cap is None) or (k == 3 and XI < source_cap <= Q(1, 4))
    stop = source_cap if k == 3 else Q(1, k - 1)
    assert XI <= source_start < stop
    shoulder = max(source_start, min(stop, Q(1, k)))
    last = 2 if k == 3 else MAX_DEPTH
    total = [0, 0, 0, 0]
    panels = Counter()
    for left, right in ((source_start, shoulder), (shoulder, stop)):
        if left == right:
            continue
        width = (right - left) / steps
        for i in range(steps):
            g0, g1 = left + i * width, left + (i + 1) * width
            l0, l1 = sorted((max(1 - g0, (k - 1) * g0),
                             max(1 - g1, (k - 1) * g1)))
            box = width * (1 - l0) / (steps * g0 * g0)
            for j in range(steps):
                b0 = l0 + (1 - l0) * Q(j, steps)
                b1 = l1 + (1 - l1) * Q(j + 1, steps)
                density = tail_density_upper(k - 1, last, b0 / g1, b1 / g0)
                if not density:
                    continue
                price = carry_price(b0, b1, g1, g0, levels)
                assert price is not None
                total[0] += upper_ticks(box * density * min(1, 2 - g0 - b0) * price)
                parts, chosen = ordered_pivot_cost(k, g0, g1, b0, b1, density, steps // 3, levels, pivot_floor)
                for j, part in enumerate(parts, 1):
                    total[j] += upper_ticks(box * part)
                panels.update(chosen)
    return {'first_cofactor_depth': k, 'last_cofactor_depth': last + 1, 'source_cap': str(stop), 'steps': steps,
            'ordinary_pivot_upper_ticks': total[0], 'least_pivot_v_upper_ticks': total[1],
            'least_pivot_qv_upper_ticks': total[2], 'least_pivot_rd_upper_ticks': total[3],
            'least_pivot_axis_boxes': dict(panels), 'upper_ticks': sum(total)}


def lower_credit(cap, steps, *, source_start=XI, levels=level_range):
    """Lower-bound the positive cofactor ranks two and four on a common band."""
    lower, _ = rank_mass_bounds()
    credit = [0, 0]
    assert XI <= source_start < cap
    dg = (cap - source_start) / steps
    positive = 0
    for i in range(steps):
        g0, g1 = source_start + i * dg, source_start + (i + 1) * dg
        db = g0 / steps
        for j in range(steps):
            b0, b1 = 1 - g0 + j * db, 1 - g0 + (j + 1) * db
            room = levels(b0, b1)[0] - g1 - RESERVE
            if room <= 2 * g1:
                continue
            level = tick(room / g1, False)
            # Normalized lower mean f_0(s)/gamma from the even rank masses.
            f_floor = 2 * Q(sum(lower[r][level] for r in range(2, MAX_DEPTH + 1, 2)),
                            DENSITY_SCALE) / room
            if f_floor == 0:
                continue
            positive += 1
            for index, rank in enumerate((1, 3)):
                density = Q(lower[rank][tick(b0 / g1, False)], DENSITY_SCALE) / b1
                term = dg * db * f_floor * density * (2 - g1 - b1) / g1
                credit[index] += int(SCALE * term)
    return {'source_cap': str(cap), 'steps': steps, 'positive_boxes': positive,
            'cofactor_depth_two_lower_ticks': credit[0], 'cofactor_depth_four_lower_ticks': credit[1],
            'lower_ticks': sum(credit)}


def axis_at(N, m, r, q, v):
    if q > r:
        return 'v', v, r, m
    d = m // q
    if q * v <= N:
        assert N < r * d
        return 'qv', q * v, r, d
    assert r * d <= N
    return 'rd', r * d, q, v


def axis_sample(N, W, x, m, r, q, v, labels):
    branch, axis, attached, quotient = axis_at(N, m, r, q, v)
    strike = axis * attached
    assert axis <= N and x == strike * quotient and pulse(strike, x)
    reads = [lifted_address(W, axis, attached, 2, y) for y in (x - 1, x)]
    assert reads[1]['lifted_face'] == [quotient, 0]
    assert reads[0]['lifted_face'][1] == strike - 1 != reads[0]['m_quotient_remainder'][1]
    return {'axis_kind': branch, 'axis': axis, 'attached_source': attached, 'quotient': quotient,
            'x': x, 'm': m, 'first_source': r, 'pivot': q, 'v': v, 'prime_labels': labels,
            'lifted_reads': reads}


def finite_replay(N, bank, prior):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head = replay_head(N)
    high, credit_cap, three_cap, singleton_cap = (
        cutoff(N, exponent) for exponent in (XI, CREDIT_CAP, DEPTH_THREE_CAP, SINGLETON_CAP)
    )
    prefix = [0]
    for value in convolve_shifts(shift_axes(N, H, ruler[0])):
        prefix.append(prefix[-1] + value)
    counts = Counter()
    bins = Counter()
    totals = defaultdict(lambda: [0, 0])
    samples = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        profile = profile_from_flicker(x, raw)
        if len(profile) < 2 or profile[0][0] <= head or any(e != 1 for _, e in profile):
            continue
        labels = tuple(p for p, _ in profile)
        pivots = tuple(p for p in labels if high < p <= N)
        if not pivots:
            continue
        i = x - N * N
        weight = prefix[min(len(prefix) - 1, i)] - prefix[min(len(prefix) - 1, max(0, i - H))]
        if not weight:
            continue
        score = defaultdict(Counter)
        for m, m_rank in divisor_rotor_labels(labels):
            if m <= high or m > N:
                continue
            rank = len(labels) - m_rank
            sign = 1 - 2 * (rank % 2)
            for q in pivots:
                if not pulse(q, m):
                    continue
                r = labels[1] if q == labels[0] else labels[0]
                if r <= high:
                    continue
                lifted, keep = toggle_at_mark(N, x, m, r)
                if not keep:
                    continue
                v, remainder = divmod(x, lifted)
                assert lifted == m * r and not remainder and v <= N < r * v
                assert pulse(lifted, x)
                assert integer_power(r, rank - 1) <= v
                counts['crossings'] += 1
                bins[(rank, x % 12, x % 4)] += 1
                score[q]['full'] += sign
                if rank >= 5 and sign < 0:
                    branch, axis, attached, quotient = axis_at(N, m, r, q, v)
                    assert axis * attached * quotient == x and axis <= N
                    counts['tail_' + branch] += 1
                    bucket = 'paid_depth_five_and_above'
                    if branch not in samples:
                        samples[branch] = axis_sample(N, W, x, m, r, q, v, labels)
                elif rank in (2, 4) and q > r and r <= credit_cap:
                    bucket = 'credit_depth_' + str(rank)
                    counts[bucket] += 1
                elif rank == 3 and r <= three_cap:
                    bucket = 'paid_depth_three_band'
                    counts[bucket] += 1
                elif rank == 1 and q <= singleton_cap:
                    bucket = 'paid_singleton_band'
                    counts[bucket] += 1
                else:
                    bucket = 'residual'
                score[q][bucket] += sign
        for q, values in score.items():
            assert values['full'] == sum(value for k, value in values.items() if k != 'full')
            for k, value in values.items():
                score_ticks(value, q, weight, totals[k])
            tail_free = values['full'] - values['paid_depth_five_and_above']
            split_free = tail_free - values['credit_depth_2'] - values['credit_depth_4']
            score_ticks(tail_free, q, weight, totals['after_full_tail'])
            score_ticks(split_free, q, weight, totals['after_tail_and_credit'])
            score_ticks(split_free - values['paid_depth_three_band'], q, weight, totals['after_depth_three'])
    assert totals['full'] == prior['signed_log_ticks']['high_source']
    assert counts['crossings'] == prior['counts']['raised_head_reads']
    return {'N': N, 'W': W, 'H': H, 'denominator': prior['denominator'],
            'counts': dict(counts), 'signed': dict(totals), 'samples': samples,
            'depth_and_phase_counts': [[*key, bins[key]] for key in sorted(bins)]}


def constructed_case(branch, r_bits, q_bits, d_bits, v_bits):
    target_bits = [r_bits, q_bits, *d_bits, *v_bits]
    witnesses = [proth_near((1 << bits) + (index + 1) * (1 << (bits - 8)))
                 for index, bits in enumerate(target_bits)]
    labels = tuple(p for p, _ in witnesses)
    r, q = labels[:2]
    d = prod(labels[2:2 + len(d_bits)])
    m, v = q * d, prod(labels[2 + len(d_bits):])
    x = (m * r) * v
    N = isqrt(x)
    W, next_prime = next_width(N)
    H = W * (N // W)
    assert N * N < x <= N * (N + 2) and m <= N < m * r and v <= N < r * v
    assert len(set(labels)) == len(labels) and min(labels[2:]) > r
    assert not below_power(r, N, XI) and not below_power(q, N, XI)
    for p, (a, step, base) in witnesses:
        assert a % 2 == 1 and a < (1 << step) and p == a * (1 << step) + 1
        assert modular_power(base, (p - 1) // 2, p) == p - 1
        assert p <= N and pulse(p, x) and not pulse(p * p, x)
    raw = tuple(p for p in sorted(labels) if pulse(p, x))
    assert tuple(profile_from_flicker(x, raw)) == tuple((p, 1) for p in raw)
    sample = axis_sample(N, W, x, m, r, q, v, labels)
    assert sample['axis_kind'] == branch
    rung, base, rem = factorial_ruler(N)
    lo, hi = log_ratio(base, 1)
    rlo, rhi = log_ratio(N, base)
    lo, hi = lo + rlo, hi + rhi
    p_l, p_h = log_ratio(sample['axis'], 1)
    attached = sample['attached_source']
    room = level_range(Q(p_l, hi), Q(p_h, lo))[0] - RESERVE
    assert Q(log_ratio(attached * 2, 1)[1], lo) < room
    shift = max(0, x - N * N - H)
    assert shift <= sum(a - 1 for a in shift_axes(N, H, rung))
    if len(v_bits) % 2:
        assert q > r and below_power(r, N, CREDIT_CAP)
        assert room > 2 * Q(log_ratio(r, 1)[1], lo)
    sample.update({'N': N, 'H': H, 'W': W, 'next_prime': next_prime, 'witnesses': witnesses,
                   'factorial_ruler': [rung, base, rem], 'v_depth': len(v_bits),
                   'cofactor_sign': 1 if len(v_bits) % 2 else -1, 'carry_room': str(room)})
    return sample


def main():
    old = json.loads((HERE / 'reciprocal_source_crossing_receipt.json').read_text())
    base = old['joint_budgets'][0]
    assert base['head'] == str(XI)
    start = base['high_crossings']['initial_loss_allowance_ticks']
    low = base['low_source']['combined_upper_ticks']
    cuts = [directed_debit(k, 48) for k in RANKS]
    credit = lower_credit(CREDIT_CAP, 60)
    local_three = directed_debit(3, 48, DEPTH_THREE_CAP)
    singleton = singleton_debit(SINGLETON_CAP)
    tail_allowance = start - low - cuts[0]['upper_ticks']
    with_credit = tail_allowance + credit['lower_ticks']
    with_three = with_credit - local_three['upper_ticks']
    scoped = {'tail_only': tail_allowance, 'bank_even_cofactors': with_credit,
              'also_pay_depth_three_band': with_three, 'also_pay_singleton_band': with_three - singleton}
    assert all(v > 0 for v in scoped.values())
    controls = [
        constructed_case('v', 40, 430, (), (97, 99, 101, 103)),
        constructed_case('qv', 60, 41, (360,), (90, 91, 94, 95)),
        constructed_case('rd', 90, 82, (375,), (98, 100, 101, 103)),
        constructed_case('v', 35, 388, (), (360,)),
        constructed_case('v', 36, 355, (), (109, 110, 111)),
    ]
    bank = source_bank(SHELLS[-1])
    shells = [finite_replay(n, bank, record) for n, record in zip(SHELLS, old['finite_shells'], strict=True)]
    native = {'high_crossings': sum(s['counts']['crossings'] for s in shells),
              'short_axis_mask_reads': len(controls) + sum(len(s['samples']) for s in shells),
              'positive_cofactor_controls': sum(c['cofactor_sign'] > 0 for c in controls),
              'phase_off_differences': len(controls) + sum(len(s['samples']) for s in shells)}
    summary = {'loss_allowances': scoped, 'tail_debit': cuts, 'credit': credit,
               'depth_three_debit': local_three, 'singleton_upper_ticks': singleton,
               'initial_loss_allowance_ticks': start, 'low_source_upper_ticks': low}
    receipt = {'all_checks_ok': True, 'native_operator_receipts': native,
               'scale': SCALE, 'directed': summary, 'controls': controls, 'finite_shells': shells}
    (HERE / 'reciprocal_short_axis_tail_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'directed': summary, 'native': native}, sort_keys=True))


if __name__ == '__main__':
    main()

