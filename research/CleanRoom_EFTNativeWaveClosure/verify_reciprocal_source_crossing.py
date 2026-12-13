#!/usr/bin/env python3
"""Replay one-source cancellation and enclose its remaining depth debit."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
import json
from math import comb, factorial, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_mask_remainder_replay import score_ticks
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, dickman_enclosure, integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import modular_power
from verify_reciprocal_depth_moment import (
    AXIS_CAP, CUTOFFS, RESERVE, SCALE, SHELLS, THETA, XI, below_power,
    lifted_address, mask_options, next_width, replay_carry, upper_ticks,
)
from verify_reciprocal_stationary_carry import level_range, proth_near
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import convolve_shifts, shift_axes
from verify_transferable_peel_capacity import cutoff


HERE = Path(__file__).resolve().parent
RANKS = (7, 9, 11, 13)
PANELS = 200
SOURCE_PANELS = 200
RECIPROCAL_POLYNOMIAL_DEGREE = 4


@lru_cache(maxsize=None)
def face_integral(head, limit, size):
    """Integrate a product of reciprocal upper polynomials on a simplex."""
    length = limit - size * head
    assert head > 0 and length > 0
    z = length / (head + length)
    poly = [Q(1)] + [Q(0)] * RECIPROCAL_POLYNOMIAL_DEGREE
    power = z
    for j in range(RECIPROCAL_POLYNOMIAL_DEGREE):
        for i in range(j + 1):
            poly[i + 1] -= power * (1 - 2 * (i % 2)) * comb(j, i)
        power *= z
    weighted = [p * factorial(i) for i, p in enumerate(poly)]
    coeff = [Q(1)]
    for _ in range(size):
        out = [Q(0)] * (len(coeff) + RECIPROCAL_POLYNOMIAL_DEGREE)
        for i, p in enumerate(coeff):
            for j, q in enumerate(weighted):
                out[i + j] += p * q
        coeff = out
    integral = sum(p / factorial(size + 1 + i) for i, p in enumerate(coeff))
    assert 0 < integral <= Q(1, factorial(size + 1))
    return integral * integer_power(length, size + 1) / (factorial(size) * integer_power(head, size))


@lru_cache(maxsize=None)
def split_options(left, right, limit, size):
    direct_level = level_range(left, right)[0]
    return mask_options(left, right, limit, size, direct_level), direct_level - limit - RESERVE


def best_face(left, right, rank, first=None, inherited_head=THETA):
    height = 2 + RESERVE - left
    local_head = max(inherited_head, 1 - right)
    best = None
    if first is None:
        head, added = local_head, 0
        fixed_log = 0
    else:
        head, added = first[0], 1
        fixed_log = first[1]
    for size in range(added or 1, rank + 1):
        variable_size = size - added
        if first is None:
            mean = size * height / rank
        else:
            mean = fixed_log + variable_size * (height - fixed_log) / (rank - 1)
        for limit in CUTOFFS:
            if limit <= mean:
                continue
            (level, branch, attached), direct = split_options(left, right, limit, size)
            raised = min(3 * head, direct)
            mask_head = THETA
            if raised > level:
                level, branch, attached = raised, 'local_head_on_short_divisor', 0
                mask_head = head
            if level <= 0:
                continue
            upper = face_integral(head, limit - (head if added else 0), variable_size)
            value = 2 * upper / (level * comb(rank - added, variable_size) * (limit - mean))
            choice = (value, limit, size, level, branch, attached, mask_head)
            if best is None or choice < best:
                best = choice
    assert best is not None, (left, right, rank, first)
    return best


def local_head_choices(left, right, rank, inherited_head):
    head, top = max(inherited_head, 1 - right), (2 + RESERVE - left) / rank
    if head >= top:
        return None, Q(0), []
    single = best_face(left, right, rank, inherited_head=inherited_head)
    bins = []
    adjusted = Q(0)
    for index in range(int(head * SOURCE_PANELS), int(top * SOURCE_PANELS) + 1):
        low = max(head, Q(index, SOURCE_PANELS))
        high = min(top, Q(index + 1, SOURCE_PANELS))
        if low < high:
            choice = best_face(left, right, rank, (low, high))
            bins.append((low, high, choice))
            adjusted += (high - low) * choice[0] / low
    assert bins and bins[0][0] == head and bins[-1][1] == top
    return single, adjusted, bins


def format_choice(choice):
    _, e, j, level, branch, attached, head = choice
    return [str(e), j, str(level), branch, attached, str(head)]


def directed_caps(inherited_head=THETA):
    prior = json.loads((HERE / 'reciprocal_depth_moment_receipt.json').read_text())['bounds']
    panels = {}
    result = {}
    for k in RANKS:
        start = 1 - Q(1, k - 1)
        unconditioned, conditioned, both, bins_used = 0, 0, 0, 0
        for i in range(int(PANELS * start), PANELS):
            a, b = max(start, Q(i, PANELS)), Q(i + 1, PANELS)
            if inherited_head >= XI:
                assert a - inherited_head >= 2 * inherited_head
                first_bank = Q(57, 100) * (b + inherited_head - XI) / inherited_head
            else:
                first_bank = 1 + min(1, max(0, (b - XI) / THETA - 1))
                first_bank += Q(57, 100) * max(0, (b - XI) / THETA - 2)
            weight = (b - a) * first_bank
            single, conditioned_cost, sources = local_head_choices(a, b, k, inherited_head)
            if single is None:
                panels[k, i] = (a, b, None, [], 0)
                continue
            use_sources = conditioned_cost < single[0]
            unconditioned += upper_ticks(weight * single[0])
            conditioned += upper_ticks(weight * conditioned_cost)
            both += upper_ticks(weight * min(single[0], conditioned_cost))
            bins_used += use_sources
            panels[k, i] = (a, b, single, sources if use_sources else [], upper_ticks(weight * min(single[0], conditioned_cost)))
        result[str(k)] = {
            'first_exponent': str(start), 'local_head_upper_ticks': unconditioned,
            'conditioned_upper_ticks': conditioned, 'upper_ticks': both,
            'conditioned_panels_used': bins_used, 'remaining_loss_ticks': prior['old_loss_allowance_ticks'] - both,
        }
    assert result['9']['remaining_loss_ticks'] > 0 and result['11']['upper_ticks'] < SCALE // 10
    return panels, {
        'scale': SCALE, 'depth_cutoffs': result, 'inherited_head': str(inherited_head),
        'initial_loss_allowance_ticks': prior['old_loss_allowance_ticks'],
        'panels': [[k, i, str(a), str(b), format_choice(s) if s else [], ticks,
                    [[str(c0), str(c1), format_choice(c)] for c0, c1, c in sources]]
                   for (k, i), (a, b, s, sources, ticks) in panels.items()],
    }


def low_source_debit(cutoff_head, *, levels=level_range, keep_log_weight=False):
    """Upper Euler costs of the smooth mark and its smaller-source correction."""
    partition = 48
    rho = dickman_enclosure(8 * MESH)[1]
    assert XI <= cutoff_head <= Q(3, 25)
    smooth_charge, correction_charge, least_charge = 0, 0, 0

    @lru_cache(maxsize=None)
    def gap(depth):
        assert depth > 0
        if depth <= 1:
            return 1 / depth
        return Q(rho[int((depth - 1) * MESH)], DENSITY_SCALE) / depth

    for left, right in ((THETA, XI), (XI, cutoff_head)):
        if left == right:
            continue
        dq = (right - left) / partition
        for i in range(partition):
            g0, g1 = left + i * dq, left + (i + 1) * dq
            for j in range(partition):
                b0 = 1 - g1 * (1 - Q(j, partition))
                b1 = 1 - g0 * (1 - Q(j + 1, partition))
                exposed = levels(b0, b1)[0] - g1 - RESERVE
                weight = dq / (partition * g0 * g0)
                log_factor = 1 - g0 * Q(j, partition) if keep_log_weight else Q(1)
                smooth_charge += upper_ticks(weight * log_factor * Q(57, 100) * gap(exposed / g1))
                for t in range(1, partition + 1):
                    if right == XI:
                        marked = g1 + (XI - g1) * Q(t, partition)
                        spend = (exposed - marked) / g1
                        factor = Q(57, 100) * gap(spend) + Q(1, factorial(10))
                        correction_charge += upper_ticks(weight * (XI - g0) * factor / partition)
                    else:
                        marked = XI + (g1 - XI) * Q(t, partition)
                        spend = (exposed - marked) / g1
                        least_charge += upper_ticks(weight * (g1 - XI) * Q(57, 100) * gap(spend) / partition)
    return {'panels_per_axis': partition, 'smooth_charge_upper_ticks': smooth_charge,
            'correction_charge_upper_ticks': correction_charge,
            'least_pivot_charge_upper_ticks': least_charge,
            'combined_upper_ticks': smooth_charge + correction_charge + least_charge}


def toggle_at_mark(N, x, m, r):
    if pulse(r, m):
        return m // r, False
    partner = m * r
    return partner, partner > N


def finite_replay(N, bank, prior):
    W, H, _, ruler, _ = anchor_for_shell(N)
    head, pivots = replay_head(N), cutoff(N, XI)
    counts = Counter()
    sign_bins = Counter()
    intervals = {key: [0, 0] for key in ('direct', 'crossed', 'proper', 'singleton', 'low_source', 'high_source')}
    L = N * N
    U = N * (N + 2)
    shifts = convolve_shifts(shift_axes(N, H, ruler[0]))
    prefix = [0]
    for value in shifts:
        prefix.append(prefix[-1] + value)
    sample = None
    for x, raw in proper_flicker_rows(N, bank).items():
        profile = profile_from_flicker(x, raw)
        if profile[0][0] <= head or any(e != 1 for _, e in profile):
            continue
        labels = tuple(p for p, _ in profile)
        large = tuple(p for p in labels if pivots < p <= N)
        if len(labels) < 2 or not large:
            continue
        i = x - L
        weight = prefix[min(len(shifts), i)] - prefix[max(0, min(len(shifts), i - H))]
        if not weight:
            continue
        marks = {m: depth for m, depth in divisor_rotor_labels(labels) if m <= N}
        direct, crossed, singletons, low = (defaultdict(int) for _ in range(4))
        for m, depth in marks.items():
            if m <= pivots:
                continue
            u, rem = divmod(x, m)
            rank = len(labels) - depth
            sign = 1 - 2 * (rank % 2)
            assert rem == 0 and N < u and pulse(m, x)
            for q in large:
                if not pulse(q, m):
                    continue
                counts['placed_pivot_reads'] += 1
                direct[q] += sign
                r = labels[1] if q == labels[0] else labels[0]
                partner, crossing = toggle_at_mark(N, x, m, r)
                if not crossing:
                    assert partner in marks and abs(marks[partner] - depth) == 1
                    assert pulse(q, partner)
                    counts['cancelled_reads'] += 1
                    if partner == N or m == N:
                        counts['inclusive_cutoff_reads'] += 1
                    continue
                counts['crossing_reads'] += 1
                crossed[q] += sign
                if r <= pivots:
                    assert r == labels[0]
                    low[q] += sign
                    counts['low_source_reads'] += 1
                else:
                    assert labels[0] > pivots
                    counts['raised_head_reads'] += 1
                v, rem = divmod(x, partner)
                assert rem == 0 and v <= N and pulse(r, u)
                assert all(p > N // m for p in labels if pulse(p, u))
                assert integer_power(N, rank) < integer_power(m, rank - 1) * U
                if rank == 1:
                    assert m == q and v == 1 and r > N and sign == -1
                    singletons[q] += sign
                    counts['singleton_reads'] += 1
                else:
                    assert max(labels) <= N
                    counts['proper_crossing_reads'] += 1
                sign_bins[(rank, x % 12, x % 4)] += 1
                if sample is None and sign < 0 and rank > 1:
                    sample = {'x': x, 'W': W, 'm': m, 'q': q, 'r': r, 'u': u, 'v': v,
                              'profile': profile, 'addresses': [lifted_address(W, m, r, 2, y)
                                                                 for y in (x - 1, x)]}
        for q in large:
            assert direct[q] == crossed[q]
            proper = crossed[q] - singletons[q]
            if labels[-1] > N:
                assert proper == 0
            score_ticks(direct[q], q, weight, intervals['direct'])
            score_ticks(crossed[q], q, weight, intervals['crossed'])
            score_ticks(proper, q, weight, intervals['proper'])
            score_ticks(singletons[q], q, weight, intervals['singleton'])
            score_ticks(low[q], q, weight, intervals['low_source'])
            score_ticks(crossed[q] - low[q], q, weight, intervals['high_source'])
    assert intervals['direct'] == intervals['crossed'] == prior['interval_numerators']['reciprocal']
    assert counts['cancelled_reads'] % 2 == 0
    assert counts['proper_crossing_reads'] + counts['singleton_reads'] == counts['crossing_reads']
    assert sample is not None
    return {'N': N, 'W': W, 'H': H, 'head': head, 'factorial_ruler': ruler, 'counts': dict(counts),
            'denominator': prior['denominator'], 'signed_log_ticks': intervals,
            'reciprocal_depth_and_phase_bins': [[*key, count] for key, count in sorted(sign_bins.items())],
            'sample': sample}


def reciprocal_polynomial_controls():
    count = 0
    for z in (Q(1, 4), Q(1, 2), Q(3, 4), Q(99, 100)):
        for i in range(65):
            t = Q(i, 64)
            partial = sum(integer_power(z * (1 - t), j) for j in range(RECIPROCAL_POLYNOMIAL_DEGREE))
            bracket = 1 - z * t * partial
            assert 0 < (1 - z) / (1 - z + z * t) <= bracket <= 1
            count += 1
    return count


def build_control(rank, axis, bit_sizes, panels, inherited_head=THETA):
    carriers = []
    minimum = 0
    for i, bits in enumerate(bit_sizes, start=1):
        seed = 1 << bits
        p, certificate = proth_near(max(minimum, seed + i * (seed // 32)))
        minimum = p + 1
        carriers.append((p, certificate))
    u = prod(p for p, _ in carriers)
    m, q_cert = proth_near(1 << int(Q(u.bit_length() - 1) * axis / (2 - axis)))
    x = m * u
    N = isqrt(x)
    assert N * N < x <= N * (N + 2) and m <= N
    W, next_prime = next_width(N)
    H = W * (N // W)
    k, F, R = factorial_ruler(N)
    F_lo, F_hi = log_ratio(F, 1)
    R_lo, R_hi = log_ratio(F + R, F)
    lo, hi = F_lo + R_lo, F_hi + R_hi
    shift = max(0, x - N * N - H)
    assert shift <= sum(j - 1 for j in shift_axes(N, H, k))
    start = N * N + shift
    assert start < x <= start + H <= N * (N + 2)
    cofactor = tuple(sorted(p for p, _ in carriers))
    r = cofactor[0]
    assert len(set(cofactor) | {m}) == rank + 1
    assert not below_power(r, N, THETA) and not below_power(m, N, XI)
    certificates = sorted([*carriers, (m, q_cert)])
    for p, (odd, shift_bits, base) in certificates:
        assert 1 <= odd < (1 << shift_bits) and odd % 2 == 1
        assert p == odd * (1 << shift_bits) + 1
        assert modular_power(base, (p - 1) // 2, p) == p - 1
        assert p <= N and p * p < x and pulse(p, x) and not pulse(p * p, x)
    assert tuple(profile_from_flicker(x, sorted((*cofactor, m)))) == tuple((p, 1) for p, _ in certificates)
    partner, crossing = toggle_at_mark(N, x, m, r)
    assert partner == m * r and x // partner == u // r and pulse(partner, x)
    v = u // r
    addresses = [lifted_address(W, m, r, 2, z) for z in (start, x - 1, x, start + H)]
    phase_off = addresses[1]['m_quotient_remainder'][1]
    assert addresses[1]['lifted_face'][1] == m * r - 1 != phase_off
    assert addresses[2]['lifted_face'] == [v, 0]
    base = {'N': N, 'N_bits': N.bit_length(), 'W': W, 'H': H, 'next_prime': next_prime,
            'm': m, 'r': r, 'u': u, 'v': v, 'rank': rank, 'factorial_ruler': [k, F, R],
            'crossing': crossing, 'addresses': addresses, 'prime_certificates': certificates,
            'cofactor_rotor_mod12_mod4': [rank % 4, u % 12, u % 4], 'phase_off_remainder': phase_off}
    if not crossing:
        assert m * r <= N and pulse(m * r, x) and v > N
        assert (1 - 2 * (rank % 2)) + (1 - 2 * ((rank - 1) % 2)) == 0
        base['paired_signs'] = [-1, 1]
        return base
    assert v <= N and min(cofactor) > N // m
    assert integer_power(N, rank) < integer_power(m, rank - 1) * N * (N + 2)
    chosen = next((entry for (test_rank, _), entry in panels.items() if test_rank == rank
                   and not below_power(m, N, entry[0]) and below_power(m, N, entry[1])), None)
    assert chosen is not None
    a, b, choice, selected, _ = chosen
    local_head = max(inherited_head, 1 - b)
    assert not below_power(r, N, local_head)
    source_bin = None
    if selected:
        source_bin = next((entry for entry in selected if below_power(r, N, entry[1])), None)
        assert source_bin is not None
        choice = source_bin[2]
    _, limit, size, room, branch, attached, mask_head = choice
    total = 2 + RESERVE - a
    assert Q(log_ratio(u, 1)[1], lo) < total
    if source_bin:
        c0, c1, _ = source_bin
        assert not below_power(r, N, c0) and below_power(r, N, c1)
        mean = c1 + (size - 1) * (total - c1) / (rank - 1)
        faces = ((r, *s) for s in combinations(cofactor[1:], size - 1))
        target = comb(rank - 1, size - 1) * (limit - mean)
    else:
        faces = combinations(cofactor, size)
        target = comb(rank, size) * (limit - size * total / rank)
    assert target > 0
    lower, accepted, rejected = Q(0), 0, 0
    sample = None
    for face in faces:
        d = prod(face)
        d_lo, d_hi = log_ratio(d, 1)
        if d_lo > limit * hi or (d_hi > limit * lo and not below_power(d, N, limit)):
            rejected += 1
            continue
        accepted += 1
        lower += max(0, limit - Q(d_hi, lo))
        assert pulse(d, u) and pulse(m * d, x)
        e, rem = divmod(x, m * d)
        assert rem == 0 and all(not pulse(p, e) for p in face)
        if sample is None:
            assert below_power(2, N, mask_head) and Q(log_ratio(2, 1)[1], lo) < room
            sample = {'sources': face, 'modulus': m * d, 'cofactor': e,
                      'carry_axes_with_mask_2': replay_carry(branch, attached, face, m, N, lo, hi),
                      'reads': [lifted_address(W, m, d, 2, y) for y in (x - 1, x)]}
    assert lower >= target and sample is not None
    base.update({'a_panel': [str(a), str(b)], 'local_head_exponent': str(local_head),
                 'least_source_bin': [str(c0), str(c1)] if source_bin else [], 'selected_parameters': format_choice(choice),
                 'checked_faces': accepted, 'product_rejections': rejected, 'subset_sample': sample,
                 'moment_lower_ticks': int(SCALE * lower), 'moment_target_upper_ticks': upper_ticks(target)})
    return base


def low_source_controls():
    out = []
    for sizes in ((61, 74, 891, 974), (85, 95, 900, 920)):
        bank = [proth_near(1 << (size * 900 // 1000)) for size in sizes]
        p, s, big, v = (entry[0] for entry in bank)
        x = p * s * big * v
        N = isqrt(x)
        assert N * N < x <= N * (N + 2) and p < s < big < v <= N
        for u, (odd, shift_bits, base) in bank:
            assert 1 <= odd < (1 << shift_bits) and odd % 2 == 1
            assert u == odd * (1 << shift_bits) + 1
            assert modular_power(base, (u - 1) // 2, u) == u - 1
            assert u * u < x and pulse(u, x) and not pulse(u * u, x)
        W, next_prime = next_width(N)
        if sizes[0] == 61:
            q, r, m = big, p, s * big
            assert not below_power(r, N, THETA)
            assert below_power(s, N, XI) and not below_power(q, N, XI)
            assert prod(u for u, _ in bank if pulse(u, m) and not below_power(u, N, XI)) == m // s == q
            foot = lifted_address(W, r * v, s, 2, x)
            assert foot['m_quotient_remainder'] == [m, 0] and foot['lifted_face'] == [q, 0]
        else:
            q, r, m = p, s, p * big
            assert not below_power(q, N, XI) and below_power(r, N, Q(1, 10))
            foot = lifted_address(W, r * v, q, 2, x)
            assert foot['m_quotient_remainder'] == [m, 0] and foot['lifted_face'] == [big, 0]
        assert m <= N < m * r and N < r * v and divmod(x, m * r) == (v, 0)
        out.append({'N': N, 'W': W, 'next_prime': next_prime, 'q': q, 'r': r, 'm': m, 'v': v,
                    'signed_cofactor': 1, 'prime_certificates': bank, 'read': foot})
    return out


def main():
    panels, bounds = directed_caps()
    print(json.dumps({'directed': bounds['depth_cutoffs']}, sort_keys=True), flush=True)
    plan = ((9, Q(86, 100), (91,) * 9), (9, Q(9, 10), (94,) * 9),
            (9, Q(19, 20), (56,) * 6 + (152,) * 3), (11, Q(73, 80), (106,) * 11))
    controls = [build_control(rank, axis, bit_sizes, panels) for rank, axis, bit_sizes in plan]
    assert not controls[0]['crossing'] and all(control['crossing'] for control in controls[1:])
    assert any(control.get('least_source_bin') for control in controls)
    assert any(control.get('product_rejections', 0) for control in controls)
    joint = []
    for head in (XI, Q(1, 10), Q(23, 200)):
        high_panels, high = directed_caps(head)
        low = low_source_debit(head)
        loss = low['combined_upper_ticks']
        for outcome in high['depth_cutoffs'].values():
            outcome['joint_upper_ticks'] = outcome['upper_ticks'] + loss
            outcome['joint_remaining_loss_ticks'] = outcome['remaining_loss_ticks'] - loss
        if head == XI:
            assert high['depth_cutoffs']['9']['joint_remaining_loss_ticks'] > 3 * SCALE // 4
            adaptive = sum(data[-1] for (rank, _), data in high_panels.items()
                           if (rank == 7 and data[1] <= Q(7, 8)) or (rank == 9 and data[0] >= Q(7, 8)))
            high['adaptive_7_9'] = {'switch': '7/8', 'upper_ticks': adaptive,
                                    'joint_remaining_loss_ticks': high['initial_loss_allowance_ticks'] - adaptive - loss}
            controls.extend([build_control(9, Q(9, 10), (94,) * 9, high_panels, head),
                             build_control(11, Q(73, 80), (106,) * 11, high_panels, head)])
        joint.append({'head': str(head), 'low_source': low, 'high_crossings': high})
    low_controls = low_source_controls()
    prior = json.loads((HERE / 'high_pivot_short_reciprocal_receipt.json').read_text())['shells']
    bank = source_bank(SHELLS[-1])
    shells = [finite_replay(N, bank, row) for N, row in zip(SHELLS, prior, strict=True)]
    native = {name: sum(s['counts'].get(name, 0) for s in shells) for name in
              ('placed_pivot_reads', 'cancelled_reads', 'crossing_reads', 'singleton_reads', 'proper_crossing_reads',
               'low_source_reads', 'raised_head_reads')}
    native.update({'marked_reciprocal_subset_pulses': sum(c.get('checked_faces', 0) for c in controls),
                   'faces_clipped_by_product': sum(c.get('product_rejections', 0) for c in controls),
                   'phase_off_mismatches': len(controls), 'low_source_transfer_controls': len(low_controls)})
    assert all(native.values())
    receipt = {'all_checks_ok': True, 'native_operator_receipts': native, 'bounds': bounds, 'joint_budgets': joint,
               'finite_shells': shells, 'construction_controls': controls,
               'low_source_transfer_controls': low_controls,
               'rational_envelope_checks': reciprocal_polynomial_controls()}
    (HERE / 'reciprocal_source_crossing_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'native': native, 'controls': [
        [c['N_bits'], c['rank'], c['crossing'], c.get('least_source_bin', [])] for c in controls]}, sort_keys=True))


if __name__ == '__main__':
    main()
