#!/usr/bin/env python3
"""Read all factor placements and both quintet signs on the same Flicker grid."""

from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json

from probe_native_wave_turnover import pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_cubic_reciprocal_pivot import replay_head
from verify_joint_prime_placement import (
    NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR, NEGATIVE_PIVOT_TOP,
    SHORT_AXIS_CAP, VAUGHAN_CUTS, XI, interval, outer_sign, prime_side_reads,
)
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_pivot_density_balance import modular_power
from verify_reciprocal_depth_moment import SCALE, SHELLS, lifted_address
from verify_reciprocal_least_pair_balance import paired_faces, rotor
from verify_reciprocal_signed_credit import improved_levels
from verify_reciprocal_stationary_carry import proth_near
from verify_rotor_extended_pairs import profile_from_flicker
from verify_smoothed_shadow_pairing import log_ratio
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes
from verify_vaughan_type_two_carry import (
    COVERED, LONG, TRIANGULAR, axes_for, marks, placed_axes, power_le,
)


HERE = Path(__file__).resolve().parent
FIRST_AXIS = Q(401, 500)
RESERVE = Q(1, 10000)
OWNER_RESERVE = Q(1, 1000)
TRIANGULAR_WIDE = Q(9979, 10000)
UNIFORM_CUT = Q(60726, 50000)
GRID = 1000
MIXED_EDGES = (XI, Q(9, 100), Q(7, 50), Q(3, 20))


@lru_cache(maxsize=2048)
def cutoff(N, level):
    power = integer_power(N, level.numerator)
    order = level.denominator
    high = 1 << ((power.bit_length() + order - 1) // order)
    low = high // 2
    while low + 1 < high:
        middle = (low + high) // 2
        if integer_power(middle, order) <= power:
            low = middle
        else:
            high = middle
    assert integer_power(low, order) <= power < integer_power(high, order)
    return low


def subset_products(labels):
    parts = [1]
    for label in labels:
        parts += [label * part for part in parts]
    return parts


def largest_axis(labels, high, low):
    candidates = ((p, bit) for bit, p in enumerate(subset_products(labels)) if low <= p <= high)
    p, bit = max(candidates, default=(0, 0))
    return p, tuple(i for i in range(len(labels)) if bit & (1 << i))


def total_level(p):
    return p + improved_levels(p, p)[0]


def reciprocal_pair_integral(y, lo, hi, upper):
    if hi <= lo:
        return Q(0)
    ratio = hi * (y - lo) / (lo * (y - hi))
    ticks = log_ratio(ratio.numerator, ratio.denominator)[upper]
    return Q(ticks, SCALE) / y


def mixed_type_one_mean(qr_panels=12, y_panels=96):
    """Directed Euler integrals in y=log_N(a*b), with the last exponent clipped."""
    a0, a1, b0, b1 = MIXED_EDGES
    da, db = (a1 - a0) / qr_panels, (b1 - b0) / qr_panels
    counts = {}
    for kind in ('negative', 'positive_rp', 'positive_ap'):
        low_sum = high_sum = 0
        for i in range(qr_panels):
            al, ah = a0 + i * da, a0 + (i + 1) * da
            for j in range(qr_panels):
                bl, bh = b0 + j * db, b0 + (j + 1) * db
                gamma_lo, gamma_hi = al + bl, ah + bh
                if kind == 'negative':
                    outer_lo, outer_hi = 1 - gamma_hi, LONG - bl
                    inner_lo, inner_hi = 1 - gamma_lo, LONG - bh
                else:
                    outer_lo, outer_hi = 1 - ah, LONG
                    inner_lo, inner_hi = 1 - al, LONG
                dy = (outer_hi - outer_lo) / y_panels
                for k in range(y_panels):
                    yl, yh = outer_lo + k * dy, outer_lo + (k + 1) * dy
                    inner_len = max(0, min(inner_hi, yh) - max(inner_lo, yl))
                    slo, shi = max(bl, 2 * yl + gamma_lo - 2), max(bh, 2 * yh + gamma_hi - 2)
                    elo, ehi = yl / 2, yh / 2
                    if kind == 'positive_ap':
                        elo = min(elo, yl + gamma_lo - 1)
                        ehi = min(ehi, yh + gamma_hi - 1)
                    lower = reciprocal_pair_integral(yh, shi, elo, False)
                    upper = reciprocal_pair_integral(yl, slo, ehi, True)
                    low_sum += int(SCALE * lower * da * db * inner_len * 4
                                   / (ah * bh * (2 - gamma_lo - yl)))
                    bound = SCALE * upper * da * db * dy * 4 / (al * bl * (2 - gamma_hi - yh))
                    high_sum -= (-bound) // 1
        counts[kind] = [low_sum, high_sum]
    low = counts['positive_rp'][0] + counts['positive_ap'][0] - counts['negative'][1]
    high = counts['positive_rp'][1] + counts['positive_ap'][1] - counts['negative'][0]
    return {'qr_panels': qr_panels, 'y_panels': y_panels, 'channels': counts, 'joint': [low, high]}


def finite_gates(N):
    caps = tuple(cutoff(N, level) for level in (LONG, SHORT_AXIS_CAP, 4 * TRIANGULAR))
    wide_triangle = cutoff(N, 4 * TRIANGULAR_WIDE)
    first = cutoff(N, FIRST_AXIS) + 1
    axis_boundaries, product_boundaries, owner_boundaries = [], [], []
    for step in range(int(GRID * FIRST_AXIS), int(GRID * LONG) + 1):
        p = Q(step, GRID)
        total = (GRID * (total_level(p) - RESERVE)) // 1
        axis_boundaries.append(cutoff(N, p) + 1)
        product_boundaries.append(cutoff(N, Q(total, GRID)))
        paid_total = (GRID * (total_level(p) - OWNER_RESERVE)) // 1
        owner_boundaries.append(cutoff(N, Q(paid_total, GRID)))
    assert axis_boundaries == sorted(axis_boundaries)
    assert product_boundaries == sorted(product_boundaries)
    assert owner_boundaries == sorted(owner_boundaries)

    def accepts(P, M, owner_safe=False):
        if not first <= P <= caps[0]:
            return False
        assert M % P == 0
        Qaxis = M // P
        index = bisect_right(axis_boundaries, P) - 1
        triangle = caps[2] if owner_safe else wide_triangle
        bound = owner_boundaries[index] if owner_safe else product_boundaries[index]
        return Qaxis <= caps[1] or M * M * M * Qaxis <= triangle or M <= bound

    return caps, first, accepts


def address(W, x, P, M):
    assert P > 0 and M % P == 0
    Qaxis = M // P
    before, hit = [lifted_address(W, P, Qaxis, 1, y) for y in (x - P, x)]
    assert pulse(P, x - P) == pulse(P, x) == 1
    assert [pulse(M, read['x']) for read in (before, hit)] == [0, 1]
    assert before['lifted_face'][1] == M - P and hit['lifted_face'][1] == 0
    return {'long': P, 'attached': Qaxis, 'read': [before, hit]}


def logarithms(N):
    k, anchor, rem = factorial_ruler(N)
    left, right = log_ratio(anchor, 1), log_ratio(N, anchor)
    nlo, nhi = left[0] + right[0], left[1] + right[1]
    assert nlo > 0

    @lru_cache(maxsize=None)
    def exponent(value):
        lo, hi = log_ratio(value, 1)
        return Q(lo, nhi), Q(hi, nlo)

    return (k, anchor, rem), exponent


def controls():
    out = {}
    for tag, sizes, v_bits in (
        ('all_split_gain', (170, 180, 275, 405, 50, 240), 680),
        ('all_split_gap', (350, 351, 352, 953, 81, 345), 1568),
    ):
        certs = [proth_near(1 << bits) for bits in sizes]
        labels = tuple(value for value, _ in certs)
        assert len(set(labels)) == 6
        for prime, (lead, shift, base) in certs:
            assert prime == (lead << shift) + 1 and lead % 2 and 0 < lead < 1 << shift
            assert modular_power(base, (prime - 1) // 2, prime) == prime - 1
        q, r, s, t, a, c = labels
        B, M, v = r * s * t, prod(labels), 1 << v_bits
        K = q * B
        x = M * v
        N, W = isqrt(x), 30030
        assert q < r < s < t < a * c * v <= N and N * N < x <= N * (N + 2)
        assert not power_le(N, q, XI) and power_le(N, q, NEGATIVE_PIVOT_TOP)
        assert power_le(N, B, NEGATIVE_AXIS_TOP) and not power_le(N, K, NEGATIVE_MODULUS_FLOOR)
        assert all(not power_le(N, value, level) for value, level in zip((a, c), VAUGHAN_CUTS))
        assert all(pulse(p, x) == 1 and pulse(p * p, x) == 0 for p in labels)
        ruler, exponent = logarithms(N)

        def below(value, level):
            lo, hi = exponent(value)
            if hi <= level:
                return True
            return lo <= level and power_le(N, value, level)

        P, bit = max((p, bit) for bit, p in enumerate(subset_products(labels))
                     if not below(p, FIRST_AXIS) and below(p, LONG))
        chosen = tuple(i for i in range(len(labels)) if bit & (1 << i))
        old = max(p for p, _ in axes_for(B, q, a, c) if below(p, LONG))
        plo, phi = exponent(P)
        mlo, mhi = exponent(M)
        old_hi = exponent(old)[1]
        assert mlo > max(total_level(old_hi), old_hi + SHORT_AXIS_CAP)
        assert mlo > max(exponent(B)[1] + SHORT_AXIS_CAP, TRIANGULAR + phi / 4)
        if tag == 'all_split_gain':
            assert 4 not in chosen and mhi < total_level(plo) - OWNER_RESERVE
            assert mlo > Q(1319, 1000) and exponent(v)[1] < Q(681, 1000)
        else:
            assert phi < Q(869, 1000) and mlo > max(total_level(phi), phi + SHORT_AXIS_CAP)
            assert mlo > Q(12159, 10000)
        out[tag] = {'N': N, 'ruler': ruler, 'W': W, 'labels': labels, 'proth': certs, 'v': v,
                    'long_factor_indices': chosen, 'bundled_long': old,
                    'modulus_exponent': [str(mlo), str(mhi)],
                    'long_exponent': [str(plo), str(phi)],
                    'cofactor_exponent': list(map(str, exponent(v))),
                    'raw_total_exponent_ceiling': str(max(total_level(phi), phi + SHORT_AXIS_CAP)),
                    'address': address(W, x, P, M)}
    return out


def type_one_channels(N, hits, weight, edges, cap):
    qlo, qhi, rlo, rhi = edges
    result = defaultdict(Counter)
    counts = Counter()
    for x, raw in hits.items():
        if len(raw) < 4 or raw[0] > qhi:
            continue
        w = weight(x)
        if not w:
            continue
        profile = None
        for q, r, a, b in combinations(raw, 4):
            if not (qlo < q <= qhi and rlo < r <= rhi):
                continue
            f = outer_sign(N, q, r, a, b)
            K = q * r * a * b
            if not f or K <= N or K * b > N * N:
                continue
            P = r * a * b if f < 0 else a * b
            D = cap[1] // (q * r)
            if P > cap[0] or not D:
                continue
            if profile is None:
                profile = profile_from_flicker(x, raw)
            labels = (q, r, a, b)
            rest = tuple((p, e - (p in labels)) for p, e in profile if e > (p in labels))
            u = x // K
            assert b < u <= N and 1 <= D and q * P > N
            assert prod(p for p, e in rest for _ in range(e)) == u
            exact, ((head, tail),) = prime_side_reads(u, rest, (D,))
            sign = 'negative' if f < 0 else 'positive'
            counts[sign] += 1
            for name, coeffs in (('Lambda', exact), ('Type_I', head), ('tail', tail)):
                for p, coefficient in coeffs.items():
                    result[sign, name][p] += 2 * f * w * coefficient
    for sign in ('negative', 'positive'):
        exact, head, tail = (result[sign, name] for name in ('Lambda', 'Type_I', 'tail'))
        assert all(exact[p] == head[p] + tail[p] for p in exact.keys() | head.keys() | tail.keys())
    return {'counts': counts, 'weights': '2 f_N w_N times log of terminal prime factors',
            'signed': [[*key, interval(vals)] for key, vals in sorted(result.items())]}


def mixed_box(N, W, H, axes, hits, weight, first, caps, accepts, previous):
    qlo, qhi, rlo, rhi = (cutoff(N, level) for level in MIXED_EDGES)
    Z = replay_head(N)
    seen, lane_score, examples = Counter(), defaultdict(Counter), {}
    pair_counts = Counter()
    all_signed = defaultdict(Counter)
    for x, raw in hits.items():
        if len(raw) != 5 or prod(raw) != x or raw[0] <= Z:
            continue
        w = weight(x)
        if not w:
            continue
        q, r, a, b, p = raw
        coin = outer_sign(N, q, r, a, b)
        if not coin:
            continue
        sign = 'negative' if coin < 0 else 'positive'
        for s in raw:
            if s > qlo:
                all_signed[sign][s] += 2 * coin * w
        if not (qlo < q <= qhi and rlo < r <= rhi):
            continue
        for prime in raw:
            assert not any(pulse(t, prime) for t in range(2, isqrt(prime) + 1))
        pair_counts[q, r] += 1
        assert w == address_weight(x, N * N, H, axes)
        assert 2 * coin == sum(f[-1] for f in paired_faces(N, tuple(raw)))
        B, K = r * a * b, q * r * a * b
        assert (sign == 'negative' and K <= q * N) or (sign == 'positive' and K > r * N)
        common_axis = B if sign == 'negative' else a * b
        assert K % common_axis == 0 and N < q * common_axis and common_axis <= N
        assert K // common_axis == (q if sign == 'negative' else q * r)
        axis, indices = largest_axis((q, r, a, b), caps[0], first)
        baseline = caps[0] >= B >= first and accepts(B, K)
        full = bool(axis and accepts(axis, K))
        assert not baseline or full
        # A fixed rectangle also has to keep its last prime above b and at most N.
        fixed_carrier = K > N and K * b <= N * N
        D = caps[1] // (q * r)
        type_one = fixed_carrier and common_axis <= caps[0] and D > 0
        if type_one:
            assert K * D // common_axis <= caps[1] and accepts(common_axis, K * D)
        assert not type_one or full
        routes = [('physical', True), ('bundled', baseline), ('all_splits', full),
                  ('unplaced', not full), ('type_one_full_prefix', type_one)]
        for placement, keep in routes:
            if keep:
                seen[placement, sign] += 1
                for s in raw:
                    if s > qlo:
                        lane_score[placement, sign, x % 12, x % 4][s] += 2 * coin * w
        if full and sign not in examples:
            examples[sign] = {'labels': raw, 'coefficient': coin, 'axis_indices': indices,
                              'type_one_full_prefix': type_one, 'common_axis': common_axis,
                              'D': D, 'address': address(W, x, axis, K)}
    for sign, face in (('negative', [1, 2]), ('positive', [2, 1])):
        bounds = interval(all_signed[sign])
        old_tiers = [v for key, _, v in previous['signed_qr_mod12_chiral'] if key == face]
        summed = [sum(v[i] for v in old_tiers) for i in range(2)]
        # Binning directed endpoints before adding may widen their interval.
        assert summed[0] <= bounds[0] <= bounds[1] <= summed[1]
    parts = {}
    for route in ('physical', 'bundled', 'all_splits', 'unplaced', 'type_one_full_prefix'):
        pos, neg = Counter(), Counter()
        for (tag, sign, mod12, chiral), values in lane_score.items():
            if tag == route:
                (pos if sign == 'positive' else neg).update(values)
        net = pos.copy()
        net.update(neg)
        parts[route] = {'positive': interval(pos), 'negative': interval(neg), 'net': interval(net),
                        'rows': {sign: seen[route, sign] for sign in ('negative', 'positive')}}
    return {'pairs': [[*k, v] for k, v in sorted(pair_counts.items())],
            'tracks': parts, 'examples': examples,
            'type_one_convolution': type_one_channels(N, hits, weight, (qlo, qhi, rlo, rhi), caps),
            'rails': [[*k, interval(v)] for k, v in sorted(lane_score.items())]}


def replay(N, bank, previous):
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, ruler[0])
    offsets = [0]
    for value in convolve_shifts(axes):
        offsets.append(offsets[-1] + value)
    L, end = N * N, len(offsets) - 1

    def weight(x):
        z = x - L
        return offsets[min(end, z)] - offsets[min(end, max(0, z - H))]

    caps, first, accepts = finite_gates(N)

    @lru_cache(maxsize=65536)
    def fixed_axis(quad, c):
        return largest_axis((*quad, c), caps[0], first)[0]

    covered = cutoff(N, COVERED)
    wide_covered = cutoff(N, UNIFORM_CUT)
    qlo, qhi, bcap, kfloor = (cutoff(N, level) for level in
        (XI, NEGATIVE_PIVOT_TOP, NEGATIVE_AXIS_TOP, NEGATIVE_MODULUS_FLOOR))
    cuts = (tuple(cutoff(N, level) for level in VAUGHAN_CUTS), (2, 3))
    counts = [Counter() for _ in cuts]
    scores = [defaultdict(Counter) for _ in cuts]
    examples = {}
    hits = proper_flicker_rows(N, bank)
    for x, raw in hits.items():
        if len(raw) < 4 or not any(qlo < p <= qhi for p in raw[:-3]):
            continue
        w = weight(x)
        if not w:
            continue
        profile = profile_from_flicker(x, raw)
        for quad in combinations(raw, 4):
            q, r, s, t = quad
            B = r * s * t
            K = q * B
            if not qlo < q <= qhi or B > bcap or K <= kfloor:
                continue
            cofactor = tuple((p, depth - (p in quad)) for p, depth in profile if depth > (p in quad))
            assert prod(p for p, depth in cofactor for _ in range(depth)) * K == x
            for (A, C), ledger, signed in zip(cuts, counts, scores, strict=True):
                for a, c, p, rank, depth in marks(cofactor, A, C):
                    M = K * a * c
                    bundled = max(P for P, _ in axes_for(B, q, a, c) if P <= caps[0])
                    old = placed_axes(N, B, q, a, c, caps, covered)
                    long, chosen = largest_axis((*quad, a, c), caps[0], first)
                    assert long >= bundled
                    if old:
                        assert accepts(bundled, M)
                        label = 'baseline'
                    elif accepts(bundled, M):
                        label = 'same_grouping_wider_level'
                    elif accepts(long, M):
                        label = 'all_factor_gain'
                    else:
                        label = 'retained'
                    # Both original exponents on the marked factors follow
                    # their specified lower cuts for index 0.
                    if (A, C) == cuts[0] and M <= wide_covered:
                        assert label != 'retained'
                    ledger[label] += 1
                    signed[label][p] += w * rotor(rank)
                    if not old and accepts(fixed_axis(quad, c), M, owner_safe=True):
                        assert label != 'retained'
                        ledger['added_owner_prefix_marks'] += 1
                        signed['added_owner_prefix'][p] += w * rotor(rank)
                    if not old and depth == 1 and pulse(p * p, x) == 0:
                        trial, _ = largest_axis((*quad, A, c), caps[0], first)
                        if not placed_axes(N, B, q, A, c, caps, 0):
                            ledger['old_exception_marks'] += 1
                            if accepts(trial, K * A * c):
                                ledger['recovered_exception_marks'] += 1
                            if accepts(fixed_axis(quad, c), K * A * c, owner_safe=True):
                                ledger['recovered_owner_prefix_exception_marks'] += 1
                    if label == 'all_factor_gain' and label not in examples:
                        assert w == address_weight(x, L, H, axes)
                        examples[label] = {'labels': (*quad, a, c), 'indices': chosen, 'depth': depth,
                                           'bundled_long': bundled, 'address': address(W, x, long, M)}
    return {'N': N, 'H': H, 'W': W, 'factorial_ruler': ruler, 'denominator': H * prod(axes) * SCALE,
            'cuts': cuts, 'type_two': [{'marks': ledger, 'signed': {k: interval(v) for k, v in score.items()}}
                                       for ledger, score in zip(counts, scores, strict=True)],
            'type_two_examples': examples,
            'mixed_eq170': mixed_box(N, W, H, axes, hits, weight, first, caps, accepts, previous)}


def main():
    examples = controls()
    mean = mixed_type_one_mean()
    path = HERE / 'joint_prime_placement_receipt.json'
    prior = json.loads(path.read_text())['shells']
    bank = source_bank(SHELLS[-1])
    shells = [replay(N, bank, old) for N, old in zip(SHELLS, prior, strict=True)]
    largest = shells[-1]['mixed_eq170']
    assert [v[:2] for v in largest['pairs']] == [[3, 7]]
    assert sum(r['marks']['all_factor_gain'] for shell in shells for r in shell['type_two']) > 0
    native = {'placement_controls': len(examples),
              'independent_pair_reads': sum(v[-1] for shell in shells for v in shell['mixed_eq170']['pairs']),
              'all_factor_gain': sum(r['marks']['all_factor_gain'] for shell in shells for r in shell['type_two']),
              'owner_prefix_gain': sum(r['marks']['added_owner_prefix_marks']
                                       for shell in shells for r in shell['type_two'])}
    out = {'all_checks_ok': True, 'native_operator_receipts': native, 'shells': shells, 'controls': examples,
           'axis_grid': GRID, 'extra_carry_reserve': str(RESERVE), 'uniform_exponent': str(UNIFORM_CUT),
           'owner_prefix_reserve': str(OWNER_RESERVE), 'signed_type_one_mean': mean}
    (HERE / 'vaughan_factor_axes_receipt.json').write_text(json.dumps(out, indent=2, sort_keys=True) + '\n')
    print(json.dumps(native, sort_keys=True))


if __name__ == '__main__':
    main()

