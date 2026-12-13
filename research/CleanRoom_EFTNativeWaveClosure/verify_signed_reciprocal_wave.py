#!/usr/bin/env python3
"""Check the signed reciprocal fold and phase-resolved wave expiration."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, independently_prime, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_full_proper_source_fold import cutoff_wave, positive_log_bracket, sharp_complement
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import ceil_div, log_ratio
from verify_triangular_high_modulus import address_weight


HERE = Path(__file__).resolve().parent
SHELLS = ((2350, 210, 11), (20887, 210, 11), (30030, 2310, 13),
          (117091, 2310, 13), (510510, 30030, 17))


def wave_replay(L, U, A, delta, lanes, rows, primes):
    first = ceil_div(L + 1 - delta, A)
    stop = (U + 1 - delta) // A
    counts = []
    for j in range(first, stop):
        start = j * A + delta
        clear = 0
        for r in lanes:
            x = start + (r - delta) % A
            sources = rows.get(x, ())
            if sources:
                p = sources[0]
                u, rem = divmod(x, p)
                assert rem == 0 and pulse(p, x) and p <= u
            else:
                clear += 1
        assert clear == bisect_left(primes, start + A) - bisect_left(primes, start)
        counts.append(clear)
    dead = [j for j, k in enumerate(counts, first) if k == 0]
    adjacent = sum(k == l == 0 for k, l in zip(counts, counts[1:]))
    max_gap = single_checks = dual_checks = 0
    for p, q in zip(primes, primes[1:]):
        a = max(first, ceil_div(p + 1 - delta, A))
        b = min(stop, (q - delta) // A)
        assert all(counts[j - first] == 0 for j in range(a, b))
        if first * A + delta <= p + 1 and q <= stop * A + delta:
            max_gap = max(max_gap, q - p)
            if not dead:
                assert q - p <= 2 * A - 2
                single_checks += 1
            if not adjacent:
                assert q - p <= 3 * A - 2 + A % 2
                dual_checks += 1
    return {'width': A, 'offset': delta, 'first': first, 'end_index_exclusive': stop,
            'first_dead_in_clip': dead[0] if dead else None, 'dead': len(dead),
            'adjacent_dead_pairs': adjacent, 'max_prime_gap_within_certified_clip': max_gap,
            'single_gap_checks': single_checks, 'dual_gap_checks': dual_checks}


def smooth_reciprocal(x, q, r, labels, bottom, top, weight):
    smoothed = (0, 0)
    edge_scores = [0, 0]
    for v, rank in divisor_rotor_labels(labels[1:-1]):
        a = r * v
        b = q * a
        u, rem = divmod(x, b)
        assert rem == 0 and pulse(b, x)
        sign = 2 * (rank % 2) - 1
        for start, stop in ((a, b), (u, q * u)):
            if rank % 2 == 1 and a > top:
                assert stop <= bottom or top < start
            for i, cutoff in enumerate((bottom, top)):
                edge_scores[i] += sign * (start <= cutoff < stop)
            smoothed = add_interval(smoothed, sign, *weight(stop))
            smoothed = add_interval(smoothed, -sign, *weight(start))
    return smoothed, edge_scores


def signed_stage(N, W, step, bank, widths):
    L, U = N * N, N * N + 2 * N
    H = W * step
    M = (2 * N - H) // 2 + 1
    T, q_bound = power_cutoff(N, 999, 1000), power_cutoff(N, 350, 1000)
    credit_cut = power_cutoff(N, 992, 1000)
    assert N < 1 << 32  # The experimental small-hit exponent is less than 1/32.
    lanes = set(widths[W])
    rows = proper_flicker_rows(N, bank)
    primes = [x for x in range(L + 1, U + 1) if x not in rows]
    for i in range(0, len(primes), max(1, len(primes) // 12)):
        assert independently_prime(primes[i])
    rung, anchor, remainder = factorial_ruler(N)
    log_ticks = add_interval(positive_log_bracket(anchor), 1, *log_ratio(N, anchor))
    bottom, top, smooth_weight = cutoff_wave(N, 1004, 1, 'asymmetric', log_ticks)
    assert credit_cut * top <= L
    counts = defaultdict(int)
    signed = defaultdict(lambda: [0, 0, 0, 0, 0, 0])
    examples = {}
    for x, raw in rows.items():
        if x % W not in lanes:
            continue
        factors = profile_from_flicker(x, raw)
        depth = len(factors)
        if factors[-1][0] > T or depth < 3 or any(e != 1 for _, e in factors):
            continue
        labels = tuple(p for p, _ in factors)
        divisors = divisor_rotor_labels(labels)
        score = sum(1 - 2 * (rank % 2) for d, rank in divisors if d <= N)
        if depth % 2 == 0:
            assert score == 0
            counts['even_midpoint_zero'] += 1
            continue
        q, s, r = labels[0], labels[1], labels[-1]
        reciprocal = [(v, rank) for v, rank in divisor_rotor_labels(labels[1:-1])
                      if r * v <= N < q * r * v]
        for v, rank in reciprocal:
            d, rem = divmod(x, q * r * v)
            assert rem == 0 and d <= N < q * d and pulse(r * v, x)
            assert (d + v) * (d + v) - (d - v) * (d - v) == 4 * d * v
            assert rank % 2 == 0 or r * s <= N
        assert score == -2 * sum(1 - 2 * (rank % 2) for _, rank in reciprocal)
        smooth, ends = smooth_reciprocal(x, q, r, labels, bottom, top, smooth_weight)
        assert ends == [sum(1 - 2 * (k % 2) for d, k in divisors if d <= edge)
                        for edge in (bottom, top)]
        direct, midpoint = sharp_complement(
            x, q, divisors, N, bottom, top, smooth_weight, depth, True)
        assert midpoint == score
        assert max(smooth[0], direct[0]) <= min(smooth[1], direct[1])
        counts['odd_reciprocal_folds'] += 1
        counts['reciprocal_cells'] += len(reciprocal)
        counts['verified_smooth_odd_rows'] += 1
        if r * s > N:
            assert score == -2 * (q * r > N)
            counts['above_second_source_wall'] += 1
        if r * s > top:
            assert smooth[0] <= 0 and direct[1] <= 0
            counts['above_smoothed_second_source_wall'] += 1
        if depth == 3:
            assert score == -2 and x <= q * T * T
            channel = 'triprime'
            if r <= credit_cut:
                assert smooth == (-2 * SCALE, -2 * SCALE)
                counts['separated_triprime_credit'] += 1
        elif depth == 5 and q <= q_bound:
            channel = 'low_quintet'
        elif depth >= 7:
            channel = 'higher_odd'
        else:
            continue
        weight = address_weight(x, L, H, M)
        values = signed[(channel, x % 12, depth % 4)]
        values[0] += 1
        values[1] += weight * score
        values[2] += weight * max(0, score)
        values[3] += weight * min(0, score)
        values[4] += weight * max(smooth[0], direct[0])
        values[5] += weight * min(smooth[1], direct[1])
        if channel not in examples and score:
            v, rank = reciprocal[0]
            t, a = divmod(x, W)
            cofactor, rem = divmod(x, r * v)
            assert x == t * W + a == (r * v) * cofactor + rem
            examples[channel] = {'physical': x, 't_wave': t, 'r_slot': a, 'divisor': r * v,
                                 'u_cof': cofactor, 'rem': rem, 'factors': factors,
                                 'species': exact_species(factors), 'cutoff_score': score,
                                 'pivot_primes': [q, r], 'dual_divisor': v, 'dual_rank': rank}
    net = sum(v[1] for v in signed.values())
    directed = sorted(net * tick for tick in log_ticks)
    waves = [wave_replay(L, U, A, phase, residues, rows, primes)
             for A, residues in widths.items() if A <= W for phase in sorted({0, (L + 1) % A})]
    gap = None
    if N == 20887:
        i = bisect_left(primes, 436273009)
        assert primes[i:i+2] == [436273009, 436273291]
        for x in range(primes[i], primes[i + 1] + 1, 2):
            assert independently_prime(x) == (x not in rows)
        gap = primes[i:i+2]
    return {'N': N, 'W0': W, 'T': T, 'q_bound': q_bound, 'triprime_credit_cut': credit_cut, 'H': H,
            'factorial_rung_anchor_remainder': [rung, anchor, remainder],
            'weight_denominator': M * M, 'log_ticks': log_ticks, 'prime_count': len(primes),
            'divisor_cutoffs': [bottom, top],
            'signed_normalized_numerators': directed, 'signed_normalized_denominator': SCALE * H * M * M,
            'mod12_rotor_cells': [[*key, *v] for key, v in sorted(signed.items())],
            'checks': dict(counts), 'wave_incidence': waves, 'placed_examples': examples,
            'gap_282': gap}


def higher_odd_depth_controls(widths):
    W = 30030
    labels = tuple(p for p in source_bank(47) if p >= 17)
    records = []
    for depth in (7, 9):
        primes = labels[:depth]
        x = prod(primes)
        N = isqrt(x)
        assert N * N < x <= N * N + 2 * N
        assert all(p * p <= x and pulse(p, x) and independently_prime(p) for p in primes)
        factors = profile_from_flicker(x, primes)
        assert factors == [(p, 1) for p in primes]
        t, r = divmod(x, W)
        assert r in widths[W] and x == t * W + r
        _, anchor, offset = factorial_ruler(N)
        assert N == anchor + offset
        log_ticks = add_interval(positive_log_bracket(anchor), 1, *log_ratio(N, anchor))
        bottom, top, weight = cutoff_wave(N, 1004, 1, 'asymmetric', log_ticks)
        q, pmax = primes[0], primes[-1]
        ordered = divisor_rotor_labels(primes)
        smooth, end_scores = smooth_reciprocal(x, q, pmax, primes, bottom, top, weight)
        direct, midpoint = sharp_complement(x, q, ordered, N, bottom, top, weight, depth, True)
        assert end_scores == [sum(1 - 2 * (k % 2) for d, k in ordered if d <= edge)
                             for edge in (bottom, top)]
        assert max(smooth[0], direct[0]) <= min(smooth[1], direct[1])
        cofactor, rem = divmod(x, pmax)
        records.append({'depth': depth, 'W0': W, 'N': N, 'physical': x, 't_wave': t, 'r_slot': r,
                        'divisor': pmax, 'u_cof': cofactor, 'rem': rem, 'factors': factors,
                        'midpoint': midpoint, 'smoothed_ticks': smooth, 'cutoffs': [bottom, top]})
    return records


def main():
    bank = source_bank(SHELLS[-1][0])
    widths = prefix_waves()
    stages = [signed_stage(N, W, step, bank, widths) for N, W, step in SHELLS]
    counts = {key: sum(s['checks'].get(key, 0) for s in stages)
              for key in sorted({k for s in stages for k in s['checks']})}
    higher_odd = higher_odd_depth_controls(widths)
    counts['constructed_higher_odd_addresses'] = len(higher_odd)
    report = {'all_checks_ok': True, 'evidence_class': 'finite physical Flicker replay',
              'columns': ['channel', 'mod12', 'rotor', 'rows', 'signed', 'positive', 'negative',
                          'smoothed_lower_ticks', 'smoothed_upper_ticks'], 'tick_scale': SCALE,
              'native_operator_receipts': counts, 'stages': stages,
              'higher_odd_controls': higher_odd}
    (HERE / 'signed_reciprocal_wave_receipt.json').write_text(json.dumps(report, sort_keys=True, indent=2) + '\n')
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
