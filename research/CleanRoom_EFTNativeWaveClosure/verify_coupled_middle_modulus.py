#!/usr/bin/env python3
"""Replay the shared bank, short dual, and contained phase averages."""

from bisect import bisect_right
from collections import defaultdict
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import clipped_residues, prefix_waves, source_bank
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, directed_ratio, log_bracket, power_cutoff


HERE = Path(__file__).resolve().parent


def proper_flicker_rows(N, bank):
    L, U = N * N, N * N + 2 * N
    hits = defaultdict(list)
    for p in bank[:bisect_right(bank, N)]:
        for u in range(L // p + 1, U // p + 1):
            x = p * u
            assert L < x <= U and p < u and pulse(p, x)
            hits[x].append(p)
    return hits


def signed_divisors(sources, cap):
    terms = [(1, 1)]
    for p in sources:
        terms.extend([(d * p, -sign) for d, sign in terms if d * p <= cap])
    return terms


def prime_blocks(N, sources, top):
    blocks = defaultdict(list)
    for p in sources:
        blocks[1 << (p.bit_length() - 1)].append(p)
    fourth = top * top * top * top
    blocks_with_cutoffs = []
    for P, ps in sorted(blocks.items()):
        primary = isqrt(isqrt(fourth // (8 * P * P * P)))
        reversed_axes = power_cutoff(top * top * top * N // (16 * P * P * P * P), 1, 3)
        blocks_with_cutoffs.append((P, ps, max(primary, reversed_axes)))
    return blocks_with_cutoffs


def modulus_carry(L, U, d):
    lq, lr = divmod(L, d)
    uq, ur = divmod(U, d)
    assert lr - ur == d * (uq - lq) - (U - L)
    return uq - lq, directed_ratio(lr - ur, d)


def remainder_split(N, K, bank, hits, sources, L, H, supply, debit, mean):
    U = L + H
    top = power_cutoff(N, 999, 1000)
    common = isqrt(isqrt(N))
    blocks = prime_blocks(N, sources, top)
    cuts = {p: limit for _, ps, limit in blocks for p in ps}
    terms = signed_divisors(bank[:bisect_right(bank, K)], top)
    supply_low, source_low, common_count = 0, 0, 0
    carry_supply, carry_source, carry_common = (0, 0), (0, 0), (0, 0)
    placements = 0
    for d, sign in terms:
        count, carry = modulus_carry(L, U, d)
        placements += 1
        supply_low += sign * count
        carry_supply = add_interval(carry_supply, sign, *carry)
        if d <= common:
            common_count -= sign * count
            carry_common = add_interval(carry_common, -sign, *carry)
        for _, ps, limit in blocks:
            if d > max(limit, common):
                continue
            for p in ps:
                count, carry = modulus_carry(L, U, p * d)
                placements += 1
                if d <= limit:
                    source_low += sign * count
                    carry_source = add_interval(carry_source, sign, *carry)
                if d <= common:
                    common_count += sign * count
                    carry_common = add_interval(carry_common, sign, *carry)
    source_tail, supply_tail, common_tail, cancelled_rows = 0, 0, 0, 0
    no_kept_tail, one_kept_tail, pair_kept_tail = 0, 0, 0
    triple_tail, triple_source_sum, multi_supply_sum, dual_largest = 0, 0, 0, 0
    for x in range(L + 1, U + 1):
        proper = hits.get(x, ())
        small = [p for p in proper if p <= K]
        marked = [p for p in proper if p in cuts]
        one_kept_band = 0
        for d, mu in signed_divisors(small, x):
            if d > common:
                common_tail += (len(marked) - 1) * mu
                if len(marked) == 1:
                    cancelled_rows += 1
            if d > top:
                assert x // d <= U // (top + 1)
                supply_tail += mu
                if not marked:
                    no_kept_tail -= mu
                elif len(marked) > 1:
                    multi_supply_sum += mu
            for p in marked:
                if d <= cuts[p]:
                    continue
                u, rem = divmod(x, p * d)
                assert rem == 0 and 0 < u <= U // (p * (cuts[p] + 1))
                dual_largest = max(dual_largest, u)
                source_tail += mu
                if len(marked) == 1 and d <= top:
                    one_kept_band += mu
                elif len(marked) == 2:
                    pair_kept_tail += mu
                elif len(marked) > 2:
                    triple_tail += 1
                    triple_source_sum += mu
        one_kept_tail += one_kept_band
    assert debit - supply == source_low - supply_low + source_tail - supply_tail
    assert debit - supply == common_count + common_tail
    assert source_tail - supply_tail == (no_kept_tail + one_kept_tail + pair_kept_tail +
                                         triple_source_sum - multi_supply_sum)
    exact = add_interval(mean, 1, SCALE * (debit - supply), SCALE * (debit - supply))
    low = add_interval(carry_source, -1, *carry_supply)
    assert all(limit <= top for _, _, limit in blocks)
    # The physical three-source exclusion and two-source supply exclusion
    # are asymptotic in the paper. Keep the finite decomposition visible.
    return {'common_cutoff': common, 'adaptive_supply_cutoff': top,
            'adaptive_source_cutoffs': [[P, limit, len(ps)] for P, ps, limit in blocks],
            'signed_carry_for_common_low_ticks': carry_common,
            'signed_carry_for_adaptive_low_ticks': low,
            'full_signed_error_ticks': exact,
            'adaptive_centered_remainder_ticks': add_interval(exact, -1, *low),
            'common_tail_physical_sum': common_tail,
            'common_tail_one_source_cancellations': cancelled_rows,
            'adaptive_tail_physical_sum': source_tail - supply_tail,
            'adaptive_zero_one_two_source_parts': [no_kept_tail, one_kept_tail, pair_kept_tail],
            'three_plus_source_tail_placements': triple_tail, 'three_plus_source_tail_sum': triple_source_sum,
            'multi_source_supply_tail_sum': multi_supply_sum, 'largest_dual_cofactor': dual_largest,
            'checked_moduli': placements}


def choose_two(x):
    return x * (x - 1) // 2


def summatory_quotient_twice(x, d):
    q, r = divmod(x, d)
    c3 = q * (q - 1) * (q - 2) // 6
    return d * d * c3 + d * (d - 1) * choose_two(q) // 2 + d * r * choose_two(q) + q * choose_two(r)


def triangle_read(x, d, M):
    F = summatory_quotient_twice
    return F(x + 2 * M, d) - 2 * F(x + M, d) + F(x, d)


def prefix_counts(values):
    sums = [0]
    for value in values:
        sums.append(sums[-1] + value)
    return sums


def merge_mean(H, K, bank, sources):
    small = bank[:bisect_right(bank, K)]
    numerator, denominator = H * prod(p - 1 for p in small), prod(small)
    recip = (0, 0)
    for p in sources:
        recip = add_interval(recip, 1, *directed_ratio(1, p))
    lower = numerator * (SCALE - recip[1]) // denominator
    upper = -(-numerator * (SCALE - recip[0]) // denominator)
    return lower, upper


def square_shell_phase(N, W, q, num, bank, prefix, hits, replay_moduli):
    L, H, U = N * N, W * q, N * N + 2 * N
    K = max(q - 1, power_cutoff(N, num, 1000))
    lower = max(K, power_cutoff(N, 510 if num == 500 else num + 5, 1000))
    upper = power_cutoff(N, 995 if num == 500 else 999, 1000)
    sources = bank[bisect_right(bank, lower):bisect_right(bank, upper)]
    assert W <= N and H <= U - L and K <= lower <= upper <= N
    mean = merge_mean(H, K, bank, sources)
    ranks = bytearray(U - L)
    keeps = bytearray(U - L)
    clear = bytearray(U - L)
    pairs = [bytearray(U - L) for _ in range(3)]
    caps = [H // M for M in (1, 2, 4)]
    rank_cap, birth = 0, K + 1
    while birth <= U:
        rank_cap += 1
        birth *= K + 1
    example = None
    for x in clipped_residues(prefix, W, L + 1, U):
        proper = hits.get(x, ())
        if proper and proper[0] <= K:
            continue
        index = x - L - 1
        clear[index] = 1
        ranks[index] = len(proper)
        keeps[index] = bisect_right(proper, upper) - bisect_right(proper, lower)
        assert len(proper) <= rank_cap
        for i, p in enumerate(proper):
            for s in proper[i + 1:]:
                for j, cap in enumerate(caps):
                    pairs[j][index] += p * s <= cap
                if example is None and p * s <= caps[1]:
                    t, r = divmod(x, W)
                    u, rem = divmod(x, p * s)
                    factors = profile(x, bank)
                    assert rem == 0 and all(f > K and pulse(f, x) for f, _ in factors)
                    assert prod(f for f, e in factors for _ in range(e)) == x
                    example = {'physical': x, 't_wave': t, 'r_slot': r, 'sources': [p, s],
                               'product_cofactor': u, 'source_cofactors': [x // p, x // s],
                               'rem': rem, 'species': exact_species(factors), 'profile': factors}
    credit = prefix_counts(max(rank - 1, 0) for rank in ranks)
    full_pairs = prefix_counts(choose_two(rank) for rank in ranks)
    supply = prefix_counts(clear)
    debit = prefix_counts(keeps)
    moments = [prefix_counts(rows) for rows in pairs]
    M = (U - L - H) // 2 + 1
    triangular, uniform = [0, 0, 0], [0, 0, 0]
    triangle_pair_weight = [0, 0, 0]
    min_credit = max_credit = credit[H]
    peak = best = debit[H] - supply[H] - credit[H]
    no_credit_peak = debit[H] - supply[H]
    min_full_pair_lower = (2 * full_pairs[H] + rank_cap - 1) // rank_cap
    min_pair_lower = [(2 * t[H] + rank_cap - 1) // rank_cap for t in moments]
    best_shift = 0
    for j in range(U - L - H + 1):
        end = j + H
        x = credit[end] - credit[j]
        weighted = min(j + 1, max(2 * M - (j + 1), 0))
        raw = debit[end] - debit[j] - (supply[end] - supply[j]) - x
        if raw < best:
            best, best_shift = raw, j
        peak = max(peak, raw)
        no_credit_peak = max(no_credit_peak, raw + x)
        min_credit, max_credit = min(min_credit, x), max(max_credit, x)
        full_pair_count = full_pairs[end] - full_pairs[j]
        assert 2 * full_pair_count <= rank_cap * x
        min_full_pair_lower = min(min_full_pair_lower, (2 * full_pair_count + rank_cap - 1) // rank_cap)
        for i, t in enumerate(moments):
            observed = t[end] - t[j]
            assert 2 * observed <= rank_cap * x
            triangle_pair_weight[i] += weighted * observed
            min_pair_lower[i] = min(min_pair_lower[i], (2 * observed + rank_cap - 1) // rank_cap)
        for stats, w in ((uniform, 1), (triangular, weighted)):
            stats[0] += w
            stats[1] += w * raw
            stats[2] += w * x
    assert triangular[0] == M * M and uniform[0] == U - L - H + 1
    check_moduli = [1, W, K, q * q]
    if sources:
        check_moduli.extend((sources[0], sources[-1] * q))
    for d in check_moduli:
        for endpoint in (L, L + H):
            direct = sum(min(j + 1, 2 * M - j - 1) * ((endpoint + j) // d)
                         for j in range(2 * M - 1))
            assert direct == triangle_read(endpoint, d, M)
    for pair_sum in triangle_pair_weight:
        assert 2 * pair_sum <= rank_cap * triangular[2]
    # Read the first frame of the stress window from the quotient cells,
    # independently of the physical strike histogram.
    small_bank = bank[:bisect_right(bank, K)]
    for i, cap in enumerate(caps):
        total = 0
        for p in bank[bisect_right(bank, K):bisect_right(bank, min(N, isqrt(cap)))]:
            for s in bank[bisect_right(bank, p):bisect_right(bank, min(N, cap // p))]:
                d = p * s
                for v in range(L // d + 1, (L + H) // d + 1):
                    total += all(not pulse(r, v) for r in small_bank)
        assert total == moments[i][H]
    k, F, offset = factorial_ruler(N)
    octaves = N.bit_length() - 1
    log_upper = octaves * log_bracket(2, 1)[1] + log_bracket(N, 1 << octaves)[1]
    reserve_floor = SCALE * SCALE * H // (100 * log_upper)
    worst = add_interval(mean, 1, SCALE * peak, SCALE * peak)
    trace = {'N': N, 'W': W, 'q': q, 'H': H, 'K': K, 'K_exponent_thousandths': num,
             'factorial_rung': k, 'factorial_anchor': F, 'within_rung': offset,
             'source_band': [lower, upper], 'rank_cap': rank_cap,
             'contained_starts': uniform[0], 'triangular_support': 2 * M - 1,
             'first_frame_credit': credit[H], 'first_frame_supply': supply[H],
             'minimum_credit': min_credit, 'maximum_credit': max_credit,
             'first_frame_full_pair_moment': full_pairs[H],
             'minimum_certified_full_pair_credit': min_full_pair_lower,
             'minimum_certified_pair_credit_by_length': min_pair_lower,
             'pair_cofactor_min_lengths': [1, 2, 4], 'pair_example': example,
             'first_frame_pair_counts': [values[H] for values in moments],
             'triangular_pair_moments': triangle_pair_weight,
             'worst_error_after_credit_ticks': worst,
             'worst_error_before_credit_ticks':
                 add_interval(mean, 1, SCALE * no_credit_peak, SCALE * no_credit_peak),
             'best_error_after_credit_ticks': add_interval(mean, 1, SCALE * best, SCALE * best),
             'best_start': L + best_shift, 'reserve_lower_ticks': reserve_floor,
             'triangular_credit_ticks': directed_ratio(triangular[2], triangular[0]),
             'uniform_error_after_credit_ticks': add_interval(mean, 1, *directed_ratio(uniform[1], uniform[0])),
             'triangular_error_after_credit_ticks':
                 add_interval(mean, 1, *directed_ratio(triangular[1], triangular[0])),
             'three_read_checks': 2 * len(check_moduli)}
    if replay_moduli:
        trace['middle_moduli'] = remainder_split(N, K, bank, hits, sources, L, H, supply[H], debit[H], mean)
    return trace


def main():
    stages = ((6, 5, 37), (30, 7, 220), (210, 11, 2350), (2310, 13, 30030),
              (30030, 17, 510510))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    frames = []
    for W, q, N in stages:
        hits = proper_flicker_rows(N, bank)
        for num in (500, 480, 450):
            frames.append(square_shell_phase(N, W, q, num, bank, waves[W], hits, num == 500 or N == 30030))
    log_bound = log_bracket(20, 9)[1]
    assert 5 * log_bound < 4 * SCALE
    nominal_floor = directed_ratio(112, 810)[0]
    edge_cap = directed_ratio(40, 927)[1] + directed_ratio(1000, 49 * 999)[1]
    assert 100 * (nominal_floor - edge_cap) > 7 * SCALE
    receipt = {'all_checks_ok': True, 'scale': SCALE, 'frames': frames,
               'lowered_cutoff_nominal_margin_ticks': [nominal_floor, edge_cap, nominal_floor - edge_cap],
               'native_operator_receipts': {
                   'recursive_prime_wave_bank_promotion': len(waves),
                   'macro_repeat_credit_ge_screened_pairs': 4 * sum(f['contained_starts'] for f in frames),
                   'triangular_shift_second_difference': sum(f['three_read_checks'] for f in frames),
                   'prime_source_lifted_count_signed': sum(f.get('middle_moduli', {}).get('checked_moduli', 0)
                                                          for f in frames)}}
    (HERE / 'coupled_middle_modulus_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(receipt['native_operator_receipts'], sort_keys=True))


if __name__ == '__main__':
    main()
