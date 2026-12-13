#!/usr/bin/env python3
"""Replay the common high-modulus cut on absolute Flicker placements."""

from bisect import bisect_right
from itertools import combinations
import json
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows, signed_divisors
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, log_bracket, power_cutoff
from verify_smoothed_shadow_pairing import build_cutoff_weights, with_mass
from verify_triangular_high_modulus import address_weight, asymptotic_center_upper_ticks, triangular_count


HERE = Path(__file__).resolve().parent


def split_supply(small, T, B, L, H, M):
    split = signed_divisors(small, T)
    sample = None
    tail_cache = {}
    for a, ma in signed_divisors(small, min(B, small[-1] * T)):
        if a <= T:
            continue
        factors = profile(a, small)
        assert all(e == 1 and pulse(p, a) for p, e in factors)
        r = factors[-1][0]
        if a // r > T:
            continue
        assert T < a <= r * T
        i = bisect_right(small, r)
        limit = B // a
        key = (i, limit)
        if key not in tail_cache:
            tail_cache[key] = signed_divisors(small[i:], limit)
        for d, md in tail_cache[key]:
            assert (limit - d) % (2 * B + 1) <= B
            split.append((a * d, ma * md))
            if d > 1 and sample is None:
                sample = {'modulus': a * d, 'prefix_product': a, 'crossing_prime': r, 'suffix_product': d}
    direct = signed_divisors(small, B)
    assert sorted(direct) == sorted(split) and len(dict(split)) == len(split)
    low_supply_mass = sum(mu * triangular_count(L, L + H, m, M) for m, mu in split)
    return len(split), low_supply_mass, sample


def screened_pair_mass(small, pair_sources, cap, Y, L, U, H, M):
    mass = 0
    low_mass = 0
    for p, q in combinations(pair_sources, 2):
        a = p * q
        if a > cap:
            continue
        for v in range(L // a + 1, U // a + 1):
            if all(not pulse(r, v) for r in small):
                x = a * v
                assert pulse(p, x) and pulse(q, x) and pulse(a, x)
                w = address_weight(x, L, H, M)
                mass += w
                if q <= Y:
                    low_mass += w
    return mass, low_mass


def shared_replay(N, W, q, alpha, bank, phase, rows):
    L, H = N * N, W * q
    M = (2 * N - H) // 2 + 1
    U = L + H + 2 * (M - 1)
    K = max(q - 1, power_cutoff(N, alpha, 1000))
    T = power_cutoff(N, 450, 1000)
    lo = max(K, power_cutoff(N, 510 if alpha == 500 else alpha + 5, 1000))
    hi = power_cutoff(N, 995 if alpha == 500 else 999, 1000)
    Y = power_cutoff(N, 490, 1000)
    pair_cap = power_cutoff(N, 999, 1000)
    pair_guard = Y * Y * Y * Y <= L and U < (K + 1) * (K + 1) * (K + 1) * (K + 1) * (K + 1)
    pair_guard = pair_guard and U < N * (K + 1) * (K + 1) * (K + 1)
    small = bank[:bisect_right(bank, K)]
    pair_sources = bank[bisect_right(bank, K):bisect_right(bank, pair_cap // (K + 1))] if pair_guard else []
    r, anchor, offset = factorial_ruler(N)
    weight, weight_stats, source_cuts, _ = build_cutoff_weights(N, r, anchor, offset)
    low_cut, high_cut = (c // 2 for c in source_cuts)
    low_terms, low_mass, split_sample = split_supply(small, T, high_cut, L, H, M)
    supply, debit, pair_tail = (0, 0), (0, 0), (0, 0)
    full_credit, pair_credit, low_pair_credit, rank_three_credited = 0, 0, 0, 0
    mass, PA_mass, clear_mass, source_mass = 0, 0, 0, 0
    rows_by_channel = [0, 0, 0]
    largest_quotient = [0, 0, 0]
    shared_gate_checks = 0
    max_quot = U // (low_cut + 1)
    nonbank_rank_guard = max_quot < (K + 1) * (K + 1)
    sample = None
    units = set(phase)
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        mass += w
        raw = rows.get(x, ())
        bank_hits = tuple(p for p in raw if p <= K)
        kept = [p for p in raw if lo < p <= hi]
        selected = [p for p in raw if pair_guard and K < p <= pair_cap // (K + 1)]
        pairs = [p * q for p, q in combinations(selected, 2) if p * q <= pair_cap]
        nonbank_proper = len(raw) - len(bank_hits)
        if not bank_hits:
            assert x % W in units
            clear_mass += w
            PA_mass += w if not raw else 0
            source_mass += w * len(raw)
            credit = max(0, len(raw) - 1)
            if pair_guard:
                low_count = sum(p <= Y for p in selected)
                assert low_count <= 3 and len(pairs) <= credit
                low_pairs = low_count * (low_count - 1) // 2
                assert low_pairs <= len(pairs)
                rank_three_credited += low_count == 3
                low_pair_credit += w * low_pairs
            pair_credit += w * len(pairs)
            full_credit += w * credit
        values = [(0, 0), (0, 0), (0, 0)]
        seen = [False, False, False]
        for d, mu in signed_divisors(bank_hits, x):
            for channel, labels in enumerate(([1], kept, pairs)):
                for a in labels:
                    m = a * d
                    if d <= high_cut:
                        assert ((high_cut // a - d) % (2 * high_cut + 1) <= high_cut) == (m <= high_cut)
                        shared_gate_checks += 1
                    bounds = weight(m, 1)
                    values[channel] = add_interval(values[channel], mu, *bounds)
                    if bounds[1]:
                        v, rem = divmod(x, m)
                        assert rem == 0 and pulse(m, x) and m > low_cut and v <= max_quot
                        largest_quotient[channel] = max(largest_quotient[channel], v)
                        seen[channel] = True
                        if nonbank_rank_guard:
                            assert nonbank_proper <= channel + 1
                        if channel == 0 and sample is None:
                            t, slot = divmod(x, W)
                            hits = profile(x, bank)
                            sample = {'physical': x, 't_wave': t, 'r_slot': slot, 'divisor': m,
                                      'u_cof': v, 'rem': rem, 'profile': hits, 'species': exact_species(hits)}
        rows_by_channel = [count + hit for count, hit in zip(rows_by_channel, seen)]
        supply = add_interval(supply, w, *values[0])
        debit = add_interval(debit, w, *values[1])
        pair_tail = add_interval(pair_tail, w, *values[2])
    assert mass == H * M * M and PA_mass == clear_mass - source_mass + full_credit
    assert (pair_credit, low_pair_credit) == screened_pair_mass(small, pair_sources, pair_cap, Y, L, U, H, M)
    assert low_pair_credit <= pair_credit <= full_credit
    physical = add_interval(debit, -1, *supply)
    remaining = add_interval(physical, -full_credit, SCALE, SCALE)
    joint = add_interval(physical, -1, *pair_tail)
    return {'N': N, 'H': H, 'W': W, 'q': q, 'K': K, 'T': T, 'Y': Y,
            'L': L, 'U': U, 'M': M, 'factorial_anchor': anchor, 'within_rung': offset,
            'cutoff_transition': [low_cut, high_cut], 'dual_upper': max_quot,
            'short_quotient_nonbank_guard': nonbank_rank_guard, 'pair_guard': pair_guard, 'pair_cap': pair_cap,
            'split_terms': low_terms, 'low_supply_mass': low_mass, 'split_example': split_sample,
            'full_credit_mass': full_credit, 'selected_credit_mass': pair_credit, 'low_pair_credit_mass': low_pair_credit,
            'three_label_credit_rows': rank_three_credited, 'shared_quotient_gates': shared_gate_checks,
            'active_rows_by_channel': rows_by_channel, 'largest_quotient_by_channel': largest_quotient,
            'shadow_weight_reads': weight_stats, 'physical_tail_ticks': with_mass(physical, M * M),
            'physical_less_full_credit_ticks': with_mass(remaining, M * M),
            'physical_less_pair_tail_ticks': with_mass(joint, M * M),
            'supply_example': sample}


def center_bounds():
    old = asymptotic_center_upper_ticks()
    assert 25 * log_bracket(5, 3)[1] < 13 * SCALE
    result = []
    for (alpha, a, b, _), bound in zip(old, (189, 218, 241)):
        leading = 570 * (SCALE - log_bracket(b, a)[0])
        ratio = 1000 * (log_bracket(1199 - a, a)[1] - SCALE)
        upper = -(-leading // alpha) - (-ratio // 1199) - 13 * SCALE // 360
        assert 1000 * upper < -bound * SCALE
        result.append([alpha, a, b, upper])
    return result


def main():
    stages = ((6, 5, 37, 450), (30, 7, 220, 450), (210, 11, 2350, 480),
              (2310, 13, 30030, 500), (30030, 17, 510510, 450))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    frames = [shared_replay(N, W, q, a, bank, waves[W], proper_flicker_rows(N, bank))
              for W, q, N, a in stages]
    operators = {'recursive_prime_wave_bank_promotion': len(waves),
                 'first_bank_product_crossing_split': sum(f['split_terms'] for f in frames),
                 'source_product_quotient_gates': sum(f['shared_quotient_gates'] for f in frames),
                 'screened_pair_credit': sum(f['three_label_credit_rows'] for f in frames)}
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE, 'averaged_centering_upper_ticks': center_bounds(),
               'frames': frames, 'native_operator_receipts': operators}
    (HERE / 'shared_physical_cutoff_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(operators, sort_keys=True))


if __name__ == '__main__':
    main()
