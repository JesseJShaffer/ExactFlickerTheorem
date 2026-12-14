#!/usr/bin/env python3
"""Exact replay of the rotor and extended pair-credit transport."""

from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows, signed_divisors
from verify_near_source_phase import factorial_ruler
from verify_prime_source_phase import SCALE, add_interval, log_bracket, power_cutoff
from verify_smoothed_shadow_pairing import build_cutoff_weights, log_ratio, with_mass
from verify_triangular_high_modulus import address_weight, asymptotic_center_upper_ticks, triangular_count


HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=65536)
def divisor_rotor_labels(bank_hits):
    terms = [(1, 0)]
    for p in bank_hits:
        terms.extend([(d * p, depth + 1) for d, depth in terms])
    expected = signed_divisors(bank_hits, prod(bank_hits))
    assert [(d, 1 - 2 * (depth % 2)) for d, depth in terms] == expected
    return terms


def profile_from_flicker(x, raw):
    remainder = x
    factors = []
    for p in raw:
        e = 0
        while pulse(p, remainder):
            remainder //= p
            e += 1
        assert e > 0
        factors.append((p, e))
    if remainder > 1:
        factors.append((remainder, 1))
    assert prod(p for p, e in factors for _ in range(e)) == x
    return factors


def replay_pair_fibres(L, U, N, H, M, W, small, pair_primes, A, C, lo_cap, bank, prefix):
    weighted = [0] * 5
    low_count, wide_count, safe_count, coprime_checks = 0, 0, 0, 0
    box_a_low, box_a_high = C, 0
    accepted = defaultdict(int)
    low_transfer_checks = 0
    low_pair_mass = [0, 0, 0]
    low_divisor_cap = C // 2
    sample = None
    for i, p in enumerate(pair_primes):
        for q in pair_primes[i + 1:bisect_right(pair_primes, C // p)]:
            a = p * q
            lower, upper = L // a + 1, U // a
            assert 1 <= (q - p) % (2 * N + 1) <= N
            for d, sign in signed_divisors(small, low_divisor_cap // a):
                m = a * d
                if m > low_divisor_cap:
                    continue
                h = q * d
                assert p * h == m and (low_divisor_cap // p - h) % (2 * low_divisor_cap + 1) <= low_divisor_cap
                assert pulse(q, h) and h // q == d
                exact = triangular_count(L, L + H, m, M)
                direct = sum(address_weight(m * v, L, H, M)
                             for v in range(L // m + 1, U // m + 1))
                assert exact == direct
                j = 0 if a <= N else 1
                low_pair_mass[j] += sign * exact
                if a > A:
                    low_pair_mass[2] += sign * exact
                low_transfer_checks += 1
            if a > N:
                box_a_low, box_a_high = min(a, box_a_low), max(a, box_a_high)
                wide_count += 1
            active_slots = {}
            for v in range(lower, upper + 1):
                x = a * v
                assert L < x <= U
                if a > N:
                    safe_count += 1
                    t_lobe, d_lobe = a + v, a - v
                    assert t_lobe * t_lobe - d_lobe * d_lobe == 4 * x
                    assert 4 * (L + 1) <= t_lobe * t_lobe - d_lobe * d_lobe <= 4 * U
                    assert t_lobe + d_lobe == 2 * a and t_lobe - d_lobe == 2 * v
                else:
                    low_count += 1
                if any(pulse(r, v) for r in small):
                    continue
                assert pulse(p, x) and pulse(q, x) and pulse(a, x)
                w = address_weight(x, L, H, M)
                t, slot = divmod(x, W)
                assert x == W * t + slot
                assert all(not pulse(r, a) for r in prefix)
                coprime_checks += 1
                if a > N:
                    assert not active_slots and v % 2 == 1
                if slot in active_slots:
                    first, last, count = active_slots[slot]
                    assert (v - last) % W == 0
                    assert count + 1 <= (v - first) // W + 1
                    active_slots[slot] = (first, v, count + 1)
                else:
                    active_slots[slot] = (v, v, 1)
                if a <= N:
                    weighted[0] += w
                    if a <= lo_cap:
                        weighted[3] += w
                    continue
                weighted[1] += w
                fs = profile(v, bank)
                v_prime = sum(e for _, e in fs) == 1
                weighted[4] += w * v_prime
                if a > A:
                    weighted[2] += w
                    accepted[x] += 1
                    if sample is None and v_prime:
                        sf = profile(x, bank)
                        sample = {'physical': x, 't_wave': t, 'r_slot': slot,
                                  'pair': [p, q], 'modulus': a, 'u_cof': v, 'rem': x % a,
                                  'tilted_lobe': [t_lobe, d_lobe], 'profile': sf,
                                  'species': exact_species(sf), 'rail': x % 12}
    assert all(count == 1 for count in accepted.values())
    enclosing = wide_count * (U // box_a_low - L // box_a_high) if wide_count else 0
    assert safe_count <= enclosing
    return (weighted, [low_count, safe_count, enclosing - safe_count], coprime_checks,
            low_transfer_checks, low_pair_mass, sample)


def signed_bin_sum(bins):
    total = (0, 0)
    for index, value in enumerate(bins):
        total = add_interval(total, 1 - 2 * (index % 2), *value)
    return total


def replay_stage(N, W, q, alpha, bank, phase, rows):
    L, H, U = N * N, W * q, N * N + 2 * N
    M = (2 * N - H) // 2 + 1
    assert L + H + 2 * (M - 1) == U
    K = max(q - 1, power_cutoff(N, alpha, 1000))
    start = bisect_right(bank, K)
    small = bank[:start]
    Q = bank[start] * bank[start + 1]
    Y = power_cutoff(N, 750, 1000)
    a0 = max(K, power_cutoff(N, alpha + 5, 1000))
    b0 = power_cutoff(N, 999, 1000)
    rung, factorial, offset = factorial_ruler(N)
    weight, _, powers, _ = build_cutoff_weights(N, rung, factorial, offset)
    C = powers[1]
    A = U // Q
    Lcap = power_cutoff(N, 999, 1000)
    assert U < prod([K + 1] * 5) and U < prod([K + 1] * 3) * N
    assert Q <= N < A < C and C * Y < L and U < prod([K + 1] * 3) * Y
    pair_primes = bank[start:bisect_right(bank, Y)]
    prefix = [p for p, _ in profile(W, bank)]
    physical_units = set(phase)
    credit = [0] * 5
    depth_mass, proper_mass = [0] * 5, [0] * 5
    phase_loads = defaultdict(int)
    credit_by_depth = [[0] * 5 for _ in range(5)]
    full_credit = 0
    repeats = 0
    im_mass = re_mass = 0
    bins = [[(0, 0) for _ in range(4)] for _ in range(5)]
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        raw = rows.get(x, ())
        bank_hits = tuple(p for p in raw if p <= K)
        kept = [p for p in raw if a0 < p <= b0]
        selected = [p for p in raw if K < p <= Y]
        low, wide, safe = [], [], []
        for p, q_ in combinations(selected, 2):
            a = p * q_
            if a <= N:
                low.append(a)
            elif a <= C:
                wide.append(a)
                if a > A:
                    safe.append(a)
        if not bank_hits:
            assert x % W in physical_units
            fs = profile_from_flicker(x, raw)
            depth = sum(e for _, e in fs)
            proper = len(raw)
            rail = prod(p % 12 for p, e in fs for _ in range(e)) % 12
            chiral = sum(e for p, e in fs if p % 6 == 5)
            assert 1 <= depth <= 4 and rail == x % 12
            assert x % 6 == (5 if chiral % 2 else 1)
            real, imag = ((1, 0), (0, 1), (-1, 0), (0, -1))[depth % 4]
            assert (imag == 1) == (not raw)
            phase_loads[(rail, depth, proper)] += w
            im_mass += w * imag
            re_mass += w * real
            depth_mass[depth] += w
            proper_mass[proper] += w
            credit_here = max(0, proper - 1)
            narrow = sum(a <= Lcap for a in low)
            single_factors = {p for p, e in fs if e == 1}
            rotor_high = sum(x // a in single_factors for a in wide)
            counts = (len(low), len(wide), len(safe), narrow, rotor_high)
            if all(e == 1 for _, e in fs):
                assert len(safe) <= rotor_high <= 1
                assert len(low) + 2 * len(safe) <= credit_here
                assert len(wide) + len(safe) <= credit_here
                assert len(low) + 2 * rotor_high <= credit_here
                if depth == 4:
                    assert counts[:3] == (3, 3, 0)
            else:
                repeats += 1
            full_credit += w * credit_here
            for j, num in enumerate(counts):
                credit[j] += w * num
                credit_by_depth[depth][j] += w * num
        families = ((0, [1]), (1, kept), (2, low), (2, wide), (2, safe))
        for d, k in divisor_rotor_labels(bank_hits):
            for j, (degree, channels) in enumerate(families):
                phase_index = (k + degree) % 4
                for a in channels:
                    m = a * d
                    fl, fu = weight(m, 1)
                    if fu:
                        assert x % m == 0
                        bins[j][phase_index] = add_interval(bins[j][phase_index], w, fl, fu)
    assert im_mass == depth_mass[1] - depth_mass[3]
    assert re_mass == depth_mass[4] - depth_mass[2]
    assert sum(phase_loads.values()) == sum(depth_mass) == sum(proper_mass)
    independent, geometry, stride, carries, sharp_low_mass, sample = replay_pair_fibres(
        L, U, N, H, M, W, small, pair_primes, A, C, Lcap, bank, prefix)
    assert independent == credit
    high = [signed_bin_sum(group) for group in bins]
    physical = add_interval((0, 0), -1, *high[0])
    physical = add_interval(physical, -1, *high[1])
    log_upper = log_ratio(factorial, 1)[1] + log_ratio(N, factorial)[1]
    new_bound = 103 if alpha == 450 else 88
    old_bound = 25 if alpha == 450 else 28
    baseline = with_mass(add_interval(physical, -full_credit, SCALE, SCALE), M * M)
    budget_records = []
    for j, double in ((2, 2), (3, 1)):
        joint = add_interval(add_interval(physical, -1, *high[j]), -double, *high[4])
        selected_mass = credit[j - 2] + double * credit[2]
        left = full_credit - selected_mass
        less_left = add_interval(joint, -left, SCALE, SCALE)
        joint_ticks = with_mass(joint, M * M)
        less_left_ticks = with_mass(less_left, M * M)
        cap = new_bound * H * SCALE * SCALE
        budget_records.append({'joint_ticks': joint_ticks, 'joint_less_leftover_ticks': less_left_ticks,
                               'selected_mass': selected_mass, 'leftover_mass': left,
                               'under_budget_without_leftover': 100 * joint_ticks[1] * log_upper < cap,
                               'under_budget_with_leftover': 100 * less_left_ticks[1] * log_upper < cap})
    return {'N': N, 'W': W, 'q': q, 'H': H, 'M': M, 'K': K, 'Y': Y,
            'first_two_primes': bank[start:start + 2], 'safe_product_lower': A, 'pair_product_upper': C,
            'geometry_cells': geometry, 'stride_checks': stride, 'example': sample,
            'ordered_low_transfer_checks': carries, 'sharp_low_pair_mass': sharp_low_mass,
            'weighted_depth_mass': depth_mass, 'weighted_proper_mass': proper_mass,
            'rotor_mod12_loads': [[*key, val] for key, val in sorted(phase_loads.items())],
            'signed_imaginary_mass': im_mass, 'signed_real_mass': re_mass, 'squareful_screened_rows': repeats,
            'full_credit_mass': full_credit, 'pair_catalog_masses': credit,
            'pair_catalog_masses_by_depth': credit_by_depth,
            'residual_bins': [[with_mass(term, M * M) for term in group] for group in bins],
            'previous_physical_budget_ticks': baseline,
            'under_previous_budget': 100 * baseline[1] * log_upper < old_bound * H * SCALE * SCALE,
            'policy_results': budget_records}


def center_bounds():
    old = asymptotic_center_upper_ticks()[:2]
    results = []
    for (alpha, a, b, _), bound in zip(old, (971, 819)):
        leading_num = 570 * (SCALE - log_bracket(b, a)[0])
        leading = -(-leading_num // alpha)
        numerator = (SCALE + log_bracket(1149 - alpha, alpha)[0] + log_bracket(a, alpha)[0]
                     + log_bracket(1199 - alpha, 1199 - a)[0])
        upper = leading - 1000 * numerator // 1174
        assert 1000 * upper < -bound * SCALE
        results.append([alpha, upper])
    return results


def main():
    stages = ((210, 11, 2350, (450, 480)), (2310, 13, 30030, (450, 480)),
              (30030, 17, 510510, (450, 480)))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    frames = []
    for W, q, N, alphas in stages:
        rows = proper_flicker_rows(N, bank)
        frames.extend(replay_stage(N, W, q, a, bank, waves[W], rows) for a in alphas)
    operators = {'recursive_prime_wave_bank_promotion': len(waves),
                 'cofactor_stride_phase_capacity': sum(f['stride_checks'] for f in frames),
                 'tilted_lobe_q_interval_cover': sum(f['geometry_cells'][1] for f in frames),
                 'ordered_pair_quotient_transfer': sum(f['ordered_low_transfer_checks'] for f in frames),
                 'screened_fifth_rotor_projection': sum(len(f['rotor_mod12_loads']) for f in frames)}
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE,
               'centering_upper_ticks': center_bounds(), 'frames': frames,
               'native_operator_receipts': operators}
    (HERE / 'rotor_extended_pair_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(operators, sort_keys=True))


if __name__ == '__main__':
    main()
