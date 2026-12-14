#!/usr/bin/env python3
"""Replay all predecessor lane windows and effective repeated-source debits."""

from bisect import bisect_right
from collections import Counter, defaultdict
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_least_source_cutoff_transfer import direct_delta, extended_cutoff
from verify_near_source_phase import root_floor
from verify_paired_frontier_progress import anchor_for_shell
from verify_rotor_extended_pairs import profile_from_flicker
from verify_triangular_high_modulus import address_weight


HERE = Path(__file__).resolve().parent


def progressive_shadow(lo, hi, bank, q):
    rows = defaultdict(list)
    for p in bank[bisect_right(bank, q - 1):bisect_right(bank, root_floor(hi, 2))]:
        for u in range(max(p, lo // p + 1), hi // p + 1):
            x = p * u
            assert lo < x <= hi and pulse(p, x)
            rows[x].append(p)
    return rows


def portfolio(W, j, bank, waves):
    V = max(w for w in waves if w < W)
    p = W // V
    q_index = bisect_right(bank, p)
    q = bank[q_index]
    assert p * V == W and bank[q_index - 1] == p
    m = min(q, 2 * p)
    lo, hi = j * W, (j + 2) * W + 1
    shadow_bank = bank[q_index:bisect_right(bank, root_floor(hi, 2))]
    shadow = progressive_shadow(lo, hi, bank, q)
    promoted = {lo + k * W + r for r in waves[W] for k in range(2)}
    exit_slot = hi
    clear = sum(not shadow[x] for x in promoted)
    dead = clear == 0 and bool(shadow[exit_slot])
    if j == 1 or dead:
        ordered = sorted(promoted | {exit_slot})
        samples = min(16, len(ordered))
        for i in range(samples):
            x = ordered[i * len(ordered) // samples]
            factors = profile(x, bank)
            assert bool(shadow[x]) == (len(factors) != 1 or factors[0][1] != 1)
    covered = set()
    checks = Counter()
    best = None
    for r in waves[V]:
        for phase in range(2 * p - m + 1):
            a = lo + V * phase + r
            addresses = [a + i * V for i in range(m) if not pulse(p, a + i * V)]
            assert m - 2 <= len(addresses) <= m and set(addresses) <= promoted
            assert all(divmod(x, V)[1] == r for x in addresses)
            covered.update(addresses)
            union = set()
            excess = active = 0
            for x in addresses:
                sources = shadow[x]
                assert not union.intersection(sources)
                union.update(sources)
                active += bool(sources)
                excess += max(0, len(sources) - 1)
            assert len(union) == active + excess <= len(shadow_bank)
            if dead:
                assert m - 2 + excess <= len(shadow_bank)
                checks['dead_portfolio_lane_windows'] += 1
            floor = max(0, len(addresses) + excess - len(shadow_bank))
            assert floor <= len(addresses) - active
            checks['bank_capacity_certifies_live_windows'] += int(floor > 0)
            checks['windows_with_extra_collision_charge'] += int(excess > 0)
            checks['lane_windows'] += 1
            if best is None or len(addresses) + excess > best['required_if_all_dead']:
                reached = []
                for x in addresses:
                    labels = profile(x, bank)
                    placed = [(u, x // u) for u in shadow[x]]
                    for u, cof in placed:
                        assert x == u * cof and pulse(u, x) and u * u <= x
                    reached.append({'physical': x, 'wave_coordinate': divmod(x, W),
                                    'old_wave_coordinate': divmod(x, V), 'strikes_and_cofactors': placed,
                                    'depths': labels, 'species': exact_species(labels)})
                best = {'predecessor_lane': r, 'subwave_phase': phase, 'excess': excess,
                        'required_if_all_dead': len(addresses) + excess, 'rows': reached}
    assert covered == promoted and len(promoted) == 2 * len(waves[W])
    checks['covered_promoted_slots'] += len(covered)
    assert len(shadow_bank) >= 3 or not dead
    return {'W': W, 'V': V, 'j': j, 'p': p, 'q': q, 'old_run': m, 'first': lo, 'last': hi,
            'old_lanes': len(waves[V]), 'promoted_lanes': len(waves[W]), 'clear_slots': clear,
            'exit_clear': not shadow[exit_slot], 'joint_dead': dead, 'bank_size': len(shadow_bank),
            'all_lane_bank_onset': bank[q_index + m - 3] * bank[q_index + m - 3],
            'one_lane_bank_onset': bank[q_index + 2] * bank[q_index + 2],
            'checks': dict(checks), 'largest_demand': best}


def repeat_debit(N, Y, bank, waves):
    W, H, M, ruler, log_ticks = anchor_for_shell(N)
    L, U = N * N, N * (N + 2)
    B = root_floor(U, 3)
    extended = extended_cutoff(N)
    source_product, rank_cap = 1, 0
    for p in bank[bisect_right(bank, Y):]:
        source_product *= p
        if source_product > U:
            break
        rank_cap += 1
    assert source_product > U
    count, depth_blind_count, high_cofactor, examples = 0, 0, set(), {}
    clock_checks = clock_crossings = 0
    units = set(waves[W])
    weighted = 0
    for p in bank[bisect_right(bank, Y):bisect_right(bank, N)]:
        p2 = p * p
        depth_blind_count += U // p - L // p
        for u in range(L // p2 + 1, U // p2 + 1):
            x = p2 * u
            assert pulse(p2, x) and L < x <= U
            count += 1
            if p > B:
                assert u <= B and u not in high_cofactor
                high_cofactor.add(u)
            if p <= 67:
                # #166 proper source coefficient and its exact depth-two shell.
                stride = W * p
                pre = int(p % W in units and pulse(p, p))
                after = int((p + stride) % W in units and pulse(p, p + stride))
                assert after * int(p2 <= p + stride) == pre * int(p < p2 <= p + stride)
                clock_crossings += pre * int(p < p2 <= p + stride)
                depth_stride = stride * p2
                before = int(x % W in units and pulse(p2, x) and not pulse(p2 * p, x))
                shifted = x + depth_stride
                after_depth = int(shifted % W in units and pulse(p2, shifted) and not pulse(p2 * p, shifted))
                assert after_depth == before
                clock_checks += 2
    row_cap = 2 * N // Y + 2 * B
    assert count <= row_cap and count < depth_blind_count
    for x, sources in proper_flicker_rows(N, bank).items():
        if sources[0] <= Y or not any(pulse(p * p, x) for p in sources):
            continue
        depths = profile_from_flicker(x, sources)
        assert len(depths) <= rank_cap
        read = abs(direct_delta(tuple(p for p, _ in depths), N, extended))
        assert read <= 1 << rank_cap
        weighted += address_weight(x, L, H, M) * read
        if read and not examples:
            p, depth = next((p, e) for p, e in depths if e > 1)
            pp = prod([p] * depth)
            next_prime = bank[bisect_right(bank, depths[0][0])]
            q, k = depths[0]
            full_depth = sum(e for _, e in depths)
            birth = prod([q] * k + [next_prime] * (full_depth - k))
            assert birth <= x and pulse(pp, x) and not pulse(pp * p, x)
            examples = {'physical': x, 'wave_coordinate': divmod(x, W), 'depths': depths,
                        'power_modulus': pp, 'cofactor_coordinate': divmod(x, pp),
                        'first_owner_birth': birth, 'species': exact_species(depths), 'absolute_delta': read}
    budget = row_cap * (1 << rank_cap)
    assert weighted <= budget * H * M
    rung, anchor, _ = ruler
    ticks, frac_rem = divmod(budget * rung * anchor, M)
    anchor_num, slot = divmod(ticks, rung)
    assert ticks == rung * anchor_num + slot and 0 <= frac_rem < M
    return {'N': N, 'Y': Y, 'W': W, 'H': H, 'M': M, 'ruler': ruler, 'sqrt_frontier': N,
            'largest_cofactor_at_high_source': max(high_cofactor, default=0), 'rank_cap': rank_cap,
            'korial_first_excluded': source_product, 'repeat_pulses': count,
            'depth_blind_source_pulses': depth_blind_count, 'exact_clock_checks': clock_checks,
            'proper_shadow_first_crossings': clock_crossings,
            'repeated_row_cap': row_cap, 'absolute_delta_weight_numerator': weighted,
            'weight_denominator': M * M, 'normalized_debit_upper_ticks': -(-budget * log_ticks[1] // M),
            'shifted_euler_pincer_for_debit_per_H': [[ticks, ticks + 1], rung * anchor, [anchor_num, slot]],
            'placed_example': examples}


def main():
    waves = prefix_waves()
    cases = ((6, 1), (6, 87), (30, 1), (30, 360), (30, 4484), (30, 5198),
             (210, 1), (210, 2077490), (2310, 1), (2310, 4620), (30030, 1), (30030, 60060))
    last = max((j + 2) * W + 1 for W, j in cases)
    bank = source_bank(root_floor(last, 2) + 100)
    portfolios = [portfolio(W, j, bank, waves) for W, j in cases]
    repeats = [repeat_debit(N, Y, bank, waves) for N, Y in ((2350, 3), (20887, 7), (30030, 11))]
    checks = Counter()
    for row in portfolios:
        checks.update(row['checks'])
    checks['repeat_square_onset_pulses'] = sum(row['repeat_pulses'] for row in repeats)
    checks['newton_shadow_clock_checks'] = sum(row['exact_clock_checks'] for row in repeats)
    assert all(checks.values()) and any(r['joint_dead'] for r in portfolios)
    assert any(r['old_run'] - 2 > 3 and r['all_lane_bank_onset'] > r['one_lane_bank_onset'] for r in portfolios)
    receipt = {'all_checks_ok': True, 'native_operator_receipts': dict(checks),
               'portfolio_cases': portfolios, 'effective_repeat_debits': repeats}
    (HERE / 'promoted_portfolio_capacity_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(dict(checks), sort_keys=True))


if __name__ == '__main__':
    main()
