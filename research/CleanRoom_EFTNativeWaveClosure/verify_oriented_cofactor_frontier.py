#!/usr/bin/env python3
"""Read both signed arms, lifted source phases, and the square-endpoint gates."""

from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import root_floor
from verify_ordered_prefix_frontier import integer_power
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, directed_ratio, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_triangular_high_modulus import address_weight, triangular_count


HERE = Path(__file__).resolve().parent
ROTOR = ((1, 0), (0, 1), (-1, 0), (0, -1))


@lru_cache(maxsize=4096)
def square_residues(p):
    return frozenset(r * r % p for r in range(p))


def lifted_endpoint(x, m, p):
    quotient, remainder = divmod(x, m)
    lift, shear = divmod(quotient, p)
    lifted = lift, remainder + m * shear
    assert lifted == divmod(x, m * p)
    return lifted


def square_gates(checks, x, N, m, candidates):
    a, b = x - N * N, (N + 1) * (N + 1) - x
    for p in candidates:
        if pulse(p, m):
            continue
        left = -a % p in square_residues(p)
        right = b % p in square_residues(p)
        # The two squares differ by 2*t + 1 on their shared square phase.
        t = (a + b - 1) * ((p + 1) // 2) % p
        assert t == N % p
        same_phase = (t * t + a) % p == 0 and ((t + 1) * (t + 1) - b) % p == 0
        hit = lifted_endpoint(x, m, p)[1] == 0
        assert same_phase == hit == bool(pulse(p, x // m))
        assert not hit or (left and right)
        checks['coupled_square_phase_checks'] += 1
        checks['two_ends_pruned'] += int(not (left and right))
        checks['shared_phase_extra_pruned'] += int(left and right and not hit)
        checks['square_phase_hits'] += int(hit)


def phase_catalog(W, unit_lanes, bank):
    residues = {a * a % (4 * W) for a in unit_lanes}
    odd_sources = [p for p in bank if p > 2 and pulse(p, W)]
    assert prod((2, *odd_sources)) == W
    assert len(residues) == prod((p - 1) // 2 for p in odd_sources)
    assert len(residues) * (1 << len(odd_sources)) == len(unit_lanes)
    return residues, odd_sources


def shell_frontier(N, bank, waves):
    W, H, M, ruler, logs = anchor_for_shell(N)
    L, U = N * N, N * (N + 2)
    checks, tables = Counter(), defaultdict(Counter)
    square_lanes, old_sources = phase_catalog(W, waves[W], bank[:16])
    if N % W in waves[W]:
        assert L % (4 * W) in square_lanes
    candidates = tuple(p for p in bank if 3 <= p <= 23)
    first_q = power_cutoff(N, 1, 5)
    q_edges = [power_cutoff(N, num, den) for num, den in ((1, 4), (1, 3), (2, 5), (1, 2))]
    box_q = power_cutoff(N, 41, 100), power_cutoff(N, 45, 100)
    box_d = power_cutoff(N, 61, 100), power_cutoff(N, 68, 100)
    n_carry = integer_power(N, 999)
    examples, box_hits = {}, set()
    for x, raw in proper_flicker_rows(N, bank).items():
        q = raw[0]
        if q <= first_q:
            continue
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        if len(labels) < 3:
            continue
        band = sum(q > edge for edge in q_edges)
        rotor = ROTOR[len(labels) % 4]
        rail = x % 12
        chiral = 1 if x % 4 == 1 else -1
        assert rail in (1, 5, 7, 11) and q > 2
        table = tables[(band, len(labels), rail, chiral, *rotor)]
        w = address_weight(x, L, H, M)
        direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
        prefix_index = bisect_right(bank, q)
        caps = 0
        product = 1
        for p in bank[prefix_index:prefix_index + len(labels)]:
            if product * p > N:
                break
            product *= p
            caps += 1
        if len(labels) % 2 and len(labels) - 1 > 4 * (caps // 2):
            assert direct <= 0
            checks['korial_nonpositive_rows'] += 1
        if q * q * q * q > N and len(labels) >= 7:
            assert direct <= 0
            checks['quartic_high_rank_nonpositive'] += 1
        oriented = 0
        for d, rank_d in divisor_rotor_labels(labels[1:]):
            e, rem = divmod(x, q * d)
            assert rem == 0
            if not d < e <= N:
                continue
            m = q * d
            rank_e = len(labels) - 1 - rank_d
            assert N < m and d * d * q <= U and d > 1 and rank_e > 0
            physical_rank_e = tuple(p for p in labels[1:] if pulse(p, e))
            assert len(physical_rank_e) == rank_e and prod(physical_rank_e) == e
            sign_d, sign_e = 1 - 2 * (rank_d % 2), 1 - 2 * (rank_e % 2)
            score = sign_d + sign_e
            oriented += score
            if q * q * q > N:
                assert max(rank_d, rank_e) <= 2 and score == 2 * rotor[1]
                checks['rotor_derived_cells'] += 1
            if integer_power(q, 5) > U:
                assert rank_d == 1 and score <= 0
            checks['oriented_cells'] += 1
            # Treating the clear cofactor as the same sign as the first arm
            # double-counts the first sign on mixed-rank cells.
            checks['lost_quotient_sign_ablation'] += int(2 * sign_d != score)
            table['weight'] += w
            table['score_weight'] += score * w
            table['rough_bit_proxy_weight'] += 2 * sign_d * w
            safe = integer_power(m, 1000) < n_carry * integer_power(d, 250)
            table['unit_lift_weight'] += safe * w
            table['negative_unit_lift_weight'] += safe * (score < 0) * w
            table['positive_weight'] += (score > 0) * w
            table['negative_weight'] += (score < 0) * w
            if score < 0 and box_q[0] < q <= box_q[1] and box_d[0] < d <= box_d[1]:
                assert rank_d == rank_e == 1 and safe and x not in box_hits
                table['interior_box_credit'] += 2 * w
                box_hits.add(x)
                checks['interior_negative_box'] += 1
            for j in physical_rank_e:
                lifted = m * j
                lifted_fourth = integer_power(lifted, 4)
                n_fourth = integer_power(N, 4)
                assert n_fourth * d < lifted_fourth and n_fourth * (q * j) < lifted_fourth
                assert q * d > N and d * j > N and lifted_endpoint(x, m, j)[1] == 0
                checks['nonunit_lifts_outside_room'] += 1
            square_gates(checks, x, N, m, candidates)
            key = 'negative' if score < 0 else 'positive' if score > 0 else 'mixed'
            if key not in examples:
                wave, slot = divmod(x, W)
                assert x == W * wave + slot == m * e and pulse(m, x)
                assert triangular_count(L, L + H, m, M) == sum(
                    address_weight(y, L, H, M) for y in range((L // m + 1) * m, U + 1, m)
                )
                examples[key] = {'physical': x, 't_wave': wave, 'r_slot': slot, 'modulus': m,
                                 'u_cof': e, 'rem': rem, 'q': q, 'd': d, 'rank_d_rank_e': [rank_d, rank_e],
                                 'depths': factors, 'species': exact_species(factors), 'rotor': rotor,
                                 'rail': rail, 'chi4': chiral, 'score': score, 'unit_lift': safe}
        assert oriented == direct
        checks['independent_direct_divisor_scores'] += 1
    scaled = sum(table['interior_box_credit'] for table in tables.values())
    assert scaled == 2 * sum(address_weight(x, L, H, M) for x in box_hits)
    return {'N': N, 'W': W, 'H': H, 'M': M, 'measure_denominator': M * M, 'ruler': ruler,
            'old_square_phase_bank': old_sources, 'unit_square_phases_mod_4W': len(square_lanes),
            'N_is_unit_at_W': N % W in waves[W], 'N_square_phase': L % (4 * W),
            'least_source_edges': q_edges, 'interior_box': [box_q, box_d],
            'interior_credit_log_ticks': [scaled * logs[0] // (H * M * M),
                                          -(-scaled * logs[1] // (H * M * M))],
            'checks': dict(checks), 'examples': examples,
            'strata_by_band_rank_mod12_chiral_rotor': [[list(key), dict(v)] for key, v in sorted(tables.items())]}


def seven_source_control(bank):
    start = bisect_right(bank, 100)
    labels = tuple(bank[start:start + 7])
    x = prod(labels)
    q = labels[0]
    N = root_floor(x, 2)
    W, H, M, ruler, _ = anchor_for_shell(N)
    assert q * q * q * q > N and (N * N < x <= N * (N + 2))
    assert all(p * p <= x and pulse(p, x) for p in labels)
    direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
    cells = [(d, x // (q * d), rank) for d, rank in divisor_rotor_labels(labels[1:])
             if d < x // (q * d) <= N]
    assert all(rank == 3 and q * d * e == x for d, e, rank in cells)
    assert direct == -2 * len(cells) < 0
    d, e, rank = cells[0]
    return {'physical': x, 'N': N, 'W': W, 'H': H, 'M': M, 'ruler': ruler,
            'wave_coordinate': divmod(x, W), 'cofactor_coordinate': divmod(x, q * d),
            'factors': labels, 'q': q, 'd': d, 'e': e, 'rank_d': rank, 'signed_score': direct}


def positive_quintet_ceiling():
    """Outward integer rectangles for the short-arm quadratic charge."""
    grid, cells = 10000, 64
    sums = {}
    for k in range(3100, 3750):
        width = 2 * grid - 5 * k
        reserve = 8 * grid * cells * 999 // 1000 - 20 * cells * (k + 1)
        value = 0
        for j in range(1, cells + 1):
            denominator = k * k * k * cells * (reserve - 3 * width * j)
            assert denominator > 0
            value += -(-4 * grid * width * width * j * SCALE // denominator)
        sums[k] = value
    budgets = {str(k): sum(sums[s] for s in range(k, 3750)) for k in (3100, 3200, 3300, 3400, 3500)}
    top = directed_ratio(5, 48)[1]
    assert budgets['3100'] + top < 698 * (SCALE // 1000)
    return {'grid': grid, 'inner_cells': cells, 'upper_ticks_to_3750': budgets,
            'upper_ticks_above_3750': top, 'upper_ticks_above_3100': budgets['3100'] + top}


def main():
    cases = (2350, 20887, 117091, 510510)
    bank = source_bank(cases[-1])
    waves = prefix_waves()
    results = [shell_frontier(N, bank, waves) for N in cases]
    native = Counter()
    for row in results:
        native.update(row['checks'])
    assert all(native[k] > 0 for k in ('interior_negative_box', 'lost_quotient_sign_ablation',
                                      'nonunit_lifts_outside_room')), native
    positive_counts = {key: value for key, value in native.items() if value}
    # Lower rectangular integral pincer conditional on both prime placements.
    model_floor = directed_ratio(2 * 4 * 7 * 100, 45 * 68 * 98)[0]
    assert 5 * model_floor > 100 * 876 * (SCALE // 1_000_000)
    receipt = {'all_checks_ok': True, 'native_operator_receipts': positive_counts,
               'conditional_model_credit_lower_ticks': model_floor, 'shells': results,
               'seven_source_control': seven_source_control(bank), 'quintet_budget': positive_quintet_ceiling()}
    (HERE / 'oriented_cofactor_frontier_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(dict(native), sort_keys=True))


if __name__ == '__main__':
    main()
