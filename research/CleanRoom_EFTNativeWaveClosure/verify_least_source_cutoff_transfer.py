#!/usr/bin/env python3
"""Replay the two moving cutoff strips on the same square-onset carrier."""

from collections import Counter, defaultdict
from math import factorial, prod
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import root_floor
from verify_ordered_prefix_frontier import (
    DENSITY_SCALE, MESH, dickman_enclosure, integer_power, prefix_terms,
)
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, directed_ratio, log_bracket, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_triangular_high_modulus import address_weight, triangular_count


HERE = Path(__file__).resolve().parent


def bracket_cutoff_mass():
    """Directed rectangles for the Dickman mass and its moving-strip read."""
    stop = 12
    size = stop * MESH
    lo, hi = dickman_enclosure(size)
    density_unit = MESH * DENSITY_SCALE
    tail = 2 * density_unit // factorial(stop) + 1
    total = sum(lo[1:]), sum(hi[:-1]) + tail
    coefficient_units = density_unit * SCALE
    reads = {}
    for cut in (0, 1, 2, 4, 8):
        # For v >= cut, integrate log((v+1)/v) against rho(v).
        # For cut-1 <= v < cut, the logarithm is log((v+1)/cut).
        low = high = 0
        start = cut - 1 if cut else 1
        if cut == 0:
            left, right = log_bracket(2, 1)
            low, high = 2 * left * density_unit, 2 * right * density_unit
        for i in range(start * MESH, size):
            den_i, den_next = max(cut * MESH, i), max(cut * MESH, i + 1)
            log_i = log_bracket(i + MESH, den_i)
            log_next = log_bracket(i + 1 + MESH, den_next)
            low += lo[i + 1] * min(log_i[0], log_next[0])
            high += hi[i] * max(log_i[1], log_next[1])
        high += tail * SCALE
        reads[cut] = (low, high)
    low, high = reads[0]
    assert max(low, total[0] * SCALE) <= min(high, total[1] * SCALE)
    assert 17808 * density_unit < 10000 * total[0] <= 10000 * total[1] < 17813 * density_unit
    shares = {
        str(cut): [directed_ratio(low, total[1] * SCALE)[0],
                   directed_ratio(high, total[0] * SCALE)[1]]
        for cut, (low, high) in reads.items()
    }
    assert shares['0'][0] <= SCALE <= shares['0'][1]
    assert all(shares[str(a)][0] > shares[str(b)][1] for a, b in ((0, 1), (1, 2), (2, 4), (4, 8)))
    mask_upper = {}
    c_num, c_den = 97, 500
    for num, den, ceiling in ((11, 250, 10506), (1, 20, 29785), (2, 25, 245341)):
        left = MESH * (c_num * den - 2 * num * c_den) // (num * c_den)
        rho_upper = sum(hi[left:-1]) + tail
        rate = directed_ratio(4 * c_den * c_den * den * rho_upper,
                              density_unit * c_num * (c_num * den - num * c_den))[1]
        assert rate < ceiling * (SCALE // 1000)
        mask_upper[f'{num}/{den}'] = rate
    return {'mesh': MESH, 'tail_start': stop, 'total_rho_ticks': fraction_bounds(total, density_unit),
            'integral_ticks': {str(cut): fraction_bounds(bounds, coefficient_units)
                               for cut, bounds in reads.items()},
            'normalized_tail_from_a_ticks': shares, 'mask_error_per_nu_upper_ticks': mask_upper}


def fraction_bounds(bounds, denominator):
    return [directed_ratio(bounds[0], denominator)[0], directed_ratio(bounds[1], denominator)[1]]


def strip_mark(q, d, N, B):
    return int(N < d <= B < q * d) - int(d <= N < q * d <= B)


def direct_delta(labels, N, B):
    return sum((1 - 2 * (r % 2)) for d, r in divisor_rotor_labels(labels) if N < d <= B)


def extended_cutoff(N):
    target = integer_power(N, 251)
    lo, hi = N, 2 * N
    while integer_power(hi, 250) <= target:
        hi *= 2
    while lo + 1 < hi:
        middle = (lo + hi) // 2
        if integer_power(middle, 250) <= target:
            lo = middle
        else:
            hi = middle
    assert integer_power(lo, 250) <= target < integer_power(lo + 1, 250)
    return lo


def read_cutoffs(N, bank, q_bank):
    W, H, M, ruler, log_ticks = anchor_for_shell(N)
    L, U = N * N, N * (N + 2)
    B = extended_cutoff(N)
    T = power_cutoff(N, 999, 1000)
    masks = {q: (max(q + 1, root_floor(N, 3)), tuple(p for p in reversed(q_bank) if p <= q))
             for q in q_bank}
    checks, by_owner = Counter(), defaultdict(Counter)
    examples = {}
    for x, raw in proper_flicker_rows(N, bank).items():
        pivots = [q for q in raw if q in masks]
        if not pivots:
            continue
        factors = profile_from_flicker(x, raw)
        labels = tuple(p for p, _ in factors)
        squarefree = len(labels) == sum(depth for _, depth in factors)
        w = address_weight(x, L, H, M)
        least, greatest = labels[0], labels[-1]
        if squarefree and least * T >= N and T < greatest <= N:
            outer = x // greatest
            assert outer > N and all(d <= N for d, _ in divisor_rotor_labels(labels[:-1]) if d < outer)
            sharp = sum(1 - 2 * (r % 2) for d, r in divisor_rotor_labels(labels) if d <= N)
            assert sharp == -(1 - 2 * ((len(labels) - 1) % 2)) - 1
            checks['late_sharp_rows'] += 1
        for q in pivots:
            level, bank_labels = masks[q]
            bank_free_labels = tuple(p for p in raw if q < p <= T)
            exact_fold = 0
            for d, r in divisor_rotor_labels(bank_free_labels):
                m = q * d
                left, right = int(d <= N < m), int(d <= B < m)
                edge = strip_mark(q, d, N, B)
                assert edge == right - left
                checks['unpaired_cells'] += left + right
                checks['overlapping_cells'] += left * right
                if not edge:
                    continue
                checks['strip_cells'] += 1
                checks['upper_strips' if edge > 0 else 'lower_strips'] += 1
                e, rem = divmod(x, m)
                assert rem == 0 and pulse(m, x) and e <= N
                if edge > 0:
                    assert (B + 1) * e <= U
                hits = tuple(p for p in bank_labels if pulse(p, e))
                assert hits == tuple(p for p, depth in reversed(factors)
                                     if p <= q and (p != q or depth > 1))
                clear = int(not hits)
                lower, upper = (sum(sign for _, sign in prefix_terms(hits, level, gate)[0])
                                for gate in (False, True))
                mark = (1 - 2 * (r % 2)) * edge
                assert abs(2 * mark * clear - mark * (upper + lower)) <= abs(mark) * (upper - lower)
                checks['nonzero_mask_gaps'] += int(lower < upper)
                checks['false_cells_without_cofactor_mask'] += 1 - clear
                exact_fold += mark * clear * int(all(p <= T for p in labels))
                if len(examples) < 4:
                    kind = ('upper' if edge > 0 else 'lower') + ('_clear' if clear else '_struck')
                    if kind not in examples:
                        t, slot = divmod(x, W)
                        assert x == W * t + slot == m * e
                        assert triangular_count(L, L + H, m, M) == sum(
                            address_weight(y, L, H, M) for y in range((L // m + 1) * m, U + 1, m)
                        )
                        examples[kind] = {
                            'physical': x, 't_wave': t, 'r_slot': slot, 'modulus': m,
                            'u_cof': e, 'rem': rem, 'q': q, 'd': d, 'mark': mark, 'depths': factors,
                            'species': exact_species(factors), 'cofactor_hits': hits, 'mask': [lower, upper],
                        }
            if squarefree:
                direct = direct_delta(labels, N, B) if q == least and greatest <= T else 0
                assert exact_fold == direct
                by_owner[q]['signed_delta'] += w * exact_fold
                checks['independent_row_scores'] += 1
    assert checks['unpaired_cells'] - checks['strip_cells'] == 2 * checks['overlapping_cells']
    return {'N': N, 'W': W, 'H': H, 'M': M, 'factorial_ruler': ruler, 'log_ticks': log_ticks,
            'B': B, 'T': T, 'weight_denominator': M * M, 'checks': dict(checks),
            'owner_weighted_delta': {str(q): by_owner[q]['signed_delta'] for q in sorted(by_owner)},
            'examples': examples}


def constructed_rank_controls(bank):
    controls = []
    for rank in (7, 9, 11, 13, 15):
        labels = tuple(bank[8:8 + rank])
        x = prod(labels)
        assert all(p * p <= x and pulse(p, x) for p in labels)
        N = root_floor(x, 2)
        W, H, M, ruler, _ = anchor_for_shell(N)
        q = labels[0]
        top = (101 * N) // 100
        cells = [(d, r, strip_mark(q, d, N, top)) for d, r in divisor_rotor_labels(labels[1:])]
        live = [(d, r, c) for d, r, c in cells if c]
        assert direct_delta(labels, N, top) == sum((1 - 2 * (r % 2)) * c for _, r, c in live)
        for d, _, c in live:
            e, rem = divmod(x, q * d)
            assert rem == 0 and e <= N and (c < 0 or (top + 1) * e <= N * (N + 2))
        controls.append({'rank': rank, 'N': N, 'W': W, 'H': H, 'M': M, 'B': top, 'ruler': ruler,
                         'physical': x, 'wave_coordinate': divmod(x, W), 'q': q,
                         'factors': labels, 'strip_cells': len(live), 'first_marks': live[:3]})
    return controls


def main():
    cases = (2350, 20887, 117091, 510510)
    bank = source_bank(cases[-1])
    q_bank = tuple(p for p in bank if p <= 31)
    shells = [read_cutoffs(N, bank, q_bank) for N in cases]
    counters = Counter()
    for row in shells:
        counters.update(row['checks'])
    assert counters['overlapping_cells'] and counters['false_cells_without_cofactor_mask']
    assert counters['upper_strips'] and counters['lower_strips'] and counters['late_sharp_rows']
    controls = constructed_rank_controls(bank)
    receipt = {'all_checks_ok': True, 'native_operator_receipts': dict(counters),
               'square_shells': shells, 'constructed_rank_controls': controls,
               'dickman_mass': bracket_cutoff_mass()}
    (HERE / 'least_source_cutoff_transfer_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps(dict(counters), sort_keys=True))


if __name__ == '__main__':
    main()
