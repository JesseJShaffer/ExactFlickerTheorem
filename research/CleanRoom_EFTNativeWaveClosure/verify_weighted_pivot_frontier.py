#!/usr/bin/env python3
"""Replay the weighted proper-pivot split and certify its Euler coefficient."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from math import isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_full_proper_source_fold import positive_log_bracket
from verify_near_source_phase import factorial_ruler
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE, add_interval
from verify_quintet_physical_debit import log_ratio_bounds
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_stationary_shift_frontier import address_weight, convolve_shifts, shift_axes


HERE = Path(__file__).resolve().parent
THETA = Fraction(27, 500)
DELTA = Fraction(1, 1000)
SWITCH = Fraction(14, 15)
HEAD_UPPER = 854588623


def mask_product_level(gamma):
    return max(Fraction(499, 500) - 3 * gamma / 4, gamma / 2 - Fraction(253, 1500))


def directed_credit(mesh):
    offset = DELTA / THETA
    prime_lower, net_lower = 0, 0
    for i in range(2 * mesh):
        t0, t1 = 1 + Fraction(i, mesh), 1 + Fraction(i + 1, mesh)
        pair_log = log_ratio_bounds(t1 - 1, Fraction(1))[1] if i >= mesh else Fraction(0)
        for j in range(mesh):
            r0 = offset + (t0 - offset) * j / mesh
            r1 = offset + (t1 - offset) * (j + 1) / mesh
            g0, g1 = 1 - THETA * r1, 1 - THETA * r0
            s0 = mask_product_level(min(g1, max(g0, SWITCH))) / THETA - t1
            s1 = max(mask_product_level(g0), mask_product_level(g1)) / THETA - t0
            assert 2 < s0 <= s1
            f_lo = 2 * log_ratio_bounds(s0 - 1, Fraction(1))[0] / s1
            net = f_lo
            if pair_log:
                assert s1 <= 5
                extra = max(Fraction(0), s1 - 3)
                net -= pair_log * 2 * (1 + extra * extra / 4) / s0
            box = net * (1 - offset / (t0 if net >= 0 else t1)) * SCALE / (mesh * mesh)
            net_lower += box.numerator // box.denominator
            if i < mesh:
                prime_lower = net_lower
    assert net_lower > 799 * SCALE // 1000
    return {'mesh_per_unit': mesh, 'scale': SCALE, 'single_label_credit_ticks': prime_lower,
            'net_credit_ticks': net_lower, 'receiver_budget_ticks': net_lower - 2 * HEAD_UPPER}


@lru_cache(maxsize=65536)
def log_interval(x):
    return positive_log_bracket(x)


def describe_cell(x, W, q, d, e, factors, clear, w):
    modulus = q * d
    wave, slot = divmod(x, W)
    cof, rem = divmod(x, modulus)
    assert x == W * wave + slot and cof == e and rem == 0
    assert pulse(q, x) and pulse(d, x // q) and pulse(modulus, x)
    assert rem == x % q + q * ((x // q) % d)
    return {'x': x, 't_wave': wave, 'r_slot': slot, 'pivot': q, 'short_arm': d,
            'divisor': modulus, 'u_cof': cof, 'rem': rem, 'factor_depths': factors,
            'species': exact_species(factors), 'cofactor_clear': clear, 'address_weight': w}


def replay(N, Z, D, Q, extra, bank):
    L, U = N * N, N * (N + 2)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, extra)
    shift_prefix = [0]
    for count in convolve_shifts(axes):
        shift_prefix.append(shift_prefix[-1] + count)
    head_bank = tuple(p for p in bank if p <= Z)
    max_shift = len(shift_prefix) - 1
    assert D * D <= N and D < (Z + 1) * (Z + 1) * (Z + 1) and Q <= N
    checks, measures, examples = Counter(), defaultdict(dict), {}

    for x, raw in proper_flicker_rows(N, bank).items():
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(depth != 1 for _, depth in factors):
            continue
        labels = tuple(p for p, _ in factors)
        direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
        pos = x - L
        w = shift_prefix[min(max_shift, pos)] - shift_prefix[max(0, min(max_shift, pos - H))]
        full_clear = all(p > Z for p in labels)
        parity = len(labels) % 4
        band = measures[(parity, x % 12, x % 4)]
        row_lo, row_hi, sum_labels = 0, 0, 0
        for q in labels:
            kept, remaining, omitted = 0, 0, 0
            terms = tuple(p for p in labels if p != q)
            for d, rank in divisor_rotor_labels(terms):
                if d > N or q * d <= N:
                    continue
                e, rem = divmod(x, q * d)
                assert 1 < d and 1 < e <= N and rem == 0
                sign = 1 - 2 * (rank % 2)
                if q <= Q and d <= D:
                    assert e > D
                    if q > Z and all(not pulse(p, d) for p in head_bank):
                        clear = all(not pulse(p, e) for p in head_bank)
                        assert clear == full_clear and rank in (1, 2)
                        key = (rank, parity, clear)
                        if key not in examples:
                            assert w == address_weight(x, L, H, axes)
                            examples[key] = describe_cell(x, W, q, d, e, factors, clear, w)
                        if clear:
                            kept += sign
                            checks['selected_signed_cells'] += 1
                            if parity % 2 == 0:
                                checks['selected_even_reversals'] += 1
                            if rank == 2:
                                checks['selected_two_label_cells'] += 1
                        else:
                            omitted += sign
                            checks['cofactor_mask_rejections'] += 1
                elif full_clear:
                    remaining += sign
            if full_clear:
                assert kept + remaining == direct
                checks['proper_pivot_checks'] += 1
            if kept or remaining or omitted or full_clear:
                lo, hi = log_interval(q)
                if full_clear:
                    sum_labels += lo
                    row_lo += kept * lo
                    row_hi += remaining * lo
                for key, value in (('selected', kept), ('remaining', remaining), ('off_increment', omitted)):
                    if value:
                        band[key] = add_interval(band.get(key, (0, 0)), w * value, lo, hi)
        if full_clear:
            assert row_lo + row_hi == direct * sum_labels
            checks['weighted_row_checks'] += 1
            if parity % 2 == 0:
                assert direct == 0 and row_lo == -row_hi
    return {'N': N, 'W': W, 'H': H, 'head': Z, 'short_arm_cap': D, 'pivot_cap': Q,
            'factorial_ruler': ruler, 'shift_axes': axes, 'weight_denominator': prod(axes),
            'checks': dict(checks), 'rotor_mod12_chiral_bins': [[list(k), v] for k, v in sorted(measures.items()) if v],
            'addressed_examples': [examples[k] for k in sorted(examples)]}


def exact_cut_controls():
    all_exponents = (89, 107, 127, 521, 607, 1279)
    exponent_bank = source_bank(max(all_exponents))
    labels = {}
    for r in all_exponents:
        assert r in exponent_bank
        p = (1 << r) - 1
        a = 4
        for _ in range(r - 2):
            a = (a * a - 2) % p
        assert a == 0
        labels[r] = p

    results = []
    for first, second in (((127,), (89, 521, 607)), ((89, 107), (127, 521, 607))):
        q = labels[1279]
        d, e = prod(labels[r] for r in first), prod(labels[r] for r in second)
        x = q * d * e
        N = isqrt(x)
        assert N * N < x <= N * (N + 2) and q <= N and e <= N
        bits = N.bit_length()
        assert 500 * d.bit_length() < 81 * (bits - 1)
        assert 500 * (e.bit_length() - 1) > 81 * bits
        assert 1000 * q.bit_length() < 999 * (bits - 1)
        factors = sorted((labels[r], 1) for r in (1279, *first, *second))
        assert min(500 * (p.bit_length() - 1) for p, _ in factors) > 27 * bits
        assert len(factors) == len(set(p for p, _ in factors))
        assert all(pulse(p, x) and not pulse(p * p, x) for p, _ in factors)
        assert q * d > N
        W = 30030
        H = W * (N // W)
        axes = shift_axes(N, H, 6)
        assert address_weight(x, N * N, H, axes) > 0
        cell = describe_cell(x, W, q, d, e, factors, True, 1)
        del cell['address_weight']
        cell.update({'N': N, 'W': W, 'H': H, 'factorial_ruler': factorial_ruler(N),
                     'positive_frame_weight': True, 'signed_short_rank': 1 - 2 * (len(first) % 2),
                     'complement_sign': 1 - 2 * (len(second) % 2), 'mersenne_exponents': [1279, *first, *second]})
        results.append(cell)
    return results


def main():
    cases = ((2350, 2, 24, 2280, 4), (20887, 5, 120, 20500, 5),
             (117091, 7, 300, 114000, 6), (510510, 11, 576, 505000, 7))
    bank = source_bank(cases[-1][0])
    runs = [replay(*case, bank) for case in cases]
    totals = Counter()
    for run in runs:
        totals.update(run['checks'])
    assert all(totals[k] > 0 for k in ('weighted_row_checks', 'proper_pivot_checks', 'selected_signed_cells',
                                       'selected_two_label_cells', 'selected_even_reversals', 'cofactor_mask_rejections'))
    credit = directed_credit(384)
    output = {'all_checks_ok': True, 'native_operator_receipts': dict(totals), 'coefficient': credit,
              'shells': runs, 'exact_cut_controls': exact_cut_controls()}
    (HERE / 'weighted_pivot_frontier_receipt.json').write_text(json.dumps(output, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'checks': dict(totals), 'coefficient': credit}, sort_keys=True))


if __name__ == '__main__':
    main()
