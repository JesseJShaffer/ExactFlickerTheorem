#!/usr/bin/env python3
"""Exact replay of the higher-order frame average and the two carry levels."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import json
from math import comb, isqrt, prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, pulse
from verify_all_lane_cofactor_capacity import source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler
from verify_ordered_prefix_frontier import DENSITY_SCALE, MESH, dickman_enclosure, integer_power, prefix_terms
from verify_paired_frontier_progress import anchor_for_shell
from verify_prime_source_phase import SCALE
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker


HERE = Path(__file__).resolve().parent
STATIONARY = Fraction(997, 3000)
TRIANGULAR = Fraction(249, 1000)


def constant_budget():
    lo, hi = dickman_enclosure(15 * MESH)
    small = 1800 * Fraction(160, 159) * prod(Fraction(3, 4 * k) for k in range(1, 19))
    values = {}
    panels = 2048

    def upper_rho(t):
        assert 1 <= t < 15
        return Fraction(hi[int(t * MESH)], DENSITY_SCALE)

    def lower_rho(t):
        assert 1 <= t < 15
        v = t * MESH
        return Fraction(lo[-(-v.numerator // v.denominator)], DENSITY_SCALE)

    for tick in (44, 50, 54, 60, 66, 70, 75, 80, 90, 100, 110, 120, 130, 140):
        theta = Fraction(tick, 1000)
        switch = min(Fraction(1), 1 / (15 * theta))
        bound = Fraction(0)
        step = switch / panels
        for j in range(1, panels + 1):
            s = STATIONARY / theta - 1 - j * step / 2
            bound += step * upper_rho(s) / STATIONARY
        if switch < 1:
            step = (1 - switch) / panels
            for j in range(1, panels + 1):
                left, right = switch + (j - 1) * step, switch + j * step
                s_lo = TRIANGULAR / theta - 1 + 3 * left / 4
                s_switch_hi = (15 * STATIONARY - Fraction(1, 2)) * right - 1
                bound += step * (upper_rho(s_lo) / TRIANGULAR +
                                 (1 / STATIONARY - 1 / TRIANGULAR) * lower_rho(s_switch_hi))
        upper = small + Fraction(57, 100) * bound
        values[str(tick)] = -(-upper.numerator * SCALE // upper.denominator)
    assert values['44'] < 148 * SCALE // 10_000_000
    assert values['54'] < 855 * SCALE // 1_000_000
    assert values['60'] < 4346 * SCALE // 1_000_000
    assert values['80'] < 1042 * SCALE // 10_000
    return {'ticks': values, 'scale': SCALE, 'integration_panels_per_piece': panels,
            'dickman_mesh': MESH, 'small_bank_bound': [small.numerator, small.denominator]}


def shift_axes(N, H, extra):
    available = 2 * N - H
    broad = available // 4 + 1
    narrow = (available - 2 * (broad - 1)) // extra + 1
    axes = (broad, broad) + (narrow,) * extra
    assert sum(n - 1 for n in axes) + H <= 2 * N
    return axes


def convolve_shifts(axes):
    values = [1]
    for length in axes:
        sliding, grown = 0, []
        for i in range(len(values) + length - 1):
            if i < len(values):
                sliding += values[i]
            if i >= length:
                sliding -= values[i - length]
            grown.append(sliding)
        values = grown
    assert sum(values) == prod(axes)
    assert values == values[::-1]
    return values


def shift_prefix(last, axes):
    broad, narrow, extra = axes[0], axes[-1], len(axes) - 2
    order = len(axes)
    terms = 0
    for i in range(3):
        for j in range(extra + 1):
            edge = last - i * broad - j * narrow
            if edge >= 0:
                terms += (1 - 2 * ((i + j) % 2)) * comb(2, i) * comb(extra, j) * comb(edge + order, order)
    return terms


def address_weight(x, L, H, axes):
    return shift_prefix(x - L - 1, axes) - shift_prefix(x - L - H - 1, axes)


@lru_cache(maxsize=256)
def finite_masks(bank):
    # A finite replay level that exercises both guards at small rulers.
    q = bank[0]
    D = q * q * q + 11
    return tuple(prefix_terms(bank, D, upper)[0] for upper in (False, True))


def replay_shell(N, bank, extra):
    L, U = N * N, N * (N + 2)
    W, H, _, ruler, _ = anchor_for_shell(N)
    axes = shift_axes(N, H, extra)
    copies = convolve_shifts(axes)
    prefix = [0]
    for count in copies:
        prefix.append(prefix[-1] + count)
    checks, bands, examples = Counter(), defaultdict(Counter), {}
    for x, raw in proper_flicker_rows(N, bank).items():
        if not any(q in raw for q in (5, 7, 11)) or 2 in raw or 3 in raw:
            continue
        factors = profile_from_flicker(x, raw)
        if factors[-1][0] > N or any(e != 1 for _, e in factors):
            continue
        labels = tuple(p for p, _ in factors)
        direct = sum(1 - 2 * (rank % 2) for d, rank in divisor_rotor_labels(labels) if d <= N)
        pos = x - L - 1
        w = prefix[min(len(copies), pos + 1)] - prefix[max(0, min(len(copies), pos + 1 - H))]
        assert w == address_weight(x, L, H, axes)
        native = 0
        for q in labels:
            if q not in (5, 7, 11):
                continue
            prefix_bank = tuple(p for p in reversed(bank[:5]) if p <= q)
            small, large = finite_masks(prefix_bank)
            pivot_score = 0
            for d, rank in divisor_rotor_labels(tuple(p for p in labels if p != q and p > q)):
                if d > N or q * d <= N:
                    continue
                base = q * d
                e, rr = divmod(x, base)
                assert e <= N and rr == 0 and pulse(base, x)
                clear = int(not any(pulse(p, e) for p in prefix_bank))
                lower = sum(sign for b, sign in small if pulse(b, e))
                upper = sum(sign for b, sign in large if pulse(b, e))
                assert lower <= clear <= upper
                sign_d = 1 - 2 * (rank % 2)
                pivot_score += sign_d * clear
                checks['clipped_signed_cells'] += 1
                measures = bands[(q, len(labels) % 4, x % 12, x % 4)]
                measures['on'] += w * sign_d * clear
                measures['off_with_plane_cover'] += w * sign_d
                measures['upper'] += w * (upper if sign_d == 1 else -lower)
                measures['lower'] += w * (lower if sign_d == 1 else -upper)
                checks['struck_cofactor_cells'] += 1 - clear
                b = max((m for m, _ in large if pulse(m, e)), default=1)
                assert x % (base * b) == base * (e % b) == 0
                if (b > 1, clear) not in examples:
                    t, r = divmod(x, W)
                    mod = base * b
                    count_pulse = sum(address_weight(addr, L, H, axes)
                                      for addr in range((L // mod + 1) * mod, U + 1, mod))
                    count_shift = sum(c * ((L + i + H) // mod - (L + i) // mod) for i, c in enumerate(copies))
                    assert count_shift == count_pulse and x == W * t + r
                    examples[(b > 1, clear)] = {'x': x, 't_wave': t, 'r_slot': r, 'q': q, 'd': d,
                                                   'mask': b, 'divisor': mod, 'u_cof': x // mod, 'rem': x % mod,
                                                   'depths': factors, 'exact_species': exact_species(factors),
                                                   'address_weight': w, 'modulus_weight': count_pulse}
            assert pivot_score == (direct if q == labels[0] else 0)
            native += pivot_score
        assert native == (direct if labels[0] in (5, 7, 11) else 0)
        checks['independent_signed_rows'] += 1
    for counts in bands.values():
        assert counts['lower'] <= counts['on'] <= counts['upper']
    return {'N': N, 'W': W, 'H': H, 'factorial_ruler': ruler, 'shift_axes': axes,
            'weight_denominator': prod(axes), 'checks': dict(checks),
            'strata_pivot_rotor_mod12_chiral': [[list(k), dict(v)] for k, v in sorted(bands.items())],
            'addressed_examples': [examples[k] for k in sorted(examples)]}


def extended_carry_control():
    mersenne_exponents = (89, 107, 127, 521, 607, 1279)
    bank = source_bank(max(mersenne_exponents))
    labels = []
    for e in mersenne_exponents:
        assert e in bank
        p = (1 << e) - 1
        state = 4
        for _ in range(e - 2):
            state = (state * state - 2) % p
        assert state == 0
        labels.append(p)
    q, *long_labels = labels
    d = prod(long_labels)
    target = d << (d.bit_length() // 80)
    b, b_labels = 1, []
    for p in bank:
        if (b * p).bit_length() > 738:
            break
        b *= p
        b_labels.append(p)
    mod = q * d * b
    depth = max(0, (target * target).bit_length() - mod.bit_length())
    u = 1 << depth
    x = mod * u
    N = isqrt(x)
    assert N * N < x <= N * (N + 2) and d <= N < q * d
    assert integer_power(q, 1000) <= integer_power(N, 54) and integer_power(q, 1000) > N
    # Integer bit floors and ceilings certify strict separation from the old cut.
    assert 1000 * (mod.bit_length() - 1) > 999 * N.bit_length() + 250 * d.bit_length()
    assert 3000 * (q * b).bit_length() + 503 * N.bit_length() < 1500 * (d.bit_length() - 1)
    assert 1000 * d.bit_length() < 999 * (N.bit_length() - 1)
    panel = sum(integer_power(d, 4) * integer_power(q, i) < integer_power(N, 4) for i in range(1, 4))
    level_bits = (997 * 4 * (N.bit_length() - 1) - (12000 + 1500 * (panel + 1)) * q.bit_length()) // 12000
    D_lo = 1 << level_bits
    prefix = 1
    for p in reversed(b_labels):
        prefix *= p
        assert prefix * p * p < D_lo
    assert prefix == b and max(b_labels) < q
    W = 30030
    H = N // W * W
    axes = shift_axes(N, H, 6)
    w = address_weight(x, N * N, H, axes)
    assert w > 0 and pulse(mod, x)
    assert (N * (N + 2)) // mod - (N * N) // mod == 1
    depths = sorted(Counter([*labels, *b_labels, *([2] * depth)]).items())
    assert prod(integer_power(p, e) for p, e in depths) == x
    assert all(pulse(integer_power(p, e), x) and not pulse(integer_power(p, e + 1), x) for p, e in depths)
    ruler = factorial_ruler(N)
    assert integer_power(ruler[0], 8) < q
    return {'N': N, 'W': W, 'factorial_ruler': ruler, 'H': H, 'shift_axes': axes, 'q': q, 'd': d,
            'mask_divisor': b, 'stationary_level_lower': D_lo, 'cofactor_panel': panel,
            'x': x, 't_wave': x // W, 'r_slot': x % W, 'divisor': mod, 'u_cof': u, 'rem': x % mod,
            'factor_depths': depths, 'exact_species': exact_species(depths), 'positive_frame_weight': w > 0,
            'mersenne_exponents': mersenne_exponents}


def main():
    shells = ((2350, 4), (20887, 5), (117091, 6), (510510, 7))
    bank = source_bank(shells[-1][0])
    replays = [replay_shell(N, bank, extra) for N, extra in shells]
    counts = Counter()
    for row in replays:
        counts.update(row['checks'])
    assert all(counts[key] > 0 for key in ('clipped_signed_cells', 'struck_cofactor_cells', 'independent_signed_rows'))
    receipt = {'all_checks_ok': True, 'native_operator_receipts': dict(counts), 'scalar_enclosure': constant_budget(),
               'shells': replays, 'stationary_only_physical_lift': extended_carry_control()}
    (HERE / 'stationary_shift_frontier_receipt.json').write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'counts': dict(counts), 'budget': receipt['scalar_enclosure']}, sort_keys=True))


if __name__ == '__main__':
    main()
