#!/usr/bin/env python3
"""Run the Kurama V3 cap ledger at physical primorial takeover frames."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import (
    STAGES, clipped_residues, has_prime_divisor, prefix_waves, source_bank,
)

HERE = Path(__file__).resolve().parent
CAPS = ('C_orig', 'C_sp', 'C_cof', 'C_ph', 'C_ov', 'C_ch')


def cube_root(value):
    lower, upper = 0, value + 1
    while upper - lower > 1:
        mid = (lower + upper) // 2
        if mid * mid * mid <= value:
            lower = mid
        else:
            upper = mid
    return lower


@lru_cache(None)
def radius_spacing(phase, head, residues):
    allowed = [r for r in range(head) if (phase - r) % head in residues and (phase + r) % head in residues]
    if not allowed:
        return 0
    return min(b - a for a, b in zip(allowed, [*allowed[1:], head + allowed[0]]))


def small_mask_receipt(W, q, p, u, N, bank, earlier):
    x = p * u
    phase, slot = divmod(x, W)
    assert W * phase + slot == p * u
    factors = profile(x, bank)
    anchor = 4 * W
    lifted = N + W
    square_lock = N % 2 and all(not pulse(d, N) for d in bank[:bisect_left(bank, q)])
    if square_lock:
        assert pulse(anchor, lifted * lifted - N * N)
    if p > 3:
        quotient, residue = divmod(u, 24)
        square = p * p
        assert (u * square) // 24 == square * quotient + ((square - 1) * residue) // 24 + residue // 24
    offset = x - N * N
    assert (-offset) % p == (N * N) % p
    banks = (tuple(d for d in earlier if d <= 3), tuple(d for d in earlier if 3 < d <= 13),
             tuple(d for d in earlier if 13 < d))
    assert [d for group in banks for d in group] == list(earlier)
    depth = []
    for e in (1, 2, 3):
        flags = [any(pulse(d if e == 1 else d * d if e == 2 else d * d * d, u) for d in group)
                 for group in banks]
        first_two = int(flags[0]) + int(flags[1]) - int(flags[0] and flags[1])
        assert int(any(flags)) == first_two + int(flags[2]) - first_two * int(flags[2])
        pattern = sum(int(bit) << i for i, bit in enumerate(flags))
        assert [serial for serial in range(8) if all(bool(serial & (1 << i)) == bit
                                                    for i, bit in enumerate(flags))] == [pattern]
        depth.append(flags)
    assert all(not hi or lo for a, b in zip(depth, depth[1:]) for lo, hi in zip(a, b))
    return {'physical': x, 't_wave': phase, 'r_slot': slot, 'divisor': p, 'u_cof': u, 'rem': 0,
            'depths': factors, 'species': exact_species(factors), 'chiral_rail': x % 4,
            'square_phase': N * N % p, 'square_lock_active': bool(square_lock),
            'predecessor_groups': banks, 'predecessor_group_depth_bits': depth}


def scaled_bounds(numerator, denominator, scale):
    lower, rem = divmod(scale * numerator, denominator)
    return lower, lower + int(rem != 0)


def cofactor_mean_balance(W, lane_count, k, lo, hi, sources, retained):
    """Enclose the exact signed terms with directed integer quotients."""
    scale = 1_000_000_000_000
    L = lo - 1
    length = hi - L
    rho_num, rho_den = lane_count, W
    reciprocal_lower = reciprocal_upper = 0
    birth_lower = birth_upper = 0
    carry_lower = carry_upper = 0
    phase_lower = phase_upper = 0
    for p in sources:
        left, rem_left = divmod(L, p)
        right, rem_right = divmod(hi, p)
        clipped = min(right, max(left, p - 1))
        assert left <= clipped <= right
        assert p * (right - left) == length + rem_left - rem_right
        lower, upper = scaled_bounds(rho_num * (clipped - left), rho_den, scale)
        birth_lower += lower
        birth_upper += upper
        lower, upper = scaled_bounds(rho_num * (rem_left - rem_right), rho_den * p, scale)
        carry_lower += lower
        carry_upper += upper
        lower, upper = scaled_bounds(rho_num * (right - clipped), rho_den, scale)
        actual = scale * retained.get(p, 0)
        phase_lower += actual - upper
        phase_upper += actual - lower
        if p <= k:
            rho_num *= p - 1
            rho_den *= p
        else:
            lower, upper = scaled_bounds(1, p, scale)
            reciprocal_lower += lower
            reciprocal_upper += upper
    nominal_lower = length * rho_num * (scale - reciprocal_upper) // rho_den
    nominal_upper = -((-length * rho_num * (scale - reciprocal_lower)) // rho_den)
    lower = nominal_lower + birth_lower - carry_upper - phase_upper
    upper = nominal_upper + birth_upper - carry_lower - phase_lower
    observed = scale * (length // W * lane_count - sum(retained.values()))
    assert lower <= observed <= upper
    return {'scale': scale, 'late_prime_reciprocal_sum': [reciprocal_lower, reciprocal_upper],
            'nominal_supply_margin': [nominal_lower, nominal_upper],
            'square_birth_credit': [birth_lower, birth_upper],
            'signed_quotient_carry': [carry_lower, carry_upper],
            'signed_centered_prefix_difference': [phase_lower, phase_upper],
            'reconstructed_screened_margin': [lower, upper]}


def run_frame(W, q, N, H, displacement, bank, waves):
    lo = N * N + 1 + displacement
    hi = lo + H - 1
    assert N * N < lo and hi < (N + 1) * (N + 1) and H % W == 0
    slots = H // W * len(waves[W])
    if H == q * W:
        wave, phase = divmod(lo, W)
        promoted_wave, copy = divmod(wave, q)
        promoted_phase = copy * W + phase
        assert promoted_wave * H + promoted_phase == lo and 0 <= promoted_phase < H
    else:
        promoted_wave = promoted_phase = None
    k = max(q - 1, isqrt(H), isqrt(isqrt(hi)))
    low = bisect_left(bank, q)
    stop = bisect_right(bank, isqrt(hi))
    head = min(W, 30)
    head_lanes = waves[head]
    cube = cube_root(hi)
    adaptive = cube_root(hi // (cube + 1))
    cap_totals = Counter()
    binding = Counter()
    hard = 0
    without_cofactor = 0
    all_hits = set()
    block_hits = set()
    block_total = 0
    source_rows = 0
    before_screen = 0
    sparse_boundary = 0
    intermediate = {}
    near = {}
    midpoint_checks = 0
    adaptive_checks = 0
    first_for_address = {}
    quartic_repeat_at = {}
    retained_per_source = {}
    samples = []
    masked_samples = []
    for index in range(low, stop):
        p = bank[index]
        begin = max(p, (lo - 1) // p + 1)
        end = hi // p
        if (index - low) % 4 == 0:
            block_total += len(block_hits)
            block_hits.clear()
        if begin > end:
            continue
        cutoff = min(k, isqrt(end))
        earlier = bank[low:min(index, bisect_right(bank, cutoff))]
        group_earlier = bank[index - (index - low) % 4:index]
        covered = set()
        phase_cap = 0
        block_predecessor_cap = 0
        for u in clipped_residues(waves[W], W, begin, end):
            phase_cap += 1
            block_predecessor_cap += all(not pulse(d, u) for d in group_earlier if d <= k)
            if any(pulse(d, u) for d in earlier):
                if len(masked_samples) < 2 or (p, u) == (11, 343):
                    receipt = small_mask_receipt(W, q, p, u, N, bank, earlier)
                    assert any(receipt['predecessor_group_depth_bits'][0])
                    masked_samples.append(receipt)
                continue
            x = p * u
            covered.add(x)
            assert lo <= x <= hi and pulse(p, x) and x % 4 == (p % 4) * (u % 4) % 4
            if p >= W:
                assert x >= W * W
            if p > cube and k >= adaptive and u <= (adaptive + 1) * (adaptive + 1) * (adaptive + 1) - 1:
                adaptive_checks += 1
                if adaptive_checks <= 6:
                    assert sum(depth for _, depth in profile(u, bank)) <= 2
            if x in first_for_address:
                s = first_for_address[x]
                assert k < s < p
                product = s * p
                assert product > H and x == product * ((lo - 1) // product + 1)
                v, rem = divmod(x, product)
                assert rem == 0 and k < v
                if x not in quartic_repeat_at and len(quartic_repeat_at) < 6:
                    assert not has_prime_divisor(v, bank)
                quartic_repeat_at[x] = len({p, s, v}) - 1
                sparse_boundary += 1
            else:
                first_for_address[x] = p
            m = (p + u) // 2
            radius = (u - p) // 2
            assert x + radius * radius == m * m
            g = radius_spacing(m % head, head, head_lanes)
            assert g > 0
            minimum_square = max(0, m * m - hi)
            minimum = 0 if minimum_square == 0 else isqrt(minimum_square - 1) + 1
            if 2 * g * minimum + g * g > hi - lo or 5 * N * N + 4 * N + 4 <= 4 * m * m:
                previous = intermediate.setdefault(m, (p, u))
                assert previous == (p, u)
                midpoint_checks += 1
            if 2 * p > N:
                assert N < u <= 2 * N + 1
                assert near.setdefault(u, p) == p
            if len(samples) < 3:
                samples.append(small_mask_receipt(W, q, p, u, N, bank, earlier))
        counts = dict(zip(CAPS, (
            hi // p - (lo - 1) // p,
            end - begin + 1,
            len(covered),
            phase_cap,
            block_predecessor_cap,
            (end + 1) // 2 - begin // 2,
        )))
        # The chiral mask keeps both odd lanes. Its range is inclusive.
        for cap_name, cap in counts.items():
            assert len(covered) <= cap
            cap_totals[cap_name] += cap
        best = min(counts.values())
        binding.update(name for name, count in counts.items() if count == best)
        hard += best
        without_cofactor += min(count for name, count in counts.items() if name != 'C_cof')
        retained_per_source[p] = len(covered)
        source_rows += len(covered)
        before_screen += phase_cap
        block_hits.update(covered)
        all_hits.update(covered)
    block_total += len(block_hits)
    within = source_rows - block_total
    across = block_total - len(all_hits)
    assert within >= 0 and across >= 0 and within + across == sparse_boundary
    assert sum(quartic_repeat_at.values()) == sparse_boundary
    assert source_rows == hard
    mean = cofactor_mean_balance(W, len(waves[W]), k, lo, hi, bank[low:stop], retained_per_source)
    witness = next((x for x in clipped_residues(waves[W], W, lo, hi) if x not in all_hits), None)
    if witness is not None:
        assert not has_prime_divisor(witness, bank)
    for x in sorted(all_hits)[:4]:
        assert has_prime_divisor(x, bank)
    # The pronic endpoint has no reflected partner in the open carrier.
    # The identities run on the paired part and keep both arm filters.
    T = N * (N + 1)
    lower = list(range(max(lo, N * N + 1), min(T, lo + 17)))
    pairs = [(not has_prime_divisor(x, bank), not has_prime_divisor(2 * T - x, bank)) for x in lower]
    both = sum(a and b for a, b in pairs)
    only_low = sum(a and not b for a, b in pairs)
    cc = sum(not a and not b for a, b in pairs)
    assert sum(a for a, _ in pairs) == both + only_low
    assert both + len(pairs) == sum(a + b for a, b in pairs) + cc
    return {'W': W, 'q': q, 'square_index': N, 'frame_start': lo, 'frame_length': H,
            'phase': lo % W, 'wave_index': lo // W, 'cap_totals': dict(cap_totals),
            'promoted_phase': promoted_phase, 'promoted_wave_index': promoted_wave,
            'binding_sources_including_ties': dict(binding), 'supply': slots,
            'predecessor_cutoff': k, 'phase_debit_before_predecessors': before_screen,
            'hardened_cap_sum': hard, 'b4_within_block_credit': within,
            'additional_inter_block_credit': across,
            'margin_without_cofactor_cap': slots - without_cofactor,
            'repeated_triprime_rows': sum(r == 1 for r in quartic_repeat_at.values()),
            'squarefree_triprime_rows': sum(r == 2 for r in quartic_repeat_at.values()),
            'margins': [slots - before_screen, slots - hard, slots + within - hard,
                        slots + within + across - hard],
            'middle_injective_checks': midpoint_checks, 'short_cofactor_columns': len(near),
            'adaptive_cubic_cofactor_checks': adaptive_checks, 'pronic_omc_rows': len(lower),
            'cofactor_mean_balance': mean,
            'witness': witness, 'address_examples': samples,
            'screened_address_examples': masked_samples}


def main():
    cases = []
    for W, q in STAGES:
        promoted = W * q
        for N in ((promoted + W) // 2, promoted, 3 * promoted // 2):
            for H in (2 * W, promoted):
                cases.append((W, q, N, H, 0))
                cases.append((W, q, N, H, min(W - 1, 2 * N - H)))
            old_phase_displacement = -N * N % W
            assert promoted + W <= 2 * N + 1
            assert promoted + old_phase_displacement <= 2 * N
            cases.append((W, q, N, promoted, old_phase_displacement))
        cases.append((W, q, promoted + 1, 2 * W, 0))
    cases.append((30, 7, 61, 60, 0))
    # The following stage's entrance is below the large takeover square.
    cases.append((510510, 19, 510511, 1021020, 0))
    bank = source_bank(max(N + 1 for _, _, N, _, _ in cases))
    prefix = prefix_waves()
    table = [run_frame(*item, bank, prefix) for item in dict.fromkeys(cases)]
    birth_rows = list(clipped_residues(prefix[6], 6, max(5, 6 // 5 + 1), 36 // 5))
    assert birth_rows == [5, 7]
    birth = cofactor_mean_balance(6, len(prefix[6]), 5, 7, 36, [5], {5: len(birth_rows)})
    assert birth['square_birth_credit'] == [birth['scale'], birth['scale']]
    summary = {}
    for W in sorted({r['W'] for r in table}):
        rows = [r for r in table if r['W'] == W]
        summary[str(W)] = {'frames': len(rows),
                           'minimum_margin': [min(r['margins'][i] for r in rows) for i in range(4)],
                           'strict': [sum(r['margins'][i] > 0 for r in rows) for i in range(4)],
                           'strict_without_cofactor_cap': sum(r['margin_without_cofactor_cap'] > 0 for r in rows),
                           'credit_added': sum(r['b4_within_block_credit'] + r['additional_inter_block_credit'] for r in rows)}
    out = {'all_checks_ok': True, 'summary': summary, 'frames': table,
           'square_birth_control': {'W': 6, 'clip': [7, 36], 'source': 5, 'quotients': birth_rows,
                                    'cofactor_mean_balance': birth},
           'native_operator_receipts': {'screened_frames': len(table),
                                        'signed_balances': len(table) + 1,
                                        'four_source_repeat_partitions': len(table)},
           'margin_order': ['phase_only', 'screened_cap', 'with_B4_local_credit', 'with_all_retained_repeat_credit'],
           'operator_trace': {'prefix': 'one erased q-copy per old residue',
                              'depth_mask': 'floor difference at d, d*d, d*d*d',
                              'cofactor': 'wave_truncated_predecessor_iff',
                              'collision': 'macro_all_lane_screened_credit',
                              'block_credit': 'macro_block_repeat_conservation',
                              'mean_balance': 'wave_cofactor_cell_signed_balance',
                              'shell': 'tail9_v3_selected_promoted_frame'}}
    (HERE / 'kurama_v3_chain_receipt.json').write_text(json.dumps(out, sort_keys=True, indent=2) + '\n')
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    main()
