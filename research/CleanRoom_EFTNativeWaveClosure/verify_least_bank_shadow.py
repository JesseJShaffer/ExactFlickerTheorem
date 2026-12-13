#!/usr/bin/env python3
"""Replay the first-bank-owner fold and signed Geode bounds on physical shells."""

from bisect import bisect_right
from collections import defaultdict
from itertools import combinations
import json
from math import prod
from pathlib import Path

from probe_native_wave_turnover import exact_species, profile, pulse
from verify_all_lane_cofactor_capacity import prefix_waves, source_bank
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_near_source_phase import factorial_ruler, root_floor
from verify_prime_source_phase import SCALE, add_interval, power_cutoff
from verify_rotor_extended_pairs import divisor_rotor_labels, profile_from_flicker
from verify_smoothed_shadow_pairing import build_cutoff_weights, ceil_div, log_ratio, with_mass
from verify_triangular_high_modulus import address_weight


HERE = Path(__file__).resolve().parent
DEGREES = (0, 2, 4, 6)
BUDGETS = {450: 103, 480: 88}
WIDE_CUTOFFS = {450: 426, 480: 450}


def bonf(degree, rank):
    if rank == 0:
        return 1
    value = 1
    for j in range(1, degree + 1):
        value = value * (rank - j) // j
    return value if degree % 2 == 0 else -value


def read_channels(raw, K, N, kept_low, kept_high, Y, A, C):
    pair_sources = [p for p in raw if K < p <= Y]
    common = [(1, 0, -1), *((p, 1, 1) for p in raw if kept_low < p <= kept_high)]
    policies = [list(common), list(common)]
    for p, s in combinations(pair_sources, 2):
        a = p * s
        if a <= N:
            policies[0].append((a, 2, -1))
        if N < a <= C:
            policies[1].append((a, 2, -1))
            if A < a:
                policies[0].append((a, 2, -2))
                policies[1].append((a, 2, -1))
    return policies


def direct_read(labels, channels, weight):
    total = (0, 0)
    for d, depth in divisor_rotor_labels(labels):
        sign = 1 - 2 * (depth % 2)
        for a, _, coefficient in channels:
            total = add_interval(total, sign * coefficient, *weight(a * d, 1))
    return total


def paired_read(q, labels, policies, weight, x=0, W=0, rails=None):
    totals = [(0, 0), (0, 0)]
    absolutes = [0, 0]
    example = None
    transitions = 0
    for d, depth in divisor_rotor_labels(labels):
        sign = 1 - 2 * (depth % 2)
        for policy, channels in enumerate(policies):
            for a, degree, coefficient in channels:
                m = a * d
                lower_on, upper_on = weight(q * m, 1)
                lower_off, upper_off = weight(m, 1)
                if upper_on == lower_off:
                    continue
                lo, hi = max(0, lower_on - upper_off), upper_on - lower_off
                assert 0 <= lo <= hi <= SCALE
                totals[policy] = add_interval(totals[policy], -sign * coefficient, lo, hi)
                absolutes[policy] += abs(coefficient) * hi
                transitions += 1
                if rails is None:
                    continue
                t, r = divmod(x, W)
                u, rem = divmod(x, m)
                q_cof, q_rem = divmod(u, q)
                lifted_rem = rem + m * q_rem
                assert (q_cof, lifted_rem) == divmod(x, q * m) == (x // (q * m), 0)
                assert x == W * t + r == q * m * q_cof + lifted_rem
                assert pulse(m, x) == pulse(q * m, x) == 1
                phase = (depth + degree) % 4
                lane = (policy, x % 12, chi4(x))
                slot = rails[(*lane, phase)]
                slot[0] += abs(coefficient) * hi
                signed_coef = coefficient * (1 - 2 * (degree % 2))
                slot[1], slot[2] = add_interval(slot[1:], signed_coef, lower_off, upper_off)
                turned = rails[(*lane, (phase + 1) % 4)]
                turned[1], turned[2] = add_interval(turned[1:], signed_coef, lower_on, upper_on)
                raw_rail = m % 12
                assert (q * raw_rail) % 12 == (q * m) % 12
                if example is None and lo and m > 1:
                    example = {'physical': x, 't_wave': t, 'r_slot': r, 'source': q, 'modulus': m,
                               'u_cof': u, 'rem': rem, 'lifted_modulus': q * m, 'lifted_u_cof': q_cof,
                               'lifted_rem': lifted_rem, 'rotation': [phase, (phase + 1) % 4],
                               'physical_rail': x % 12, 'divisor_rails': [raw_rail, (q * m) % 12],
                               'cofactor_chi4': chi4(q_cof), 'paired_difference_ticks': [lo, hi]}
    return totals, absolutes, example, transitions


def chi4(n):
    rail = n % 4
    return 1 if rail == 1 else -1 if rail == 3 else 0


def full_and_single_omission(profile, S, channels, weight, x):
    # On the cofactor cap, the only possible omissions are one label and none.
    full_bank = prod(S)
    full_support = {p for p, _ in profile}
    full_sign = 1 - 2 * (len(S) % 2)
    result = (0, 0)
    for a, degree, coefficient in channels:
        m = a * full_bank
        if len(full_support) - len(S) - degree > 1:
            assert weight(m, 1) == (0, 0)
            continue
        result = add_interval(result, full_sign * coefficient, *weight(m, 1))
        if m == x:
            for p in S:
                result = add_interval(result, -full_sign * coefficient, *weight(m // p, 1))
    return result


def signed_geode_upper(lo, hi, rank, degree):
    # Positive coefficients multiply the even majorant. Negative coefficients
    # multiply the odd minorant. Both use the same earlier-owner rank.
    if rank == 0:
        return hi
    return max(max(0, hi) * bonf(degree, rank), max(0, -lo) * (-bonf(degree + 1, rank)))


def replay(N, W, q_next, alpha, bank, units, rows, cosets):
    L, U, H = N * N, N * N + 2 * N, W * q_next
    M = (2 * N - H) // 2 + 1
    K = max(q_next - 1, power_cutoff(N, alpha, 1000))
    kept_low = max(K, power_cutoff(N, alpha + 5, 1000))
    kept_high, Y = power_cutoff(N, 999, 1000), power_cutoff(N, 750, 1000)
    start = bisect_right(bank, K)
    A = U // (bank[start] * bank[start + 1])
    rung, anchor, offset = factorial_ruler(N)
    weight, _, powers, _ = build_cutoff_weights(N, rung, anchor, offset)
    Bmin, Bmax = powers[0] // 2, powers[1] // 2
    vcap = U // (Bmin + 1)
    assert H <= N < Bmin <= Bmax < L and U == L + H + 2 * (M - 1)
    assert prod([K] * 4) < L and K * powers[1] < L
    prefix = 1
    smaller_products = {}
    for q in bank[:start]:
        smaller_products[q] = prefix
        prefix *= q
    whole = [(0, 0), (0, 0)]
    clear = [(0, 0), (0, 0)]
    by_q = defaultdict(lambda: [[0, 0, 0, 0, 0] for _ in range(2)])
    bins = defaultdict(lambda: [0, 0, 0])
    strata = defaultdict(lambda: [[0, 0, 0] for _ in range(2)])
    geodes = [[0 for _ in DEGREES] for _ in range(2)]
    owner_geodes = defaultdict(lambda: [[0 for _ in DEGREES] for _ in range(2)])
    squarefree_joint = [(0, 0), (0, 0)]
    examples = {}
    counts = defaultdict(int)
    unit_residues = set(units)
    for x in range(L + 1, U + 1):
        w = address_weight(x, L, H, M)
        raw = rows.get(x, ())
        hits = tuple(p for p in raw if p <= K)
        channels = read_channels(raw, K, N, kept_low, kept_high, Y, A, powers[1])
        if not hits:
            assert x % W in unit_residues
            for j, channel in enumerate(channels):
                lo, hi = direct_read(hits, channel, weight)
                assert hi <= 0
                clear[j] = add_interval(clear[j], w, lo, hi)
            continue
        q = hits[0]
        factors = profile_from_flicker(x, raw)
        depth = sum(e for _, e in factors)
        assert factors[0][0] == q
        squarefree = depth == len(factors)
        if squarefree:
            assert prod(p for p, _ in factors) == x
            for width, cutoff, unit_set in cosets:
                assert (q > cutoff) == (x % width in unit_set)
                counts['prefix_unit_coset'] += 1
        row_bins = defaultdict(lambda: [0, 0, 0])
        paired, absolute, sample, transitions = paired_read(q, hits[1:], channels, weight, x, W, row_bins)
        counts['lifted_quotient_transition'] += transitions
        counts['lpf_pivot_rows'] += 1
        for j, channel in enumerate(channels):
            lo, hi = paired[j]
            direct_lo, direct_hi = direct_read(hits, channel, weight)
            assert direct_lo <= lo <= hi <= direct_hi
            whole[j] = add_interval(whole[j], w, lo, hi)
            if squarefree:
                if depth <= 3:
                    assert hi <= 0
                    counts['low_depth_nonpositive'] += 1
                squarefree_joint[j] = add_interval(squarefree_joint[j], w, lo, hi)
                tally = by_q[q][j]
                tally[0] += w
                tally[1] += w * lo
                tally[2] += w * hi
                tally[3] += w * max(0, hi)
                tally[4] += w * absolute[j]
                if q * q > vcap:
                    assert len(factors) <= 4 and len(hits) < 4
                    face_lo, face_hi = full_and_single_omission(factors, hits, channel, weight, x)
                    assert max(face_lo, lo) <= min(face_hi, hi)
                    if depth < 4:
                        assert face_hi <= 0
                    face = strata[(len(factors), len(hits))][j]
                    face[0] += w
                    face[1] += w * face_lo
                    face[2] += w * face_hi
                    counts['codimension_one_catalog'] += 1
        if squarefree:
            for key, row in row_bins.items():
                for j, value in enumerate(row):
                    bins[key][j] += w * value
            # Keep all candidate pivots on the same physical row and apply
            # the polynomial in the count of earlier Flicker strikes.
            attributed = owner_geodes[q]
            for rank, p in enumerate(hits):
                candidates = paired if not rank else paired_read(p, hits[rank + 1:], channels, weight)[0]
                for j, (lo, hi) in enumerate(candidates):
                    for i, degree in enumerate(DEGREES):
                        upper = w * signed_geode_upper(lo, hi, rank, degree)
                        geodes[j][i] += upper
                        attributed[j][i] += upper
                counts['geode_candidate_pivots'] += 1
        if sample and squarefree and 'pivot' not in examples and q > 3:
            stride = q * smaller_products[q]
            fapa = lambda y: int(y >= q * q and pulse(q, y) and
                                 all(not pulse(r, y) for r in bank[:bisect_right(bank, q - 1)]))
            assert fapa(x) == fapa(x + stride) == 1
            sample.update({'earlier_bank_product': smaller_products[q], 'fapa_stride': stride,
                           'profile': factors, 'species': exact_species(factors), 'bank_support': hits})
            examples['pivot'] = sample
            counts['newtons_shadow_clock_stride_cancel'] += 1
    assert all(all(v >= squarefree_joint[j][1] for v in upper) for j, upper in enumerate(geodes))
    coset_summary = []
    for width, cutoff, unit_set in cosets:
        loads = [[with_mass((sum(v[j][1] for q, v in by_q.items() if q > cutoff),
                             sum(v[j][2] for q, v in by_q.items() if q > cutoff)), M * M),
                  ceil_div(sum(v[j][4] for q, v in by_q.items() if q > cutoff), M * M),
                  [ceil_div(sum(v[j][i] for q, v in owner_geodes.items() if q > cutoff), M * M)
                   for i in range(len(DEGREES))]] for j in range(2)]
        coset_summary.append({'period': width, 'unit_residues': len(unit_set), 'last_source': cutoff,
                              'policy_signed_absolute_geode_ticks': loads})
    log_lo, log_hi = add_interval(log_ratio(anchor, 1), 1, *log_ratio(anchor + offset, anchor))
    assert log_lo <= log_hi and anchor <= N < anchor * (rung + 1)
    # Shift the unit #150 Euler tail cell onto the factorial anchor denominator.
    cell_den = rung * anchor
    cell_lo = log_lo * cell_den // SCALE
    assert cell_lo * SCALE <= log_lo * cell_den <= log_hi * cell_den <= (cell_lo + 1) * SCALE
    joint_ticks = [with_mass(add_interval(whole[j], 1, *clear[j]), M * M) for j in range(2)]
    return {'N': N, 'W': W, 'H': H, 'M': M, 'K': K, 'alpha_milli': alpha, 'U': U,
            'factorial_ruler': [rung, anchor, offset], 'log_pincer': [log_lo, log_hi, SCALE],
            'factorial_log_cell': [cell_lo, cell_lo + 1, cell_den],
            'B_min': Bmin, 'B_max': Bmax, 'cofactor_cap': vcap, 'example': examples,
            'all_joint_ticks': joint_ticks, 'clear_ticks': [with_mass(v, M * M) for v in clear],
            'struck_squarefree_ticks': [with_mass(v, M * M) for v in squarefree_joint],
            'geode_upper_ticks': [[ceil_div(v, M * M) for v in upper] for upper in geodes],
            'under_budget': [100 * max(0, v[1]) * (cell_lo + 1) < BUDGETS[alpha] * H * SCALE * cell_den
                             for v in joint_ticks],
            'lpfs_raw': [[q, values] for q, values in sorted(by_q.items())],
            'prefix_coset_ticks': coset_summary,
            'rail_chiral_rotor_ticks': [[*key, ceil_div(v[0], M * M), *with_mass(v[1:], M * M)]
                                      for key, v in sorted(bins.items())],
            'one_face_raw_by_depth_and_bank_rank': [[*key, v] for key, v in sorted(strata.items())],
            'checks': dict(counts)}


def budget_arithmetic():
    # Geometric bound for the block-tail factorials and the Euler volume.
    assert 8 * 72 * 600 < 5040 * 71
    assert 57 * 600 * 250 < 100 * 599 * 3 * 48
    out = []
    for a, bound_num, bound_den in ((450, 1, 10), (480, 9, 250)):
        b = a - 1
        num, den = 6 * 48 * (2000 - 4 * b), 3 * b * b
        assert num * bound_den < den * bound_num
        out.append([b, a, num, den, bound_num, bound_den])
    assert 100 * prod([7] * 5) * 4200 * 1000 < 49 * prod([10] * 5) * 120 * 4151 * 3
    assert 57 * 250 * prod([67] * 4) * 1000 * 4 < 100 * 11 * prod([60] * 4) * 997 * 81
    wider = []
    for a, b, cap in ((450, 426, 794), (480, 450, 601)):
        num = 81 * (a - b) * (2000 - 2 * (a + b) + 2 * (a - b))
        den = 4 * b * b
        assert num * 1000 < den * cap
        wider.append([b, a, num, den, cap, 1000])
    return {'top_strips': out, 'wider_strips': wider}


def top_owner_catalog(N, alpha):
    """Replay the ordered first-two-prime cap on larger physical clips."""
    L, U, W, H = N * N, N * N + 2 * N, 30030, 510510
    M = (2 * N - H) // 2 + 1
    lo, K = power_cutoff(N, WIDE_CUTOFFS[alpha], 1000), power_cutoff(N, alpha, 1000)
    vcap = U // prod([lo + 1] * 2)
    upper_source = root_floor(U // (lo + 1), 3)
    bank = source_bank(max(upper_source, root_floor(vcap, 2)))
    rung, anchor, off = factorial_ruler(N)
    weight, _, powers, _ = build_cutoff_weights(N, rung, anchor, off)
    k = bisect_right(bank, K)
    two_sources = bank[k] * bank[k + 1]
    A = U // two_sources
    Y, kept_low, kept_high = [power_cutoff(N, j, 1000) for j in (750, alpha + 5, 999)]
    # Two representative degree bands at finite scale. The proof uses the
    # cutoff N^(3/250), which has no prime labels at these N.
    prefix, bands = bank[:3], (tuple(bank[3:9]), tuple(bank[9:17]))
    debit, upper = [[0, 0] for _ in BUDGETS], 0
    visits = quartets = 0
    for i in range(bisect_right(bank, lo), bisect_right(bank, K)):
        q = bank[i]
        assert prod([q] * 5) > U
        assert prod([two_sources] * 3) <= L * q * q
        for s in bank[i + 1:]:
            if q * prod([s] * 3) > U:
                break
            a = q * s
            assert a <= N
            for u in range(L // a + 1, U // a + 1):
                x = a * u
                w = address_weight(x, L, H, M)
                assert pulse(a, x) == pulse(q, x) == pulse(s, x) == 1
                visits += 1
                if any(pulse(p, u) for p in prefix):
                    continue
                ranks = [sum(pulse(p, u) for p in band) for band in bands]
                mask = prod(bonf(deg, rank) for deg, rank in zip((2, 4), ranks, strict=True))
                assert mask >= 0
                cap = 3 + 2 * int(a <= two_sources)
                upper += cap * w * mask
                cofactor = profile(u, bank)
                if len(cofactor) != 2 or any(e != 1 or p <= s for p, e in cofactor):
                    continue
                quartets += 1
                assert mask == 1
                factors = (q, s, *(p for p, _ in cofactor))
                proper = tuple(p for p in factors if p <= N)
                hits = tuple(p for p in proper if p <= K)
                policies = read_channels(proper, K, N, kept_low, kept_high, Y, A, powers[1])
                for j, channels in enumerate(policies):
                    f_lo, f_hi = direct_read(hits, channels, weight)
                    assert f_hi <= cap * SCALE
                    debit[j][0] += w * max(0, f_lo)
                    debit[j][1] += w * max(0, f_hi)
    assert all(magnitude[1] <= upper * SCALE for magnitude in debit)
    return {'N': N, 'alpha_milli': alpha, 'least_bank_band': [lo + 1, K], 'ordered_cells': visits,
            'squarefree_quartets': quartets, 'weighted_positive_ticks': [with_mass(v, M * M) for v in debit],
            'geode_upper_ticks': ceil_div(upper * SCALE, M * M), 'finite_head': [prefix, bands]}


def main():
    stages = ((210, 11, 2350), (2310, 13, 30030), (30030, 17, 510510))
    bank = source_bank(stages[-1][2])
    waves = prefix_waves()
    frames = []
    for W, q, N in stages:
        rows = proper_flicker_rows(N, bank)
        cosets = [(width, profile(width, bank)[-1][0], set(units))
                  for width, units in waves.items() if 6 <= width <= W and W % width == 0]
        frames.extend(replay(N, W, q, alpha, bank, waves[W], rows, cosets) for alpha in BUDGETS)
    old = json.loads((HERE / 'rotor_extended_pair_receipt.json').read_text())
    for new, original in zip(frames, old['frames'], strict=True):
        assert (new['N'], new['K']) == (original['N'], original['K'])
        for (lo, hi), comparison in zip(new['all_joint_ticks'], original['policy_results'], strict=True):
            old_lo, old_hi = comparison['joint_ticks']
            assert old_lo <= lo <= hi <= old_hi
    counts = defaultdict(int)
    for frame in frames:
        for name, count in frame['checks'].items():
            counts[name] += count
    top = [top_owner_catalog(N, a) for N in (3_000_017, 25_000_003, 50_000_017) for a in BUDGETS]
    counts['top_owner_ordered_geode_cells'] = sum(t['ordered_cells'] for t in top)
    receipt = {'all_checks_ok': True, 'tick_scale': SCALE, 'degrees': DEGREES,
               'frames': frames, 'top_owner_frames': top, 'budget_rational_comparisons': budget_arithmetic(),
               'native_operator_receipts': dict(counts),
               'evidence_class': 'exact finite shell replay'}
    (HERE / 'least_bank_shadow_receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    main()
