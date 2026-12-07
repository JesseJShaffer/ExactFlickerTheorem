#!/usr/bin/env python3
"""5UP finite maximal gaps + P(n+1) upper-prime/MUR owner stages.

Self-contained Python 3.10+ (standard library only).

The prime-gap scan, P(n+1) selection, raw modular strikes, proper LPF
ownership, physical upper-prime budgets, and RSC classification are exact
for the requested finite domain. The Catalan moments are exact rational
bookkeeping and are not used as a surrogate for physical cardinality.

Upper-prime domain for E = 2M:
  C(M) = {prime g : M < g <= 2M-3}.
  L(g) = 2M-g  (odd, 3 <= L(g) < M).
  B_q(M) = {g in C(M) : L(g) composite, LPF(L(g)) = q}.
  |C(M)| = sum_q |B_q(M)| + |{g in C(M) : L(g) prime}|.

For an old stage p and next prime q = P_(n+1):
  q | x and x > q on an old-prefix-safe x imply LPF(x)=q.
  q^2 is the first possible proper q-owner composite.
  The upper and lower modular roots in r=g-M are -M and +M mod q.
  When q is odd, their roots coincide iff q | E.

Example:
  python 5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py \
      --bound 20000 --even 2688 16968 --next-prime-from 19609 \
      --output pnext_upper.json
  python 5UP_ExactSpecies_Catalan_MaxGap_Pn1_UpperPrimes_v2.py \
      --even 2688 --stage-cutoff 7
"""
from __future__ import annotations

import argparse
import json
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path


def smallest_prime_factors(bound: int) -> list[int]:
    if bound < 3:
        raise ValueError('max bound must be >= 3')
    spf = list(range(bound + 1))
    for p in range(2, isqrt(bound) + 1):
        if spf[p] == p:
            for n in range(p * p, bound + 1, p):
                if spf[n] == n:
                    spf[n] = p
    return spf


def primes_through(limit: int, spf: list[int]) -> list[int]:
    return [q for q in range(2, min(limit, len(spf) - 1) + 1) if spf[q] == q]


def factor_signature(n: int, spf: list[int]) -> list[tuple[int, int]]:
    if not 1 <= n < len(spf):
        raise ValueError('factor out of available sieve range')
    factors = []
    while n > 1:
        p, e = spf[n], 0
        while n % p == 0:
            n //= p
            e += 1
        factors.append((p, e))
    return factors


def canonical_rsc(n: int, spf: list[int]) -> dict:
    factors = factor_signature(n, spf)
    R = S = C = 1
    k = j = ell = shared = depth = 0
    for p, e in factors:
        if e == 1:
            R *= p
            k += 1
        elif e % 2 == 0:
            S *= p ** (e // 2)
            j += 1
            depth += e // 2
        else:
            C *= p
            ell += 1
            if e >= 5:
                S *= p ** ((e - 3) // 2)
                j += 1
                shared += 1
                depth += (e - 3) // 2
    assert R * S**2 * C**3 == n
    assert gcd(R, S * C) == 1
    assert k + j + ell - shared == len(factors)
    A, B = R * C, S * C
    assert A * B * B == n
    return {
        'n': n, 'factors': factors,
        'R': R, 'S': S, 'C': C,
        'P_k': k, 'SQ_j': j, 'C_l': ell, 'shared_s': shared,
        'square_block_depth': depth, 'LPF': factors[0][0] if factors else None,
        'GPF': factors[-1][0] if factors else None,
        'pseudo_square_rank_B': len(factor_signature(A, spf)) + int(B > 1),
        'is_prime': len(factors) == 1 and factors[0][1] == 1,
        'is_square': B > 1 and A == 1,
    }


def chi4(n: int) -> int:
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def cat_signed(n: int) -> Fraction:
    return Fraction(chi4(n), n * n)


def cat_positive(n: int) -> Fraction:
    return Fraction(1, n * n)


def moments(ns: list[int]) -> dict[str, Fraction]:
    return {
        'signed': sum((cat_signed(n) for n in ns), Fraction()),
        'positive': sum((cat_positive(n) for n in ns), Fraction()),
    }


def max_gap_to(bound: int, spf: list[int]) -> dict:
    ps = primes_through(bound, spf)
    intervals = [(b - a, a, b) for a, b in zip(ps, ps[1:])]
    size = max(g for g, _, _ in intervals)
    return {
        'bound': bound, 'prime_count': len(ps), 'max_gap': size,
        'all_ties': [{'from': a, 'to': b} for g, a, b in intervals if g == size],
        'largest_odd_prime_gap': max(g for g, a, b in intervals if a > 2),
    }


def next_prime_by_pn1(p: int, spf: list[int]) -> dict:
    """V1–3 first-survivor P(n+1), using known preceding-prime pulses."""
    if p < 2 or p >= len(spf) or spf[p] != p:
        raise ValueError('starting p must be a certified prime in the sieve range')
    if 2 * p - 1 >= len(spf):
        raise ValueError('extend the sieve through 2*p-1 for the P(n+1) window')
    known = primes_through(p, spf)
    screened = 0
    for d in range(1, p):
        x = p + d
        # B_r(p,d)=floor((p+d)/r)-floor((p+d-1)/r), exact zero/one.
        # r<=sqrt(x) suffices: every composite has such a prime divisor.
        strike = next((r for r in known if r * r <= x and x % r == 0), None)
        survived = strike is None
        assert survived == (spf[x] == x)
        if survived:
            assert screened == d - 1
            # V3 initial-run formula counts d-1 preceding failed offsets.
            return {
                'previous_prime': p, 'next_prime': x, 'gap': d,
                'composite_offsets_before_first_survivor': screened,
                'first_survivor_offset': d,
                'first_survivor_one_hot': True,
                'v3_next_prime_reconstructed': p + 1 + screened,
            }
        screened += 1
    raise AssertionError('Bertrand successor must occur below 2p')


def upper_candidate_coordinates(E: int) -> list[int]:
    if E < 8 or E % 2:
        raise ValueError('E must be even and >= 8')
    M = E // 2
    return [g for g in range(M + 1, E - 2) if g % 2 == 1]


def upper_prime_generation(E: int, spf: list[int]) -> list[dict]:
    """Generate all upper-prime g>M by chaining the one-hot P(n+1) selector."""
    M = E // 2
    earlier = [p for p in primes_through(M, spf)]
    p = earlier[-1]
    result = []
    while True:
        step = next_prime_by_pn1(p, spf)
        if step['next_prime'] > E - 3:
            break
        assert step['next_prime'] > M
        result.append(step)
        p = step['next_prime']
    return result


def pn1_upper_analysis(E: int, spf: list[int], stage_cutoff: int | None = None,
                       details: bool = False) -> dict:
    """Upper and paired Goldbach lanes; first-owner q-stage exact accounting."""
    if E >= len(spf):
        raise ValueError('sieve should be at least E')
    M = E // 2
    candidates = upper_candidate_coordinates(E)
    actual_upper = [g for g in candidates if spf[g] == g]
    births = upper_prime_generation(E, spf)
    assert [s['next_prime'] for s in births] == actual_upper

    # The upper-prime carrier C(M) is exact; lower complements are screened by P(n+1).
    true_pairs = [g for g in actual_upper if spf[E - g] == E - g]
    bad_upper = [g for g in actual_upper if spf[E - g] != E - g]
    # The target-specific P(n+1) shield from the supplied rules.
    # For a prime upper g>M and q|E, q cannot divide E-g (else q|g).
    # Hence any composite lower complement has LPF >= first q not dividing E.
    qE = next(q for q in primes_through(E, spf) if E % q != 0)
    first_missing_prime_sq = qE * qE
    shield_witnesses = [g for g in actual_upper if 3 <= E-g < first_missing_prime_sq]
    assert set(shield_witnesses).issubset(true_pairs)
    owner_buckets = {}
    for g in bad_upper:
        q = spf[E - g]
        assert q >= qE and E % q != 0 and E-g >= q*q
        owner_buckets.setdefault(q, []).append(g)

    # Independent screening of all physical upper coordinates, including
    # those still composite: records *both* reflected strike channels.
    raw_upper_live = candidates[:]
    paired_live = candidates[:]
    prime_upper_lower_live = actual_upper[:]
    stage_rows = []
    max_active_q = isqrt(E - 3)
    if stage_cutoff is not None and stage_cutoff < 2:
        raise ValueError('stage cutoff must be >= 2')
    selected_cutoff = max_active_q if stage_cutoff is None else min(stage_cutoff, max_active_q)
    stage_primes = primes_through(selected_cutoff, spf)
    processed_owner_qs = set()
    for stage_index, q in enumerate(stage_primes):
        previous = paired_live[:]
        raw_upper_removed = [g for g in raw_upper_live if g > q and g % q == 0]
        # Already prefix-safe, so the first proper q hit has exact LPF=q.
        assert all(spf[g] == q and q * q <= g for g in raw_upper_removed)
        raw_upper_removed_set = set(raw_upper_removed)
        raw_upper_live = [g for g in raw_upper_live if g not in raw_upper_removed_set]

        upper_killed = [g for g in previous if g > q and g % q == 0]
        lower_killed = [g for g in previous if E - g > q and (E - g) % q == 0]
        both_killed = sorted(set(upper_killed) & set(lower_killed))
        assert all(spf[g] == q for g in upper_killed)
        assert all(spf[E - g] == q for g in lower_killed)
        killed = set(upper_killed) | set(lower_killed)
        paired_live = [g for g in previous if g not in killed]
        # Prime upper g is retained; only its lower complement can be blocked.
        lower_owner_removed = [g for g in prime_upper_lower_live
                               if E - g > q and (E - g) % q == 0]
        assert lower_owner_removed == owner_buckets.get(q, [])
        if E % q == 0:
            assert not lower_owner_removed  # Target-divisor upper-prime shield.
        lower_owner_removed_set = set(lower_owner_removed)
        prime_upper_lower_live = [g for g in prime_upper_lower_live
                                  if g not in lower_owner_removed_set]
        assert all(g in actual_upper for g in prime_upper_lower_live)

        root_upper = (-M) % q
        root_lower = M % q
        assert all((g - M) % q == root_upper for g in upper_killed)
        assert all((g - M) % q == root_lower for g in lower_killed)
        processed_owner_qs.add(q)
        row = {
            'q': q, 'previous_prime': stage_primes[stage_index-1]
            if stage_index else None,
            'q_square_frontier': q*q,
            'upper_radius_phase': root_upper,
            'lower_radius_phase': root_lower,
            'phase_coincident': root_upper == root_lower,
            'phase_lock_iff_q_divides_E': E % q == 0,
            'raw_residue_exclusions_per_q_cycle': 1 if E % q == 0 else 2,
            'upper_raw_removed': len(raw_upper_removed),
            'upper_raw_remaining': len(raw_upper_live),
            'paired_before': len(previous),
            'paired_upper_removed': len(upper_killed),
            'paired_lower_removed': len(lower_killed),
            'paired_both_removed': len(both_killed),
            'paired_after': len(paired_live),
            'exact_upper_prime_lower_Bq_removed': len(lower_owner_removed),
            'exact_upper_prime_lower_remaining': len(prime_upper_lower_live),
            'catalan_signed_upper_Bq_float': float(moments(lower_owner_removed)['signed']),
        }
        assert row['phase_coincident'] == row['phase_lock_iff_q_divides_E']
        assert row['paired_before'] - row['paired_after'] == (
            len(upper_killed) + len(lower_killed) - len(both_killed)
        )
        if details:
            row['upper_raw_removed_coordinates'] = raw_upper_removed
            row['paired_upper_removed_coordinates'] = upper_killed
            row['paired_lower_removed_coordinates'] = lower_killed
            row['paired_both_removed_coordinates'] = both_killed
            row['exact_upper_prime_lower_Bq_coordinates'] = lower_owner_removed
            row['paired_survivors'] = paired_live[:]
        stage_rows.append(row)

    upper_certified = selected_cutoff >= isqrt(E - 3)
    lower_certified = selected_cutoff >= isqrt(M - 1)
    if upper_certified:
        assert raw_upper_live == actual_upper
        assert paired_live == true_pairs
    if lower_certified:
        assert prime_upper_lower_live == true_pairs
    assert len(actual_upper) == len(bad_upper) + len(true_pairs)
    assert sum(map(len, owner_buckets.values())) == len(bad_upper)
    assert sum(len(owner_buckets.get(q, [])) for q in processed_owner_qs) + \
        len(prime_upper_lower_live) == len(actual_upper)

    signed_all = moments(actual_upper)
    signed_bad = moments(bad_upper)
    signed_good = moments(true_pairs)
    assert signed_all['signed'] == signed_bad['signed'] + signed_good['signed']
    assert signed_all['positive'] == signed_bad['positive'] + signed_good['positive']

    owner_species = {}
    for q, gs in sorted(owner_buckets.items()):
        counts = Counter(
            f"P{a['P_k']}/SQ{a['SQ_j']}/C{a['C_l']}[s{a['shared_s']}]"
            for a in (canonical_rsc(E - g, spf) for g in gs)
        )
        owner_species[str(q)] = dict(sorted(counts.items()))

    data = {
        'even_target_E': E, 'midpoint_M': M,
        'physical_upper_interval': [M+1, E-3],
        'first_missing_prime_qE': qE,
        'qE_square_frontier': first_missing_prime_sq,
        'certified_upper_prime_witness_window':
            [max(M+1, E-first_missing_prime_sq+1), E-3],
        'certified_pairs_from_qE_frontier':
            [{'upper': g, 'lower': E-g} for g in shield_witnesses],
        'certified_pair_count_from_qE_frontier': len(shield_witnesses),
        'physical_domain': 'M < g <= E-3; g odd; lower L=E-g>=3',
        'upper_candidate_count': len(candidates),
        'exact_upper_prime_count_C': len(actual_upper),
        'Pn_plus_1_upper_primes_generated': len(births),
        'square_root_owner_cutoff': max_active_q,
        'last_processed_owner_prime': stage_primes[-1] if stage_primes else None,
        'stage_cutoff': selected_cutoff,
        'stage_complete_for_upper': upper_certified,
        'stage_complete_for_lower': lower_certified,
        'upper_raw_survivors_after_stage': len(raw_upper_live),
        'paired_raw_survivors_after_stage': len(paired_live),
        'physical_upper_primes_with_lower_not_yet_blocked': len(prime_upper_lower_live),
        'audit_full_lower_composite_owner_Bq': {str(k): len(v) for k,v in sorted(owner_buckets.items())},
        'stage_blocked_upper_by_processed_Bq': sum(len(owner_buckets.get(q, [])) for q in processed_owner_qs),
        'exact_lower_owner_species': owner_species,
        'total_blocked_upper': len(bad_upper),
        'total_goldbach_offdiagonal_pairs': len(true_pairs),
        'strict_capacity_sum_Bq_plus_one_le_C': len(bad_upper) + 1 <= len(actual_upper),
        'exact_capacity_identity': 'sum_q |B_q(M)| + |G(M)| = |C(M)|',
        'goldbach_pairs_upper_lower': [
            {'upper': g, 'lower': E-g, 'radius': g-M} for g in true_pairs
        ],
        'catalan_exact_partition_valid': True,
        'catalan_signed_upper_mass_float': float(signed_all['signed']),
        'catalan_signed_blocked_mass_float': float(signed_bad['signed']),
        'catalan_signed_pair_mass_float': float(signed_good['signed']),
        'catalan_positive_upper_mass_float': float(signed_all['positive']),
        'catalan_positive_blocked_mass_float': float(signed_bad['positive']),
        'catalan_positive_pair_mass_float': float(signed_good['positive']),
        'stages': stage_rows,
    }
    if details:
        data['upper_Pn_plus_1_birth_steps'] = births
        data['upper_prime_coordinates'] = actual_upper
        data['exact_lower_owner_Bq_coordinates'] = {
            str(k): v for k, v in sorted(owner_buckets.items())
        }
        data['post_stage_upper_candidates'] = raw_upper_live
        data['post_stage_paired_candidates'] = paired_live
        data['post_stage_upper_primes_with_unblocked_lower'] = prime_upper_lower_live
        data['exact_catalan_signed_upper_mass'] = str(signed_all['signed'])
        data['exact_catalan_signed_blocked_mass'] = str(signed_bad['signed'])
        data['exact_catalan_signed_pair_mass'] = str(signed_good['signed'])
        data['exact_catalan_positive_upper_mass'] = str(signed_all['positive'])
        data['exact_catalan_positive_blocked_mass'] = str(signed_bad['positive'])
        data['exact_catalan_positive_pair_mass'] = str(signed_good['positive'])
    return data


def gap_signature(a: int, b: int, spf: list[int]) -> dict:
    if not (3 <= a < b < len(spf) and a % 2 and b % 2 and
            spf[a] == a and spf[b] == b):
        raise ValueError('invalid odd prime endpoints')
    profiles = [canonical_rsc(n, spf) for n in range(a + 2, b, 2)]
    if any(x['is_prime'] for x in profiles):
        raise ValueError('selected example includes an intervening prime')
    sp = Counter(
        f"P{x['P_k']}/SQ{x['SQ_j']}/C{x['C_l']}[s{x['shared_s']}]"
        for x in profiles
    )
    return {
        'lower_prime': a, 'upper_prime': b, 'gap': b-a,
        'odd_composite_count': len(profiles),
        'owner_histogram': {str(k):v for k,v in sorted(Counter(
            x['LPF'] for x in profiles).items())},
        'species_histogram': dict(sorted(sp.items())),
        'perfect_square_positions': [x['n'] for x in profiles if x['is_square']],
        'catalan_signed_float': float(moments([x['n'] for x in profiles])['signed']),
    }


def primorial_pn1_transition(W: int, spf: list[int], detailed: bool = False) -> dict:
    """V4/5 and V13: unique struck copy and signed weighted transport.

    W must be exactly a primorial with last prime p, q=next prime.
    This function uses a small W (30, 210, 2310) so it can enumerate residues.
    """
    if W < 2:
        raise ValueError('W must be at least 2')
    fs = factor_signature(W, spf)
    if any(e != 1 for _, e in fs):
        raise ValueError('W has a repeated factor, expected exact primorial')
    ps = [p for p,_ in fs]
    if ps != primes_through(ps[-1], spf):
        raise ValueError('W is not a primorial prefix of the ordered primes')
    q = next_prime_by_pn1(ps[-1], spf)['next_prime']
    if W*q >= len(spf):
        raise ValueError('extend sieve for W*q')
    base = [a for a in range(1, W) if gcd(a, W) == 1]
    invW = pow(W, -1, q)
    struck = []
    for a in base:
        j = (-a*invW) % q
        x = a + j*W
        assert x % q == 0
        struck.append(x)
    lifted = [a+j*W for j in range(q) for a in base]
    remained = sorted(set(lifted) - set(struck))
    should = [x for x in range(1, q*W) if gcd(x,q*W)==1]
    assert remained == should
    # Exact V4/5 struck-copy permutation and polynomial subtraction:
    # P_{qW}(X) = P_W(X) sum_{j<q} X^{jW} - P_W(X^q).
    assert sorted(struck) == sorted(q*a for a in base)
    assert len(remained) == (q-1)*len(base)
    # Signed Catalan weighted physical transport: reweight every translated
    # integer, not the old a-coordinate denominator.
    signed_all = moments(lifted)['signed']
    signed_hit = moments(struck)['signed']
    signed_keep = moments(remained)['signed']
    assert signed_all == signed_keep + signed_hit
    predicted_struck = Fraction(chi4(q), q*q)*moments(base)['signed']
    assert signed_hit == predicted_struck
    r = {
        'W': W, 'next_prime_q': q, 'new_primorial': q*W,
        'initial_reduced_residue_count': len(base),
        'struck_copy_count': len(struck),
        'new_reduced_residue_count': len(remained),
        'exact_cardinality_formula': f'({q}-1)*{len(base)}={len(remained)}',
        'weighted_struck_transport_verified': True,
        'signed_struck_Catalan_float': float(signed_hit),
        'signed_survivor_Catalan_float': float(signed_keep),
    }
    if detailed:
        r['struck_coordinates'] = sorted(struck)
        r['survivor_coordinates'] = remained
        r['exact_weighted_struck_Catalan'] = str(signed_hit)
    return r


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=20000)
    parser.add_argument('--examples', nargs='*', default=['113:127','1327:1361','8467:8501'])
    parser.add_argument('--even', nargs='*', type=int, default=[2688])
    parser.add_argument('--stage-cutoff', type=int, default=None)
    parser.add_argument('--next-prime-from', type=int, default=19609)
    parser.add_argument('--wheel', type=int, default=30)
    parser.add_argument('--detailed', action='store_true')
    parser.add_argument('--output', type=Path, default=None)
    args = parser.parse_args()
    examples = [tuple(map(int,x.split(':'))) for x in args.examples]
    max_needed = max([3,args.bound, 2*args.next_prime_from - 1,
                      *(2*E for E in args.even),
                      *(b for _,b in examples)])
    # q*W is only modestly larger than W for supported primorials.
    # Recompute the wheel maximum using a small preliminary sieve.
    if args.wheel > 0:
        preliminary = smallest_prime_factors(max(2*args.wheel, 100))
        ps = factor_signature(args.wheel, preliminary)
        largest_wheel_prime = ps[-1][0]
        candidate_q = next((t for t in range(largest_wheel_prime+1,len(preliminary))
                            if preliminary[t]==t), None)
        if candidate_q is None:
            raise ValueError('wheel prime successor exceeds preliminary bound')
        max_needed = max(max_needed, args.wheel*candidate_q)
    spf = smallest_prime_factors(max_needed)
    report = {
        'maximal_gap_result': max_gap_to(args.bound, spf),
        'next_prime_Pn_plus_one': next_prime_by_pn1(args.next_prime_from, spf),
        'primorial_Pn_plus_one_transition':
            primorial_pn1_transition(args.wheel, spf, args.detailed) if args.wheel else None,
        'examples': [gap_signature(a,b,spf) for a,b in examples],
        'upper_prime_MUR': [pn1_upper_analysis(E, spf, args.stage_cutoff, args.detailed)
                            for E in args.even],
    }
    summary = {
        'maximal_gap_result': report['maximal_gap_result'],
        'next_prime_Pn_plus_one': report['next_prime_Pn_plus_one'],
        'primorial_Pn_plus_one_transition': report['primorial_Pn_plus_one_transition'],
        'examples': report['examples'],
        'upper_prime_MUR': [{
            k: v for k, v in row.items()
            if k in ('even_target_E','midpoint_M','first_missing_prime_qE',
                     'qE_square_frontier','certified_pair_count_from_qE_frontier',
                     'upper_candidate_count',
                     'exact_upper_prime_count_C','Pn_plus_1_upper_primes_generated',
                     'square_root_owner_cutoff','last_processed_owner_prime','stage_cutoff',
                     'stage_complete_for_upper','stage_complete_for_lower',
                     'upper_raw_survivors_after_stage',
                     'paired_raw_survivors_after_stage',
                     'physical_upper_primes_with_lower_not_yet_blocked',
                     'audit_full_lower_composite_owner_Bq',
                     'stage_blocked_upper_by_processed_Bq',
                     'total_blocked_upper','total_goldbach_offdiagonal_pairs',
                     'strict_capacity_sum_Bq_plus_one_le_C',
                     'catalan_exact_partition_valid')
        } for row in report['upper_prime_MUR']],
    }
    print(json.dumps(summary, indent=2))
    if args.output:
        args.output.write_text(json.dumps(report, indent=2) + '\n')
        print(f'Full stage-by-stage report: {args.output}')


if __name__ == '__main__':
    main()
