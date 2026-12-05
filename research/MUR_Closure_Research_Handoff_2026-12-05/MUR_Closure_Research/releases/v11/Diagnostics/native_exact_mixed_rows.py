#!/usr/bin/env python3
"""Twelve finite native mixed-clock rows, with separate physical LPF checks."""

from datetime import datetime, timezone
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from time import perf_counter
import argparse
import json


MIDPOINTS = (2097153, 2097154, 111546646, 111546648)
ADMISSIONS = (31, 37, 41)
OWNER = 17
UNITS12 = (1, 5, 7, 11)


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def clock_phase(A, modulus, offset):
    """Reduce modulus | A*j+offset; return (phase, period) or no solution."""
    assert modulus > 0
    g = gcd(A, modulus)
    if offset % g:
        return None
    period = modulus // g
    phase = 0 if period == 1 else (
        -(offset // g) * pow(A // g, -1, period)) % period
    assert (A * phase + offset) % modulus == 0
    return phase, period


def progression_count(state, length):
    """Exact original-phase remainder, with the V10 shifted-floor identity."""
    if state is None:
        return 0
    beta, period = state
    count = (length + period - 1 - beta) // period - (
        period - 1 - beta) // period
    first_hit = 0 if beta >= length else 1 + (length - 1 - beta) // period
    assert count == first_hit and 0 <= count <= length
    return count


def intersect(left, right):
    """Exact generalized CRT, including incompatible shared-source phases."""
    if left is None or right is None:
        return None
    a, m = left
    b, n = right
    g = gcd(m, n)
    if (b - a) % g:
        return None
    n_reduced = n // g
    shift = 0 if n_reduced == 1 else (
        ((b - a) // g) * pow(m // g, -1, n_reduced)) % n_reduced
    modulus = m * n_reduced
    phase = (a + m * shift) % modulus
    assert phase % m == a and phase % n == b
    return phase, modulus


def hit_outside_prior(states, target, length):
    """States encode the signed inclusion-exclusion of all prior exclusions."""
    return sum(coefficient * progression_count(intersect(state, target), length)
               for state, coefficient in states.items())


def exclude(states, target):
    """Add one exclusion; merge identical CRT states, retaining label outputs."""
    updated = states.copy()
    for state, coefficient in states.items():
        combined = intersect(state, target)
        if combined is not None:
            updated[combined] = updated.get(combined, 0) - coefficient
    return {state: coefficient for state, coefficient in updated.items()
            if coefficient}


def least_prime_factor(n):
    """Independent integer trial factorization, without the source-wheel mask."""
    assert n >= 2
    for divisor in range(2, isqrt(n) + 1):
        if n % divisor == 0:
            return divisor
    return n


def compute_row(M, p, r):
    E = 2 * M
    lower = primes_below(p)
    block = [2, 3, 5, 7]
    retained = [t for t in lower if t <= 7]
    omitted = [t for t in lower if t not in retained]
    active = [t for t in block if t != p and not (t in lower and E % t == 0)]
    remaining = [t for t in primes_below(r) if t not in active]
    rails = [v for v in UNITS12 if (E - p * v) % 12 in UNITS12]
    a = max(p, (3 + p - 1) // p)
    reciprocal_upper = (M - 1) // p
    square_upper = max(0, E - r * r) // p
    b = min(reciprocal_upper, square_upper)
    n = max(0, b + 1 - a)
    P = lcm(12, r, prod(retained), prod(active))
    affine_step = p * P
    assert r * r <= E and gcd(p, r) == 1
    labels = ([{'label': t, 'arm': 'lower', 'source': t, 'offset': 0}
               for t in omitted] +
              [{'label': p + t, 'arm': 'reflected', 'source': t, 'offset': -E}
               for t in remaining])
    assert [d['label'] for d in labels] == sorted({d['label'] for d in labels})

    def retained_mask(k):
        return (k % 12 in rails and (p * k) % r == E % r
                and all((p * k) % t for t in retained)
                and all((p * k) % t != E % t for t in active))

    # Main count: original-phase fibers, exact signed-offset CRT intersections,
    # and disjoint first-hit masses. This does not scan the physical source row.
    phases = [c for c in range(min(P, n)) if retained_mask(a + c)]
    first_hit_totals = [0] * len(labels)
    raw_hit_totals = [0] * len(labels)
    full_remaining_counts = {t: 0 for t in remaining}
    fibers = []
    base = 0
    largest_state_count = 0
    for c in phases:
        J = 1 + (n - 1 - c) // P
        x0 = p * (a + c)
        targets = [clock_phase(affine_step, d['source'], x0 + d['offset'])
                   for d in labels]
        states = {(0, 1): 1}
        first_hits = []
        for i, target in enumerate(targets):
            raw = progression_count(target, J)
            first = hit_outside_prior(states, target, J)
            assert 0 <= first <= raw
            raw_hit_totals[i] += raw
            first_hit_totals[i] += first
            first_hits.append(first)
            states = exclude(states, target)
            largest_state_count = max(largest_state_count, len(states))
        lower_states = {(0, 1): 1}
        for target in targets[:len(omitted)]:
            lower_states = exclude(lower_states, target)
        for d, target in zip(labels[len(omitted):], targets[len(omitted):]):
            full_remaining_counts[d['source']] += hit_outside_prior(
                lower_states, target, J)
        surviving = sum(coefficient * progression_count(state, J)
                        for state, coefficient in states.items())
        assert sum(first_hits) + surviving == J
        base += J
        fibers.append({'c': c, 'first_cofactor': a + c, 'length': J,
                       'first_lower_endpoint': x0,
                       'first_reflected_offset': x0 - E,
                       'first_hit_counts': first_hits, 'survivors': surviving})

    lower_union = sum(first_hit_totals[:len(omitted)])
    full_base = base - lower_union
    mixed_union = sum(first_hit_totals)
    novelty = base - mixed_union
    partial_veto_sum = sum(raw_hit_totals[len(omitted):])
    full_veto_sum = sum(full_remaining_counts.values())
    upper_union_on_full = mixed_union - lower_union
    v10_gain = max(0, full_base - partial_veto_sum)
    grouped_floor = max(0, full_base - full_veto_sum)
    assert 0 <= v10_gain <= grouped_floor <= novelty <= full_base <= base
    assert novelty == sum(f['survivors'] for f in fibers)

    # Independent physical crosscheck. The row is cut by the actual endpoints,
    # tested with the original block B, and lower ownership is checked by LPF.
    # No number from this pass supplies a main CRT count above.
    first = (E * pow(p, -1, r) - a) % r
    candidates = range(a + first, b + 1, r)
    physical_partial = physical_full = physical_novelty = 0
    physical_first_hits = [0] * len(labels)
    physical_raw_hits = [0] * len(labels)
    physical_full_veto = {t: 0 for t in remaining}
    reflected_lpf_histogram = {}
    for k in candidates:
        x, y = p * k, E - p * k
        assert p <= k and 3 <= x <= M - 1 and r * r <= y and y % r == 0
        if not (k % 12 in rails and x % 12 in UNITS12 and y % 12 in UNITS12):
            continue
        if any(x % t == 0 for t in retained) or any(y % t == 0 for t in block):
            continue
        physical_partial += 1
        hits = [((x if d['arm'] == 'lower' else y) % d['source'] == 0)
                for d in labels]
        for i, hit in enumerate(hits):
            physical_raw_hits[i] += int(hit)
        if any(hits):
            physical_first_hits[hits.index(True)] += 1
        if least_prime_factor(x) != p:
            continue
        physical_full += 1
        for t in remaining:
            physical_full_veto[t] += int(y % t == 0)
        owner = least_prime_factor(y)
        reflected_lpf_histogram[owner] = reflected_lpf_histogram.get(owner, 0) + 1
        physical_novelty += int(owner == r)
    assert physical_partial == base and physical_full == full_base
    assert physical_novelty == novelty
    assert physical_first_hits == first_hit_totals and physical_raw_hits == raw_hit_totals
    assert physical_full_veto == full_remaining_counts
    assert sum(reflected_lpf_histogram.values()) == full_base

    summary = {'retained_base': base, 'lower_omission_union': lower_union,
               'full_grouped_base': full_base,
               'partial_remaining_veto_sum': partial_veto_sum,
               'v10_native_pair_gain': v10_gain,
               'full_remaining_veto_sum': full_veto_sum,
               'existing_grouped_admission_floor': grouped_floor,
               'full_remaining_veto_union': upper_union_on_full,
               'mixed_union': mixed_union, 'exact_reflected_lpf_novelty': novelty,
               'veto_hits_removed_with_lower_omissions': partial_veto_sum - full_veto_sum,
               'veto_overlap_excess_on_full_base': full_veto_sum - upper_union_on_full}
    if (M, p, r) == (2097153, 17, 31):
        expected = {'retained_base': 568, 'lower_omission_union': 94,
                    'full_grouped_base': 474, 'v10_native_pair_gain': 306,
                    'existing_grouped_admission_floor': 327,
                    'exact_reflected_lpf_novelty': 341, 'mixed_union': 227}
        assert all(summary[key] == value for key, value in expected.items())
    eligible = E % p != 0
    return {'M': M, 'E': E, 'p': p, 'r': r,
            'eligible_earlier_owner': eligible,
            'eligibility_note': 'p does not divide E' if eligible else
                'Ineligible for concreteEarlierOwners: p divides E. Counts are shown only as an exact row check.',
            'retained_lower_sources': retained, 'omitted_lower_sources': omitted,
            'original_reflected_block': block, 'active_reflected_block': active,
            'remaining_reflected_sources': remaining,
            'cofactor_mod12_rails': rails,
            'window': {'lower': a, 'upper_inclusive': b, 'length': n,
                       'reciprocal_upper': reciprocal_upper, 'square_upper': square_upper,
                       'constraints': ['p <= k', '3 <= p*k <= M-1', 'r^2 <= E-p*k']},
            'retained_period': P, 'affine_fiber_step': affine_step,
            'retained_phase_count': len(phases),
            'largest_sparse_ie_state_count': largest_state_count,
            'labels': [dict(d, raw_count=raw_hit_totals[i],
                            disjoint_first_hit_count=first_hit_totals[i])
                       for i, d in enumerate(labels)],
            'summary': summary, 'full_remaining_veto_counts': full_remaining_counts,
            'phase_fibers': fibers,
            'physical_lpf_crosscheck': {
                'status': 'All main counts and first-hit labels agree.',
                'candidate_count': len(candidates), 'retained_count': physical_partial,
                'actual_lower_lpf_p_count': physical_full,
                'actual_reflected_lpf_r_count': physical_novelty,
                'reflected_lpf_histogram_on_full_base': reflected_lpf_histogram,
                'used_to_supply_main_counts': False}}


def main():
    start = perf_counter()
    package = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frozen-root', type=Path, default=package.parent / 'frozen_v11')
    args = parser.parse_args()
    frozen = args.frozen_root
    lean = 'Goldbach/Research/PairedContinuation'
    source_paths = {
        'diagnostic': Path(__file__),
        'native_shifted_clock': frozen / 'native_kernel/FlickerWaveform/PrimeFlicker_Definitions.lean',
        'grouped_physical_mask': frozen / 'v6' / lean / 'GroupedCreditAdmission.lean',
        'native_physical_row': frozen / 'v7' / lean / 'ConcreteGroupedCofactorLedger.lean',
        'reduced_period': frozen / 'v8' / lean / 'ReducedGroupedPeriodAndSchedule.lean',
        'native_phase_fibers': frozen / 'v10' / lean / 'NativePhaseClockFibers.lean',
        'native_grouped_first_hits': package / lean / 'NativeGroupedClockCover.lean',
        'native_exact_admission': package / lean / 'NativeExactGroupedAdmission.lean',
        'v10_diagnostic_script': frozen / 'v10/Diagnostics/native_clock_pair_row.py',
        'v10_diagnostic_result': frozen / 'v10/Diagnostics/native_clock_pair_row.json',
    }
    sources = {key: {'filename': path.name, 'available': path.is_file(),
                     'sha256': sha256(path.read_bytes()).hexdigest() if path.is_file() else None}
               for key, path in source_paths.items()}
    assert all(source['available'] for source in sources.values())
    rows = [compute_row(M, OWNER, r) for M in MIDPOINTS for r in ADMISSIONS]
    result = {
        'schema_version': 1, 'created_utc': datetime.now(timezone.utc).isoformat(),
        'status': 'Finite exact integer diagnostic; numerical execution is not a Lean numeral proof.',
        'sources': sources, 'requested_midpoints': MIDPOINTS,
        'requested_reflected_admissions': ADMISSIONS, 'outer_owner': OWNER,
        'method': {
            'arithmetic': 'Python standard library, arbitrary-precision integers, exact gcd/lcm, modular inverses, quotient and remainder.',
            'phase': 'Keep a=max(p,ceil(3/p)), b=min(floor((M-1)/p),floor((2M-r^2)/p)); enumerate only retained phases c<min(P,n); Jc=1+floor((n-1-c)/P).',
            'labels': 'Lower omitted source t has label t<p and signed offset 0. Remaining reflected source t has label p+t and signed offset -E. Least numeric label owns each union hit.',
            'main_algorithm': 'Sparse generalized CRT intersections evaluate each first-hit mass by inclusion-exclusion of earlier labels on each retained P-fiber. Incompatible congruences give zero; identical CRT states combine integer coefficients. Shared moduli retain both labeled offsets.',
            'relation_to_lean': 'NativeGroupedClockCover proves its nativePhaseClockMass evaluator equals the disjoint first-hit union. This Python sparse-CRT algorithm counts the same finite predicate but is not a formally proved refinement or an extraction of that Lean evaluator.',
            'physical_crosscheck': 'A separate original-block physical scan performs integer trial factorization of both endpoints, checks LPF(p*k)=p and LPF(E-p*k)=r, and compares every disjoint label count. No crosscheck number supplies a main CRT count.',
            'main_full_source_window_scan': False,
            'diagnostic_scope': 'Exactly the requested four midpoints and three admissions; no broader sweep.'},
        'rows': rows,
        'limits': [
            'These twelve rows establish no uniform strict bank margin, tail renewal, or Goldbach closure.',
            'p-divides-E rows are ineligible for concreteEarlierOwners and are not admission evidence for that owner ledger.',
            'No local gain is added to an already final exact endpoint budget; no endpoint bank balance is computed here.',
            'The arbitrary cofactor rank, physical clips, actual mod-12 collision rails and original remainder phase are retained.',
            'No chiral sign product or exact species conservation claim is replaced or simplified by this numerical diagnostic.',
            'Source hashes record files at execution time; rerun after any source modification.'],
        'seconds': round(perf_counter() - start, 6)}
    output = Path(__file__).with_suffix('.json')
    output.write_text(json.dumps(result, indent=2) + '\n')
    combined = output.stat().st_size + Path(__file__).stat().st_size
    assert combined < 2_000_000
    print(json.dumps({'rows': [dict(M=row['M'], r=row['r'],
                                  eligible=row['eligible_earlier_owner'],
                                  **row['summary']) for row in rows],
                      'seconds': result['seconds'], 'combined_bytes': combined}, indent=2))


if __name__ == '__main__':
    main()
