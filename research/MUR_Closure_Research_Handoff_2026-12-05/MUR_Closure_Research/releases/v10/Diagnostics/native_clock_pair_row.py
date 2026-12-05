#!/usr/bin/env python3
"""One native shifted-clock row; finite numerical evidence, separate from Lean."""

from datetime import datetime, timezone
from hashlib import sha256
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from time import perf_counter
import argparse
import json


def primes_below(n):
    return [p for p in range(2, n)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def shifted_clock(A, m, J, u):
    """Native C(A,m,0,J,u): count m | A*j+u by its guarded reduced phase."""
    assert m > 0 and J >= 0
    g = gcd(A, m)
    T = m // g
    solvable = u % g == 0
    if not solvable:
        return {'gcd': g, 'reduced_period': T, 'offset': u,
                'solvable': False, 'phase': None, 'count': 0}
    beta = 0 if T == 1 else (-(u // g) * pow(A // g, -1, T)) % T
    # These are the native +T shifted floors, at t_0=0. Their arguments
    # are nonnegative because 0 <= beta < T; no truncation is hidden.
    count = (J + T - 1 - beta) // T - (T - 1 - beta) // T
    first_hit_count = 0 if beta >= J else 1 + (J - 1 - beta) // T
    signed_floor_count = (J - 1 - beta) // T - (-1 - beta) // T
    assert count == first_hit_count == signed_floor_count
    assert (A * beta + u) % m == 0
    return {'gcd': g, 'reduced_period': T, 'offset': u,
            'solvable': True, 'phase': beta, 'count': count}


def cycle_envelope(period, mass, n):
    cycles, tail = divmod(n, period)
    return {'period': period, 'period_mass': mass, 'full_cycles': cycles,
            'remainder_length': tail,
            'lower': cycles * mass + max(0, mass - (period - tail)),
            'upper': cycles * mass + min(tail, mass)}


def compute_row():
    M, p, r = 2097153, 17, 31
    E = 2 * M
    block = [2, 3, 5, 7]
    lower = primes_below(p)
    retained = [t for t in lower if t <= 7]
    omitted = [t for t in lower if t not in retained]
    active = [t for t in block if t != p and not (t in lower and E % t == 0)]
    remaining = [t for t in primes_below(r) if t not in active]
    rails = [v for v in (1, 5, 7, 11) if (E - p * v) % 12 in (1, 5, 7, 11)]
    a = max(p, (3 + p - 1) // p)
    reciprocal_upper = (M - 1) // p
    square_upper = (E - r * r) // p
    b = min(reciprocal_upper, square_upper)
    n = max(0, b + 1 - a)
    P0 = lcm(12, r, prod(retained), prod(active))
    P = lcm(12, r, prod(lower), prod(active))
    A = p * P0
    assert omitted == [11, 13] and r * r <= E
    assert gcd(p, E) == gcd(p, r) == 1 and set(block) <= set(primes_below(r))

    def mask(k, wheel, veto):
        return (k % 12 in rails and p * k % r == E % r
                and all(p * k % t for t in wheel)
                and all(p * k % t != E % t for t in veto))

    # The main certificate enumerates only the retained base-period phases.
    phases = [c for c in range(min(P0, n)) if mask(a + c, retained, active)]
    fibers = []
    omission_counts = {t: 0 for t in omitted}
    intersection_count = 0
    veto_counts = {t: 0 for t in remaining}
    resonances = {'lower_owner': 0, 'reflected_admission': 0,
                  'reflected_resonant_unsolvable': {t: 0 for t in remaining}}
    for c in phases:
        J = 1 + (n - 1 - c) // P0
        x0 = p * (a + c)
        lower_clocks = {t: shifted_clock(A, t, J, x0) for t in omitted}
        overlap = shifted_clock(A, lcm(*omitted), J, x0)
        upper_clocks = {t: shifted_clock(A, t, J, x0 - E) for t in remaining}
        for t, clock in lower_clocks.items():
            omission_counts[t] += clock['count']
        intersection_count += overlap['count']
        for t, clock in upper_clocks.items():
            veto_counts[t] += clock['count']
            if clock['gcd'] > 1 and not clock['solvable']:
                resonances['reflected_resonant_unsolvable'][t] += 1
        owner = shifted_clock(A, p, J, x0)
        admission = shifted_clock(A, r, J, x0 - E)
        assert owner['reduced_period'] == admission['reduced_period'] == 1
        assert owner['count'] == admission['count'] == J
        resonances['lower_owner'] += owner['count']
        resonances['reflected_admission'] += admission['count']
        fibers.append({'c': c, 'first_cofactor': a + c, 'J': J,
                       'first_lower_endpoint': x0, 'lower_clocks': lower_clocks,
                       'lower_intersection_clock': overlap,
                       'reflected_clocks': upper_clocks,
                       'lower_owner_clock': owner,
                       'reflected_admission_clock': admission})
    base = sum(f['J'] for f in fibers)
    omission_union = sum(omission_counts.values()) - intersection_count
    full_count = base - omission_union
    veto_sum = sum(veto_counts.values())
    certificate = max(0, full_count - veto_sum)
    assert min(omission_counts.values()) >= intersection_count

    # Recompute the earlier V9 envelopes using finite period phases. This
    # comparator is separate from the P0-fiber certificate above. Lifting
    # 60 retained phases through P/P0 visits 8,580 candidates, not the row.
    full_phases = [c + P0 * j for c in phases for j in range(P // P0)
                   if mask(a + c + P0 * j, lower, active)]
    partial_envelope = cycle_envelope(P0, len(phases), n)
    full_envelope = cycle_envelope(P, len(full_phases), n)
    omission_envelopes = {}
    for t in omitted:
        period = lcm(P0, t)
        mass = sum(shifted_clock(A, t, period // P0, p * (a + c))['count']
                   for c in phases)
        omission_envelopes[t] = cycle_envelope(period, mass, n)
    v9_lower = max(full_envelope['lower'], max(0, partial_envelope['lower'] -
                   sum(e['upper'] for e in omission_envelopes.values())))
    v9_veto_rows = []
    bare_period = lcm(12, r)
    bare_phases = [c for c in range(bare_period) if mask(a + c, [], [])]
    for t in remaining:
        data = {}
        for key, period, offsets in [('full', P, full_phases),
                                     ('partial', P0, phases),
                                     ('bare', bare_period, bare_phases)]:
            target_period = lcm(period, t)
            mass = sum(shifted_clock(p * period, t, target_period // period,
                                    p * (a + c) - E)['count'] for c in offsets)
            data[key] = cycle_envelope(target_period, mass, n)
        data['source'] = t
        data['upper'] = min(data[k]['upper'] for k in ['full', 'partial', 'bare'])
        v9_veto_rows.append(data)
    v9_upper_sum = sum(d['upper'] for d in v9_veto_rows)
    v9_certificate = max(0, v9_lower - v9_upper_sum)

    # Independent crosscheck only: original physical block, owned row,
    # reciprocal clip, and proper reflected square onset. The r congruence
    # reduces this check to 3,979 candidate cofactors.
    first = (E * pow(p, -1, r) - a) % r
    candidates = range(a + first, b + 1, r)
    partial_physical = [k for k in candidates if mask(k, retained, block)]
    physical = [k for k in candidates if mask(k, lower, block)
                and p <= k and 3 <= p * k <= M - 1 and r * r <= E - p * k]
    actual_omissions = {t: sum(p * k % t == 0 for k in partial_physical) for t in omitted}
    actual_intersection = sum(all(p * k % t == 0 for t in omitted) for k in partial_physical)
    actual_union = sum(any(p * k % t == 0 for t in omitted) for k in partial_physical)
    partial_veto = {t: sum((E - p * k) % t == 0 for k in partial_physical) for t in remaining}
    full_veto = {t: sum((E - p * k) % t == 0 for k in physical) for t in remaining}
    original_remaining = [t for t in primes_below(r) if t not in block]
    original_veto_sum = sum(sum((E - p * k) % t == 0 for k in physical)
                            for t in original_remaining)
    actual_floor = max(0, len(physical) - original_veto_sum)
    novelty = sum(all((E - p * k) % t for t in primes_below(r)) for k in physical)
    assert base == len(partial_physical) and full_count == len(physical)
    assert omission_counts == actual_omissions and intersection_count == actual_intersection
    assert omission_union == actual_union and veto_counts == partial_veto
    assert sum(full_veto.values()) == original_veto_sum
    assert all(full_veto[t] <= veto_counts[t] for t in remaining)
    assert v9_certificate <= certificate <= actual_floor <= novelty
    computed = {'retained_base': base, 'lower_11': omission_counts[11],
                'lower_13': omission_counts[13], 'lower_intersection': intersection_count,
                'lower_union': omission_union, 'full_grouped_base': full_count,
                'partial_remaining_veto_sum': veto_sum, 'native_pair_certificate': certificate,
                'v9_singleton_certificate': v9_certificate, 'actual_grouped_floor': actual_floor,
                'actual_remaining_veto_sum': original_veto_sum, 'exact_novelty': novelty}
    expected = dict(zip(computed, [568, 53, 44, 3, 94, 474, 168, 306, 132, 327, 147, 341]))
    assert computed == expected, (computed, expected)
    return {'M': M, 'E': E, 'p': p, 'r': r, 'block': block, 'active_block': active,
            'retained_lower_sources': retained, 'omitted_lower_sources': omitted,
            'remaining_reflected_sources': remaining, 'cofactor_mod12_rails': rails,
            'window': {'lower': a, 'upper_inclusive': b, 'length': n,
                       'reciprocal_upper': reciprocal_upper, 'square_upper': square_upper,
                       'constraints': ['p <= k', '3 <= p*k <= M-1', 'r^2 <= E-p*k']},
            'P0': P0, 'affine_fiber_step': A, 'retained_phase_count': len(phases),
            'computed': computed, 'expected_values_independently_checked': True,
            'lower_intersection_method': 'One same-endpoint clock with modulus lcm(11,13)=143.',
            'partial_remaining_veto_counts': veto_counts,
            'resonances': resonances, 'phase_fibers': fibers,
            'v9_comparator': {'partial_base_envelope': partial_envelope,
                              'full_base_envelope': full_envelope,
                              'omission_envelopes': omission_envelopes,
                              'lower': v9_lower, 'veto_rows': v9_veto_rows,
                              'veto_upper_sum': v9_upper_sum},
            'physical_crosscheck': {'status': 'all exact counts agree',
                                    'candidate_count': len(candidates),
                                    'partial_count': len(partial_physical),
                                    'full_count': len(physical),
                                    'full_remaining_veto_counts': full_veto,
                                    'independent_original_block': block,
                                    'used_to_supply_main_certificate': False}}


def main():
    start = perf_counter()
    package = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native-root', type=Path, default=package.parent / 'frozen_v10/native_kernel')
    parser.add_argument('--v9-root', type=Path, default=package.parent / 'frozen_v10/v9')
    args = parser.parse_args()
    source_paths = {
        'diagnostic': Path(__file__),
        'native_shifted_clock': args.native_root / 'FlickerWaveform/PrimeFlicker_Definitions.lean',
        'native_phase_adapter': package / 'Goldbach/Research/PairedContinuation/NativePhaseClockFibers.lean',
        'native_admission': package / 'Goldbach/Research/PairedContinuation/NativeClockGroupedAdmission.lean',
        'v9_short_window': args.v9_root / 'Goldbach/Research/PairedContinuation/ShortWindowGroupedSurvival.lean',
    }
    sources = {key: {'filename': path.name,
                     'sha256': sha256(path.read_bytes()).hexdigest() if path.is_file() else None,
                     'available': path.is_file()} for key, path in source_paths.items()}
    row = compute_row()
    result = {
        'schema_version': 1,
        'created_utc': datetime.now(timezone.utc).isoformat(),
        'status': 'Exact finite integer diagnostic; not a Lean numeral proof.',
        'sources': sources,
        'native_supplier': 'ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card',
        'native_adapter': 'ExactFlickerTheorem.Goldbach.Research.PairedContinuation.nativePhaseClockMass',
        'method': {'arithmetic': 'Python arbitrary-precision integers; gcd, lcm, modular inverse via pow(a,-1,m), exact Euclidean quotient and remainder.',
                   'clock': 'For g=gcd(A,m), return zero unless g divides signed u; otherwise T=m/g and beta=(-(u/g)*(A/g)^(-1)) mod T. Use the native +T shifted-floor difference at t0=0.',
                   'phase': 'Enumerate c<min(P0,n) satisfying the retained native mask at k=a+c; preserve Jc=1+(n-1-c)//P0 and the signed offset p*(a+c) or p*(a+c)-E.',
                   'main_full_source_window_scan': False,
                   'main_period_candidates': row['P0'],
                   'main_retained_fibers': row['retained_phase_count'],
                   'crosscheck': 'Separately enumerate only the original r-congruence physical row; never use its counts as certificate inputs.'},
        'row': row,
        'limits': ['One finite row only; no uniform strict-margin theorem or Goldbach closure.',
                   'The Python integers are independently crosschecked but are not certified Lean numerals.',
                   'No row gain is added to the q=1447 endpoint margin: the r=31 source is already screened there.',
                   'No chi4 sign product is cancelled and no ExactSpecies/OMC conservation claim is replaced by this count.'],
        'seconds': round(perf_counter() - start, 6),
    }
    output = Path(__file__).with_suffix('.json')
    output.write_text(json.dumps(result, indent=2) + '\n')
    assert output.stat().st_size + Path(__file__).stat().st_size < 2_000_000
    print(json.dumps({'computed': row['computed'], 'seconds': result['seconds'],
                      'bytes': output.stat().st_size}, indent=2))


if __name__ == '__main__':
    main()
