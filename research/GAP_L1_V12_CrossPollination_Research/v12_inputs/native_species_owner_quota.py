#!/usr/bin/env python3
"""Bounded exact native species/owner quota rows and square-onset pulse checks."""
from collections import Counter, defaultdict
from datetime import datetime, timezone
from functools import lru_cache
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
from time import perf_counter
import argparse
import json

MIDPOINTS = (2097153, 2097154, 111546646, 111546648)
FIELDS = ('k', 'j', 'j0', 'ell', 'c0', 's', 'B')
SPECIES = ('UNIT', 'P_A', 'P_B', 'SQ_A', 'SQ_B', 'SQ_SQ', 'C_A',
           'SQ_A_C_A', 'SQ_B_C_A', 'C_C', 'P_SQ', 'P_C', 'SQ_C', 'P_SQ_C')


def nat_sub(a, b):
    return max(0, a - b)


@lru_cache(maxsize=None)
def factor(n):
    """Trial factorization of the actual integer, separate from pulse evaluation."""
    assert n >= 1
    remaining = n
    result = []
    d = 2
    while d * d <= remaining:
        exponent = 0
        while remaining % d == 0:
            remaining //= d
            exponent += 1
        if exponent:
            result.append((d, exponent))
        d = 3 if d == 2 else d + 2
    if remaining > 1:
        result.append((remaining, 1))
    assert prod(p ** e for p, e in result) == n
    return tuple(result)


def prime_by_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d != 0 for d in range(3, isqrt(n) + 1, 2))


@lru_cache(maxsize=None)
def next_prime(p):
    q = p + 1
    while not prime_by_trial(q):
        q += 1
    return q


def primes_le_sieve(cut):
    """Small exact generator bank; no number-line or midpoint-range sieve."""
    marked = bytearray(b'\x01') * (cut + 1)
    if cut >= 0:
        marked[0] = 0
    if cut >= 1:
        marked[1] = 0
    for p in range(2, isqrt(cut) + 1):
        if marked[p]:
            marked[p * p:cut + 1:p] = b'\x00' * ((cut - p * p) // p + 1)
    return tuple(p for p in range(2, cut + 1) if marked[p])


def root_floor(X, exponent):
    """Exact integer root, the value characterized by native irootExec_spec."""
    assert exponent >= 1
    lo, hi = 0, X
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** exponent <= X:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** exponent <= X < (lo + 1) ** exponent
    return lo


def rsc(n):
    """Literal native local exponent registers, retaining all seven fields."""
    k = j = ell = shared = B = 0
    for _, e in factor(n):
        cb = min(e % 2, e // 2)
        lin = nat_sub(e % 2, cb)
        sq = nat_sub(e // 2, cb)
        sq_ind = min(1, sq)
        shared_ind = sq_ind * cb
        assert e == lin + 2 * sq + 3 * cb
        k += lin
        j += sq_ind
        ell += cb
        shared += shared_ind
        B += sq
    result = (k, j, nat_sub(j, shared), ell, nat_sub(ell, shared), shared, B)
    assert result[0] + 2 * result[6] + 3 * result[3] == sum(e for _, e in factor(n))
    return result


def classify(z):
    k, j, j0, ell, c0, shared, B = z
    if k == 0 and j == 0 and ell == 0:
        return 'UNIT'
    if j == 0 and ell == 0:
        return 'P_A' if k == 1 else 'P_B'
    if k == 0 and ell == 0:
        return ('SQ_A' if B == 1 else 'SQ_B') if j == 1 else 'SQ_SQ'
    if k == 0 and j0 == 0:
        if ell == 1:
            return 'C_A' if shared == 0 else ('SQ_A_C_A' if B == 1 else 'SQ_B_C_A')
        return 'C_C'
    if ell == 0:
        return 'P_SQ'
    if j0 == 0:
        return 'P_C'
    if k == 0:
        return 'SQ_C'
    return 'P_SQ_C'


def first_birth(sp, q0, q1, q2):
    return {
        'UNIT': 1, 'P_A': q0, 'P_B': q0 * q1, 'SQ_A': q0 ** 2,
        'SQ_B': q0 ** 4, 'SQ_SQ': q0 ** 2 * q1 ** 2,
        'C_A': q0 ** 3, 'SQ_A_C_A': q0 ** 5, 'SQ_B_C_A': q0 ** 7,
        'C_C': min(q0 ** 3 * q1 ** 3, q0 ** 5 * q1 ** 3),
        'P_SQ': min(q0 ** 2 * q1, q0 * q1 ** 2),
        'P_C': min(q0 ** 3 * q1, q0 * q1 ** 3),
        'SQ_C': min(q0 ** 3 * q1 ** 2, q0 ** 2 * q1 ** 3),
        'P_SQ_C': q0 ** 3 * q1 ** 2 * q2,
    }[sp]


@lru_cache(maxsize=None)
def gpf_cap(sp, q0, q1, q2, X):
    if sp == 'UNIT': return 1
    if sp == 'P_A': return X
    if sp == 'P_B': return X // q0
    if sp == 'SQ_A': return root_floor(X, 2)
    if sp == 'SQ_B': return root_floor(X, 4)
    if sp == 'SQ_SQ': return root_floor(X // q0 ** 2, 2)
    if sp == 'C_A': return root_floor(X, 3)
    if sp == 'SQ_A_C_A': return root_floor(X, 5)
    if sp == 'SQ_B_C_A': return root_floor(X, 7)
    if sp == 'C_C': return root_floor(X // q0 ** 3, 3)
    if sp == 'P_SQ': return max(X // q0 ** 2, root_floor(X // q0, 2))
    if sp == 'P_C': return max(X // q0 ** 3, root_floor(X // q0, 3))
    if sp == 'SQ_C': return max(root_floor(X // q0 ** 3, 2), root_floor(X // q0 ** 2, 3))
    if sp == 'P_SQ_C':
        return max(X // min(q0 ** 3 * q1 ** 2, q0 ** 2 * q1 ** 3),
                   root_floor(X // (q0 ** 3 * q1), 2), root_floor(X // (q0 ** 2 * q1), 3))
    raise ValueError('Unimplemented native species: ' + sp)


def pulse(cut, n, generators):
    """Native tdmEndpointPulse: product of proper square-onset factors."""
    assert all(q <= cut for q in generators)
    return prod(0 if q * q <= n and n % q == 0 else 1 for q in generators)


def digest_value(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def compute_row(M, ell):
    E = 2 * M
    canonical = isqrt(M - 1)
    while not prime_by_trial(canonical):
        canonical -= 1
    q = canonical + 1
    assert prime_by_trial(ell) and canonical < ell <= isqrt(E - 3)
    L, U = max(ell, M // ell + 1), (E - 3) // ell
    cut = isqrt(U)
    generators = primes_le_sieve(cut)
    assert all(prime_by_trial(r) for r in generators)
    support, selected, pulse_selected = [], [], []
    cells = defaultdict(list)
    cell_bounds = {}
    species_support, species_selected = Counter(), Counter()
    heights = Counter()
    clip_stats = Counter()
    samples = {}
    checks = Counter()
    pure_power_samples = []
    max_lower_height = 0
    for k in range(L, U + 1):
        x, y = E - ell * k, ell * k
        fx, fy = factor(x), factor(y)
        p, g = fx[0][0], fx[-1][0]
        zx, zy = rsc(x), rsc(y)
        spx, spy = classify(zx), classify(zy)
        h = zx[0] + 2 * zx[6] + 3 * zx[3]
        assert p ** h <= x <= g ** h
        checks['physical_rsc_depth_envelope'] += 1
        pp, ppp = next_prime(p), next_prime(next_prime(p))
        owner_birth = first_birth(spx, p, pp, ppp)
        previous_birth = first_birth(spx, 5, 7, 11)
        previous_upper = min(U, nat_sub(E, previous_birth) // ell, nat_sub(E, owner_birth) // ell)
        lower_clip = max(L - 1, nat_sub(nat_sub(E, g ** h), 1) // ell)
        upper_clip = min(previous_upper, nat_sub(E, p ** h) // ell)
        old_cap = gpf_cap(spx, 5, 7, 11, M - 1)
        owner_cap = gpf_cap(spx, p, pp, ppp, M - 1)
        supported = (5 <= p < q and h >= 2 and lower_clip < k <= upper_clip
                     and g <= min(old_cap, owner_cap))
        independent_selected = (prime_by_trial(k) and ell <= k and M < y <= E - 3
                                and not prime_by_trial(x) and 5 <= p < q)
        if independent_selected:
            selected.append(k)
        if not supported:
            assert not independent_selected
            continue
        support.append(k)
        key = (p, g, zx, zy)
        cells[key].append(k)
        cell_bounds[key] = (lower_clip, upper_clip, previous_upper)
        species_support[(spx, spy)] += 1
        heights[h] += 1
        max_lower_height = max(max_lower_height, h)
        assert 3 <= x <= M - 1 and M < y <= E - 3 and ell <= k
        assert previous_birth <= x and owner_birth <= x
        assert all(t == p or t == pp or ppp <= t for t, _ in fx)
        assert L - 1 <= lower_clip and upper_clip <= previous_upper
        pulse_value = pulse(cut, k, generators)
        prime_value = int(prime_by_trial(k))
        assert pulse_value == prime_value
        assert independent_selected == (pulse_value == 1)
        if pulse_value:
            pulse_selected.append(k)
            species_selected[(spx, spy)] += 1
            assert fy[0][0] == ell
            assert len(fy) <= 2 and sum(e for _, e in fy) == 2
        checks['support_clips_birth_gpf_eligibility'] += 1
        checks['support_exact_square_onset_pulse'] += 1
        clip_stats['lower_clip_strict'] += int(L - 1 < lower_clip)
        clip_stats['upper_clip_strict'] += int(upper_clip < previous_upper)
        clip_stats['owner_birth_stronger_than_5711_birth'] += int(previous_birth < owner_birth)
        clip_stats['owner_GPF_cap_stronger_than_5711_cap'] += int(owner_cap < old_cap)
        sample = {
            'cofactor': k, 'lower_endpoint': x, 'upper_endpoint': y,
            'lower_factorization': fx, 'upper_factorization': fy,
            'lower_LPF': p, 'lower_GPF': g,
            'lower_RSC': dict(zip(FIELDS, zx)), 'upper_RSC': dict(zip(FIELDS, zy)),
            'lower_species': spx, 'upper_species': spy, 'lower_height': h,
            'lower_LPF_power': p ** h, 'lower_GPF_power': g ** h,
            'birth_previous': previous_birth, 'birth_owner': owner_birth,
            'GPF_cap_previous': old_cap, 'GPF_cap_owner': owner_cap,
            'previous_interval_exclusive_inclusive': [L - 1, previous_upper],
            'new_interval_exclusive_inclusive': [lower_clip, upper_clip],
            'cofactor_pulse': pulse_value, 'cofactor_trial_prime': bool(prime_value),
        }
        for category, condition in [
            ('first_support', True), ('first_selected', bool(pulse_value)),
            ('higher_lower_rank', h >= 3), ('lower_shared_source', zx[5] > 0),
            ('strict_lower_clip', L - 1 < lower_clip),
            ('strict_upper_clip', upper_clip < previous_upper),
            ('pure_lower_power', p == g),
        ]:
            if condition and category not in samples:
                samples[category] = sample
        if p == g:
            assert x == p ** h and lower_clip == k - 1 and upper_clip == k
            if len(pure_power_samples) < 4:
                pure_power_samples.append(sample)
    assert selected == pulse_selected
    assert len(support) == sum(len(values) for values in cells.values())
    cell_prime_sum = sum(sum(prime_by_trial(k) for k in values) for values in cells.values())
    cell_pulse_sum = sum(sum(pulse(cut, k, generators) for k in values) for values in cells.values())
    assert cell_prime_sum == cell_pulse_sum == len(selected)
    flattened = [k for values in cells.values() for k in values]
    assert len(flattened) == len(set(flattened)) == len(support)
    # Exact small cofactor pi table for the literal Lean cell and row bounds.
    # This is bounded by U, never by the midpoint M or the even endpoint E.
    prime_prefix = [0]
    for n in range(1, U + 1):
        prime_prefix.append(prime_prefix[-1] + int(prime_by_trial(n)))
    common_window = prime_prefix[U] - prime_prefix[L - 1]
    interval_cap_sum = native_cap_sum = 0
    singleton_branch_counts = Counter()
    cell_clip_counts = Counter()
    singleton_prime_tally = other_prime_tally = 0
    multi_member_examples = []
    for key, values in sorted(cells.items()):
        p, g, zx, zy = key
        h = zx[0] + 2 * zx[6] + 3 * zx[3]
        lo, hi, previous_hi = cell_bounds[key]
        assert 0 <= lo < hi <= U
        interval_cap = prime_prefix[hi] - prime_prefix[lo]
        singleton_branch = (p == g or h == 2)
        native_cap = min(1, interval_cap) if singleton_branch else interval_cap
        actual_prime_card = sum(prime_by_trial(k) for k in values)
        assert actual_prime_card <= native_cap <= interval_cap
        if p == g:
            assert all(E - ell * k == p ** h for k in values)
        if h == 2:
            assert all(E - ell * k == p * g for k in values)
        if singleton_branch:
            assert len(values) <= 1
            singleton_prime_tally += actual_prime_card
        else:
            other_prime_tally += actual_prime_card
        singleton_branch_counts['LPF_equals_GPF'] += int(p == g)
        singleton_branch_counts['lower_height_equals_two'] += int(h == 2)
        singleton_branch_counts['both_conditions'] += int(p == g and h == 2)
        singleton_branch_counts['union'] += int(singleton_branch)
        singleton_branch_counts['retained_other_cells'] += int(not singleton_branch)
        singleton_branch_counts['singleton_cap_strictly_below_interval_cap'] += int(native_cap < interval_cap)
        cell_clip_counts['lower_clip_strict'] += int(L - 1 < lo)
        cell_clip_counts['upper_clip_strict'] += int(hi < previous_hi)
        interval_cap_sum += interval_cap
        native_cap_sum += native_cap
        if len(values) > 1 and len(multi_member_examples) < 4:
            multi_member_examples.append({
                'lower_LPF': p, 'lower_GPF': g,
                'lower_RSC': dict(zip(FIELDS, zx)), 'upper_RSC': dict(zip(FIELDS, zy)),
                'lower_height': h, 'lower_species': classify(zx), 'upper_species': classify(zy),
                'cofactors': values, 'lower_endpoints': [E - ell * k for k in values],
                'lower_factorizations': [factor(E - ell * k) for k in values],
                'prime_cofactors': [k for k in values if prime_by_trial(k)],
                'clipped_interval_exclusive_inclusive': [lo, hi],
                'interval_pi_cap': interval_cap, 'native_cell_cap': native_cap,
            })
    row_bound = min(common_window, native_cap_sum)
    assert len(selected) <= row_bound <= common_window
    checks['native_cell_cap_sound_on_actual_cells'] = len(cells)
    checks['native_singleton_cell_cardinality'] = singleton_branch_counts['union']
    row_bounds = {
        'shared_prime_window_pi_count': common_window,
        'summed_clipped_cell_pi_caps': interval_cap_sum,
        'summed_singleton_aware_native_cell_caps': native_cap_sum,
        'native_species_owner_row_bound': row_bound,
        'exact_selected_quota': len(selected),
        'row_bound_slack': row_bound - len(selected),
        'aggregate_gain_over_shared_prime_window': common_window - row_bound,
        'singleton_cap_sum_reduction': interval_cap_sum - native_cap_sum,
        'proven_singleton_branch_counts': dict(singleton_branch_counts),
        'actual_cells_with_more_than_one_member': sum(len(v) > 1 for v in cells.values()),
        'selected_in_singleton_branch_cells': singleton_prime_tally,
        'selected_in_other_cells': other_prime_tally,
        'shared_window_is_active_bound': common_window <= native_cap_sum,
    }
    catalog = sorted((key, values) for key, values in cells.items())
    species_table = [{'lower_species': a, 'upper_species': b,
                      'support_count': species_support[(a, b)],
                      'selected_count': species_selected[(a, b)]}
                     for a, b in sorted(species_support)]
    return {
        'M': M, 'E': E, 'canonical_square_horizon_prime': canonical,
        'selected_lower_owner_cutoff_q': q, 'upper_owner_ell': ell,
        'window': {'lower': L, 'upper': U, 'length': max(0, U - L + 1)},
        'pulse_cut': cut, 'pulse_generator_count': len(generators),
        'support_count': len(support), 'selected_tail_count': len(selected),
        'pulse_tally': len(pulse_selected), 'disjoint_cell_count': len(cells),
        'cell_prime_tally': cell_prime_sum, 'cell_pulse_tally': cell_pulse_sum,
        'support_sha256': digest_value(support), 'selected_sha256': digest_value(selected),
        'full_keyed_cell_catalog_sha256': digest_value(catalog),
        'all_seven_RSC_fields_retained_for_both_endpoints': True,
        'cell_cardinality_histogram': dict(sorted(Counter(len(v) for v in cells.values()).items())),
        'lower_height_histogram': dict(sorted(heights.items())),
        'max_lower_height': max_lower_height, 'clip_stats': dict(clip_stats),
        'clip_stats_unit': 'Supported cofactor addresses; distinct-key counts are reported separately.',
        'distinct_key_clip_stats': dict(cell_clip_counts),
        'native_row_bound_metrics': row_bounds,
        'multi_member_cell_examples': multi_member_examples,
        'species_pairs': species_table, 'checks': dict(checks),
        'samples': samples, 'pure_power_singleton_examples': pure_power_samples,
        'support_filter_prime_equals_native_selected_tail': True,
        'native_pulse_tally_equals_independent_trial_prime_tally': True,
        'full_RSC_owner_cells_are_disjoint_and_exhaust_support': True,
        'unimplemented_species_cells': [],
    }


def main():
    start = perf_counter()
    package = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--frozen-root', type=Path, default=package.parent / 'frozen_v12')
    parser.add_argument('--small-only', action='store_true')
    args = parser.parse_args()
    frozen = args.frozen_root
    paths = {
        'diagnostic': Path(__file__),
        'native_quota': package / 'Goldbach/Research/PairedContinuation/NativeSpeciesOwnerQuota.lean',
        'native_rsc': frozen / 'native_kernel/ExactSpecies/RSC_canonicalDefinitions.lean',
        'native_local_exponents': frozen / 'native_kernel/ExactSpecies/PrimeEX/PrimeExDefinitions.lean',
        'native_species': frozen / 'native_kernel/ExactSpecies/ExactSpecies_canonicalDefinitions.lean',
        'native_gpf_bounds': frozen / 'native_kernel/LimitsAndBounds/GPFownershipRules.lean',
        'native_ftdm_pulse': frozen / 'native_kernel/PrimePulseGenerator/FTDMPrimeSourceGenerator.lean',
        'native_source_generator': frozen / 'native_kernel/PrimePulseGenerator/FactorialPrimorialGeneratorSource.lean',
        'canonical_horizon': frozen / 'v7/Goldbach/Research/PairedContinuation/CanonicalSquareHorizonCapacity.lean',
        'selected_tail': frozen / 'v8/Goldbach/Research/PairedContinuation/ConcreteGroupedTailLedger.lean',
        'selected_rsc_pair': frozen / 'v10/Goldbach/Research/PairedContinuation/NativeSpeciesSelectedObstruction.lean',
        'owner_species_clip': frozen / 'v11/Goldbach/Research/PairedContinuation/NativeOwnerSpeciesClips.lean',
    }
    sources = {name: {'filename': p.name, 'sha256': sha256(p.read_bytes()).hexdigest()}
               for name, p in paths.items()}
    rows = []
    for M in MIDPOINTS[:2] if args.small_only else MIDPOINTS:
        ell = next_prime(isqrt(M - 1))
        for _ in range(3):
            rows.append(compute_row(M, ell))
            ell = next_prime(ell)
    report = {
        'schema_version': 1, 'created_utc': datetime.now(timezone.utc).isoformat(),
        'status': 'Finite exact integer diagnostic; not a Lean numeral certificate or verified Python refinement.',
        'sources': sources,
        'definition_mapping': {
            'RSC_fields': FIELDS,
            'local_registers': 'cb=min(e%2,e//2); lin=(e%2)-cb; sq=(e//2)-cb; sqInd=min(1,sq); shared=sqInd*cb, with natural saturated subtraction.',
            'RSC_height': 'k+2*B+3*ell equals the sum of actual prime exponents.',
            'species': 'All14 classify5Tuple branches are implemented literally: UNIT plus13 native global species; no replacement classification.',
            'GPF_bounds': 'All14 speciesMinBirth and speciesGPFMaxBound branches; integer roots equal the value characterized by irootExec_spec.',
            'source_bank': 'Small exact primes<=cut bank using the proved native derivedGeneratorFinset membership equivalence; generated by a bounded sieve.',
            'pulse': 'Product over generator q of 0 if q*q<=cofactor and cofactor%q==0, else1; cut=floor(sqrt(window upper)).',
            'support': 'Literal nativeSpeciesOwnerQuotaSupport on the complete bounded integer cofactor window before cofactor primality filtering.',
            'selected': 'Independent original selected-tail predicate with cofactor primality, physical reciprocal bounds, composite lower reflection and actual lower LPF cutoff.',
            'cell_key': 'Actual lower LPF, actual lower GPF, full seven-field lower RSC, full seven-field upper RSC.',
            'cell_cap': 'Literal nativeSpeciesOwnerCellCap: clipped pi difference, capped at1 when LPF=GPF or lower native RSC height=2.',
            'row_bound': 'Literal nativeSpeciesOwnerRowBound: min of shared physical prime-window count and sum of native cell caps over actual distinct support keys.',
            'diagnostic_pi': 'Exact trial-primality prefix table only through each small cofactor upper endpoint.',
        },
        'rows': rows,
        'limits': [
            'Only three upper-owner rows at each included midpoint are checked; the full midpoint number line is not scanned.',
            'This exact integer implementation is source-mapped and independently crosschecked but is not extracted from Lean or proved equivalent to it.',
            'The support uses actual factorization data; its exact definition does not by itself provide an independent aggregate bound or fast all-scale algorithm.',
            'No arbitrary rank restriction is imposed on the lower endpoint; full lower height and shared-source registers are retained.',
            'Per-cell interval caps can overlap; their valid summed upper bound is capped once by the common physical prime-window count, exactly as in the Lean row-bound definition.',
            'A tighter individual key interval does not remove valid support and does not by itself establish an aggregate cardinality gain.',
            'No uniform strict margin, renewal, global Goldbach closure or historical capstone repair is claimed.',
            'Source hashes identify the snapshot at execution; rerun after any source modification.',
        ],
        'seconds': round(perf_counter() - start, 6),
    }
    out = Path(__file__).with_suffix('.json')
    out.write_text(json.dumps(report, indent=2) + '\n')
    assert out.stat().st_size + Path(__file__).stat().st_size < 2_000_000
    print(json.dumps({'rows': [dict(M=r['M'], ell=r['upper_owner_ell'],
          window=r['window']['length'], support=r['support_count'], selected=r['selected_tail_count'],
          pulse=r['pulse_tally'], cells=r['disjoint_cell_count'], max_lower_height=r['max_lower_height'],
          pure_power_examples=len(r['pure_power_singleton_examples']),
          row_bounds=r['native_row_bound_metrics'], **r['clip_stats']) for r in rows],
          'seconds': report['seconds'], 'combined_bytes': out.stat().st_size + Path(__file__).stat().st_size}, indent=2))


if __name__ == '__main__':
    main()
