"""Replay optional native keyed-cell relaxation using the V12 diagnostic's definitions."""
import argparse
from collections import defaultdict
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import gcd
from pathlib import Path
from goldbach_clock_dual import primes_up_to, stable_hash


def load_native(script):
    spec = spec_from_file_location("v12_native_row", script)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def evaluate(native, receipt_path, M=2097153, ell=1451):
    # Construct all keys on the raw eligible interval before asking if k is prime.
    E = 2*M
    q = primes_up_to(native.isqrt(M - 1))[-1] + 1
    A, U = max(ell, M//ell + 1), (E-3)//ell
    cells = defaultdict(list)
    bounds = {}
    for k in range(A, U+1):
        x = E - ell*k
        f = native.factor(x)
        p, g = f[0][0], f[-1][0]
        z, y = native.rsc(x), native.rsc(ell*k)
        h = z[0] + 2*z[6] + 3*z[3]
        sp = native.classify(z)
        p1 = native.next_prime(p)
        p2 = native.next_prime(p1)
        lo = max(A-1, max(0, E - g**h - 1)//ell)
        birth = max(native.first_birth(sp, 5, 7, 11), native.first_birth(sp, p, p1, p2))
        hi = min(U, max(0, E-birth)//ell, max(0, E-p**h)//ell)
        cap = min(native.gpf_cap(sp, 5, 7, 11, M-1), native.gpf_cap(sp, p, p1, p2, M-1))
        if 5 <= p < q and h >= 2 and lo < k <= hi and g <= cap:
            key = (p, g, z, y)
            cells[key].append(k)
            bounds[key] = (lo, hi)
    # Only the library of nonempty keys and their clip endpoints passes to the
    # relaxation; individual cell memberships do not become candidate edges.
    window = [k for k in primes_up_to(U) if k >= A]
    names = ('clipped', 'forced_singletons', 'with_LPF_clock',
             'with_LPF_and_GPF_clocks', 'with_remaining_factor_envelope',
             'with_both_clocks_and_native_low_owner_clearance')
    result = {name: [set(), set()] for name in names}
    native_sum = interval_sum = 0
    for key, (lo, hi) in bounds.items():
        p, g, z, y = key
        h = z[0] + 2*z[6] + 3*z[3]
        singleton = h == 2 or p == g
        addresses = [k for k in window if lo < k <= hi]
        native_sum += min(1, len(addresses)) if singleton else len(addresses)
        interval_sum += len(addresses)
        forced = p**h if p == g else p*g if h == 2 else None
        branch = int(not singleton)
        for k in addresses:
            x = E - ell*k
            result['clipped'][branch].add(k)
            if forced is not None and x != forced:
                continue
            result['forced_singletons'][branch].add(k)
            if x % p:
                continue
            result['with_LPF_clock'][branch].add(k)
            if x % g:
                continue
            result['with_LPF_and_GPF_clocks'][branch].add(k)
            if gcd(x, 6) == 1:
                result['with_both_clocks_and_native_low_owner_clearance'][branch].add(k)
            if p != g and not (p*g*p**(h-2) <= x <= p*g*g**(h-2)):
                continue
            result['with_remaining_factor_envelope'][branch].add(k)
    outputs = {}
    for name, (singleton, other) in result.items():
        outputs[name] = {'singleton_branch_prime_address_union': len(singleton),
                         'higher_nonpure_branch_prime_address_union': len(other),
                         'row_prime_address_union': len(singleton | other),
                         'cross_branch_intersection': len(singleton & other)}
    # Post hoc verification checks keyed catalog and exact selected list hashes.
    row = next(r for r in json.loads(Path(receipt_path).read_text())['rows']
               if (r['M'], r['upper_owner_ell']) == (M, ell))
    catalog_hash = stable_hash(sorted(cells.items()))
    assert row['full_keyed_cell_catalog_sha256'] == catalog_hash
    window_set = set(window)
    exact_addresses = sorted(k for values in cells.values() for k in values if k in window_set)
    assert stable_hash(exact_addresses) == row['selected_sha256']
    exact = set(exact_addresses)
    for stage in names:
        candidate_union = result[stage][0] | result[stage][1]
        assert exact <= candidate_union
        outputs[stage]['posthoc_contains_all_selected_addresses'] = True
        if stage == 'with_both_clocks_and_native_low_owner_clearance':
            outputs[stage]['candidate_union_sha256'] = stable_hash(sorted(candidate_union))
            assert outputs[stage]['candidate_union_sha256'] == row['selected_sha256']
            outputs[stage]['posthoc_selected_set_hash_matches'] = True
        if stage in ('with_LPF_and_GPF_clocks', 'with_remaining_factor_envelope'):
            excess = candidate_union - exact
            outputs[stage]['posthoc_excess_with_lower_factor_3'] = sum(
                (E - ell*k) % 3 == 0 for k in excess)
            assert outputs[stage]['posthoc_excess_with_lower_factor_3'] == len(excess)
    selected_by_branch = row['native_row_bound_metrics']
    assert len(exact) == selected_by_branch['exact_selected_quota']
    assert native_sum == row['native_row_bound_metrics']['summed_singleton_aware_native_cell_caps']
    assert interval_sum == row['native_row_bound_metrics']['summed_clipped_cell_pi_caps']
    return {'M': M, 'ell': ell, 'physical_window_prime_count': len(window),
            'cell_count': len(cells), 'native_cell_catalog_sha256': catalog_hash,
            'archive_diagnostic_sha256': sha256(Path(native.__file__).read_bytes()).hexdigest(),
            'summed_interval_count': interval_sum, 'summed_native_cell_caps': native_sum,
            'relaxations': outputs,
            'posthoc_selected_quota': len(exact),
            'posthoc_selected_sha256': stable_hash(exact_addresses),
            'posthoc_native_selected_singleton': selected_by_branch['selected_in_singleton_branch_cells'],
            'posthoc_native_selected_higher': selected_by_branch['selected_in_other_cells'],
            'scope': 'Key bank is computed from unconditional physical integer support before prime filtering. The subsequent candidate sets use only key labels, their clips and cofactor primality; final hashes are checked after construction.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('v12_diagnostics', type=Path)
    args = parser.parse_args()
    data = args.v12_diagnostics
    print(json.dumps(evaluate(load_native(data/'native_species_owner_quota.py'),
                              data/'native_species_owner_quota.json'), indent=2))
