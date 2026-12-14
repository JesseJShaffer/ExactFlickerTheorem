"""Finite V12 Goldbach row: rational block dual over independently generated clocks."""
from fractions import Fraction
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import argparse
import json


def primes_up_to(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(min(2, limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if prime[p]]


def stable_hash(value):
    return sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def reflected_owner_clocks(E, ell, bound, A, U):
    """Necessary and sufficient lower composite/owner predicate on the eligible row."""
    low_clear = [gcd(E - ell*k, 6) == 1 for k in range(A, U + 1)]
    covered = bytearray(U - A + 1)
    for p in primes_up_to(bound - 1):
        if p < 5:
            continue
        assert gcd(p, ell) == 1
        r = (E * pow(ell, -1, p)) % p
        first = A + (r - A) % p
        last = min(U, (E - p*p) // ell)
        for k in range(first, last + 1, p):
            if low_clear[k - A]:
                covered[k - A] = 1
    return list(covered)


def dual(block_width, basis, A, U, mask, prefix, emit_certificate=False):
    # The mass is primality of k. Composite locations rejected by the small
    # cofactor wheel have capacity zero. The objective is the lower-owner mask.
    mod = prod(basis)
    cutoffs = list(range(A - 1, U, block_width)) + [U]
    prices = []
    bounds = []
    for start, stop in zip(cutoffs, cutoffs[1:]):
        candidate_capacity = sum(mask[k - A] for k in range(start + 1, stop + 1)
                                 if gcd(k, mod) == 1 or k in basis)
        prime_mass = prefix[stop] - prefix[start]
        prices.append(Fraction(int(prime_mass <= candidate_capacity)))
        bounds.append(min(prime_mass, candidate_capacity))
    prices.append(Fraction(0))
    # Independent verification by Abel's dual formula at all integer addresses.
    total = Fraction(0)
    for i, (start, stop) in enumerate(zip(cutoffs, cutoffs[1:])):
        price = prices[i]
        for k in range(start + 1, stop + 1):
            cap = int(gcd(k, mod) == 1 or k in basis)
            total += max(Fraction(0), mask[k - A] - price) * cap
        total += (price - prices[i + 1]) * (prefix[stop] - prefix[A - 1])
    assert total.denominator == 1 and total == sum(bounds)
    info = {'block_width': block_width, 'wheel_primes': basis, 'blocks': len(bounds),
            'prefix_points_used_in_Abel_sum': sum(prices[i] != prices[i+1] for i in range(len(bounds))),
            'upper_bound': int(total)}
    if emit_certificate:
        info['prices_by_block'] = [int(p) for p in prices[:-1]]
        info['terminal_price'] = 0
        info['nonzero_coefficients_of_absolute_prime_prefix'] = [
            [stop, int(prices[i] - prices[i + 1]), prefix[stop]-prefix[A-1]]
            for i, stop in enumerate(cutoffs[1:]) if prices[i] != prices[i+1]]
    return info


def compute(M, ell, archive=None):
    E = 2 * M
    canonical = primes_up_to(isqrt(M - 1))[-1]
    q = canonical + 1
    A, U = max(ell, M // ell + 1), (E - 3) // ell
    assert ell in primes_up_to(isqrt(E - 3)) and ell > canonical
    # Build the analytic inputs without any count, lower factorization, or keyed
    # support from the archived observed answer.
    mask = reflected_owner_clocks(E, ell, q, A, U)
    primes = set(primes_up_to(U))
    prefix = [0]
    for k in range(1, U + 1):
        prefix.append(prefix[-1] + int(k in primes))
    widths = [1440, 480, 240, 120, 60, 30, 20, 15, 12, 10, 8, 6, 4, 3, 2, 1]
    banks = [[], [2, 3, 5], [2, 3, 5, 7], primes_up_to(13), primes_up_to(23)]
    results = [dual(b, bank, A, U, mask, prefix) for bank in banks for b in widths]
    complete = sum(mask[k - A] for k in primes if A <= k <= U)
    # Every physical interval contains consecutive parity pairs from an odd
    # start here. Fix width two in advance, without optimizing against an answer.
    best = dual(2, [], A, U, mask, prefix, True)
    addresses = [k for k in range(A, U+1) if mask[k-A]]
    certificate = {'M': M, 'ell': ell, 'q': q, 'A_inclusive': A, 'U_inclusive': U,
                   'physical_window_prime_count': prefix[U]-prefix[A-1],
                   'lower_mask_cardinality': sum(mask), 'lower_mask_sha256': stable_hash(addresses),
                   'computed_reflected_clock_prime_intersection': complete,
                   'bounds': results, 'example_exact_dual': best,
                   'scope': 'Finite integer clock expansion and rational dual; no all-row occupancy or Lean certificate.'}
    if archive is not None:
        row = next(r for r in json.loads(Path(archive).read_text())['rows']
                   if (r['M'], r['upper_owner_ell']) == (M, ell))
        assert row['support_sha256'] == stable_hash(addresses)
        assert row['selected_sha256'] == stable_hash([k for k in addresses if k in primes])
        assert row['native_row_bound_metrics']['shared_prime_window_pi_count'] == prefix[U]-prefix[A-1]
        certificate['posthoc_archive_check'] = 'Both lower-support and selected-address digests agree.'
    return certificate


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--midpoint', type=int, default=2097153)
    parser.add_argument('--owner', type=int, default=1451)
    parser.add_argument('--archive', type=Path)
    args = parser.parse_args()
    print(json.dumps(compute(args.midpoint, args.owner, args.archive), indent=2))
