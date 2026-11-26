"""Replay the eight-slot Goldbach regression on the physical mod-30 tracks."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd, isqrt
from audit_goldbach_primorial_continuation import species, trial_factors

FIRST = 223_092_872
LAST = 223_112_870
WHEEL = 30
SLOTS = 8
PHASES = tuple(r for r in range(WHEEL) if gcd(r, WHEEL) == 1)


def prime_interval(low, high):
    sieve = bytearray([1]) * (isqrt(high) + 1)
    sieve[:2] = b"\0\0"
    flags = bytearray([1]) * (high - low + 1)
    for p in range(2, len(sieve)):
        if not sieve[p]:
            continue
        start = p * p
        if start < len(sieve):
            sieve[start::p] = bytes((len(sieve) - 1 - start) // p + 1)
        start = max(start, ((low + p - 1) // p) * p)
        if start <= high:
            flags[start - low::p] = bytes((high - start) // p + 1)
    for n in (0, 1):
        if low <= n <= high:
            flags[n - low] = 0
    def is_prime(n):
        if n < low or n > high:
            raise IndexError(n)
        return bool(flags[n - low])

    return is_prime


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def moments(mask):
    indices = [i for i in range(SLOTS) if mask & (1 << i)]
    return len(indices), sum(indices), sum(i*i for i in indices)


def track_mask(base, test):
    return sum(1 << j for j in range(SLOTS) if test(base + WHEEL*j))


def pure_products(primes, limit, depth):
    """Enumerate products of exactly depth distinct eligible primes up to limit."""
    def extend(first, prefix, remaining):
        if remaining == 0:
            yield prefix
            return
        for i in range(first, len(primes)):
            q = primes[i]
            if q**remaining > limit // prefix:
                break
            yield from extend(i + 1, prefix*q, remaining - 1)

    yield from extend(0, 1, depth)


def mirrored_species_checks():
    """Replay pages 12 and 15 with the two different prime-conditioned carriers."""
    is_prime = prime_interval(0, 30_030)
    for even, expected in ((4, []), (6, [3]), (28, [5, 11])):
        addresses = [p for p in range(3, even//2 + 1, 2) if is_prime(p)]
        winner_degrees = [p for p in addresses if species(trial_factors(even-p))[0] == "P_A"]
        assert winner_degrees == expected
        assert winner_degrees == [p for p in addresses if is_prime(even-p)]
        print("mirrored odd winner degrees", even, winner_degrees)

    even = 30_030
    midpoint = even // 2
    lower_prime_ledger, upper_prime_ledger = Counter(), Counter()
    rough_triples, aligned_triples = [], []
    for lower in range(3, midpoint + 1, 2):
        upper = even - lower
        if is_prime(lower):
            lower_prime_ledger[species(trial_factors(upper))[0]] += 1
        if lower == midpoint:
            continue
        factors = trial_factors(lower)
        if is_prime(upper):
            assert gcd(lower, even) == 1
            upper_prime_ledger[species(factors)[0]] += 1
        if gcd(lower, even) == 1 and len(factors) == 3 and set(factors.values()) == {1}:
            rough_triples.append(lower)
            if is_prime(upper):
                aligned_triples.append(lower)

    eligible = [p for p in range(3, midpoint, 2) if is_prime(p) and even % p]
    assert sorted(pure_products(eligible, midpoint-1, 3)) == rough_triples
    assert (len(rough_triples), len(aligned_triples)) == (11, 5)
    assert lower_prime_ledger == {"P_A": 905, "P_B": 810, "SQ_A": 9, "C_A": 2, "P_SQ": 28}
    assert upper_prime_ledger == {"P_A": 905, "P_B": 563, "SQ_A": 13, "C_A": 2, "P_SQ": 9}
    print("mirrored lower-prime ledger", even, dict(sorted(lower_prime_ledger.items())))
    print("mirrored upper-prime ledger", even, dict(sorted(upper_prime_ledger.items())))
    print("rough pure P-3", rough_triples, "aligned", aligned_triples)


def main():
    mirrored_species_checks()
    profiles = defaultdict(list)
    for mask in range(1 << SLOTS):
        profiles[moments(mask)].append(mask)

    @cache
    def floor(a, b):
        return min((x & y).bit_count() for x, y in product(profiles[a], profiles[b]))

    def rigid(mask):
        k = mask.bit_count()
        return k <= 2 or SLOTS-k <= 2

    combinations = 0
    for a, b in product(range(1 << SLOTS), repeat=2):
        if rigid(a) and rigid(b):
            assert floor(moments(a), moments(b)) == (a & b).bit_count()
            combinations += 1
    assert trial_prime(613) and trial_prime(223_092_257)
    assert trial_prime(79) and 79 - 2 == 7*11 and gcd(77, 30) == 1
    assert not trial_prime(45) and 45 % 3 == 45 % 5 == 0
    assert gcd(38-17,38+17) == 1 and not trial_prime(21) and not trial_prime(55)

    anchor_low = WHEEL * (FIRST // (4*WHEEL))
    anchor_high = WHEEL * (LAST // (4*WHEEL)) + 2*SLOTS*WHEEL - 1
    anchor_prime = prime_interval(anchor_low, anchor_high)
    inside_prime = prime_interval(FIRST-anchor_high, LAST-anchor_low)
    outside_prime = prime_interval(FIRST+anchor_low, LAST+anchor_high)
    for lo, hi, check in ((anchor_low, anchor_high, anchor_prime),
                          (FIRST-anchor_high, LAST-anchor_low, inside_prime),
                          (FIRST+anchor_low, LAST+anchor_high, outside_prime)):
        for n in [lo, hi, *range(lo, hi+1, 137)]:
            assert check(n) == trial_prime(n)

    results = defaultdict(Counter)
    examples = {}
    for even in range(FIRST, LAST+1, 2):
        start = WHEEL*(even // (4*WHEEL))
        hits = Counter()
        for phase in PHASES:
            base = start+phase
            assert 2 <= base and 2*(base+WHEEL*(SLOTS-1)) <= even
            a = track_mask(base, anchor_prime)
            b = track_mask(base, lambda x: inside_prime(even-x))
            c = track_mask(base, lambda x: outside_prime(even+x))
            positive = a & b
            signed = a & (b | c)
            if positive:
                hits['positive'] += 1
                if a.bit_count() <= 2 and b.bit_count() <= 2:
                    hits['sparse'] += 1
                if rigid(a) and rigid(b):
                    hits['sparse_or_dense'] += 1
            if floor(moments(a), moments(b)):
                hits['positive_profile'] += 1
            if signed:
                hits['signed'] += 1
                if floor(moments(a), moments(b | c)):
                    hits['signed_profile'] += 1
        if hits['signed'] and not hits['positive']:
            examples.setdefault('exterior_rescue', even)
        if hits['sparse_or_dense'] and not hits['sparse']:
            examples.setdefault('dense_extension', even)
        if not hits['signed']:
            examples.setdefault('both_miss', even)
            for phase in PHASES:
                base = start + SLOTS*WHEEL + phase
                assert 2*(base+WHEEL*(SLOTS-1)) <= even
                a = track_mask(base, anchor_prime)
                b = track_mask(base, lambda x: inside_prime(even-x))
                c = track_mask(base, lambda x: outside_prime(even+x))
                if a & (b | c):
                    hits['rescued_next'] = 1
                    break
            if not hits['rescued_next']:
                examples.setdefault('two_banks_miss', even)
        row = results[even % 12]
        row['E'] += 1
        row.update({k: 1 for k, count in hits.items() if count})
    cols = ['E','sparse','sparse_or_dense','positive_profile','positive','signed_profile','signed','rescued_next']
    print("rigid mask pairs", combinations)
    print("rail", *cols)
    for rail, row in sorted(results.items()):
        print(rail, *[row[k] for k in cols])
    total = sum(results.values(), Counter())
    print("all", *[total[k] for k in cols])
    print("first examples", dict(sorted(examples.items())))
    for key in ('both_miss', 'exterior_rescue'):
        even = examples[key]
        base = WHEEL*(even // (4*WHEEL))
        for slab in (base, base+WHEEL*SLOTS):
            inside, outside = [], []
            for j in range(SLOTS):
                for phase in PHASES:
                    a = slab+phase+WHEEL*j
                    if trial_prime(a):
                        if trial_prime(even-a):
                            inside.append((a, even-a))
                        if trial_prime(even+a):
                            outside.append((a, even+a))
            print(key, even, slab, "inside", len(inside), inside[:1],
                  "outside", len(outside), outside[:1])


if __name__ == "__main__":
    main()
