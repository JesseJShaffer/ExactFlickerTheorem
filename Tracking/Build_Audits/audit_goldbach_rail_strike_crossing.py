"""Check physical overlap credit and the two residue-class certificates."""

from bisect import bisect_right
from collections import Counter
from math import isqrt, lcm

from audit_goldbach_historical_placements import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_signed_track_regression import prime_interval


WAVE = 30
BLOCK = 8 * WAVE
BLOCKS = 31
FIRST = 223_092_872
REFERENCE = {223_092_946, 223_093_252}


def small_profiles():
    limit = 2400
    prime = prime_interval(2, limit)
    factors = {n: trial_factors(n) for n in range(2, limit + 1)}
    proper = {n: {p for p in fs if p*p <= n} for n, fs in factors.items()}
    assert factors[25] == {5: 2} and factors[35] == {5: 1, 7: 1}
    assert (species(factors[25])[0], species(factors[35])[0]) == ("SQ_A", "P_B")
    assert proper[25] == proper[35] == {5}
    # Consecutive copies of the same phase, inside the aligned quarter on E10.
    assert 47+WAVE == 77 < cut(370)
    assert factors[323] == {17: 1, 19: 1} and factors[77] == {7: 1, 11: 1}
    assert [len(proper[a]) - len(proper[370-a]) for a in (47, 77)] == [-1, 1]
    totals = Counter()
    for even in range(4, limit + 1, 2):
        columns = Counter()
        credit = winners = 0
        for a in range(2, even//2 + 1):
            left, right = proper[a], proper[even-a]
            columns.update(("lower", p) for p in left)
            columns.update(("upper", p) for p in right)
            m = len(left) + len(right)
            row_credit = max(0, m-1)
            common = left & right
            assert common == {p for p in factors[even] if a % p == 0 and p*p <= a}
            assert row_credit == len(common) + max(0, len(left | right)-1)
            assert (m == 0) == (prime(a) and prime(even-a))
            credit += row_credit
            winners += prime(a) and prime(even-a)
        rows = even//2 - 1
        assert winners + columns.total() == rows + credit
        totals.update(targets=1, rows=rows, wins=winners, cost=columns.total(), credit=credit)
    requests = [
        ((), ()), (((5, 1), (5, 2)), ((5, 1), (7, 1))),
        (((3, 3),), ((5, 1),)), (((2, 1), (3, 1)), ((2, 2),)),
    ]
    for even in (60, 62, 110, 420):
        for lower, upper in requests:
            dl = lcm(*(p**e for p, e in lower))
            du = lcm(*(p**e for p, e in upper))
            for addresses in (range(2, even//2 + 1), range(19, even//2 + 1, 30), ()):
                hits = [a for a in addresses if all(factors[a].get(p, 0) >= e for p, e in lower)
                        and all(factors[even-a].get(p, 0) >= e for p, e in upper)]
                assert hits == [a for a in addresses if a % dl == (even-a) % du == 0]
    print("full carriers", dict(totals))


def head_owners(low, high, primes, cutoff):
    """First proper source through a cutoff, preserving a prime's own seed."""
    owner = [0] * (high-low + 1)
    for p in primes:
        if p > cutoff:
            break
        start = max(p*p, low + (-low) % p)
        for n in range(start, high + 1, p):
            if not owner[n-low]:
                owner[n-low] = p
    return owner


def cut(even):
    return WAVE * ((even-5) // (4*WAVE))


def run_band(first, last):
    width = BLOCKS * BLOCK
    bmin, bmax = (isqrt(e-5)//2 for e in (first, last))
    assert width <= bmin + 1
    low, high = cut(first)-width, cut(last)-1
    ulo, uhi = first-high, last-low
    primes = primes_through((last-5)//(bmin+1))
    lower_owners = head_owners(low, high, primes, bmax)
    upper_owners = head_owners(ulo, uhi, primes, bmax)
    columns = [[] for _ in range(uhi-ulo + 1)]
    for p in primes:
        if p > bmin:
            for u in range(ulo + (-ulo) % p, uhi + 1, p):
                columns[u-ulo].append(p)
    lower_prime = prime_interval(low, high)
    upper_prime = prime_interval(ulo, uhi)
    near_prime = prime_interval(first-300, last+300)
    anchors = [n for n in range(first-300, last+301) if near_prime(n)]
    offset_prime = prime_interval(2, max(q-p for p, q in zip(anchors, anchors[1:]))+1)
    first_hits = {key: Counter() for key in ("direct", "total_pool", "split_pool")}
    stats = Counter()
    gain_example = None
    for even in range(first, last+1, 2):
        if even % 6 != 4:
            continue
        i = bisect_right(anchors, even-3)-1
        p, q = anchors[i:i+2]
        assert p+3 <= even <= q+1
        if offset_prime(even-p):
            continue
        stats["targets"] += 1
        b = isqrt(even-5)//2
        cap = (even-5)//(b+1)
        pool = set()
        colors = Counter()
        earliest = {}
        admitted = winners = 0
        for block in range(1, BLOCKS+1):
            end = cut(even) - (block-1)*BLOCK
            for a in range(end-1, end-BLOCK-1, -1):
                u = even-a
                left, right = lower_owners[a-low], upper_owners[u-ulo]
                # U uses the full lower head and only half of the upper head.
                if (0 < left <= b) or (0 < right <= b//2):
                    continue
                marks = [d for d in columns[u-ulo] if b < d <= cap]
                assert pool.isdisjoint(marks)
                pool.update(marks)
                colors.update(d % 3 for d in marks)
                if 0 < right <= b:
                    continue
                # The independent prime oracle is used only to check the certificate.
                assert lower_prime(a)
                won = upper_prime(u)
                assert sorted(d % 3 for d in marks) == ([] if won else [1, 2])
                admitted += 1
                winners += won
            old = 2*admitted > len(pool)
            split = admitted > min(colors[1], colors[2])
            assert colors[1] + colors[2] == len(pool)
            assert admitted <= winners + min(colors[1], colors[2])
            assert not old or split
            assert not split or winners
            for label, good in (("direct", bool(winners)), ("total_pool", old), ("split_pool", split)):
                if good:
                    earliest.setdefault(label, block)
            if split and not old:
                stats["split_only_prefixes"] += 1
                if gain_example is None:
                    gain_example = (even, p, q, block, admitted, colors[1], colors[2], winners)
            if even in REFERENCE and block <= 3:
                print("reference prefix E, blocks, V, D1, D2, wins",
                      even, block, admitted, colors[1], colors[2], winners)
            if (even, block) == (223_109_038, 2):
                a = 55_777_061
                assert cut(even)-block*BLOCK <= a < cut(even)
                assert lower_prime(a) and upper_prime(even-a)
                assert pool == {27_427, 27_481} and winners == admitted == 1
        for label, counts in first_hits.items():
            counts[earliest.get(label, 0)] += 1
        stats["earlier_targets"] += earliest.get("split_pool", BLOCKS+1) < earliest.get("total_pool", BLOCKS+1)
        stats.update(checked_head_rows=admitted, checked_winners=winners)
    print("band", first, last, dict(stats))
    for key, counts in first_hits.items():
        print("first successful cumulative block", key, sorted(counts.items()))
    print("first split-only prefix E, P, Q, blocks, V, D1, D2, wins", gain_example)


if __name__ == "__main__":
    small_profiles()
    for start in (FIRST, FIRST+20_000):
        run_band(start, start+19_998)
