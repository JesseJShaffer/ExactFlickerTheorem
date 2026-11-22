"""Replay the old donor distances, incoming source phases and even remainders."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import gcd, prod

from audit_goldbach_signed_track_regression import prime_interval, trial_prime


WAVE = 223_092_870
DISTANCES = (43, 101, 97, 197, 293, 61, 389, 199, 239, 127, 401, 181, 269, 113, 439, 509)
PHASES = range(0, 421, 2)


def small_prime(n, source):
    clocks = [p for p in range(2, source) if trial_prime(p)]
    return 2 <= n < source**2 and (n in clocks or gcd(n, prod(clocks)) == 1)


def phase_bank():
    assert WAVE == prod(p for p in range(2, 24) if trial_prime(p))
    assert all(trial_prime(WAVE - d) for d in DISTANCES)
    for q in (3, 5, 7, 11, 23, 29, 31, 37, 41):
        for n in range(2, q**2):
            assert small_prime(n, q) == trial_prime(n)
        assert not trial_prime(q*q) and not small_prime(q*q, q)
    clears = {c: [d for d in DISTANCES if small_prime(c+d, 29)] for c in PHASES}
    assert all(len({d % 29 for d in ds}) >= 2 for ds in clears.values())
    for c, ds in clears.items():
        for d in ds:
            assert c+d < WAVE-d and (c+d)+(WAVE-d) == WAVE+c
            assert trial_prime(c+d)
        for j in range(29):
            assert any((WAVE*j-d) % 29 for d in ds)
    shallow_donors = [d for d in range(1, 421, 2) if trial_prime(WAVE-d)]
    missing_shallow = [c for c in PHASES
                       if len({d % 29 for d in shallow_donors if small_prime(c+d, 29)}) < 2]
    assert missing_shallow == [244, 314]
    counts = Counter(d for ds in clears.values() for d in ds)
    print("base offsets, min/max bank pairs, 29-phase checks", len(clears),
          min(map(len, clears.values())), max(map(len, clears.values())), len(clears)*29)
    print("single donor 43 / 61 simultaneous offsets", counts[43], counts[61])
    print("one-residue offsets at depth 420 and their repaired banks", {c: clears[c] for c in missing_shallow})
    multiplier = prod(DISTANCES)*19
    assert multiplier % 29 == 1
    for j in range(29):
        k = multiplier*(j+29)
        assert k % 29 == j
        for d in DISTANCES:
            assert (WAVE*k-d) % d == 0 and 1 < d < WAVE*k-d


def physical_copies():
    # The same sieve at each boundary supplies all earlier candidate donors.
    # A separate exact small-prime list decodes the lower window.
    cutoffs = (29, 31, 37, 41)
    lower = prime_interval(0, max(cutoffs)**2)
    heads = {q: prod(p for p in range(2, q) if trial_prime(p)) for q in cutoffs}
    frozen_hits = Counter()
    refill_hits = Counter()
    full = Counter()
    misses = {}
    promoted = Counter()
    for k in range(1, 30):
        b = k*WAVE
        upper = prime_interval(b-max(cutoffs)**2, b)
        for d in DISTANCES:
            assert upper(b-d) == trial_prime(b-d)
            assert ((b-d) % 29 == 0) == (k % 29 == (d*pow(WAVE, -1, 29)) % 29)
        live = [d for d in range(1, max(cutoffs)**2, 2) if upper(b-d)]
        count = Counter()
        for c in PHASES:
            frozen_hits[k] += any(upper(b-d) and c+d < 29**2 and lower(c+d) for d in DISTANCES)
            already = any(c+d < 29**2 and lower(c+d) for d in live)
            for q, r in zip(cutoffs, cutoffs[1:]):
                rows = [d for d in live if q*q <= c+d < r*r and gcd(c+d, heads[q]) == 1]
                for d in rows:
                    n = c+d
                    assert lower(n) == (n % q != 0)
                    if not lower(n):
                        assert q <= n//q and trial_prime(n//q)
                gains = any(lower(c+d) for d in rows)
                split = len({d % q for d in rows}) >= 2
                assert not split or gains
                if not already and gains:
                    promoted[q, "new"] += 1
                    promoted[q, "two residues"] += split
                already |= gains
            for q in cutoffs:
                hit = any(lower(c+d) for d in live if c+d < q*q)
                count[q] += hit
                if not hit:
                    misses.setdefault(q, (k, c, b+c))
        for q in cutoffs:
            refill_hits[q] += count[q]
            full[q] += count[q] == len(PHASES)
    print("physical k=1..29, 6119 offsets, frozen wins and complete blocks",
          sum(frozen_hits.values()), sum(n == len(PHASES) for n in frozen_hits.values()))
    for q in cutoffs:
        print("refilled bank, source, wins, complete blocks, first miss", q,
              refill_hits[q], full[q], misses.get(q))
    print("new promoted wins and two-residue certificates", sorted(promoted.items()))


def exact_remainders():
    top = 1200
    primes = [p for p in range(2, top+1) if trial_prime(p)]
    sums = {p+q for p in primes for q in primes if (p+q) % 2 == 0 and p+q <= top}
    def predecessor(n):
        return primes[bisect_right(primes, n)-1]

    for even in range(6, top+1, 2):
        anchor = predecessor(even-3)
        c = even-anchor
        tails = [even-u-predecessor(even-u) for u in primes if 3 <= u <= anchor]
        true_slack = even-max(n for n in sums if n <= even)
        previous = max(n for n in range(anchor+3, even+1, 2) if n in sums)
        assert true_slack == min(tails) == even-previous
        assert true_slack <= c-predecessor(c) and 2*(c-predecessor(c)) < c
    assert max(n-predecessor(n) for n in range(3, 536, 2)) == 12
    assert 537-predecessor(537) == 14
    print("small evens, exhaustive minimum; sharp anchor tails through 535 / at 537",
          len(range(6, top+1, 2)), 12, 14)
    anchor, lower = 436_273_009, 113
    even = anchor+125
    slack = even-anchor-lower
    assert predecessor(125) == lower and trial_prime(anchor)
    assert trial_prime(anchor-48) and trial_prime(173) and anchor-48+173 == even
    print("fixed donor integer slack, primorial and target fractions, alternative zero pair",
          slack, Fraction(slack, WAVE), Fraction(slack, even), (anchor-48, 173))


def moving_anchor(first, last):
    depth = 4096
    upper = prime_interval(first-depth-1024, last+1024)
    earlier = [p for p in range(first-depth-1024, last+1025) if upper(p)]
    lower = prime_interval(0, depth+1024)
    by_rail = Counter()
    first_donor = Counter()
    deepest = None
    for even in range(first, last+1, 2):
        i = bisect_right(earlier, even-3)-1
        p, q = earlier[i:i+2]
        c = even-p
        assert 3 <= c <= q+1-p and c % 2 == 1
        # Start at the anchor and move through the preceding prime addresses.
        for j in range(i, -1, -1):
            u = earlier[j]
            d = p-u
            if d > depth:
                raise AssertionError(("exhausted", even))
            if lower(c+d):
                break
        else:
            raise AssertionError(("donor outside segment", even))
        by_rail[even % 12] += 1
        first_donor[d == 0] += 1
        if deepest is None or d > deepest[0]:
            deepest = (d, even, p, u, c+d)
    d, even, p, u, companion = deepest
    assert d == p-u and u+companion == even and trial_prime(u) and trial_prime(companion)
    print("moving anchor", first, last, "rails", sorted(by_rail.items()),
          "anchor / earlier wins", first_donor[True], first_donor[False], "deepest", deepest)


if __name__ == "__main__":
    phase_bank()
    physical_copies()
    exact_remainders()
    moving_anchor(WAVE+2, WAVE+40000)
    moving_anchor(436_273_012, 436_273_292)
