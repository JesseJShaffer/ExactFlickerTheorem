"""Recompute the secant decoder census and the two frontier examples by trial division."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from math import isqrt


@lru_cache(maxsize=None)
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def wing_start(midpoint, q):
    difference = midpoint**2 - q**3
    return 0 if difference < 0 else isqrt(difference) + 1


def clears(midpoint, radius, odd_sources):
    return all((midpoint**2 + (p - 1) * radius**2) % p for p in odd_sources)


def census(limit):
    primes = [p for p in range(3, limit + 1, 2) if prime(p)]
    counts = Counter()
    for midpoint in range(3, limit + 1):
        cutoff = (isqrt(8 * midpoint + 1) - 1) // 2
        canonical_q = next(p for p in primes if p > cutoff)
        cube_union, square_union, canonical_hits = set(), set(), set()
        for index, q in enumerate(primes):
            if q > midpoint:
                break
            counts["midpoint_cutoffs"] += 1
            start = wing_start(midpoint, q)
            stop = midpoint - q
            sources = primes[:index]
            cube_rows = cube_hits = 0
            for radius in range(stop + 1):
                lower, upper = midpoint - radius, midpoint + radius
                if lower % 2 == 0:
                    continue
                in_cube = radius >= start
                assert in_cube == (lower * upper < q**3)
                if upper >= q**2:
                    assert not in_cube
                    continue
                clear = clears(midpoint, radius, sources)
                assert clear == (prime(lower) and prime(upper)), (midpoint, radius, q)
                counts["square_rows"] += 1
                counts["square_hits"] += clear
                if clear:
                    square_union.add(radius)
                    if q == canonical_q:
                        canonical_hits.add(radius)
                if in_cube:
                    cube_rows += 1
                    cube_hits += clear
                    if clear:
                        cube_union.add(radius)
            assert bool(cube_rows) == (2 * midpoint < q**2 + q)
            counts["cube_rows"] += cube_rows
            counts["cube_hits"] += cube_hits
            counts["nonempty_wings"] += bool(cube_rows)
            counts["nonempty_wings_without_hit"] += bool(cube_rows) and not cube_hits
            if q == canonical_q:
                counts["canonical_cube_hits"] += cube_hits
                counts["midpoints_with_canonical_cube_hit"] += bool(cube_hits)

        direct = {
            midpoint - lower
            for lower in range(3, midpoint + 1, 2)
            if prime(lower) and prime(2 * midpoint - lower) and 2 * midpoint < lower * (lower + 1)
        }
        assert direct == cube_union == square_union == canonical_hits, midpoint
        counts["canonical_square_hits"] += len(direct)
        counts["midpoints_with_canonical_square_hit"] += bool(direct)
    return counts


def frontier_examples():
    odd_sources = [p for p in range(3, 2048, 2) if prime(p)]
    q = next(p for p in range(2048, 2054) if prime(p))
    assert q == 2053
    for midpoint, expected in ((2097157, {2053}), (2097158, set())):
        assert (isqrt(8 * midpoint + 1) - 1) // 2 == 2047
        hits = set()
        for radius in range(wing_start(midpoint, q), midpoint - q + 1):
            lower, upper = midpoint - radius, midpoint + radius
            if lower % 2:
                clear = clears(midpoint, radius, odd_sources)
                assert clear == (prime(lower) and prime(upper))
                if clear:
                    hits.add(lower)
        assert hits == expected
    lower, upper = 2097158 - 291, 2097158 + 291
    assert q <= lower <= upper < q**2 and prime(lower) and prime(upper)
    assert clears(2097158, 291, odd_sources)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-midpoint", type=int, default=300)
    args = parser.parse_args()
    if args.max_midpoint < 3:
        parser.error("the maximum midpoint must be at least three")
    for name, count in census(args.max_midpoint).items():
        print(f"{name} = {count}")
    frontier_examples()
    print("Both frontier targets matched.")
