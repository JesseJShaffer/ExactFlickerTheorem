"""Replay the clipped cofactor floor on the Step 4B midpoints and two larger residuals."""

from bisect import bisect_left, bisect_right
import csv
from math import gcd, isqrt, prod
from pathlib import Path


def primes_through(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for d in range(2, isqrt(limit) + 1):
        if flags[d]:
            flags[d*d::d] = bytes((limit - d*d) // d + 1)
    return [n for n, prime in enumerate(flags) if prime]


def cofactor_floor(target, cutoff, primes):
    midpoint = target // 2
    z = bisect_left(range(target + 1), target, key=lambda k: k**3)
    lower = z + 1
    assert cutoff >= 3
    small_primes = set(primes[:bisect_right(primes, cutoff)])
    small_wheel = prod(small_primes)
    cube_wheel = prod(primes[:bisect_right(primes, z)])

    # On prime lower sources > z, this covers both allowed classes for Threevens.
    # For the remaining families it selects the rail on which both ends clear 3.
    def on_rail(p):
        return p % 6 in (1, 5) and (target-p) % 3 != 0

    supply = sum(on_rail(p) and gcd(target-p, cube_wheel) == 1
                 for p in primes[bisect_left(primes, lower):bisect_right(primes, midpoint)])
    cap = 0
    for d in primes[bisect_right(primes, z):bisect_right(primes, isqrt(target))]:
        first = max(d, (target-midpoint+d-1) // d)
        last = (target-lower) // d
        for k in primes[bisect_left(primes, first):bisect_right(primes, last)]:
            p = target - d*k
            # A small prime can fire its own channel and still be a valid source.
            if on_rail(p) and (p in small_primes or gcd(p, small_wheel) == 1):
                cap += 1
    return supply, cap


def main():
    root = Path(__file__).resolve().parents[2]
    sample = root / "research/eft_stage08_all_species_closure/space2_midpoints_summary.csv"
    with sample.open() as rows:
        targets = sorted(int(row["E"]) for row in csv.DictReader(rows))
    # Both additional targets have an even midpoint and E-3 divisible by five.
    cases = [(target, (5, 13)) for target in targets]
    cases.extend((target, (13, 19)) for target in (4_181_168, 8_388_608))
    primes = primes_through(max(target for target, _ in cases) // 2)
    print("target,small_cutoff,screened_sources,cofactor_cap,signed_margin")
    for target, cutoffs in cases:
        for cutoff in cutoffs:
            supply, cap = cofactor_floor(target, cutoff, primes)
            print(f"{target},{cutoff},{supply},{cap},{supply-cap}")


if __name__ == "__main__":
    main()
