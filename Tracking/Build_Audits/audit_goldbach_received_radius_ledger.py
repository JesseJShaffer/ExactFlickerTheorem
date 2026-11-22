"""Compare the same received target on three physical carriers and replay the RSC census."""

import csv
from collections import Counter, defaultdict
from math import gcd, prod
from pathlib import Path

from audit_goldbach_peano_owner_band import ARCHIVE
from audit_goldbach_primorial_continuation import species, trial_factors
from audit_goldbach_signed_track_regression import prime_interval


def census():
    path = Path(__file__).resolve().parents[1] / "Goldbach_GSR_Species_Census_2026-11-21.csv"
    keys, channels, rails = set(), Counter(), Counter()
    with path.open() as source:
        for row in csv.DictReader(source):
            even, radius, mid = (int(row[k]) for k in ("E", "radius", "M"))
            assert (even, radius) not in keys and even == 2*mid
            keys.add((even, radius))
            assert int(row["E_mod12"]) == even % 12 and int(row["diagonal"]) == (radius == 0)
            rails[even % 12] += 1
            endpoint_wins = []
            for side, n in (("lower", mid-radius), ("upper", mid+radius)):
                factors = trial_factors(n)
                lpf, gpf = min(factors), max(factors)
                linear = prod(p for p, e in factors.items() if e == 1)
                square = prod(p**((e-3)//2 if e % 2 else e//2)
                              for p, e in factors.items() if e >= 2)
                cube = prod(p for p, e in factors.items() if e >= 3 and e % 2)
                assert linear*square**2*cube**3 == n == int(row[side])
                exact, pseudo = species(factors)
                is_prime = factors == {n: 1}
                family = ("P_Lower" if n < 6 else f"P_R{n % 12}") if is_prime else ""
                measured = dict(lpf=lpf, gpf=gpf, lpf_cofactor=n//lpf, gpf_cofactor=n//gpf,
                                big_omega=sum(factors.values()), small_omega=len(factors),
                                R=linear, S=square, C=cube, exact_species=exact,
                                pseudo_species=pseudo, prime_subfamily=family)
                for name, value in measured.items():
                    assert row[f"{side}_{name}"] == str(value), (even, radius, side, name)
                endpoint_wins.append(is_prime)
                channels[exact] += 1
            assert int(row["winner"]) == all(endpoint_wins)
    assert len(keys) == 1536
    print("census keys / endpoint records", len(keys), sum(channels.values()),
          "target rails", sorted(rails), "species", sorted(channels.items()))


def compare_carriers():
    mid = 18_754
    even = 2*mid
    prime = prime_interval(0, even)
    rises = {r for r in range(mid-1) if prime(mid-r) and prime(mid+r)}
    lower_wins = {a for a in range(2, mid+1) if prime(a) and prime(even-a)}
    assert {mid-r for r in rises} == lower_wins and len(rises) == 274
    horizon = {r for r in rises if r < 567}
    assert horizon == {297, 315, 327, 387, 453, 465, 555}
    print("horizon radii", sorted(horizon), "full unordered carrier winners", len(rises))
    for r in (15, 289, 297):
        print("two-arm factorizations", r, trial_factors(mid-r), trial_factors(mid+r))

    lower_prime = {r for r in range(567) if prime(mid-r)}
    hits, least = defaultdict(set), defaultdict(set)
    for r in lower_prime:
        proper = [p for p in trial_factors(mid+r) if p*p <= mid+r]
        for p in proper:
            hits[p].add(r)
        if proper:
            least[min(proper)].add(r)
    blocked = set.union(set(), *hits.values())
    assert lower_prime-horizon == blocked == set.union(set(), *least.values())
    assert sum(map(len, least.values())) == len(blocked)
    print("horizon lower-prime supply / distinct losses / raw proper strikes",
          len(lower_prime), len(blocked), sum(map(len, hits.values())))

    def bank(m):
        return {p for p in range(m-(m-1)//3, m) if p % 2 and prime(p)}

    old, new = bank(mid-1), bank(mid)
    prev = {p for p in old if prime(even-2-p)}
    curr = {p for p in new if prime(even-p)}
    keep, rel, blk = prev & curr, (curr-prev) & old, (prev-curr) & new
    enters, exits = curr-old, prev-new
    assert curr == keep | rel | enters and prev == keep | blk | exits
    assert (len(prev), len(keep), len(rel), len(blk), len(enters), len(exits), len(curr)) == (219, 25, 56, 194, 0, 0, 81)
    assert {mid-p for p in curr} == {r for r in rises if mid-r in new}
    wheel = prod(p for p in range(2, 20) if prime(p))
    old_rough = sum(gcd(even-2-p, wheel) == 1 for p in rel)
    new_rough = sum(gcd(even-p, wheel) == 1 for p in rel)
    with (ARCHIVE / "caterpillar_peano_turnover_summary.csv").open() as source:
        record = next(row for row in csv.DictReader(source) if int(row["N_dest"]) == mid)
    assert int(record["Rel_FromRough"]) == old_rough == 13
    assert new_rough == 56 and int(record["Win_N"]) == len(curr)
    print("previous / retained / released / newly blocked / entering / exiting / current",
          len(prev), len(keep), len(rel), len(blk), len(enters), len(exits), len(curr))
    print("released with a rough old upper / rough new upper", old_rough, new_rough)


def compare_wave_phases():
    stages = ((6, 5), (30, 7), (210, 11), (2_310, 13), (30_030, 17))
    expected_count_certificates = {6: 4, 30: 6, 210: 10, 2_310: 6, 30_030: 1}
    prime = prime_interval(0, max(width*following for width, following in stages))
    for mid, left, right in ((156, {5}, {1}), (54, {1}, {5})):
        assert {r for r in range(6) if prime(mid-r)} == left
        assert {r for r in range(6) if prime(mid+r)} == right
        r, = left
        s, = right
        assert 2*mid - ((mid-r)+(mid+s)) == r-s
        print("fixed width 6, midpoint, radii, signed slack", mid, r, s, r-s)
    assert prime(149) and prime(163) and 149+163 == 312

    for width, following in stages:
        with_pair = with_count_certificate = 0
        first_shortfall = None
        for k in range(1, following):
            mid = k*width
            # At these midpoints both endpoints clear the old sources exactly
            # when the radius is a unit of the local primorial.
            carrier = {r for r in range(min(width, mid-1)) if gcd(r, width) == 1}
            left = {r for r in carrier if prime(mid-r)}
            right = {r for r in carrier if prime(mid+r)}
            winners = left & right
            assert winners == {r for r in carrier if prime(mid-r) and prime(mid+r)}
            assert len(left) + len(right) == len(left | right) + len(winners)
            with_pair += bool(winners)
            if len(left) + len(right) > len(carrier):
                with_count_certificate += 1
                assert winners
            elif first_shortfall is None:
                first_shortfall = k, len(carrier), len(left), len(right), len(winners)
        assert with_pair == following-1 and with_count_certificate == expected_count_certificates[width]
        if width == 2_310:
            assert first_shortfall == (7, 480, 242, 237, 117)
        print("native width, aligned centers, paired, forced by counts, first shortfall (k,D,L,U,G)",
              width, following-1, with_pair, with_count_certificate, first_shortfall)


if __name__ == "__main__":
    compare_carriers()
    census()
    compare_wave_phases()
