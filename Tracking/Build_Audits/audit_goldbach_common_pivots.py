"""Compare jointly placed FTDM obstructions on two semiprime-witnessed evens."""

import argparse
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, gcd, isqrt
from pathlib import Path

from audit_goldbach_historical_placements import factors
from audit_goldbach_witness_return import Arithmetic, FIXTURES, cube_cutoff, fitting_wave, input_rows, save


def square_values(low, high, primes):
    return {p*p for p in primes[bisect_left(primes, isqrt(low-1)+1):bisect_right(primes, isqrt(high))]
            if p != 2}


def signed_checks(ar):
    primes = [p for p in ar.primes if p <= 997]
    for p in primes:
        if gcd(p, 6) == 1:
            assert -p*p % 24 == 23
        if gcd(p, 30) == 1:
            assert -p*p % 120 in (71, 119)
        for e in range(0, 120, 2):
            assert (e-p*p) % 30 == (e % 30 + (-p*p) % 30) % 30
    inert_cases = 0
    for p, r in combinations_with_replacement(primes, 2):
        for q in set(factors(p*p+r*r, ar.primes)):
            if q % 4 == 3:
                assert p == r == q
                inert_cases += 1
    return len(primes)*(len(primes)+1)//2, inert_cases


def reciprocal_checks(ar):
    counts = Counter()
    for p in ar.primes[:bisect_right(ar.primes, 31)]:
        for k in range(1, 6):
            power = p**k
            for high in (power-1, power, power+1):
                root = bisect_right(range(1, high+1), high, key=lambda z: z**k)
                assert (p <= root) == (power <= high)
                assert (p <= root) == (power < high+1)
                counts["root_brackets"] += 1
            for wave in (30, 210):
                common = gcd(wave, power)
                period = power//common
                inverse = pow(wave//common, -1, period) if period > 1 else 0
                for cofactor in (1, 3, 5, 7):
                    center = cofactor*power
                    for n in (center-1, center, center+1):
                        t, r = divmod(n, wave)
                        phase = (-(r//common)*inverse) % period
                        hit = r % common == 0 and t % period == phase
                        assert hit == (n % power == 0)
                        counts["physical_addresses"] += 1
                        if hit:
                            a = min(factors(n, ar.primes))
                            assert power <= n and (n < a*power) == (n == power)
                            counts["pure_hits" if n == power else "mixed_hits"] += 1
    return dict(counts)


def shell_checks(ar, limit):
    counts = Counter()
    ceiling = (limit+1)**2-1
    least = array("H", [0])*(ceiling+1)
    for p in ar.primes[:bisect_right(ar.primes, isqrt(ceiling))]:
        for n in range(p*p, ceiling+1, p):
            if not least[n]:
                least[n] = p
    for s in range(1, limit+1):
        low, high = s*s+1, (s+1)**2-1
        z = max(2, cube_cutoff(high)-1)
        # Native wheel 2 and every head source through z, generated from their multiples.
        rough = set(range(low | 1, high+1, 2))
        for p in ar.primes[1:bisect_right(ar.primes, z)]:
            rough.difference_update(range(((low+p-1)//p)*p, high+1, p))
        all_rows = set()
        for q in ar.primes[bisect_right(ar.primes, max(z, 2)):bisect_right(ar.primes, s)]:
            j = s-q
            first, last = j*j//(2*q)+1, (j*j+2*s)//(2*q)
            for m in range(first, last+1):
                r = q+2*j+2*m
                if ar.prime(r):
                    assert low <= q*r <= high and least[q*r] == q
                    assert q+r == 2*(s+m) < q*r and q+r <= high//q+q
                    all_rows.add(q*r)
        expected = {n for n in range(low | 1, high+1, 2) if least[n] > z}
        assert expected == all_rows
        winners = rough-all_rows
        assert winners and winners == {n for n in range(low | 1, high+1, 2) if n > z and not least[n]}
        near = {q for q in ar.primes[1:bisect_right(ar.primes, s)] if (s-q+1)**2 <= 2*q}
        predicted = {q*(2*(s+1)-q) for q in near if ar.prime(2*(s+1)-q)}
        actual = set()
        for q in near:
            for r in range(max(q, (low+q-1)//q), high//q+1):
                if r % 2 and ar.prime(r):
                    actual.add(q*r)
                    assert q+r == 2*(s+1) and q*r+(s-q+1)**2 == (s+1)**2
        assert actual == predicted and not square_values(low, high, ar.primes)
        counts["shells"] += 1
        counts["near_owner_rows"] += len(actual)
        counts["all_rough_products"] += len(expected)
        counts["far_rough_products"] += len(expected-actual)
        counts["shells_with_near_owner"] += int(bool(actual))
        counts["head_survivors"] += len(rough)
        counts["sum_shell_margins"] += len(winners)
        if s >= 33 and ("least_margin_after_32" not in counts or len(winners) < counts["least_margin_after_32"]):
            counts["least_margin_after_32"] = len(winners)
            counts["first_shell_at_least_margin"] = s
    for a, b in zip(ar.primes[1:], ar.primes[2:]):
        if a > 97:
            break
        for n in range(a**3, min(a**4, a*a*b)):
            q = least[n]
            if q >= a:
                assert n == a**3 or least[n//q] == 0
                counts["extra_band_composites"] += 1
                counts["extra_band_cubes"] += int(n == a**3)
        assert least[a*a*b] == a and least[a*b] == a and b != a
    # Same native shell and owner, different physical reflection of the primes.
    rough = {n for n in range(50, 64) if n%2 and n%3}
    assert rough == {53, 55, 59, 61}
    for e, winners in ((84, {53, 61}), (86, set())):
        available = {n for n in rough if ar.prime(e-n)}
        closed = {n for n in available if any(n % p == 0 for p in (5, 7))}
        assert available-closed == winners
        assert winners == {n for n in available if ar.prime(n)}
    rough = {n for n in range(122, 144) if n%2 and n%3}
    extended = {5**3} | {q*r for q in (5, 7, 11) for r in range(q, 144//q+1)
                         if q*r in rough and ar.prime(r)}
    assert extended == {125, 133, 143} and rough-extended == {127, 131, 137, 139}
    assert {n for n in rough-extended if ar.prime(160-n)} == {131, 137}
    for wave in (6, 30, 210, 2310):
        incoming = next(p for p in ar.primes if wave % p)
        for q in ar.primes[1:bisect_right(ar.primes, incoming)]:
            d = 2*q
            for j in range(d):
                s = q+j
                low, high = j*j, j*j+2*s
                delta = wave*(2*j+wave)
                after = ((j+wave)**2, (j+wave)**2+2*(s+wave))
                for old, change, new in zip((low, high), (delta, delta+2*wave), after):
                    assert new//d == old//d + change//d + int(old%d + change%d >= d)
                if wave % d == 0:
                    growth = (after[1]//d-after[0]//d) - (high//d-low//d)
                    assert growth == wave//q
                    counts["locked_source_copies"] += 1
                else:
                    counts["incoming_source_copies"] += 1
    return dict(counts)


def examine(e, ar):
    count = Counter(targets=1)
    examples = {}
    witnesses = {}
    for outside, u, v, _, _ in input_rows(e, ar):
        witnesses.setdefault(u+v, (u, v, outside))
    centers = list(witnesses)[:16]
    count["centers"] = len(centers)
    if len(centers) < 2:
        return count, examples
    width = fitting_wave(min(210, isqrt(e)), ar.primes)
    z = cube_cutoff(e-2)
    gap_cutoff = max(1, (z-1)//2)

    @cache
    def catalog(low, high):
        late = ar.catalog(z, low, high)
        early = {n for n in range(low | 1, high+1, 2) if not ar.head_clear(n, z)}
        sq = square_values(low, high, ar.primes)
        return early | late, late, sq

    @cache
    def close_products(low, high):
        placed = set()
        for d in range(gap_cutoff):
            for c in range(isqrt(low+d*d-1)+1, isqrt(high+d*d)+1):
                if ar.prime(c-d) and ar.prime(c+d):
                    placed.add(c*c-d*d)
        independent = set()
        for n in range(low | 1, high+1, 2):
            row = ar.semiprime(n)
            if row and (row[1]-row[0])//2 < gap_cutoff:
                independent.add(n)
        assert placed == independent
        assert len(placed) <= gap_cutoff*(1+(high-low)//(2*isqrt(low)+1))
        return placed

    @cache
    def donors(f, low, high):
        if high <= ar.limit:
            candidates = ar.primes[bisect_left(ar.primes, low):bisect_right(ar.primes, high)]
        else:
            candidates = (x for x in range(low | 1, high+1, 2) if ar.prime(x))
        return {x for x in candidates if ar.prime(f-x)}

    # Check the binomial double count on the first complete primorial tile.
    old = {f: donors(f, 3, min(width, f-2)) for f in centers}
    degree = Counter(x for f in centers for x in old[f])
    assert sum(len(old[f] & old[g]) for f, g in combinations(centers, 2)) == sum(
        comb(d, 2) for d in degree.values())

    for f, g in combinations(sorted(centers), 2):
        if g-f > isqrt(e):
            continue
        # Prescribed primorial tiles at the beginning and at the middle of the smaller old frame.
        for tile in sorted({0, 1, 2, (f//2-1)//width}):
            low, high = max(3, tile*width+1), min((tile+1)*width, f//2)
            if low > high:
                continue
            X = donors(f, low, high) & donors(g, low, high)
            if not X:
                continue
            count["nonempty_banks"] += 1
            count["shared_addresses"] += len(X)
            count["same_least_factor_banks"] += int(witnesses[f][0] == witnesses[g][0])
            pivot = catalog(e-high, e-low)
            arms = {j: catalog(e-j+low, e-j+high) for j in (f, g)}
            span_squares = square_values(e-g+low, e-f+high, ar.primes)
            assert len(pivot[2]) <= 1 and len(span_squares) <= 1
            square_hits = {x for x in X if e-x in pivot[2] or
                           any(e-j+x in span_squares for j in (f, g))}
            assert len(square_hits) <= 3
            assert {x for x in X if any(isqrt(n)**2 == n and ar.prime(isqrt(n))
                                        for n in (e-x, e-f+x, e-g+x))} == square_hits
            count["square_hits"] += len(square_hits)
            near_pivot = close_products(e-high, e-low)
            near_arms = {j: close_products(e-j+low, e-j+high) for j in (f, g)}
            near_hits = {x for x in X if e-x in near_pivot or any(e-j+x in near_arms[j] for j in (f, g))}
            assert square_hits <= near_hits
            count["close_product_hits"] += len(near_hits)
            same_early = {x for x in X if all(ar.head_clear(n, z) for n in (e-x, e-f+x, e-g+x))}
            oracle = {x for x in X if any(ar.prime(n) for n in (e-x, e-f+x, e-g+x))}
            # Two catalogs from the same bank, with and without early proper P-ven owners.
            # The last two also remove squares and progressively wider factor gaps.
            for mode, bank, index in (("full", X, 0), ("tail", same_early, 1),
                                      ("distinct", same_early-square_hits, 1),
                                      ("separated", same_early-near_hits, 1)):
                if not bank:
                    continue
                q0 = pivot[index]
                qarm = {j: a[index] for j, a in arms.items()}
                if mode == "distinct":
                    q0 = q0-pivot[2]
                    qarm = {j: q-span_squares for j, q in qarm.items()}
                if mode == "separated":
                    q0 = q0-near_pivot
                    qarm = {j: q-near_arms[j] for j, q in qarm.items()}
                caps = [{n for n in q0 if 2*e-j-n in qarm[j]} for j in (f, g)]
                joint = caps[0] & caps[1]
                hit = bank & oracle
                assert {x for x in bank if e-x in joint} == bank-hit
                assert len(bank)-len(joint) <= len(hit)
                strict = len(bank) > len(joint)
                gain = strict and min(map(len, caps)) >= len(bank)
                count[mode+"_banks"] += 1
                count[mode+"_certificates"] += int(strict)
                count[mode+"_joint_only"] += int(gain)
                if gain or (mode not in examples and strict):
                    row = dict(E=e, rail=e%12, mode=mode, joint_only=int(gain), z=z,
                               wavelength=width, tile=tile, low=low, high=high, F=f, G=g,
                               uF=witnesses[f][0], vF=witnesses[f][1], pF=witnesses[f][2],
                               uG=witnesses[g][0], vG=witnesses[g][1], pG=witnesses[g][2],
                               pivots=len(bank), pivot_catalog=len(q0), capF=len(caps[0]),
                               capG=len(caps[1]), joint=len(joint), winning_pivots=len(hit),
                               first_pivot=min(hit), square_hits=len(square_hits),
                               half_gap_cutoff=gap_cutoff, close_product_hits=len(near_hits))
                    if mode not in examples or gain > examples[mode]["joint_only"]:
                        examples[mode] = row
    catalog.cache_clear()
    close_products.cache_clear()
    donors.cache_clear()
    for mode in ("full", "tail", "distinct", "separated"):
        count[mode+"_targets"] = int(count[mode+"_certificates"] > 0)
        count[mode+"_joint_only_targets"] = int(count[mode+"_joint_only"] > 0)
    return count, examples


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--limit", type=int, default=6000)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    limit = max(args.limit, max(FIXTURES))
    # The final tile can begin far above the stored prime list on the large fixtures.
    # Generate its narrow prime slice on demand via the independent trial-division reader.
    ar = Arithmetic(limit, max(2500, args.limit))
    counts = {rail: Counter() for rail in range(0, 12, 2)}
    samples = []
    seen = set()
    for e in sorted(set(range(4, args.limit+1, 2)) | set(FIXTURES)):
        rows, ex = examine(e, ar)
        if e <= args.limit:
            counts[e%12].update(rows)
        for mode, row in ex.items():
            key = (e%12, mode)
            if e in FIXTURES or (row["joint_only"] and key not in seen):
                samples.append(row)
                if row["joint_only"]:
                    seen.add(key)
    keys = sorted(set().union(*counts.values()))
    totals = [dict(rail=rail, **{k: c[k] for k in keys}) for rail, c in counts.items()]
    save(args.out / "Goldbach_Common_Pivot_Rails_2026-11-21.csv", totals)
    save(args.out / "Goldbach_Common_Pivot_Examples_2026-11-21.csv", samples)
    print("Exhaustive range totals", dict(sum(counts.values(), Counter())))
    print("Gaussian square-pair checks and inert-divisor cases", signed_checks(ar))
    print("Reciprocal brackets and physical depth pulses", reciprocal_checks(ar))
    print("Stage 11 shell, owner and extra-band checks", shell_checks(ar, 2048))
    print("Saved examples", len(samples))


if __name__ == "__main__":
    main()
