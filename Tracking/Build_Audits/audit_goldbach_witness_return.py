"""Compare returned FTDM addresses and paired product budgets on a prescribed target."""

import argparse
import csv
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from math import isqrt
from pathlib import Path

from audit_goldbach_historical_placements import factors, primes_through


RADIUS = 128
FIXTURES = (44, 50, 56, 292, 420, 3_933_720, 9_353_820, 37_787_012,
            *range(223_092_870, 223_092_882, 2), 317_395_192, 361_497_412)


class Arithmetic:
    def __init__(self, largest, small):
        self.limit = max(isqrt(largest) + 1, small)
        self.primes = primes_through(self.limit)
        self.small = set(self.primes)

    @cache
    def prime(self, n):
        if n <= self.limit:
            return n in self.small
        for p in self.primes:
            if p*p > n:
                break
            if n % p == 0:
                return False
        return True

    @cache
    def semiprime(self, n):
        if n < 9 or n % 2 == 0 or self.prime(n):
            return None
        fs = factors(n, self.primes)
        return fs if len(fs) == 2 else None

    def catalog(self, z, low, high):
        products = set()
        for q in self.primes[bisect_left(self.primes, z):bisect_right(self.primes, isqrt(high))]:
            for v in range(max(q, (low+q-1)//q), high//q + 1):
                if self.prime(v):
                    products.add(q*v)
        return products

    def head_clear(self, n, z):
        for q in self.primes:
            if q >= z or q*q > n:
                return True
            if n % q == 0:
                return False
        return True


def fitting_wave(m, primes):
    w = 1
    for q in primes:
        if w*q > m:
            break
        w *= q
    return w


def cube_cutoff(n):
    lo, hi = 1, isqrt(n) + 1
    while lo < hi:
        mid = (lo+hi)//2
        if mid**3 <= n:
            lo = mid+1
        else:
            hi = mid
    return lo


def prime_family(p):
    return "P_Lower" if p in (2, 3, 5) else f"P_R{p % 12}"


def child_cycle(e, w, q, a, b):
    inv = pow(w, -1, q)
    roots = {(a-e)*inv % q, (b-e)*inv % q}
    expected = {k for k in range(q) if 2*k % q not in roots}
    physical = {k for k in range(q) if (e+2*k*w-a) % q and (e+2*k*w-b) % q}
    assert physical == expected
    assert len(physical) == q-(1 if (b-a) % q == 0 else 2)
    return len(physical)


def input_rows(e, ar):
    m = e//2
    w = fitting_wave(m, ar.primes)
    extent = min(RADIUS, w-1, m-3)
    rows = []
    for r in range(extent+1):
        for p in ((m-r, m+r) if r else (m,)):
            if p < 3 or not ar.prime(p):
                continue
            pair = ar.semiprime(e-p)
            if pair is not None:
                u, v = pair
                c, d = (u+v)//2, (v-u)//2
                assert (u, v, e-p) == (c-d, c+d, c*c-d*d)
                assert 3*(u+v) <= e+6 and 2*(u+v) <= e
                assert e-(u+v) == p+(u-1)*(v-1)-1
                if 3 not in (p, u, v):
                    if e % 3 == 1:
                        assert (u+v) % 3 == 0
                    if e % 3 == 2:
                        assert u % 3 == v % 3 and (((u+v) % 3 == 2) == (u % 3 == 1))
                rows.append((p, u, v, c, d))
    if rows:
        low, high = m-extent, m+extent
        coords = {(c, d) for _, _, _, c, d in rows}
        assert len(rows) == len(coords)
        greatest = {v for _, _, v, _, _ in rows}
        assert len(rows) <= len(greatest)*(1+(high-low)//isqrt(low))
        for d0 in (0, 1, isqrt(m)//4, isqrt(m)+1):
            centers = {c for c, d in coords if d >= d0}
            short = d0*(1+(high-low)//(2*isqrt(low)+1))
            long = len(centers)*(1+(high-low)//(2*d0+1))
            assert sum(d < d0 for _, d in coords) <= short
            assert sum(d >= d0 for _, d in coords) <= long
    return rows


def returned_rows(e, row, w, ar):
    p, u, v, c, _ = row
    f = u+v
    radius = min(RADIUS, c-2)
    low, high = e-c-radius, e-c+radius
    z = cube_cutoff(high)
    products = ar.catalog(z, low, high)
    t = 2*e-f
    double = {n for n in products if n <= t//2 and t-n in products}
    old_pairs = [(a, f-a) for a in range(c-radius, c+1) if ar.prime(a) and ar.prime(f-a)]
    screened, single = [], set()
    eq, es = divmod(e, w)
    for a, b in old_pairs:
        if a % 3 and b % 3:
            struck = int((e-a) % 3 == 0) + int((e-b) % 3 == 0)
            expected = 0 if e % 3 == 0 or f % 3 == e % 3 else (1 if f % 3 == 0 else 2)
            assert struck == expected
        clear_a, clear_b = ar.head_clear(e-a, z), ar.head_clear(e-b, z)
        for x, clear in ((a, clear_a), (b, clear_b)):
            xq, xs = divmod(x, w)
            assert divmod(e-x, w) == (eq-xq-int(es < xs), (es-xs) % w)
            if clear:
                single.add(x)
            assert ar.prime(e-x) == (clear and e-x not in products)
        if clear_a and clear_b:
            screened.append((a, b))
    charged = {e-b for a, b in screened if not ar.prime(e-a) and not ar.prime(e-b)}
    assert charged == {e-b for _, b in screened if e-b in double}
    assert len(screened)-len(double) <= len(screened)-len(charged)
    assert len(single)-len(products) <= sum(ar.prime(e-x) for x in single)
    direct = {x for x in (u, v) if ar.prime(e-x)}
    siblings = sorted({x for pair in old_pairs for x in pair if x not in (u, v) and ar.prime(e-x)})
    first = siblings[0] if siblings else 0
    return dict(p=p, u=u, v=v, species="SQ_A" if u == v else "P_B", F=f,
                old_pairs=len(old_pairs), direct_hits=len(direct), sibling_hits=len(siblings),
                first_sibling=first, sibling_family=prime_family(first) if first else "",
                returned_upper=e-first if first else "", z=z, low=low, high=high,
                screened_pairs=len(screened), upper_products=len(products),
                double_products=len(double), placed_double=len(charged),
                single_floor=len(single)-len(products), paired_floor=len(screened)-len(double))


def examine(e, ar):
    rows = input_rows(e, ar)
    info = dict(E=e, rail=e%12, witnesses=len(rows), square_witnesses=sum(u == v for _, u, v, _, _ in rows))
    if rows:
        w = fitting_wave(e//2, ar.primes)
        q = next(p for p in ar.primes if w % p)
        child_counts = [child_cycle(e, w, q, u, v) for _, u, v, _, _ in rows]
        banks = [returned_rows(e, row, w, ar) for row in rows]
        info.update(banks[0])
        info.update(wavelength=w, next_source=q, clear_children=child_counts[0],
                    coincident_cycles=child_counts.count(q-1))
        info.update(any_direct=int(any(b["direct_hits"] for b in banks)),
                    any_return=int(any(b["direct_hits"] or b["sibling_hits"] for b in banks)),
                    any_paired=int(any(b["paired_floor"] > 0 for b in banks)),
                    any_single=int(any(b["single_floor"] > 0 for b in banks)),
                    any_placed=int(any(b["screened_pairs"] > b["placed_double"] for b in banks)))
    if not info.get("any_return"):
        m = e//2
        w = fitting_wave(m, ar.primes)
        info["centered_fallback_radius"] = next((r for r in range(min(2*w, m-1))
                                                  if ar.prime(m-r) and ar.prime(m+r)), "")
    return info


def save(path, rows):
    fields = list(dict.fromkeys(key for row in rows for key in row))
    with path.open("w", newline="") as dest:
        out = csv.DictWriter(dest, fields, lineterminator="\n")
        out.writeheader()
        out.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=20_000)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    ar = Arithmetic(max(max(FIXTURES), args.limit), args.limit)
    counters = {r: Counter() for r in range(0, 12, 2)}
    samples = {}
    first_examples = set()
    for e in range(4, args.limit+1, 2):
        info = examine(e, ar)
        count = counters[e%12]
        count["targets"] += 1
        count["product_rows"] += info["witnesses"]
        count["square_rows"] += info["square_witnesses"]
        if info["witnesses"]:
            direct, siblings = bool(info["direct_hits"]), bool(info["sibling_hits"])
            paired, single = info["paired_floor"] > 0, info["single_floor"] > 0
            flags = dict(seed=True, direct=direct, sibling_rescue=siblings and not direct,
                         no_return=not (direct or siblings), paired_certificate=paired,
                         single_certificate=single, paired_only=paired and not single,
                         **{k: info[k] for k in ("any_direct", "any_return", "any_paired",
                                                  "any_single", "any_placed")})
            for key, flag in flags.items():
                count[key] += int(flag)
            if info["first_sibling"]:
                count[info["sibling_family"]] += 1
            for key in ("sibling_rescue", "no_return", "paired_only"):
                if flags[key] and key not in first_examples:
                    samples[e] = info
                    first_examples.add(key)
        if not info.get("any_return"):
            samples[e] = info
            count["centered_fallback"] += int(info["centered_fallback_radius"] != "")
        if e in FIXTURES:
            samples[e] = info
    for e in FIXTURES:
        if e not in samples:
            samples[e] = examine(e, ar)
    metrics = ("targets", "product_rows", "square_rows", "seed", "direct", "sibling_rescue",
               "no_return", "paired_certificate", "single_certificate", "paired_only",
               "any_direct", "any_return", "any_paired", "any_single", "any_placed", "centered_fallback",
               "P_Lower", "P_R1", "P_R5", "P_R7", "P_R11")
    table = [dict(rail=r, **{k: counts[k] for k in metrics}) for r, counts in counters.items()]
    save(args.out / "Goldbach_Witness_Return_Rails_2026-11-21.csv", table)
    save(args.out / "Goldbach_Witness_Return_Examples_2026-11-21.csv", [samples[e] for e in sorted(samples)])
    print({k: sum(row[k] for row in table) for k in metrics})


if __name__ == "__main__":
    main()
