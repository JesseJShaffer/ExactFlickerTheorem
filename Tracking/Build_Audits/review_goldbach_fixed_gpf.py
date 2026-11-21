"""Independently replay the three fixed-GPF ledgers from 21 November 2026.

Run with Python 3.10 or later. Uses only the standard library, reads the archived
CSV files next to this script, and prints the source-3 counts on all six rails.
"""

import csv
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path


RAILS = range(0, 12, 2)
BLOCKS = ((2 * 30030, 210), (16 * 30030, 2310), (16358 * 2310, 2310))
# (smaller prime, greater prime, residue of the prime input modulo 1716)
TEMPLATES = {
    0: (5, 7, 817), 2: (7, 19, 1381), 4: (5, 7, 245),
    6: (5, 7, 1675), 8: (7, 19, 523), 10: (5, 7, 1103),
}
FRONTIERS = (("7", 30), ("11", 210), ("13", 2310), ("square_root", 30030))


def read_ledger(name, key_fields):
    path = Path(__file__).with_name(f"Goldbach_Coherent_GPF_{name}_2026-11-21.csv")
    records = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            key = tuple(row[field] for field in key_fields)
            if key in records:
                raise ValueError(f"{path.name} repeats {key}")
            records[key] = row
    return records


def check_fields(record, **expected):
    for field, value in expected.items():
        if str(value) != record[field]:
            raise ValueError(f"Expected {field}={value}, found {record[field]} in {record}")


def prime_tools(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p::p] = bytes((limit - p * p) // p + 1)
    small = [p for p in range(2, isqrt(limit) + 1) if prime[p]]

    @cache
    def factor(n):
        factors = []
        for p in small:
            if p * p > n:
                break
            if n % p == 0:
                exponent = 0
                while n % p == 0:
                    exponent += 1
                    n //= p
                factors.append((p, exponent))
        if n > 1:
            factors.append((n, 1))
        return tuple(factors)

    @cache
    def strikes(n):
        return frozenset(p for p, _ in factor(n) if p * p <= n)

    return prime, factor, strikes


def source_three_pools(e, edges):
    bank = {a for a, q, r in edges if a > 3 and q > 3}
    via_q = {a for a, q, r in edges if a in bank and (e - q) % 3}
    via_r = {a for a, q, r in edges if a in bank and (e - r) % 3}
    unit_q = {a for a, q, r in edges if a in bank and q % 3 == 1}
    if e % 12 in (0, 6):
        holds = via_q == via_r == bank
    elif e % 12 in (4, 10):
        holds = via_q.isdisjoint(via_r) and via_q | via_r == bank
    else:
        holds = via_q == via_r == unit_q
    if not holds:
        raise ValueError(f"Source-3 pools disagree on E={e}")
    return Counter(eligible=len(bank), via_q=len(via_q), via_r=len(via_r),
                   both=len(via_q & via_r), neither=len(bank - (via_q | via_r)),
                   excluded=len(edges) - len(bank))


def verify_window(record, e, width, lo, hi, prime, factor, strikes):
    z = int(record["rough"])
    if not (z - 1) ** 8 < e <= z ** 8:
        raise ValueError(f"Incorrect eighth-root cutoff on E={e}")
    inputs = [a for a in range(max(3, lo), hi) if prime[a] and e % a]
    edges = []
    for a in inputs:
        factors = factor(e - a)
        if len(factors) == 2:
            (q, v), (r, w) = factors
            if v == w == 1 and q >= z:
                edges.append((a, q, r))

    coherent = [(a, q, r) for a, q, r in edges if prime[e - q] or prime[e - r]]
    split = sum(not prime[e - q] and not prime[e - r]
                and strikes(e - q).isdisjoint(strikes(e - r)) for a, q, r in edges)
    large = [r for a, q, r in edges if q**5 <= e**2 and r*r > e]
    top = {r for r in large if max(strikes(e - r), default=0) <= isqrt(e) // 2}
    kept = {r for r in top if all(v == 1 or p**v <= 121 for p, v in factor(e - r))}
    winners = {r for r in kept if prime[e - r]}
    losses = kept - winners
    loads = Counter(factor(e - r)[0][0] for r in losses)
    peak = max(loads.values(), default=0)
    threshold = max(2, (peak + 1) // 2)
    heavy = {p for p in loads if loads[p] >= threshold}
    forbidden = sorted((p for p in loads if p >= 17), key=lambda p: (-loads[p], p))[:2]
    witness = next(((a, q, r, x, e - x) for a, q, r in coherent
                    for x in (q, r) if prime[e - x]), ())
    gpf_witness = next(((a, q, r, e - r) for a, q, r in edges
                        if q**5 <= e**2 and r in winners), ())

    check_fields(record, rail=e % 12, W=width, lo=lo, hi=hi,
                 direct_prime_inputs=len(inputs), direct_pairs=sum(prime[e - a] for a in inputs),
                 rows=len(edges), coherent_rows=len(coherent), both_fail=len(edges) - len(coherent),
                 split_owner_rows=split, large_gpf_rows=len(large), large_gpf_inputs=len(set(large)),
                 after_top=len(top), after_power=len(kept), winning_gpfs=len(winners),
                 lpf_count=len(loads), max_lpf_load=peak, heavy_threshold=threshold,
                 heavy_reciprocal=sum((Fraction(1, p) for p in heavy), Fraction()),
                 losing_after_heavy=sum(strikes(e - r).isdisjoint(heavy) for r in losses),
                 forbidden=" ".join(map(str, forbidden)),
                 after_forbidden=sum(strikes(e - r).isdisjoint(forbidden) for r in kept),
                 witness_a_q_r_x_h=" ".join(map(str, witness)),
                 gpf_witness_a_q_r_h=" ".join(map(str, gpf_witness)))
    return source_three_pools(e, edges)


def verify_windows(prime, factor, strikes):
    records = read_ledger("Windows", ("E", "window"))
    totals = defaultdict(Counter)
    for base, width in BLOCKS:
        for e in range(base, base + 60, 2):
            midpoint_cut = (e // (2 * width)) * width
            windows = {"extremis": (3, width), "mid_left": (midpoint_cut - width, midpoint_cut),
                       "mid_right": (midpoint_cut, midpoint_cut + width),
                       "mid_union": (midpoint_cut - width, midpoint_cut + width)}
            for name, (lo, hi) in windows.items():
                row = records.pop((str(e), name))
                pools = verify_window(row, e, width, lo, hi, prime, factor, strikes)
                if name in ("extremis", "mid_union"):
                    totals[e % 12].update(pools)
    if records:
        raise ValueError(f"Unexpected window keys {list(records)}")
    print("360 window records match. Source-3 pools on the disjoint input windows")
    print("rail  eligible  via_q  via_r  both  neither  excluded")
    for rail in RAILS:
        counts = totals[rail]
        print(rail, *(counts[k] for k in ("eligible", "via_q", "via_r", "both", "neither", "excluded")))


def verify_stages(prime, strikes):
    records = read_ledger("Stages", ("rail", "source"))
    full_totals = Counter()
    for rail, (q, r, residue) in TEMPLATES.items():
        a = residue
        while a < 200 or not prime[a]:
            a += 1716
        e = a + q*r
        for source, width in FRONTIERS:
            ceiling = None if source == "square_root" else int(source)
            individually_open, coherent = [], []
            for j in range(7 * 11 * 13):
                shift = 60 * j
                sets = [strikes(n + shift) for n in (a, e - q, e - r)]
                if ceiling is not None:
                    sets = [{p for p in sources if p <= ceiling} for sources in sets]
                input_hits, q_hits, r_hits = sets
                individually_open.append(not input_hits and q_hits.isdisjoint(r_hits))
                coherent.append(not input_hits and (not q_hits or not r_hits))
            choices, fixed = sum(individually_open), sum(coherent)
            row = records.pop((str(rail), source))
            check_fields(row, E=e, a=a, q=q, r=r, width=width, children=len(coherent),
                         individually_open=choices, coherent=fixed, switches=choices - fixed,
                         original_individually_open=int(individually_open[0]),
                         original_coherent=int(coherent[0]))
            if ceiling is None:
                full_totals.update(children=len(coherent), choices=choices, fixed=fixed)
    if records:
        raise ValueError(f"Unexpected frontier keys {list(records)}")
    print("24 frontier records match. Full square cutoff", dict(full_totals))


def verify_band(prime):
    records = read_ledger("Band", ("rail",))
    low, high = 420 * 30030, 26 * 510510
    length = (high - low) // 2
    pad = 67 * 5077
    # Bit i denotes the odd address low - pad + 2*i.
    odd_flags = prime[low - pad:high:2]
    packed = bytearray((len(odd_flags) + 7) // 8)
    for i, is_prime in enumerate(odd_flags):
        if is_prime:
            packed[i // 8] |= 1 << (i % 8)
    prime_bits = int.from_bytes(packed, "little")
    uncovered = (1 << length) - 1
    every_sixth = ((1 << (6 * ((length + 5) // 6))) - 1) // 63
    qs = [q for q in range(11, 68) if prime[q]]
    last = {}
    for r in range(isqrt(high) + 1, 5078):
        if not prime[r]:
            continue
        input_bits = 0
        for q in qs:
            input_bits |= prime_bits >> ((pad - q*r) // 2)
        hits = uncovered & input_bits & (prime_bits >> ((pad - r) // 2))
        for rail in RAILS:
            rail_hits = hits & (every_sixth << (((rail - low) % 12) // 2))
            if rail_hits:
                first_slot = (rail_hits & -rail_hits).bit_length() - 1
                e = low + 2 * first_slot
                q = next(q for q in qs if prime[e - q*r])
                last[rail] = (r, e, e - q*r, q, e - r)
        uncovered ^= hits
        if not uncovered:
            break
    if uncovered:
        raise ValueError(f"{uncovered.bit_count()} targets have no transfer in the fixed band")
    for rail in RAILS:
        r, e, a, q, g = last[rail]
        first_slot = ((rail - low) % 12) // 2
        check_fields(records.pop((str(rail),)), lo=low, hi_exclusive=high,
                     targets=len(range(first_slot, length, 6)), largest_first_gpf=r,
                     example_E=e, prime_a=a, lpf_q=q, reflected_prime=g)
    if records:
        raise ValueError(f"Unexpected band keys {list(records)}")
    print(f"{length:,} band targets and six complete rail examples match.")


def main():
    prime, factor, strikes = prime_tools(max(base for base, _ in BLOCKS) + 60)
    verify_windows(prime, factor, strikes)
    verify_stages(prime, strikes)
    verify_band(prime)


if __name__ == "__main__":
    main()
