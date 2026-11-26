"""Audit the old-owner bank and its fourth-order handoff cap on a growing clip."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from dataclasses import dataclass
from math import comb, factorial, isqrt
from pathlib import Path


def prime_sieve(limit: int) -> bytearray:
    primes = bytearray(b"\x01") * (limit + 1)
    primes[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if primes[p]:
            primes[p * p :: p] = b"\x00" * ((limit - p * p) // p + 1)
    return primes


def integer_root(n: int, power: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length() + power - 1) // power)
    hi += 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**power <= n:
            lo = mid
        else:
            hi = mid
    return lo


def strikes(target: int, lower: int, upper: int, source: int) -> range:
    first = (target - lower) % source
    last = min(upper, target - source * source) - lower
    return range(first, last + 1, source)


def head_owners(target: int, lower: int, upper: int, sources: list[int]) -> list[int]:
    owners = [0] * (upper - lower + 1)
    for source in sources:
        for j in strikes(target, lower, upper, source):
            if not owners[j]:
                owners[j] = source
    return owners


def count_late(target: int, lower: int, upper: int, sources: list[int]) -> bytearray:
    counts = bytearray(upper - lower + 1)
    for source in sources:
        for j in strikes(target, lower, upper, source):
            counts[j] += 1
    return counts


@dataclass
class Hull:
    first: int
    last: int
    supply: int = 0


def check_prime(n: int) -> bool:
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def audit(order: int, delta: int, tile_frames: int) -> dict:
    height = factorial(order)
    x = factorial(order - 1) // 4
    lower, upper = x // 2 + 1, 3 * x // 4
    shift = 12
    if not 2 <= delta <= x // 8 or delta % 2 or tile_frames < 1:
        raise ValueError("Choose a positive tile width and an even reset in [2, X/8].")
    assert legal_clip(height, x, delta, shift, lower, upper)

    analytic_head = integer_root(x**9, 40)
    receiver_head = max(analytic_head, integer_root(height, 5))
    old_head = min(receiver_head, 2 * order)
    assert height < (receiver_head + 1) ** 5

    primes = prime_sieve(max(upper, isqrt(height)))
    donors = [a for a in range(lower, upper + 1) if primes[a]]
    sources = [q for q in range(2, isqrt(height) + 1) if primes[q]]

    old_sources = [q for q in sources if q <= old_head]
    new_sources = [q for q in sources if q <= receiver_head]
    late_sources = [q for q in sources if q > receiver_head]
    tile_width = 12 * tile_frames
    exact_union = tuple(sum((-1) ** (k + 1) * comb(m, k) for k in range(1, 5))
                        for m in range(5))
    rows = []
    for offset in range(2, delta + 1, 2):
        target = height + offset
        previous = head_owners(target - shift, lower, upper, old_sources)
        current = head_owners(target, lower, upper, new_sources)
        late = count_late(target, lower, upper, late_sources)
        hulls: dict[tuple[int, int, int], Hull] = {}
        by_rail: Counter[int] = Counter()
        donor_multiplicity: Counter[int] = Counter()
        witness = None
        inherited = 0
        for a in donors:
            j = a - lower
            p = previous[j]
            if not p or current[j]:
                continue
            key = p, a % 12, j // tile_width
            if key not in hulls:
                hulls[key] = Hull(a, a)
            hull = hulls[key]
            hull.last = a
            hull.supply += 1
            by_rail[a % 12] += 1
            inherited += p <= order
            m = late[j]
            assert m <= 4
            donor_multiplicity[m] += 1
            if not m and witness is None:
                witness = a

        raw_floor, union_floor, multiple_donor_floor = 0, 0, 0
        hull_multiplicity: Counter[int] = Counter()
        for (p, _, _), hull in hulls.items():
            raw_cap, union_cap = 0, 0
            for a in range(hull.first, hull.last + 1, 12):
                j = a - lower
                if previous[j] != p or current[j]:
                    continue
                m = late[j]
                assert m <= 4
                hull_multiplicity[m] += 1
                raw_cap += m
                value = exact_union[m]
                assert value == bool(m)
                union_cap += value
            raw_floor += max(0, hull.supply - raw_cap)
            gain = max(0, hull.supply - union_cap)
            union_floor += gain
            if hull.supply >= 2:
                multiple_donor_floor += gain

        if witness is not None:
            assert check_prime(witness) and check_prime(target - witness)
            p = previous[witness - lower]
            assert p * p <= target - shift - witness
            assert (target - shift - witness) % p == 0
        assert 0 <= raw_floor <= union_floor <= donor_multiplicity[0]
        if offset == shift:
            assert inherited == 0

        rows.append(dict(E=target, offset=offset, supply=sum(by_rail.values()),
                         by_rail=dict(sorted(by_rail.items())), inherited=inherited,
                         raw_floor=raw_floor, union_floor=union_floor,
                         multiple_donor_floor=multiple_donor_floor,
                         witness=witness, donor_multiplicity=dict(donor_multiplicity),
                         hull_multiplicity=dict(hull_multiplicity)))

    return dict(order=order, H=height, X=x, delta=delta, donor_clip=[lower, upper],
                old_head=old_head, analytic_head=analytic_head, receiver_head=receiver_head,
                tile_frames=tile_frames, rows=rows)


def legal_clip(height: int, x: int, delta: int, shift: int, lower: int, upper: int) -> bool:
    return (2 * delta < lower <= upper <= (height + 2 - shift) // 2
            and height - x + delta < height + 2 - shift - upper
            and height + delta - lower < height - delta)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("--delta", type=int, default=120)
    parser.add_argument("--tile-frames", type=int, default=256)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = audit(args.order, args.delta, args.tile_frames)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    rows = result["rows"]
    print(json.dumps(dict(order=args.order, targets=len(rows), old_head=result["old_head"],
                          receiver_head=result["receiver_head"],
                          minimum_supply=min(row["supply"] for row in rows),
                          raw_positive=sum(row["raw_floor"] > 0 for row in rows),
                          union_positive=sum(row["union_floor"] > 0 for row in rows),
                          minimum_union_floor=min(row["union_floor"] for row in rows),
                          multiple_donor_positive=sum(row["multiple_donor_floor"] > 0 for row in rows),
                          old_head_handoffs=sum(row["inherited"] for row in rows),
                          hull_fourfold=sum(row["hull_multiplicity"].get(4, 0) for row in rows))))
