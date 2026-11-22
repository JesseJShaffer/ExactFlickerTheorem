"""Check the primorial square-difference masks at physical FTDM addresses on four rails."""

import argparse
import csv
from array import array
from bisect import bisect_right
from math import factorial, gcd, isqrt, prod
from pathlib import Path

from audit_legendre_void_rails import PRODUCT_RAIL, RAILS, cube_floor, wave_primes


PREFIX = (5, 7, 11, 13, 17)


def repeated_bits(word, period, length):
    copies = (length+period-1)//period
    repeat = ((1 << (period*copies))-1)//((1 << period)-1)
    return (word*repeat) & ((1 << length)-1)


def masks(s, rail, base, length, sources, horizon):
    """Bit j represents base + 12*j, including its absolute prime-power phases."""
    full = (1 << length)-1
    prefix = full
    local = {}
    for h in sources:
        units = [j for j in range(h) if (base+12*j)%h]
        prefix &= repeated_bits(sum(1 << j for j in units), h, length)
        squares = {x*x%h for x in range(h)}
        local[h] = {}
        for t in range(h):
            word = sum(1 << j for j in units if (t*t-base-12*j)%h in squares)
            assert 2*word.bit_count() == h-1
            local[h][t] = repeated_bits(word, h, length)
    visible, incidences, frames = 0, 0, 0
    half_product = prod((p-1)//2 for p in sources)
    for m in range(1, horizon+1):
        if PRODUCT_RAIL[(s+m)%6] != rail:
            continue
        frames += 1
        possible = prefix
        for h in sources:
            possible &= local[h][(s+m)%h]
        if length == prod(sources):
            assert possible.bit_count() == half_product
        incidences += possible.bit_count()
        visible |= possible
    return prefix, prefix & ~visible, incidences, frames


def packet(sources, s, rail):
    period = 12*prod(sources)
    horizon = 6*(2**(len(sources)-2))
    unit_count = prod(h-1 for h in sources)
    length = prod(sources)
    prefix, shield, _, frames = masks(s, rail, rail, length, sources, horizon)
    floor = unit_count - frames*prod((h-1)//2 for h in sources)
    assert prefix.bit_count() == unit_count and shield.bit_count() >= floor > 0
    assert 4*floor == (3 if rail in (5, 11) else 2)*unit_count
    return period, horizon, floor


def shell(s, primes):
    low, high = s*s+1, (s+1)**2-1
    k = max((k for k in range(2, 6) if 12*prod(PREFIX[:k]) <= 2*s), default=2)
    sources = PREFIX[:k]
    z = max(3, cube_floor(high))
    rectangles = set()
    horizon = 6*(2**(k-2))
    for m in range(1, horizon+1):
        center = s+m
        bottom, top = max(0, center*center-high), center*center-low
        first = isqrt(bottom)
        first += int(first*first < bottom)
        for u in range(first, isqrt(top)+1):
            rectangles.add(center*center-u*u)
    rows = []
    for rail in RAILS:
        period, _, floor = packet(sources, s, rail)
        base = low+(rail-low)%12
        length = (high-base)//12+1
        prefix, shield, incidences, frames = masks(s, rail, base, length, sources, horizon)
        assert shield.bit_count() >= (2*s//period)*floor
        assert all(not ((shield >> ((n-base)//12)) & 1) for n in rectangles if n%12 == rail)
        owners = array("I", [0])*length
        for q in primes[2:bisect_right(primes, s)]:
            start = (-base*pow(12, -1, q))%q
            for i in range(start, length, q):
                if not owners[i]:
                    owners[i] = q
        rough, true_primes, late, gap_limit = 0, 0, 0, 0
        packed = shield.to_bytes((length+7)//8, "little")
        for j, q in enumerate(owners):
            if not (packed[j//8] >> (j%8)) & 1:
                continue
            if q and q <= z:
                continue
            rough += 1
            if q:
                n = base+12*j
                r = n//q
                m = (q+r)//2-s
                assert q*r == n and q <= s < r and m > horizon
                assert 2*q*(horizon+1) <= (s-q)**2+2*s
                assert (r-q)**2 >= 4*(2*s*horizon+(horizon+1)**2)
                late += 1
                gap_limit = max(gap_limit, q)
            else:
                true_primes += 1
        assert rough == late+true_primes
        rows.append(dict(s=s, rail=rail, period=period, frames_excluded=horizon,
                         eligible_frame_classes=frames, complete_waves=2*s//period,
                         proved_floor_per_wave=floor, physical_prefix=prefix.bit_count(),
                         frame_incidence_sum=incidences, protected=shield.bit_count(),
                         cube_rough_protected=rough, late_deposits=late, primes=true_primes,
                         largest_late_lpf=gap_limit))
    return rows


def check_bisection():
    for W in (30, 210, 420, 2310, factorial(6), factorial(8)):
        anchor = 3*W
        for mod in (2, 3, 5, 7, 11, 13, 17, 4, 8, 9, 12, 25, 27, 49):
            for a in range(mod):
                count = lambda L: (L+W-1-a)//mod - (L-1-a)//mod
                assert count(anchor)+count(anchor+W) == (anchor+2*W-1-a)//mod-(anchor-1-a)//mod
                if W%mod == 0:
                    assert count(anchor) == count(anchor+W) == W//mod
                clock = mod//gcd(W, mod)
                assert len({(a+t*W)%mod for t in range(clock)}) == clock and W*clock%mod == 0
    assert tuple((r+210)%12 for r in (1, 5, 7, 11)) == (7, 11, 1, 5)
    assert tuple((r+420)%12 for r in (1, 5, 7, 11)) == (1, 5, 7, 11)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, required=True)
    args = cli.parse_args()
    check_bisection()
    for s in range(420):
        for rail in RAILS:
            packet(PREFIX[:2], s, rail)
    indices = (14, 36, 209, 210, 211, 420, 997, 2309, 2310, 4096, 10000, 30029, 30030,
               50000, 100000, 510509, 510510, 1000000)
    primes = wave_primes(max(indices))
    rows = [row for s in indices for row in shell(s, primes)]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open("w", newline="") as target:
        writer = csv.DictWriter(target, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for s in (14, 210, 2310, 30030, 510510, 1000000):
        same = [r for r in rows if r["s"] == s]
        print(s, same[0]["period"], same[0]["frames_excluded"],
              tuple(sum(row[key] for row in same) for key in
                    ("physical_prefix", "protected", "cube_rough_protected", "late_deposits", "primes")))


if __name__ == "__main__":
    main()
