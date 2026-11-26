"""Replay square-shell rectangles, greatest-factor columns and reciprocal power counts."""

import argparse
import csv
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd, isqrt
from pathlib import Path

from audit_legendre_void_rails import RAILS, cube_floor, wave_primes


DEPTHS = (2, 3, 4, 5)


def root(n, k):
    lo, hi = 0, 1 << ((n.bit_length() + k - 1) // k)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if m**k <= n:
            lo = m
        else:
            hi = m - 1
    return lo


def early_rectangles(s, B):
    low, high = s*s + 1, (s+1)**2 - 1
    limit = isqrt(max(0, 2*s*B + B*B - 1))
    early = set()
    for u in range(1, limit + 1):
        t = isqrt(s*s + u*u) + 1
        n = t*t - u*u
        assert n >= low
        if t <= s+B and n <= high:
            early.add(n)
    by_center = set()
    for t in range(s+1, s+B+1):
        start = isqrt(max(0, t*t - high - 1)) + 1
        for u in range(start, isqrt(t*t - low) + 1):
            by_center.add(t*t-u*u)
    assert early == by_center and len(early) <= limit
    return early, limit


def adaptive_heads(s):
    """Choose B from the actual density of each measured primorial or factorial phase set."""
    low, high = s*s+1, (s+1)**2-1
    result = (0,0,0)
    for W in (12, 60, 420, 720, 4620, 5040, 60060):
        if W > s:
            continue
        sizes = [sum(gcd(a,W)==1 for a in range(r,W,12)) for r in RAILS]
        assert len(set(sizes)) == 1
        a = sizes[0]
        B = s*a*a//(12*W*W)
        early, _ = early_rectangles(s,B)
        counts = [sum(n not in early and gcd(n,W)==1 for n in range(low+(r-low)%12,high+1,12))
                  for r in RAILS]
        assert s*a <= 2*W*min(counts)
        if W not in (720,5040):
            result = (W,B,min(counts))
    return result


def segmented_species(s):
    """Independent integer sieve, including the seed 2 and all repeated powers."""
    low, high = s*s+1, (s+1)**2-1
    count = 2*s
    rest = array('Q', range(low, high+1))
    least, greatest, omega = array('Q', [0])*count, array('Q', [0])*count, bytearray(count)
    bases = {k: array('I', [1])*count for k in DEPTHS}
    sieve = bytearray([1])*(s+1)
    for p in range(2, s+1):
        if not sieve[p]:
            continue
        if p*p <= s:
            sieve[p*p::p] = bytes((s-p*p)//p+1)
        for i in range((-low)%p, count, p):
            e = 0
            while rest[i]%p == 0:
                rest[i] //= p
                e += 1
            least[i] = least[i] or p
            greatest[i] = p
            omega[i] += e
            for k in DEPTHS:
                if k <= e:
                    bases[k][i] *= p**(e//k)
    for i, r in enumerate(rest):
        if r > 1:
            least[i] = least[i] or r
            greatest[i] = r
            omega[i] += 1
    return least, greatest, omega, bases


def column_catalog(s, z, primes, ps):
    """Generate q*r from the smaller inputs r and q, using both parity clocks."""
    low, high = s*s+1, (s+1)**2-1
    columns = {}
    for r in primes[bisect_right(primes, s):bisect_right(primes, high//max(2,z+1))]:
        base = s*s//r
        for e in (0, 1):
            q = base + 1 + (base+1+e)%2
            if z < q <= s and q in ps and low <= q*r <= high:
                assert q*r not in columns and q%2 == e
                columns[q*r] = (r,e)
    return columns


def power_limits(s, bases):
    high = (s+1)**2 - 1
    Z = max(1, root(s, 6))
    counts = {}
    for k, values in bases.items():
        tail = sum(a > Z for a in values)
        Y = root(high, k+1)
        small = sum(high//d**k - s**2//d**k for d in range(Z+1, Y+1))
        cap = small + high//(Y+1)**k
        assert tail <= cap
        counts[f'power{k}_hits'] = tail
        counts[f'power{k}_cap'] = cap
        if s <= 64:
            by_divisor = {n for d in range(Z+1, root(high,k)+1)
                          for n in range((s*s//d**k+1)*d**k, high+1, d**k)}
            assert by_divisor == {s*s+i+1 for i,a in enumerate(values) if a>Z}
    return counts


def folded_wave(s, z, rough, early, late, primes, prime_slots, semis):
    """Fold two adjacent wings about the physical midpoint and compare smaller-even credits."""
    midpoint = s*(s+1)
    target = 2*midpoint
    width = max(w for w in (0,1,2,6,30,210,2310,30030,510510) if w < s)
    whole = range(midpoint-width, midpoint+1)
    selected = {a for a in whole if a in rough and target-a in rough}
    endpoints = selected | {target-a for a in selected}
    paired = {a for a in selected if a in prime_slots and target-a in prime_slots}
    doubled = {a for a in selected if a < midpoint and a not in prime_slots and target-a not in prime_slots}
    head, tail = len(endpoints & early), len(endpoints & late)
    assert len(paired)+head+tail == len(selected)+len(doubled)
    placed = endpoints & (early | late)
    assert paired == {a for a in selected if a not in placed and target-a not in placed}
    assert doubled == {a for a in selected if a != midpoint and a in placed and target-a in placed}

    # The unrestricted fold also tests both the prime and composite diagonal.
    raw_pairs = sum(a in prime_slots and target-a in prime_slots for a in whole)
    raw_doubles = sum(a < midpoint and a not in prime_slots and target-a not in prime_slots for a in whole)
    raw_cost = sum(n not in prime_slots for n in range(midpoint-width,midpoint+width+1))
    assert raw_pairs+raw_cost == len(whole)+raw_doubles

    def in_wave(p):
        i = bisect_left(primes, p)
        return i < len(primes) and primes[i] == p

    lifted = set()
    for q in primes[bisect_right(primes,z):bisect_right(primes,s)]:
        if target%q:
            continue
        F = target//q
        first = max(q, (midpoint-width+q-1)//q)
        for k in range(first, (midpoint-1)//q+1):
            a = q*k
            if a in selected and in_wave(k) and in_wave(F-k):
                assert a in doubled and a not in lifted
                lifted.add(a)
    same_owner = {a for a in doubled if a//semis[a][0] == (target-a)//semis[target-a][0]}
    assert lifted == same_owner
    return dict(fold_width=width, fold_rows=len(selected), fold_early=head, fold_late=tail,
                fold_double=len(doubled), fold_lifted=len(lifted), fold_pairs=len(paired))


def probe(s, primes, ps):
    low, high = s*s+1, (s+1)**2-1
    least, greatest, omega, powers = segmented_species(s)
    z, B = cube_floor(high), s//1000
    early, limit = early_rectangles(s, B)
    assert 20*limit <= s
    if s <= 64:
        for other in (1, 2, 6, s+1):
            early_rectangles(s, other)
    heads = [sum(n not in early and gcd(n,35)==1 for n in range(low+(a-low)%12, high+1, 12)) for a in RAILS]
    if s >= 210:
        assert all(140*h >= s and h+limit >= 24*(s//210) for h in heads)
    prime_slots = {low+i for i,w in enumerate(omega) if w==1}
    rough = {low+i for i,p in enumerate(least) if p>z}
    assert prime_slots <= rough and early.isdisjoint(prime_slots)
    semis = {low+i: (greatest[i],least[i]%2) for i,w in enumerate(omega) if w==2}
    assert len(set(semis.values())) == len(semis)
    if s >= 4:
        assert len({r for r,e in semis.values()}) == len(semis)
    if s == 3:
        assert {n for n,(r,e) in semis.items() if r==5} == {10,15}
    columns = column_catalog(s, z, primes, ps)
    assert columns == {n: pair for n,pair in semis.items() if n in rough}
    if s <= 256:
        assert column_catalog(s, 0, primes, ps) == semis
    late = set(columns) - early
    assert len(rough) == len(prime_slots) + len(rough & early) + len(late)
    frames = Counter()
    for n in late:
        r,e = columns[n]
        q = n//r
        if q%2 == r%2 == 1:
            t = (q+r)//2
            u = (r-q)//2
            assert t > s+B and t == isqrt(s*s+u*u)+1
            frames[t] += 1
    per_frame = 1 + 2*s//(2*isqrt(2*s*B+B**2)+1)
    assert max(frames.values(), default=0) <= per_frame
    assert sum(frames.values()) <= len(frames)*per_frame
    # Each lower donor x already occurs on its earlier even F=x+3 <= E/2.
    midpoint = s*s+s
    E = 2*midpoint
    reflected = {E-x for x in prime_slots if x%2==1 and x+3 <= midpoint and E-x in rough}
    pairs = {n for n in reflected if n in prime_slots}
    assert len(pairs) == len(reflected) - len(reflected & early) - len(reflected & late)
    if s == 100000:
        assert 10000197353 in pairs and E-10000197353 == 10000002647
    adaptive_period, adaptive_B, adaptive_minimum = adaptive_heads(s)
    return dict(s=s, B=B, half_gap_limit=limit, early=len(early), smallest_rail_head=min(heads),
                adaptive_period=adaptive_period, adaptive_B=adaptive_B, adaptive_smallest_head=adaptive_minimum,
                shell_primes=len(prime_slots), all_semiprimes=len(semis), cube_root=z, rough=len(rough),
                rough_early=len(rough & early), late_columns=len(late), late_frames=len(frames),
                busiest_frame=max(frames.values(), default=0), frame_cap=per_frame,
                target=E, reflected=len(reflected), reflected_early=len(reflected & early),
                reflected_late=len(reflected & late), pairs=len(pairs),
                **folded_wave(s, z, rough, early, late, primes, prime_slots, semis),
                **power_limits(s, powers))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    indices = [*range(1,257), 419,420,999,1000,1001,2309,2310,4096,10000,30029,30030,100000]
    max_column = max(max((s+1)**2//(cube_floor((s+1)**2-1)+1) for s in indices), (256+1)**2//2)
    primes = wave_primes(max_column)
    ps = set(primes[:bisect_right(primes, max(indices))])
    rows = [probe(s, primes, ps) for s in indices]
    with args.out.open('w', newline='') as handle:
        writer = csv.DictWriter(handle, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)
    for row in rows:
        if row['s'] in (3,210,1000,2310,30030,100000):
            print(*(f'{k}={row[k]}' for k in ('s','B','early','rough','rough_early','late_columns','shell_primes','pairs')))


if __name__ == '__main__':
    main()
