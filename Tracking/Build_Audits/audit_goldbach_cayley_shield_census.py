"""Audit the full Cayley fold and independently place composite overlaps by CRT and GPF."""

import argparse
import csv
import sys
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd, isqrt, prod

from audit_goldbach_historical_placements import primes_through
from audit_goldbach_primorial_continuation import species, trial_factors


TRACKS = (0, 66, 148, 214, 296, 362)
ANCHOR = 210


def factor_tables(limit):
    primes = primes_through(limit)
    least = array("I", range(limit + 1))
    for p in primes[:bisect_right(primes, isqrt(limit))]:
        for n in range(p*p, limit + 1, p):
            if least[n] == n:
                least[n] = p
    greatest = array("I", least)
    for n in range(2, limit + 1):
        if least[n] < n:
            greatest[n] = greatest[n // least[n]]
    return primes, least, greatest


def physical_credits(e, primes, least, greatest, z, cofactor_cap):
    """Mark actual unordered lower addresses. Prime-self multiples and the diagonal are excluded."""
    m = e // 2
    placed = bytearray(m)
    owners = [p for p in primes[:bisect_right(primes, z)] if e % p]
    for p in owners:
        for q in owners:
            if p == q:
                continue
            period = p*q
            residue = p * (e * pow(p, -1, q) % q)
            start = p + 1 + (residue - p - 1) % period
            for a in range(start, min(m, e-q), period):
                if gcd(e, a) == 1:
                    placed[a] = 1
    small = placed.count(1)
    # n = t*q has canonical greatest prime q iff all primes of t are at most q.
    for t in range(2, min(cofactor_cap, (e-2)//2) + 1):
        for i in range(bisect_left(primes, greatest[t]), bisect_right(primes, (e-2)//t)):
            n = t*primes[i]
            other = e-n
            a = min(n, other)
            if a < m and least[other] <= z and least[other] < other and gcd(a, e) == 1:
                placed[a] = 1
    return small, placed


def census(e, primes, least, greatest, z, cofactor_cap):
    m = e // 2
    divisor_sources = trial_factors(e)
    phi = e
    for p in divisor_sources:
        phi -= phi // p
    supply = bisect_right(primes, e-2) - len(divisor_sources)
    small_placed, placed = physical_credits(e, primes, least, greatest, z, cofactor_cap)
    states = Counter()
    owner_thresholds = Counter()
    direct_winners = 0
    for a in range(2, m+1):
        b = e-a
        pa, pb = least[a], least[b]
        lower_prime, upper_prime = pa == a, pb == b
        winner = lower_prime and upper_prime
        direct_winners += winner
        if a == m or gcd(a, e) != 1:
            assert a == m or not winner
            continue
        states[lower_prime, upper_prime] += 1
        cc = not (lower_prime or upper_prime)
        if cc:
            owner_thresholds[max(pa, pb)] += 1
        small = max(pa, pb) <= z
        mixed = (pa <= z and b // greatest[b] <= cofactor_cap or
                 pb <= z and a // greatest[a] <= cofactor_cap)
        assert bool(placed[a]) == (cc and (small or mixed)), (e, a)
    rows = sum(states.values())
    pp, pc = states[True, True], states[True, False]
    cp, cc = states[False, True], states[False, False]
    diagonal = int(least[m] == m)
    assert 2*rows + 2 == phi
    assert supply == 2*pp + pc + cp
    assert pp == supply + cc - rows and direct_winners == pp + diagonal
    assert small_placed == sum(n for p, n in owner_thresholds.items() if p <= z)
    bound = supply - rows
    first = 0 if bound > 0 else None
    for p, count in sorted(owner_thresholds.items()):
        bound += count
        if first is None and bound > 0:
            first = p
    assert (first is not None) == (pp > 0)
    mixed_placed = placed.count(1)
    return dict(E=e, rail=e%12, primitive=rows, PP=pp, PC=pc, CP=cp, CC=cc,
                diagonal=diagonal, winning_pairs=direct_winners, prime_ends=supply,
                small_CC=small_placed, mixed_CC=mixed_placed,
                small_lower_bound=supply+small_placed-rows,
                mixed_lower_bound=supply+mixed_placed-rows, first_LPF_cutoff=first)


def full_rows(e, least, greatest):
    """Export every unordered pair, including even, imprimitive and diagonal rows."""
    m = e // 2
    eq, es = divmod(e, ANCHOR)
    for a in range(2, m+1):
        b = e-a
        r = m-a
        scale = gcd(m, r)
        j, t = divmod(b, a)
        assert (j+1)*a <= e < (j+2)*a and e%a == t
        aq, ar = divmod(a, ANCHOR)
        bq, br = divmod(b, ANCHOR)
        assert (bq, br) == (eq-aq-int(es < ar), (es-ar)%ANCHOR)
        row = dict(E=e, even_rail=e%12, radius=r, scale=scale, slope_num=r//scale,
                   slope_den=m//scale, sector=j, sector_remainder=t,
                   primitive_row=int(a<m and gcd(e,a)==1), diagonal=int(a==m))
        for side, n, quotient, slot in (("L", a, aq, ar), ("U", b, bq, br)):
            sources = trial_factors(n)
            lpf, gpf = min(sources), max(sources)
            assert (lpf, gpf) == (least[n], greatest[n])
            exact, pseudo = species(sources)
            is_prime = lpf == n
            assert (exact == "P_A") == is_prime
            family = ("P_Lower" if n in (2, 3, 5) else f"P_R{n%12}") if is_prime else ""
            fields = dict(n=n, wave_quot=quotient, slot=slot, lpf=lpf, lpf_co=n//lpf,
                          gpf=gpf, gpf_co=n//gpf, species=exact, pseudo=pseudo, prime_family=family)
            row.update((side+"_"+name, value) for name, value in fields.items())
            # The raw residue determines the side; the proper hit also tests q < n.
            for q, depth in sources.items():
                power = q**depth
                phase = m if side == "L" else -m
                assert r%power == phase%power and r%(power*q) != phase%(power*q)
        row["state"] = ("P" if least[a]==a else "C") + ("P" if least[b]==b else "C")
        yield row


def wave_window(e, primes, least, periods):
    """Fit the base wavelength first, then clip the requested number of waves at one."""
    m = e // 2
    w = 1
    head_primes = []
    for q in primes:
        if w*q > m:
            break
        w *= q
        head_primes.append(q)
    z = head_primes[-1]
    start = max(1, m+1-periods*w)
    complete, partial = divmod(m+1-start, w)
    raw = raw_legal = head = next_survivors = wins = 0
    first_radius = None
    for a in range(m, start-1, -1):
        b = e-a
        clear = gcd(a, w) == gcd(b, w) == 1
        raw += clear
        if a < 2:
            continue
        raw_legal += clear
        lower_owner = least[a]
        upper_owner = least[b]
        proper_clear = (lower_owner > z or lower_owner == a) and (upper_owner > z or upper_owner == b)
        head += proper_clear
        if not proper_clear:
            continue
        next_hit = any(n % q == 0 and q*q <= n for n in (a, b))
        assert next_hit == (lower_owner == q < a or upper_owner == q < b)
        next_survivors += not next_hit
        tail = (lower_owner < a and lower_owner > z) or (upper_owner < b and upper_owner > z)
        if not tail:
            wins += 1
            if first_radius is None:
                first_radius = m-a
    per_wave = prod(p-1 if e%p == 0 else p-2 for p in head_primes)
    edge = sum(gcd(a*(e-a), w) == 1 for a in range(start, start+partial))
    assert w <= m < w*q and raw == complete*per_wave+edge and per_wave > 0
    assert raw_legal <= head and wins <= next_survivors <= head
    assert wins == sum(least[a] == a and least[e-a] == e-a for a in range(max(2,start),m+1))
    return dict(E=e, rail=e%12, z=z, W=w, next_prime=q, target_stride=2*w, requested_waves=periods,
                complete_waves=complete, partial_slots=partial, raw_per_wave=per_wave, first_lower=start,
                raw_prefix=raw, raw_legal=raw_legal, rescued_seed_rows=head-raw_legal,
                proper_head=head, next_source_losses=head-next_survivors,
                after_next=next_survivors, later_losses=next_survivors-wins, winning_pairs=wins,
                first_winning_radius=first_radius)


def nearest_by_stage(limit, primes, least):
    """Exhaustive nearest-pair test, advancing the physical width only at 2*p#."""
    stages = {}
    w = 1
    source = 0
    for e in range(4, limit+1, 2):
        m = e//2
        if w*primes[source] <= m:
            w *= primes[source]
            source += 1
        if w not in stages:
            stages[w] = dict(W=w, z=primes[source-1], first_E=e, last_E=e, targets=0,
                             one_wave_misses=0, two_wave_misses=0, first_one_miss=None,
                             first_two_miss=None, max_first_radius=None, max_at=None, no_pair=0)
        d = stages[w]
        d['last_E'] = e
        d['targets'] += 1
        nearest = next((r for r in range(m-1) if least[m-r] == m-r and least[m+r] == m+r), None)
        for periods, counts, first in ((1,'one_wave_misses','first_one_miss'),
                                       (2,'two_wave_misses','first_two_miss')):
            if nearest is None or nearest >= periods*w:
                d[counts] += 1
                if d[first] is None:
                    d[first] = e
        if nearest is None:
            d['no_pair'] += 1
        elif d['max_first_radius'] is None or nearest > d['max_first_radius']:
            d['max_first_radius'], d['max_at'] = nearest, e
    return stages.values()


def compare_420_track(limit):
    """Compare two fixed physical widths to the adaptive widths on E=420k."""
    maximum = 420*limit
    primes = primes_through(maximum)
    is_prime = bytearray(maximum+1)
    for p in primes:
        is_prime[p] = 1
    rules = ("fixed_210", "fixed_420", "adaptive_W", "adaptive_2W")
    result = {rule: dict(rule=rule, last_k=limit, misses=0, first_miss_k=None,
                         first_miss_E=None, nearest_at_first_miss=None, max_nearest=None,
                         first_k_at_max=None, no_pair=0) for rule in rules}
    w = 1
    source = 0
    for k in range(1, limit+1):
        m = 210*k
        while w*primes[source] <= m:
            w *= primes[source]
            source += 1
        # The midpoint is even. Both primes in any pair here are odd.
        r = next((r for r in range(1,m-1,2) if is_prime[m-r] and is_prime[m+r]), None)
        for rule,width in zip(rules,(210,420,w,2*w)):
            d = result[rule]
            if r is None or r >= width:
                d['misses'] += 1
                if d['first_miss_k'] is None:
                    d['first_miss_k'], d['first_miss_E'], d['nearest_at_first_miss'] = k, 2*m, r
            if r is None:
                d['no_pair'] += 1
            elif d['max_nearest'] is None or r > d['max_nearest']:
                d['max_nearest'], d['first_k_at_max'] = r, k
    return result.values()


def write_csv(data):
    rows = iter(data)
    first = next(rows)
    out = csv.DictWriter(sys.stdout, fieldnames=first.keys(), lineterminator="\n")
    out.writeheader()
    out.writerow(first)
    out.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("targets", nargs="*", type=int, help="Even targets at least 4")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--rows", type=int, help="Write all physical rows of this even target")
    mode.add_argument("--wave-windows", action="store_true",
                      help="Compare one and two centered wavelengths at the largest fitting primorial")
    mode.add_argument("--window-range", type=int, help="Tabulate the nearest pair at every even through LIMIT")
    mode.add_argument("--track-420", type=int, metavar="K", help="Compare fixed and adaptive widths on k=1..K")
    parser.add_argument("--owner-limit", type=int, default=19)
    parser.add_argument("--cofactor-limit", type=int, default=121)
    args = parser.parse_args()
    if args.track_420 is not None:
        if args.targets or args.track_420 < 1:
            parser.error("The 420 track takes a single positive multiplier limit.")
        write_csv(compare_420_track(args.track_420))
        return
    if args.targets and (args.rows is not None or args.window_range is not None):
        parser.error("Supply positional targets only for a summary or a wave-window comparison.")
    if min(args.owner_limit, args.cofactor_limit) < 0:
        parser.error("Limits must be nonnegative.")
    targets = args.targets
    if args.rows is not None:
        targets = [args.rows]
    elif args.window_range is not None:
        targets = [args.window_range]
    if not targets:
        targets = sorted(set(range(4, 842, 2)) |
                         {420*k+r for k in range(1, 33) for r in TRACKS} | {3_933_720})
        if args.wave_windows:
            boundaries = (4, 12, 60, 420, 4620, 60_060, 1_021_020)
            targets = sorted(set(targets) | {b+d for b in boundaries for d in (-2,0,2) if b+d >= 4})
    if any(e < 4 or e % 2 for e in targets):
        parser.error("Every target must be even and at least 4.")
    primes, least, greatest = factor_tables(max(targets))
    if args.rows is not None:
        data = full_rows(args.rows, least, greatest)
    elif args.window_range is not None:
        data = nearest_by_stage(args.window_range, primes, least)
    elif args.wave_windows:
        data = (wave_window(e, primes, least, periods) for e in targets for periods in (1, 2))
    else:
        data = (census(e, primes, least, greatest, args.owner_limit, args.cofactor_limit)
                for e in targets)
    write_csv(data)


if __name__ == "__main__":
    main()
