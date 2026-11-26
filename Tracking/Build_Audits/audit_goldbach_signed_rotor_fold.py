"""Replay the signed owner and V4 rotor consumers on physical Goldbach rows."""

import json
import sys
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path

from audit_legendre_factor_geometry import segmented_species
from audit_legendre_void_rails import cube_floor, least_factors, wave_primes


PROJECT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PROJECT / "Python" / "signed_extension_audit"))
from verify_native_omega_v4 import classify_signed_pven_exact, rotor_of


def factor_arrays(limit):
    """Compute multiplicity and repeated-square flags from a separate Eratosthenes sieve."""
    least = least_factors(limit)
    depth, repeats = bytearray(limit + 1), bytearray(limit + 1)
    for n in range(2, limit + 1):
        p = least[n] or n
        q = n // p
        depth[n] = depth[q] + 1
        repeats[n] = repeats[q] or q % p == 0
    return least, depth, repeats


def cutoffs(least, depth, repeats, phases):
    result = []
    for z, eligible in ((5, (7, 11, 13, 17, 19)), (13, (17, 19, 23, 29, 31))):
        lower = eligible[0] ** 5
        top = prod(eligible)
        first = squarefree_first = None
        rough_rows = squarefree_rows = 0
        for n in range(2, top + 1):
            p = least[n] or n
            if p <= z:
                continue
            rough_rows += 1
            squarefree_rows += not repeats[n]
            if least[n] and phases[depth[n]] == 1:
                if first is None:
                    first = n
                if not repeats[n]:
                    assert squarefree_first is None and n == top
                    squarefree_first = n
        assert (first, squarefree_first) == (lower, top)
        result.append(dict(head=z, fifth_power=first, five_distinct=squarefree_first,
                           rough_rows_inclusive=rough_rows, squarefree_rows_inclusive=squarefree_rows))
    return result


def signed_bands(limit, least):
    channels = wave_primes(isqrt(limit))
    signed, totals = set(), Counter()
    for x in range(-limit, limit + 1):
        owners = [p for p in channels if classify_signed_pven_exact(p, x) == "ownedPvenTailHit"]
        n = abs(x)
        assert owners == ([least[n]] if least[n] else [])
        if owners:
            signed.add(x)
            totals["BP1" if owners[0] <= 13 else "BP2"] += 1
        else:
            totals["origin" if n == 0 else "unit" if n == 1 else "prime"] += 1
    assert sum(totals.values()) == 2 * limit + 1
    return signed, totals


def fold_census(limit, least, depth, repeats, phases, signed):
    primes = set(wave_primes(limit))
    assert primes == {n for n in range(2, limit + 1) if not least[n]}
    head = wave_primes(13)
    earlier = {q: [p for p in primes if p < q] for q in wave_primes(isqrt(limit))}
    flag = {n for n in range(2, limit + 1)
            if all(classify_signed_pven_exact(p, n) != "ownedPvenTailHit" for p in head)
            and not repeats[n] and phases[depth[n]] == 1}
    assert flag == primes
    rails = {}
    for E in range(4, limit + 1, 2):
        rows = range(2, E // 2 + 1)
        direct = {a for a in rows if a in primes and E - a in primes}
        assert direct == {a for a in rows if a in flag and E - a in flag}
        assert direct == {a for a in rows if -a not in signed and E - a not in signed}
        same_owner = 0
        for a in rows:
            q, other = least[a], E - a
            if q:
                predicted = E % q == 0 and q < other and all(other % p for p in earlier[q])
                assert predicted == (least[other] == q)
                same_owner += predicted and a != other
        counts = rails.setdefault(E % 12, Counter())
        counts.update(targets=1, rows=len(rows), pairs=len(direct), midpoint=int(E // 2 in direct),
                      same_owner_off_diagonal=same_owner)
    return rails


def physical_roots(limit):
    wheel = {a for a in range(30) if gcd(a, 30) == 1}
    tiers, kept = Counter(), Counter()
    for E in range(4, limit + 1, 2):
        immune = wheel - {(E - a * a) % 30 for a in wheel}
        size = 8 if E % 6 == 4 else 7 if E % 5 in (1, 4) else 6
        roots = {a for a in wheel if (E - a * a) % 30 in wheel}
        assert len(roots) == 4 * (8 - len(immune)) and len(immune) == size
        wing = range(isqrt(E // 2) + 1, isqrt(E - 3) + 1)
        direct = [t for t in wing if gcd(t, 30) == gcd(E - t*t, 30) == 1]
        assert direct == [t for t in wing if t % 30 in roots]
        if E == 66:
            assert direct == [7] and E - 7*7 == 17
        tiers[size] += 1
        kept[size] += len(direct)
    return dict(targets=tiers, physical_root_hits=kept)


def mixed_owner_frames(s, width):
    """Compare a segmented shell with prime products generated entirely below the shell."""
    M = s * (s + 1)
    z = cube_floor((s + 1)**2 - 1)
    start, end = M - width, M + width
    base = s*s + 1
    least, _, _, _ = segmented_species(s)
    primes = set(wave_primes(end // (z + 1)))
    placed = {}
    for q in sorted(p for p in primes if z < p <= s):
        for r in range((start + q - 1) // q, end // q + 1):
            if r in primes:
                assert r > s and q*r not in placed
                placed[q*r] = (q, r)
    direct = {a for a in range(start, M) if z < least[a-base] <= s
              and z < least[2*M-a-base] <= s}
    doubled = {a for a in placed if a < M and 2*M-a in placed}
    assert direct == doubled
    frames, common = {}, 0
    for a in sorted(doubled):
        (q, r), (h, l) = sorted((placed[a], placed[2*M-a]))
        if q == h:
            assert (2*M) % q == 0 and r + l == (2*M) // q
            common += 1
            continue
        assert q < h <= s < l < r
        m, n = (q+h)//2, (l+r)//2
        u, v = (h-q)//2, (r-l)//2
        delta = m*n-M
        assert (m-u, m+u, n-v, n+v) == (q,h,l,r)
        assert u*v == delta and abs(m*v-n*u) == M-a
        assert 2*m < 2*M and 2*n < 2*M and m+n > 2*width
        assert (m,n) not in frames
        frames[m,n] = (u,v)
        guess = isqrt(m*delta//n)
        possible = [(j,delta//j) for j in (guess,guess+1)
                    if j and delta%j == 0 and abs(m*(delta//j)-n*j) <= width]
        assert possible == [(u,v)]
    return dict(shell=s, width=width, double_hits=len(doubled), same_owner=common,
                distinct_owner_frames=len(frames), first=next(iter(frames.items()), None))


def main():
    least, depth, repeats = factor_arrays(17*19*23*29*31)
    phases = [rotor_of(k)[1] for k in range(max(depth) + 1)]
    assert phases[depth[27]] == phases[depth[125]] == -1 and 27 + 125 == 152
    assert not repeats[105] and not repeats[165] and 105 + 165 == 270
    assert phases[depth[105]] == phases[depth[165]] == -1
    signed, ledger = signed_bands(6000, least)
    result = dict(cutoffs=cutoffs(least, depth, repeats, phases),
                  signed_carrier_6000=ledger,
                  even_rails=fold_census(6000, least, depth, repeats, phases, signed),
                  square_tiers=physical_roots(6000),
                  mixed_frames=[mixed_owner_frames(33,30), mixed_owner_frames(100000,30030)])
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
