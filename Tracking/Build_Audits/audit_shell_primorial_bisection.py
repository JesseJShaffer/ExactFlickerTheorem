"""Replay post-primorial bisection, LPF strikes, and same-shell mirrored heads."""

from bisect import bisect_right
from math import gcd, isqrt

from audit_goldbach_signed_track_regression import prime_interval


def sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p + 1)
    return flags


def source_primes(stop):
    return [n for n in range(2, stop+1)
            if all(n % d for d in range(2, isqrt(n)+1))]


def strike_rows(clear, lo, hi, sources):
    for p in sources:
        first = max(p*p, ((lo+p-1)//p)*p)
        if first < hi:
            clear[first-lo::p] = bytes((hi-1-first)//p+1)


def tail_rail(n):
    return (11, 1, 7, 5, 7, 1)[(n+1) % 6]


def promoted_halves():
    wave = 2
    for q in (3, 5, 7, 11, 13, 17, 19):
        half = (q-1)//2
        inv = pow(wave, -1, q)
        phases = 0
        bounds = [half, half]
        for a in range(1, wave):
            if gcd(a, wave) != 1:
                continue
            phases += 1
            strike = (-a*inv) % q
            for side, start in enumerate((1, half+1)):
                indices = range(start, start+half)
                expected = [j for j in indices if j != strike]
                actual = [j for j in indices if gcd(a+j*wave, wave*q) == 1]
                assert actual == expected
                bounds[side] = min(bounds[side], len(actual))
        assert min(bounds) >= half-1
        print(f"W={wave} q={q} cut={(half+1)*wave} old_phases={phases} "
              f"minimum_promoted_copies_per_phase={bounds}")
        wave *= q


def shell_audit(limit):
    primes = source_primes(limit)
    oracle = sieve((limit+1)**2)
    waves, wave = [], 1
    for p in primes:
        wave *= p
        if wave > limit:
            break
        if wave >= 6:
            waves.append(wave)
    shells_with_match = 0
    shells_with_pair = 0
    empty_matches = []
    row_count = tail_count = matches = protected_pairs = predicted_primes = 0
    first_both_sides = None
    for n in range(1, limit+1):
        lo, hi = n*n+1, (n+1)**2
        cutoff = n+1-isqrt(2*n+3)
        clear = bytearray(b"\x01") * (hi-lo)
        cut_index = bisect_right(primes, cutoff)
        strike_rows(clear, lo, hi, primes[:cut_index])
        head = clear.copy()
        strike_rows(clear, lo, hi, primes[cut_index:bisect_right(primes, n)])
        assert len(clear) == 2*n and clear == oracle[lo:hi]
        row_count += len(clear)
        if n < 5:
            continue
        bad_rail = tail_rail(n)
        losers = [a for a in range(lo | 1, hi, 2) if head[a-lo] and not clear[a-lo]]
        assert all(a % 12 == bad_rail for a in losers)
        tail_count += len(losers)

        # Select a wave and center using only N, before inspecting either head.
        wave = waves[max(0, bisect_right(waves, n//2)-1)]
        center = ((n*(n+1) + wave//2)//wave)*wave
        matched = both_safe = 0
        chosen = set()
        for a in range(max(lo, 2*center-hi+1) | 1, min(center, hi), 2):
            b = 2*center-a
            if not head[a-lo] or not head[b-lo]:
                continue
            matched += 1
            pick = b if a % 12 == bad_rail else a
            assert pick not in chosen and oracle[pick]
            chosen.add(pick)
            if a % 12 != bad_rail and b % 12 != bad_rail:
                assert oracle[a] and oracle[b] and a+b == 2*center
                both_safe += 1
            elif first_both_sides is None and (not oracle[a] or not oracle[b]):
                first_both_sides = (n, wave, center, a, b, pick)
        assert len(chosen) == matched <= sum(clear)
        if not matched:
            empty_matches.append(n)
        shells_with_match += bool(matched)
        shells_with_pair += bool(both_safe)
        matches += matched
        protected_pairs += both_safe
        predicted_primes += sum(head[i] for i in range(len(head)) if (lo+i) % 12 != bad_rail
                                and (lo+i) % 2)
    print(f"Full shell N=1..{limit}: oracle agrees at all {row_count} physical addresses.")
    print(f"N=5..{limit}: {tail_count} late composite addresses, all on the predicted mod-12 "
          f"rail; {predicted_primes} odd head rows off that rail.")
    print(f"Predetermined centers: {shells_with_match}/{limit-4} shells had a matched head; "
          f"{matches} distinct-arm selections; empty shell indices {empty_matches}.")
    print(f"Both arms off the tail rail: {protected_pairs} certified pairs at the selected centers "
          f"across {shells_with_pair}/{limit-4} shells.")
    print(f"First reflected prime/composite example (N,W,B,a,b,pick)={first_both_sides}.")
    witness = [n for n in range(101, 121) if oracle[n]]
    assert witness == [101, 103, 107, 109, 113] and oracle[120] == 0
    print(f"W=30, q=7, cut=120, shell N=10: primes below cut {witness}; "
          "the upper child contains only 120.")


def extension_seams():
    wave = 30
    for q in (7, 11, 13, 17, 19, 23, 29, 31):
        center = (q+1)//2*wave
        n = isqrt(center)
        lo, hi = n*n+1, (n+1)**2
        cutoff = n+1-isqrt(2*n+3)
        head = bytearray(b"\x01") * (hi-lo)
        sources = sieve(cutoff)
        strike_rows(head, lo, hi, (p for p, pp in enumerate(sources) if pp))
        prime = prime_interval(lo, hi-1)
        pairs = protected = 0
        for a in range(max(lo, 2*center-hi+1) | 1, center, 2):
            b = 2*center-a
            if not head[a-lo] or not head[b-lo]:
                continue
            pairs += 1
            pick = b if a % 12 == tail_rail(n) else a
            assert prime(pick)
            if a % 12 != tail_rail(n) and b % 12 != tail_rail(n):
                assert prime(a) and prime(b)
                protected += 1
        print(f"Stage split W={wave} q={q}: B={center} N={n} "
              f"matched_heads={pairs} both_protected={protected}")
        wave *= q


if __name__ == "__main__":
    promoted_halves()
    shell_audit(2500)
    extension_seams()
