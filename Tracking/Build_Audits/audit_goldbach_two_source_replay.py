"""Check clipped prefix-copy counts against independent factor tests. Standard library only."""

import json
from math import gcd, isqrt, prod


def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p, flag in enumerate(flags) if flag]


def base_residue(even, wave):
    return next(
        r for r in range(wave)
        if gcd(r, wave) == 1 and gcd(even - r, wave) == 1
    )


def check_centered_replay(middle, wave, q, h, shell=None):
    primes = primes_through(h)
    radius = prod(p for p in primes if p < q and middle % p)
    start = middle - radius - wave * (q * h - 1)
    assert gcd(start, wave) == gcd(2 * middle - start, wave) == 1
    assert 1 <= radius <= wave and start >= middle - wave * q * h
    double = 0
    for j in range(q * h):
        a = start + j * wave
        b = 2 * middle - a
        assert h < a < middle < b
        if shell is not None:
            assert shell**2 < a and b < (shell + 1)**2
        left = next((p for p in primes if a % p == 0), None)
        right = next((p for p in primes if b % p == 0), None)
        assert left in (None, q, h) and right in (None, q, h)
        double += left is not None and right is not None
    even = 2 * middle
    expected = (h + (q - 1 if even % h == 0 else 0) if even % q == 0
                else q if even % h == 0 else 2)
    assert double == expected
    return double


def test_centered_replays():
    # At W=30 the first midpoint allowed by the scalar theorem is 2322.
    seen = {check_centered_replay(m, 30, 7, 11) for m in range(2322, 4632)}
    assert seen == {2, 7, 11, 17}
    shells = []
    for wave, q, h in [(2, 3, 5), (6, 5, 7), (30, 7, 11), (210, 11, 13),
                       (2310, 13, 17), (30030, 17, 19)]:
        s = wave * q * h + 1
        count = check_centered_replay(s * (s + 1), wave, q, h, shell=s)
        shells.append(dict(W=wave, q=q, h=h, first_shell=s, double_hits=count))
    return dict(first_midpoint=2322, last_midpoint=4631, midpoints=2310,
                compared_midpoint_rows=2310 * 77, counts=sorted(seen), first_shells=shells)


def test_two_clocks():
    # Every target phase of each odd two-clock period occurs once.
    profiles = [(2, 3, 5), (6, 5, 7), (30, 7, 11), (210, 11, 13),
                (2310, 13, 17), (30030, 17, 19)]
    targets = rows = 0
    sharp = None
    rails = set()
    for wave, q, h in profiles:
        sources = primes_through(h)
        period = q * h
        for k in range(period):
            even = 4 * wave * period + 2 * k
            residue = base_residue(even, wave)
            start = wave * period + residue
            if even % q == 0:
                predicted = h + (q - 1 if even % h == 0 else 0)
            else:
                predicted = q if even % h == 0 else 2
            doubles = 0
            clear = []
            for j in range(period):
                a = start + j * wave
                b = even - a
                assert h < a <= b
                left = next((p for p in sources if a % p == 0), None)
                right = next((p for p in sources if b % p == 0), None)
                assert left in (None, q, h) and right in (None, q, h)
                direct = left is not None and right is not None
                assert direct == (
                    (a % q == 0 or a % h == 0) and
                    (a % q == even % q or a % h == even % h)
                )
                doubles += direct
                clear.append(left is None and right is None)
            assert doubles == predicted
            if q >= 5:
                wrapped = clear + clear[:4]
                for j in range(period):
                    assert any(wrapped[j:j + 5])
                    if sharp is None and not any(wrapped[j:j + 4]) and j + 4 < period:
                        sharp = dict(E=even, W=wave, q=q, h=h, start=start + j * wave,
                                     first_clear_copy=4)
            rails.add(even % 12)
            targets += 1
            rows += period
    assert sharp is not None and rails == set(range(0, 12, 2))
    return dict(target_phases=targets, compared_rows=rows, rails=sorted(rails),
                four_blocked_copies=sharp)


def clipped_strikes(even, start, wave, copies, prime):
    inverse = pow(wave, -1, prime)
    first_hits = {(-start * inverse) % prime, ((even - start) * inverse) % prime}
    mask = 0
    for first in first_hits:
        for j in range(first, copies, prime):
            mask |= 1 << j
    return mask


def charge_strikes(even, start, wave, copies, primes):
    ceiling = isqrt(even - start)
    masks = []
    raw = one = two = adaptive = previously_hit = 0
    for p in primes:
        if p > ceiling:
            break
        if wave % p == 0:
            continue
        mask = clipped_strikes(even, start, wave, copies, p)
        if not mask:
            continue
        raw += mask.bit_count()
        # Each selected comparison is with a strictly smaller prime. Keep the
        # lowest one on equal scores for a reproducible choice of parents.
        rest = mask
        for level in (1, 2):
            if rest and masks:
                best = max(masks, key=lambda prior: (rest & prior).bit_count())
                rest &= ~best
            if level == 1:
                one += rest.bit_count()
            else:
                two += rest.bit_count()
        if p < copies:
            adaptive += (mask & ~previously_hit).bit_count()
        else:
            assert mask.bit_count() <= (1 if even % p == 0 else 2)
            assert rest == mask & ~previously_hit
            adaptive += rest.bit_count()
        previously_hit |= mask
        masks.append(mask)
    return raw, one, two, adaptive


def is_prime(n, primes):
    if n < 2:
        return False
    for p in primes:
        if p * p > n:
            break
        if n % p == 0:
            return False
    return True


def compare_strip(even, copies, primes, wave=30, residue=None):
    middle = even // 2
    if residue is None:
        residue = base_residue(even, wave)
    last = middle - (middle - residue) % wave
    start = last - (copies - 1) * wave
    assert start >= 2 and gcd(start, wave) == gcd(even - start, wave) == 1
    raw, one, two, adaptive = charge_strikes(even, start, wave, copies, primes)
    prime_rows = []
    for j in range(copies):
        lower = start + j * wave
        if is_prime(lower, primes) and is_prime(even - lower, primes):
            prime_rows.append(lower)
    # No prime seed lies in a tested tail channel in these physical clips.
    assert start > isqrt(even - start)
    assert copies - adaptive == len(prime_rows) and adaptive <= two <= one <= raw
    return dict(E=even, rail=even % 12, W=wave, residue=residue, copies=copies, start=start,
                sqrt_tail=isqrt(even - start), raw_cost=raw, one_prior_cost=one,
                two_prior_cost=two, adaptive_cost=adaptive, actual_pairs=len(prime_rows),
                first_pair=[prime_rows[0], even - prime_rows[0]] if prime_rows else None)


def compare_all_phases(even, copies, primes, wave=30):
    rows = [
        compare_strip(even, copies, primes, wave, r)
        for r in range(wave) if gcd(r, wave) == gcd(even - r, wave) == 1
    ]
    first = even // 2 + 1 - wave * copies
    assert all(first <= row["start"] < first + wave for row in rows)
    floors = {}
    for cost in ("raw_cost", "one_prior_cost", "two_prior_cost", "adaptive_cost"):
        floors[cost] = sum(max(0, copies - row[cost]) for row in rows)
    return dict(E=even, starting_address=first, last_address=even // 2,
                base_residues=[row["residue"] for row in rows], floors=floors,
                actual_pairs=sum(row["actual_pairs"] for row in rows),
                best_two_prior_residue=max(rows, key=lambda row: -row["two_prior_cost"])["residue"])


def main():
    shell = 1_000_000
    center = shell * (shell + 1)
    primes = primes_through(isqrt(center + 6000) + 1)
    small = [compare_strip(e, 16, primes) for e in range(4200, 12001, 2)]
    large = [compare_strip(2 * center + d, 64, primes) for d in range(0, 12, 2)]
    all_phases = [compare_all_phases(row["E"], 64, primes) for row in large]
    for row in large:
        assert shell**2 < row["start"] and row["E"] - row["start"] < (shell + 1)**2
    costs = ("raw_cost", "one_prior_cost", "two_prior_cost", "adaptive_cost")
    summary = {name: sum(row[name] < row["copies"] for row in small) for name in costs}
    summary["tested_targets"] = len(small)
    summary["with_prime_pair"] = sum(bool(row["actual_pairs"]) for row in small)
    summary["first_two_prior_miss_with_pair"] = next(
        (row for row in small if row["two_prior_cost"] >= row["copies"] and row["actual_pairs"]), None
    )
    print(json.dumps(dict(two_clock_periods=test_two_clocks(), centered_replay=test_centered_replays(),
                          small_strips=summary,
                          open_square_shell=shell, large_strips=large,
                          large_all_phases=all_phases), indent=2))


if __name__ == "__main__":
    main()
