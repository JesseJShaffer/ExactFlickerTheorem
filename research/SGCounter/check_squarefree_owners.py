"""Replay the signed first-owner and primorial identities against physical addresses."""

from bisect import bisect_right
from math import factorial, isqrt, prod

from check_split_window import clear


def squarefree_sign(n, sources):
    """Read prime powers from their quotient pulses, keeping the original integer."""
    rest = n
    sign = 1
    for p in sources:
        if p * p > rest:
            break
        if rest // p == (rest - 1) // p:
            continue
        rest //= p
        if rest % p == 0:
            return 0
        sign = -sign
    return -sign if rest > 1 else sign


def divisor_rows(sources, limit, character):
    rows = [(1, 1)]
    for p in sources:
        rows.extend([(d * p, -weight * character(p)) for d, weight in rows
                     if d * p <= limit])
    return sorted(rows)


def verify(x, primes, mu, char):
    y = isqrt(x)
    small = primes[:bisect_right(primes, y)]
    available = primes[:bisect_right(primes, x)]
    prime_mass = sum(char(p) for p in available)
    lower_owner_mass = upper_band = 0
    for p in small:
        local = 0
        for c in range(p + 1, x // p + 1):
            if all(c % d for d in small if d <= p):
                local -= char(p) * char(c) * mu[c]
        lower_owner_mass += local
        if p**3 > x:
            upper_band += local
            assert local == char(p) * sum(char(q) for q in available
                                           if p < q <= x // p)
    mertens = [0]
    for n in range(1, x + 1):
        mertens.append(mertens[-1] + char(n) * mu[n])
    assert mertens[x] == 1 - prime_mass + lower_owner_mass

    # Rebuild the smooth part independently by signed, increasing-prime products.
    rows = divisor_rows(small, x, char)
    smooth = sum(weight for _, weight in rows)
    big_rows = -sum(char(p) * mertens[x // p] for p in available if p > y)
    assert smooth + big_rows == mertens[x]

    # Replay a short initial alphabet, including physically incomplete divisor sets.
    anchor_primes = [p for p in (2, 3, 5, 7) if p <= y]
    wave = prod(anchor_primes)
    divisors = divisor_rows(anchor_primes, x, char)
    positions = [d for d, _ in divisors]
    partial = [0]
    for _, weight in divisors:
        partial.append(partial[-1] + weight)
    rough_total = 0
    for b in range(1, x + 1):
        if any(b % p == 0 for p in anchor_primes):
            continue
        rough_total += mu[b] * char(b) * partial[bisect_right(positions, x // b)]
    assert rough_total == mertens[x]
    # At each new prime, compare the clipped divisor update at exact copy boundaries.
    for p in (11, 13):
        extended = divisor_rows(anchor_primes + [p], x, char)
        cutoffs = {x, x // p, min(x, wave), min(x, wave * p)}
        for t in cutoffs:
            expected = partial[bisect_right(positions, t)]
            expected -= char(p) * partial[bisect_right(positions, t // p)]
            assert expected == sum(weight for d, weight in extended if d <= t)
    for q in available[bisect_right(primes, y):]:
        # Last physical multiple in the row, at the simultaneous wave and quotient cut.
        cofactor, remainder = divmod(x, q)
        t_wave, r_slot = divmod(x, wave)
        assert wave * t_wave + r_slot == q * cofactor + remainder
        if x // q == 2:
            assert -char(q) * mertens[2] == -char(q) * (1 - char(2))
    return prime_mass, upper_band, smooth, big_rows, mertens[x]


def verify_shell(k, primes, mu, char):
    low, stop = k * k, (k + 1)**2
    length = stop - low
    def copies(n):
        return max(0, min(length, stop - n))

    small_count = bisect_right(primes, k)
    rows = divisor_rows(primes[:small_count], stop - 1, char)
    smooth_mass = sum(weight * copies(d) for d, weight in rows)
    prime_mass = 0
    for c in range(1, k + 1):
        end = bisect_right(primes, (stop - 1) // c)
        prime_mass += mu[c] * char(c) * sum(char(q) * copies(c*q)
                                           for q in primes[small_count:end])
    numerator = smooth_mass - prime_mass
    current = sum(char(n) * mu[n] for n in range(1, low))
    prefix_total = 0
    for n in range(low, stop):
        current += char(n) * mu[n]
        assert abs(length * current - numerator) <= length * k
        prefix_total += current
    assert prefix_total == numerator


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for certificate replay")
    anchors = [prod((2, 3, 5, 7, 11)), prod((2, 3, 5, 7, 11, 13)), factorial(7), factorial(8)]
    targets = sorted(set(range(1, 257)) | {h+d for h in anchors for d in (-1, 0, 1)}
                     | {k*k+d for k in (19, 29, 53, 97) for d in (-1, 0, 1)})
    primes = []
    for n in range(2, max(targets) + 1):
        if clear(n, primes):
            primes.append(n)
    mu = [0] + [squarefree_sign(n, primes) for n in range(1, max(targets) + 1)]
    characters = {
        "principal": lambda n: 1,
        "chi_-4": lambda n: (0, 1, 0, -1)[n % 4],
        "chi_-7": lambda n: (0, 1, 1, -1, 1, -1, -1)[n % 7],
    }
    print("X,character,prime_mass,outer_semiprime_mass,smooth_mass,large_gpf_mass,M")
    for x in targets:
        for name, char in characters.items():
            receipt = verify(x, primes, mu, char)
            if x in (100, 210, 2310, 30030, 40320):
                print(",".join(map(str, (x, name, *receipt))))
    print(f"Verified {len(targets)} endpoints and {len(characters)} weights through {max(targets)}.")
    shells = (1, 2, 3, 4, 5, 6, 7, 10, 14, 19, 31, 53, 97, 127, 199)
    for k in shells:
        for char in characters.values():
            verify_shell(k, primes, mu, char)
    print(f"Verified {len(shells)} complete square shells in all three weights.")


if __name__ == "__main__":
    main()
