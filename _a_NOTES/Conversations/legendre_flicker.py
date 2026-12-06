"""Exact Legendre Flicker on the integers strictly between consecutive squares."""
import argparse
from fractions import Fraction
from math import isqrt


def cube_root_floor(n):
    low, high = 0, 1
    while high**3 <= n:
        high *= 2
    while high - low > 1:
        middle = (low + high) // 2
        if middle**3 <= n:
            low = middle
        else:
            high = middle
    return low


def prime_bank(n):
    return [m for m in range(2, n + 1)
            if all(m % divisor for divisor in range(2, isqrt(m) + 1))]


def head_clear(lower, upper, head):
    """Physical integers in (lower, upper] after the head pulses."""
    remaining = set(range(lower + 1, upper + 1))
    for p in head:
        first = (lower // p + 1) * p
        remaining.difference_update(range(first, upper + 1, p))
    return remaining


def flicker(n):
    if n < 2:
        raise ValueError("Use N >= 2. The exceptional first shell contains 2 and 3.")
    lower, upper = n*n, n*n + 2*n
    z = cube_root_floor(upper)
    bank = prime_bank(n)
    head = [p for p in bank if p <= z]
    clear = head_clear(lower, upper, head)
    owners = {}
    for p in bank:
        if p <= z:
            continue
        for q in head_clear(lower // p, upper // p, head):
            address = p*q
            assert z < p <= n < q < (z + 1)**2
            assert address in clear and address not in owners
            owners[address] = (p, q)
    return z, clear, owners, clear.difference(owners)


def catalan(address):
    return Fraction((0, 1, 0, -1)[address % 4], address**2)


def prime_oracle(limit):
    """Independent ordinary Eratosthenes sieve, used only by --check."""
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            first = p*p
            flags[first::p] = bytes(len(range(first, limit + 1, p)))
    return flags


def check():
    last = 256
    truth = prime_oracle(last*last + 2*last)
    for n in range(2, last + 1):
        lower, upper = n*n, n*n + 2*n
        z, clear, owners, primes = flicker(n)
        assert z**3 <= upper < (z + 1)**3
        assert prime_bank(n) == [p for p in range(2, n + 1) if truth[p]]
        assert primes == {m for m in range(lower + 1, upper + 1) if truth[m]}
        for m, (p, q) in owners.items():
            assert m == p*q and truth[p] and truth[q]
            assert catalan(m) == catalan(p)*catalan(q)
        expected_clear = {m for m in range(lower + 1, upper + 1)
                          if all(m % r for r in range(2, z + 1))}
        assert clear == expected_clear
        for d in range(2, n + 1):
            phase = (-lower) % d
            assert (phase - (2*n + 1)) % d == (-(n + 1)**2) % d
    z, clear, owners, primes = flicker(10)
    assert owners == {115: (5, 23), 119: (7, 17)}
    assert primes == {101, 103, 107, 109, 113}
    def strikes(d):
        return 120 // d - 100 // d
    head_count = strikes(1) - strikes(2) - strikes(3) + strikes(6)
    composite_cap = sum(strikes(p) - strikes(2*p) for p in (5, 7))
    assert head_count - composite_cap == 3 <= len(primes)
    print("PASS: 255 shells N=2..256, exact prime and head supports, owners,")
    print("      Catalan products, phase handoff, N=10 raw-period lower bound.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("N", type=int, nargs="?", default=10)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        z, clear, owners, primes = flicker(args.N)
        print("N =", args.N, "  cube cutoff =", z, "  head-clear count =", len(clear))
        print("P-2 owners (address: (p,q)) =", dict(sorted(owners.items())))
        print("P-A prime addresses =", sorted(primes))
        print("P-A prime offsets =", [m - args.N**2 for m in sorted(primes)])
        print("P-A count =", len(primes))
        print("P-A signed Catalan mass =", sum(map(catalan, primes), Fraction()))
