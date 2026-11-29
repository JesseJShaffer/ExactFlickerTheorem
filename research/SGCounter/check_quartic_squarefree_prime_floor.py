"""Replay the sharp and ramp-weighted prime ties using exact integer arithmetic."""

from bisect import bisect_right
from fractions import Fraction
from math import isqrt

from check_squarefree_owners import clear, divisor_rows, squarefree_sign


def check_frontier(a, primes, mu, ramp):
    y = isqrt(a)
    split = bisect_right(primes, y)
    rows = divisor_rows(primes[:split], a, lambda _: 1)
    addresses = []
    signed_count = [0]
    signed_first_moment = [0]
    for d, sign in rows:
        addresses.append(d)
        signed_count.append(signed_count[-1] + sign)
        signed_first_moment.append(signed_first_moment[-1] + sign * d)

    def kernel(c):
        j = bisect_right(addresses, a // c)
        return a * signed_count[j] - c * signed_first_moment[j]

    prime_rows = 0
    for q in primes[split:bisect_right(primes, a)]:
        value = kernel(q)
        prime_rows += value
        if a > 25 and 5 * q > a:
            if 2 * q > a:
                expected = a - q
            elif 3 * q > a:
                expected = q
            else:
                expected = 4 * q - a
            assert value == expected
    odd = sum(a - n for n in range(1, a + 1) if mu[n] == -1)
    all_squarefree = sum(a - n for n in range(1, a + 1) if mu[n])
    absorber = 0
    for d in range(1, y + 1):
        count = a // (d * d)
        absorber += mu[d] * (a * count - d * d * count * (count + 1) // 2)
    assert absorber == all_squarefree
    assert kernel(1) - prime_rows == all_squarefree - 2 * odd == ramp[a]
    return all_squarefree, odd, kernel(1), prime_rows, ramp[a]


def check_marked_sources(primes, mu, limit):
    factors = [tuple(p for p in primes[:bisect_right(primes, n)] if n % p == 0)
               for n in range(limit + 1)]
    omega = [len(row) for row in factors]
    prime_set = set(primes[:bisect_right(primes, limit)])
    for n in range(1, limit + 1):
        assert sum(mu[d] * omega[n // d] for d in range(1, n + 1) if n % d == 0
                   ) == int(n in prime_set)

    # Freeze each endpoint's source alphabet before examining physical copies.
    for x in range(1, limit + 1):
        head = primes[:bisect_right(primes, isqrt(x))]
        last = omega[:x + 1]
        for i, p in enumerate(head):
            updated = [0]
            for n in range(1, x + 1):
                marks = sum(all((n // q) % s for s in head[:i + 1]) for q in factors[n])
                assert marks == last[n] - (last[n // p] if n % p == 0 else 0)
                updated.append(marks)
            last = updated
        for n in range(1, x + 1):
            crossing = sum(q <= isqrt(x) < n // q and n // q in prime_set for q in factors[n])
            assert last[n] == int(n in prime_set) + crossing


def check_tents(mu, mertens, ramp):
    tested = 0
    for a in range(1, 21):
        for h in (1, 2, 3, 7, 12, 27):
            b = a + h
            for j in range(3 * h + 1):
                x = a + Fraction(j, 3)
                v = (x - a) / h
                base = int(x)
                f = ramp[base] + (x - base) * mertens[base]
                deviation = (1 - v) * ramp[a] + v * ramp[b] - f
                signed = absolute_envelope = 0
                for n in range(a + 1, b):
                    tent = min((1 - v) * (n - a), v * (b - n))
                    signed += mu[n] * tent
                    absolute_envelope += tent
                fraction = x - base
                exact = ((x - a) * (b - x) - fraction * (1 - fraction)) / 2
                assert deviation == signed and absolute_envelope == exact
                assert abs(deviation) <= exact <= Fraction(h * h, 8)
                tested += 1
    return tested


def check_cutoff_coefficient(mu, ramp):
    def coefficient(c):
        return sum(Fraction(mu[d], 2*d) * (1 - Fraction(d, c))**2 for d in range(1, c+1))

    assert coefficient(4) == Fraction(5, 24)
    assert coefficient(5) - coefficient(4) == -Fraction(1, 200)
    for c in range(1, 151):
        derivative = sum(mu[d] * (1 - Fraction(d, c)) for d in range(1, c+1)) / c**2
        assert derivative == Fraction(ramp[c], c**3)


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for replay")
    anchors = [420 * m**4 for m in range(1, 6)]
    primes = []
    for n in range(2, anchors[-1] + 1):
        if clear(n, primes):
            primes.append(n)
    mu = [0] + [squarefree_sign(n, primes) for n in range(1, anchors[-1] + 1)]
    mertens, ramp = [0], [0]
    for sign in mu[1:]:
        ramp.append(ramp[-1] + mertens[-1])
        mertens.append(mertens[-1] + sign)
    check_marked_sources(primes, mu, 150)
    check_cutoff_coefficient(mu, ramp)
    print("marked-source update and square-cutoff classification: 150 complete prefixes")
    print("fixed-ratio coefficients: 5/24 and -1/200; 150 derivative checks")
    print("rational interpolation points:", check_tents(mu, mertens, ramp))
    print("A,all_squarefree_ramp,odd_species_ramp,head_kernel,large_prime_sum,signed_ramp")
    for a in sorted(set(range(1, 151)) | set(anchors)):
        row = check_frontier(a, primes, mu, ramp)
        if a in anchors:
            print(",".join(map(str, (a, *row))))


if __name__ == "__main__":
    main()
