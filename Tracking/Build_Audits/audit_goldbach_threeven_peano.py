"""Independent integer replay of the factorial separator and Threeven Peano steps."""

from collections import Counter
from math import factorial, isqrt, prod


def primes_through(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes(len(range(p * p, limit + 1, p)))
    return prime


def check_factorial_bands(prime):
    cases = 0
    for p, order_max in ((5, 7), (7, 5)):
        divisors = [q for q in range(2, p) if prime[q]]
        for k in range(3, order_max + 1):
            lo, hi = p ** (k - 1), p**k
            fac = factorial(lo - 1)
            tested = 0
            for n in range(lo, hi):
                if all(n % q for q in divisors):
                    assert bool(fac % n) == bool(prime[n]), (p, k, n)
                    tested += 1
            cases += tested
            print(f"p={p}, k={k}, all {tested} rough inputs passed in [{lo}, {hi})")
    assert factorial(8) % 25 == 20 and factorial(5) % 25 and factorial(10) % 25 == 0
    print(f"Factorial band checks: {cases} rough inputs, with multiplicity across bands.")


def check_routes(prime):
    anchors = [3, 5, 7, 11, 13]
    for odd in range(1, 12, 2):
        assert all(any((odd - c) % 12 in (r, s) for c in anchors)
                   for r in range(0, 12, 2) for s in range(r + 2, 12, 2))
    for n in range(9, 1002, 2):
        c = {1: 7, 3: 3, 5: 5}[n % 6]
        e = n - c
        assert e >= 6 and e % 6 == 0
        assert any(prime[a] and prime[e - a] for a in range(3, e // 2 + 1, 2))
    assert 3 + 23 + 215959 == 215985 and all(prime[p] for p in (3, 23, 215959))
    assert all(not prime[x] for x in (63, 123, 121, 119)) and prime[13] and prime[113]
    def pairs(e):
        return {(a, e - a) for a in range(2, e // 2 + 1) if prime[a] and prime[e - a]}

    assert pairs(38) == {(7, 31), (19, 19)}
    assert pairs(40) == {(3, 37), (11, 29), (17, 23)}


def check_peano_steps(prime, start, stop):
    lowers = [p for p in range(3, 8598, 2) if prime[p]]
    population = Counter()
    worst = {}
    max_replay = (0, 0)
    for e in range(start, stop, 2):
        anchor = e - 3
        while not prime[anchor]:
            anchor -= 2
        initial = e - anchor
        s = (initial - 3) // 2
        is_threeven = e % 6 == 0
        assert (s % 3 == anchor % 3) == is_threeven
        for a in lowers:
            if prime[e - a] and prime[e - 6 - a]:
                break
        else:
            raise AssertionError(f"No retained lower for {e}")
        j = (a - initial) // 2
        assert j >= 0 and a == 3 + 2 * (s + j) and anchor - 2 * j == e - a
        rail = e % 12
        worst[rail] = max(worst.get(rail, (0, 0)), (a, e))
        population[rail] += 1
        if is_threeven and not (prime[initial] or prime[e - 5] or prime[e - 7]):
            population["residual"] += 1
            max_replay = max(max_replay, (j, e))
    assert sum(population[r] for r in range(0, 12, 2)) == 255255
    assert population[0] == 42543 and population[6] == 42542
    assert max(worst.values())[0] == 8597 and max(worst[0], worst[6])[0] == 3011
    print(f"Threeven rails in [{start}, {stop}): {population[0]} on E0, {population[6]} on E6")
    for rail in range(0, 12, 2):
        print(f"E{rail} had {population[rail]} targets; largest least retained lower (prime, target): {worst[rail]}")
    print(f"Threevens after the initial offset and 5/7 screens: {population['residual']} targets")
    print(f"Largest backward index for their least retained lower (j, target): {max_replay}")


if __name__ == "__main__":
    primorial = prod((2, 3, 5, 7, 11, 13, 17))
    start, stop = 26 * primorial, 27 * primorial
    prime = primes_through(stop)
    check_routes(prime)
    check_factorial_bands(prime)
    check_peano_steps(prime, start, stop)
