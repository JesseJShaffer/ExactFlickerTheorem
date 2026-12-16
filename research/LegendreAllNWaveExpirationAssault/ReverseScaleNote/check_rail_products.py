"""Run with python3 -B. Check the two shifted products using exact integers."""
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "FLogPLogGLogCurves"))
from probe_curves import pulse, selector

LIMIT = 10_000
RESIDUES = {1: (0, 0), 5: (0, 3), 7: (4, 0), 11: (4, 3)}


def prime_bank(limit):
    bank = []
    for x in range(2, limit + 1):
        wave, slot = divmod(x, 12)
        if all(selector(12, p, 0, wave, slot) for p in bank if p*p <= x):
            bank.append(x)
    assert bank == [x for x in range(2, limit + 1)
                    if all(x % d for d in range(2, isqrt(x) + 1))]
    return bank


def check_prime(p):
    a = b = 1
    gaussian = eisenstein = 0
    for j in range(1, p):
        u = j*j + 1
        v = u + j
        gaussian += pulse(u, p)
        eisenstein += pulse(v, p)
        a, b = a*u % p, b*v % p
    assert (a, b) == RESIDUES[p % 12]
    assert (gaussian, eisenstein) == (2*(a == 0), 2*(b == 0))


def check_stage(primes, cutoff):
    stage = [p for p in primes if p <= cutoff]
    W = prod(stage)
    a = b = 1
    for j in range(1, cutoff//2 + 1):
        a = a*(j*j+1) % W
        b = b*(j*j+j+1) % W
    g, e = gcd(a, W), gcd(b, W)
    c = gcd(g, e)
    parts = (c, g//c, e//c, W//(g*e//c))
    assert prod(parts) == W
    assert parts == tuple(prod(p for p in stage if p % 12 == r) for r in RESIDUES)
    return parts


if __name__ == "__main__":
    primes = prime_bank(LIMIT)[2:]
    for p in primes:
        check_prime(p)
    print("primes above 3", len(primes), "by rail", Counter(p % 12 for p in primes))
    for limit in (29, 120, 720, 5040, LIMIT):
        parts = check_stage(primes, limit)
        print("partition checked through", limit, parts if limit == 29 else "")
    for x in (911, 935, 959):
        wave, slot = divmod(x, 24)
        factors = [p for p in primes if p <= x and selector(24, p, 0, wave, slot) == 0]
        assert prod(factors) == x
        print(x, (wave, slot), x % 12, factors, [p % 12 for p in factors])
