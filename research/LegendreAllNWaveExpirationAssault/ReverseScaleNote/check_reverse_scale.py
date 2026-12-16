"""Finite checks for the Dec 16 restart note. Run with python3 -B, no output files."""
import sys
from bisect import bisect_right
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, isqrt, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "FLogPLogGLogCurves"))
from probe_curves import at, pulse, selector

shells = (*range(1, 129), 1326)
top = (max(shells) + 1)**2
facts = [factorial(m) for m in range(top.bit_length() + 3)]
squares = [f*f for f in facts]
cubes = [m**3 for m in range(isqrt(top) + 2)]
bank = []
for m in range(2, max(shells) + 1):
    if all(not pulse(m, p) for p in bank):
        bank.append(m)


def read(marks, x):
    j, _, v = at(marks, x)
    w = marks[j+1] - marks[j]
    error = w*(v-j) - (x-marks[j])
    assert 0 <= error < Fraction(1, 2)
    assert marks[j] + int(w*(v-j)) == x
    return j, v, w


def hit(A, t, r, d):
    # PrimeFlicker_Definitions.wavesetDepthPulse, with d = p^e.
    g = gcd(A, d)
    period = d//g
    return r % g == 0 and t % period == (-(r//g)*pow(A//g, -1, period)) % period


def profile(n, A, t, r):
    x = A*t + r
    residual = x
    exps = {}
    for p in bank:
        if p > n:
            break
        e = 0
        for i in range(1, x.bit_length()+1):
            bit = hit(A, t, r, p**i)
            assert bit == pulse(x, p**i)
            if not bit:
                break
            e = i
        if e:
            assert selector(A, p, e, t, r) == 1
            exps[p] = e
            residual //= p**e
    if residual > 1:
        assert residual > n
        exps[residual] = 1
    return exps


def grid_check(n, b, z, x, exps):
    assert sum(exps.values()) < 6
    tail = x
    drops = []
    for m in range(b+1, n+1):
        step = gcd(tail, m**6)
        if step > 1:
            assert step == m**exps[m]
            tail //= step
            drops.append(m)
        if tail == 1:
            break
    assert drops == [p for p in exps if p <= n]
    assert (tail == x) == (min(exps) == x)
    B = prod(p**e for p, e in exps.items() if p <= z)
    assert x//B == Fraction(x, factorial(z)**6).numerator
    columns = sum(p > z for p in drops) + sum(p*q <= n for p, q in combinations(drops, 2))
    assert columns == sum(x % d == 0 and isqrt(d)**2 != d for d in range(z+1, n+1))
    return columns - int(n < B < x and x//B <= n)


def check(n):
    U = n*n + 2*n
    b, z = (bisect_right(cubes, u)-1 for u in (n, U))
    assert b == isqrt(z) and b**6 <= n*n < U < (b+1)**6
    j, v0, w = read(squares, n*n)
    assert j == read(facts, n)[0]
    A = facts[j]
    kernels = set()
    rows = charge = supply = primes = 0
    for x in range(n*n+1, U+1):
        h, v, width = read(squares, x)
        assert (h, width) == (j, w) and round(w*(v-v0)) == x-n*n
        f = read(facts, x)[0]
        assert facts[f] <= x < facts[f+1]
        t, r = divmod(x, A)
        exps = profile(n, A, t, r)
        D = prod(p for p, e in exps.items() if e % 2)
        T = prod(p**(e//2) for p, e in exps.items())
        assert x == D*T*T and D not in kernels
        kernels.add(D)
        # Independent first divisor and successive reduced numerator checks.
        least = next((d for d in range(2, n+1) if x % d == 0), x)
        first = next((m for m in range(2, n+1) if gcd(x, m**2) > 1), x)
        assert least == min(exps) == first
        assert (Fraction(x, factorial(b)**6).numerator == x) == (least > b)
        if least <= b:
            continue
        rows += 1
        primes += int(least == x)
        supply += int(least > z)
        charge += grid_check(n, b, z, x, exps)
        if x in (911, 931, 935, 959):
            print(x, (A, t, r), exps, [Fraction(x, factorial(m)**6).numerator for m in (4, 5, 7, 9, 30)])
    if n in (30, 1326):
        print("N, charge, supply, margin, primes", n, charge, supply, supply-charge, primes)
    return rows


if __name__ == "__main__":
    count = sum(check(n) for n in shells)
    print("addresses, early rows", 2*sum(shells), count)
