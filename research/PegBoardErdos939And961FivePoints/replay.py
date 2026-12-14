"""Finite integer checks independent of the Lean proof terms and table of bounds."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from math import comb, factorial, prod


def b_pulse(q, start, displacement=0):
    """#016 bPulse at a positive physical address."""
    x = start + displacement
    return x // q - (x - 1) // q


def prime_bank(limit):
    """#171 first clear address. No primes outside the prefix are consulted."""
    bank = [2]
    for x in range(3, limit + 1):
        for p in bank:
            if p*p > x:
                bank.append(x)
                break
            if b_pulse(p, x):
                break
        else:
            raise AssertionError(x)
    return bank


def tower(p, n):
    d = p
    while d <= n:
        yield d
        d *= p


def layers(n, bank):
    facts = {}
    for p in bank:
        if p > n:
            break
        if b_pulse(p, n):
            facts[p] = sum(b_pulse(d, n) for d in tower(p, n))
    assert rebuild(facts) == n
    return facts


def stretch(x, k):
    return prod(x for _ in range(k))


def rebuild(facts):
    return prod(stretch(p, e) for p, e in facts.items())


def split(r):
    t = r//2 - 3
    coeffs = [(j, 2*comb(r, j)) for j in range(1, r+1, 2) if j != 3]
    pieces = list(range(1, t+1))
    pieces.append(2*comb(r, 3) - sum(pieces))
    assert min(pieces) > 0 and len(set(pieces)) == r//2 - 2
    return sorted(coeffs + [(3, c) for c in pieces])


def powerful_sets(bank):
    records = []
    for r in range(6, 11):
        terms = split(r)
        # Least common multiple by taking the largest depth on each rail.
        head = Counter()
        for _, c in terms:
            head |= Counter(layers(c, bank))
        B = rebuild(head)
        qs = [p for p in bank if p > B][:3]
        assert len(qs) == 3
        previous = 0
        for q in qs:
            assert all(not b_pulse(p, q) for p in bank if p < q)
            X, Y = stretch(q, r), stretch(B, r)
            z = stretch(X-Y, r)
            total = stretch(X+Y, r)
            values = [z]
            factors = []
            for j, c in terms:
                assert b_pulse(c, B) and c <= 2*stretch(2, r)
                v = c * stretch(X, r-j) * stretch(Y, j)
                # A complete factorization by independent prime-power pulses.
                f = {p: sum(b_pulse(d, v) for d in tower(p, v))
                     for p in (*head, q) if b_pulse(p, v)}
                assert rebuild(f) == v and min(f.values()) >= r
                assert f.get(q, 0) == r*(r-j)
                factors.append(f)
                values.append(v)
            assert len(set(values)) == len(values) == r-2 and min(values) > 0
            assert sum(values) == total > previous
            previous = total
            # Both z and total are exact r-th powers by construction.
            assert prod([X-Y]*r) == z and prod([X+Y]*r) == sum(values)
            # Compute all gcds via the *complete* mixed supports. Unknown
            # primes of z cannot occur in a gcd with any mixed term.
            assert all(not b_pulse(p, z) for p in (*head, q))
            shared = Counter(factors[0])
            for f in factors[1:]:
                shared &= Counter(f)
            global_divisor = prod(stretch(p, min(e, sum(b_pulse(d, z) for d in tower(p, z))))
                                  for p, e in shared.items())
            assert global_divisor == 1
            pair_values = [1 for _ in factors]
            for f, g in combinations(factors, 2):
                common = rebuild(Counter(f) & Counter(g))
                assert common >= Y
                pair_values.append(common)
            assert len(pair_values) == comb(r-2, 2)
            records.append(dict(r=r, B=B, q=q, pieces=terms, terms=values, total=total,
                                global_gcd=global_divisor, pairs=len(pair_values),
                                pairs_coprime=pair_values.count(1), pairwise=False,
                                mixed_common_factor=Y))
    return records


def tangent(bank):
    a, b = 243*stretch(146, 3), stretch(271, 3)
    assert a+b == stretch(919, 3)
    assert {2, 3, 73, 271, 919}.issubset(bank)
    sizes = []
    for _ in range(5):
        assert a > b > 0 and b_pulse(3, a*b*(a+b))
        A = a*stretch(a+2*b, 3)
        B = b*stretch(2*a+b, 3)
        C = (a+b)*stretch(a-b, 3)
        assert A == B+C > a+b and B != C
        assert b_pulse(3, A*B*C)
        sizes.append(A.bit_length())
        a, b = max(B, C), min(B, C)
    return sizes


def windows(bank):
    facts = [{}] + [layers(x, bank) for x in range(1, 2100)]
    assert all((x in bank) == (facts[x] == {x: 1}) for x in range(2, 2100))
    powers = {p: tuple(tower(p, 2099)) for p in bank if p < 2100}
    # Independent quotient-count clocks for all nontrivial sources.
    clocks = {p: [sum(x//d for d in ds) for x in range(2100)]
              for p, ds in powers.items()}
    receipt = sha256()
    count = checks = equal = 0
    examples = []
    for k in range(1, 101):
        base = factorial(k)
        hits = Counter()
        for x in range(k+1, 2*k):
            hits.update(facts[x])
        for m in range(k+1, 2001):
            n = m+k-1
            hits.update(facts[n])
            choose = comb(n, k)
            korial = prod(range(m, n+1))
            assert korial == base*choose
            image = 1
            for p, multiplicity in hits.items():
                clock = clocks[p]
                assert clock[n]-clock[m-1] == multiplicity
                v = multiplicity-clock[k]
                assert v >= 0
                if v:
                    # Kummer bound for the actual binomial valuation, not
                    # merely for the total depth in the rising product.
                    peak = powers[p][v-1]
                    assert peak <= n and b_pulse(peak, choose) and not b_pulse(peak*p, choose)
                    equal += int(peak == n)
                    image *= peak
                    checks += 1
            assert image == choose
            # Select the first positive address with a live p>k pulse.
            i = next(x for x in range(m, n+1) if max(facts[x]) > k)
            p = max(facts[i])
            assert m <= i < m+k and p > k and p in hits and b_pulse(p, m, i-m)
            assert b_pulse(p, choose)
            receipt.update(f"{k},{m},{i},{p},{choose}\n".encode())
            count += 1
            if (k, m) in {(1, 2), (2, 9), (5, 11), (7, 17), (100, 2000)}:
                examples.append(dict(k=k, start=m, offset=i-m, address=i, p=p,
                                     cofactor=i//p, valuation=facts[i][p],
                                     pulse=b_pulse(p, m, i-m), end_exclusive=m+k))
            for p, v in facts[m].items():
                hits[p] -= v
                if not hits[p]:
                    del hits[p]
    assert count == 194950
    return dict(k_inclusive=[1, 100], last_start=2000, first_start="k+1", windows=count,
                nonzero_valuations=checks, cap_equalities=equal, witness_digest=receipt.hexdigest(),
                examples=examples)


def reflection():
    cells = 0
    for a in range(1, 101):
        m = 11*a+12
        for i in range(a):
            j = a-1-i
            assert (m+i)*(m+j) >= 529*(i+1)*(j+1)
            cells += 1
        assert comb(m+a-1, a) >= stretch(23, a)
    # The midpoint attains equality when a is odd.
    for j in range(1, 51):
        m = 11*(2*j+1)+12
        assert m+j == 23*(j+1)
        assert m-1+j < 23*(j+1)
    return cells


def wheel(bank):
    # log 2 = 2 atanh(1/3). Keep three positive terms and bound the rest
    # by a geometric series with ratio 1/9 and denominators at least 7.
    s = 2*(405+15+1)  # denominator 1215
    assert 693*1215 < 1000*s
    assert (694*1215-1000*s)*7*2187*8 > 1000*1215*2*9
    out = []
    for n in (65536, 100000, 312500, 312501, 350000):
        upper = n*10904//10000
        assert upper <= bank[-1]
        # Bit length gives a rigorous bracket on log(lcm[1..n]).
        bits = prod(max(tower(p, n)) for p in bank if p <= n).bit_length()
        assert (bits-1)*693 >= 957*n-4000 and bits*1388 <= 2087*n
        margin = 957*10904*n - 4000*10000 - 2087*5000*n
        assert margin == 128*(n-312500)
        # A positive psi jump by itself would allow a prime power.
        primes = sum(n < p <= upper for p in bank)
        jumps = sum(n < d <= upper for p in bank if p <= upper for d in tower(p, upper))
        assert jumps >= primes > 0
        out.append(dict(n=n, lcm_bits=bits, margin_over_10000000=margin,
                        primes=primes, prime_powers=jumps))
    return out


def main():
    assert __debug__
    bank = prime_bank(400000)
    sets = powerful_sets(bank)
    scan = windows(bank)
    data = dict(all_checks_ok=True, bank_limit=400000, last_prime=bank[-1],
                erdos939=sets, tangent_sum_bits=tangent(bank), erdos961=scan,
                wheel2310=wheel(bank), native_operator_receipts={
                    "genPrimeAt_prefix_size": len(bank), "split_three_witnesses": len(sets),
                    "korial_and_bPulse_windows": scan["windows"],
                    "power_layer_checks": scan["nonzero_valuations"],
                    "reflected_korial_cells": reflection()})
    print(json.dumps(data, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
