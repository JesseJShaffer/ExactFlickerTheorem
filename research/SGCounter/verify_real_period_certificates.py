"""Independently verify the saved real-character certificates with exact arithmetic."""

import csv
from fractions import Fraction
from itertools import accumulate, groupby
from math import comb, isqrt
from pathlib import Path

from sympy import Poly, Symbol, factorint, kronecker_symbol


def fundamental(d):
    if d in (0, 1):
        return False
    if d % 4 == 1:
        radicand = d
    elif d % 4 == 0 and d // 4 % 4 in (2, 3):
        radicand = d // 4
    else:
        return False
    return all(exponent == 1 for exponent in factorint(abs(radicand)).values())


def verify_polynomial(c):
    x = Symbol('x')
    p = Poly.from_list(list(reversed(c)), gens=x)
    while p.eval(1) == 0:
        p = p.exquo(Poly(1-x, x))
    a = list(reversed([int(v) for v in p.all_coeffs()]))
    m = p.degree()
    assert a[0] == 1
    for k in range(m+1):
        assert sum(a[j]*comb(m-j, k-j) for j in range(k+1)) >= 0


def independent_abel(c, periods):
    q = len(c)
    T = q*periods
    A = [0, *accumulate(c)]
    assert A[-1] == 0
    mu = Fraction(sum(A[:-1]), q)
    minimum = min([0, *accumulate(Fraction(v)-mu for v in A[:-1])])
    nonnegative_tail = mu >= 0 and T*mu + minimum >= 0
    B = -min(A)
    scale = 2**48
    moments = {}

    def endpoint(s):
        if s not in moments:
            v, u = s.denominator, s.numerator
            assert v & (v-1) == 0
            power = scale**v
            positive = negative = 0
            ln = scale
            for n in range(1, T):
                rn = power // (n+1)**u
                for _ in range(v.bit_length()-1):
                    rn = isqrt(rn)
                weight = A[n%q]
                positive += max(0, weight)*max(0, ln-rn-1)
                negative += min(0, weight)*(ln-rn+1)
                ln = rn
            if not nonnegative_tail:
                negative -= B*(ln+1)
            moments[s] = Fraction(positive, scale)/s, Fraction(negative, scale)/s
        return moments[s]

    return endpoint


def main():
    path = Path(__file__).with_name('real_period_certificates.csv')
    with path.open() as stream:
        rows = list(csv.DictReader(stream))
    expected = [d for d in range(-256, 257) if fundamental(d)]
    actual = []
    boxes = polynomial = residue_count = 0
    for d, group in groupby(rows, key=lambda row: int(row['discriminant'])):
        actual.append(d)
        q = abs(d)
        c = [int(kronecker_symbol(d, n)) for n in range(1, q+1)]
        residue_count += q
        certificate = list(group)
        T = 16*q
        harmonic = sum((Fraction(max(s, 0), n) + Fraction(550*min(s, 0), 549*n)
                        for n, s in enumerate(c*16, start=1)), Fraction(0))
        tail = Fraction(550*min([0, *accumulate(c)]), 549*T)
        assert all(0 < Fraction(row['near_one_L_floor']) <= harmonic+tail for row in certificate)
        if certificate[0]['method'] == 'polynomial':
            assert len(certificate) == 1
            verify_polynomial(c)
            polynomial += 1
            continue
        periods = int(certificate[0]['periods'])
        endpoint = independent_abel(c, periods)
        left = Fraction(1, 2)
        for row in certificate:
            hi = Fraction(row['s_upper'])
            assert row['method'] == 'abel' and int(row['periods']) == periods
            assert Fraction(row['s_lower']) == left < hi <= 1
            lo_bound = endpoint(hi)[0] + endpoint(left)[1]
            assert 0 < Fraction(row['L_over_s_floor']) <= lo_bound
            left = hi
            boxes += 1
        assert left == 1
    assert actual == expected
    print(f'{len(actual)} fundamental discriminants, {residue_count} character residues, '
          f'{polynomial} positive polynomials, {boxes} closed Abel boxes')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
