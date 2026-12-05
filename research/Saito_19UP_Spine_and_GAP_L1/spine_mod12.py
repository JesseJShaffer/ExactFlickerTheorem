"""Exact checks for the square-one phase, its lifts, and the D=7 factor incidences."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path


def square_one_phases(depth):
    two_part, three_part = 4**depth, 3**depth
    modulus = two_part * three_part
    phases = {}
    for sign2, sign3 in product([1, -1], repeat=2):
        for bit in range(1 if depth == 1 else 2):
            residue2 = (sign2 + bit * (two_part // 2)) % two_part
            multiplier = (sign3 - residue2) * pow(two_part, -1, three_part)
            residue = (residue2 + two_part * multiplier) % modulus
            phases[residue] = (sign2 * sign3 * (-1)**bit, sign2, sign3)
    return phases


def prime_by_division(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def chi_minus_seven(n):
    residue = n % 7
    if residue == 0:
        return 0
    return 1 if residue in (1, 2, 4) else -1


def factor_case(a, b):
    n = a * b
    assert 7**2 < a < b and n <= 7**8
    assert prime_by_division(a) and prime_by_division(b)
    phases = square_one_phases(2)
    roots_next = square_one_phases(3)
    for p in (a, b):
        assert sum(r % 144 == p % 144 for r in roots_next) == 2
        assert p % 144 in phases
    assert 720 <= a < b < 5040
    assert chi_minus_seven(a*a - 1) == chi_minus_seven(b*b - 1) == 1
    assert chi_minus_seven(a) == chi_minus_seven(b)
    return dict(n=n, factors=[a,b], gap=b-a, endpoints_mod_144=[a%144,b%144],
                n_mod_1008=n%1008, shifts=[chi_minus_seven(p*p-1) for p in (a,b)],
                endpoint_characters=[chi_minus_seven(a),chi_minus_seven(b)],
                prime_ex=4 if chi_minus_seven(a)==1 else 0)


def audit():
    rows = []
    for k in range(1, 6):
        m = 12**k
        phases = square_one_phases(k)
        exhaustive = [r for r in range(m) if r*r % m == 1]
        assert sorted(phases) == exhaustive and len(phases) == (4 if k==1 else 8)
        for a, b in product(phases, repeat=2):
            assert phases[(a*b)%m] == tuple(x*y for x,y in zip(phases[a], phases[b]))
        if k >= 2:
            for a, (x,y,z) in phases.items():
                assert phases[(a + m//2)%m] == (-x,y,z)
        children = Counter(r % m for r in square_one_phases(k+1))
        for r, (x,y,z) in phases.items():
            assert children[r] == (2 if x == y*z else 0)
        rows.append(dict(depth=k, modulus=m, roots=exhaustive,
                         children={r:children[r] for r in exhaustive}))
    cases = [factor_case(1439,3329),factor_case(1151,3041)]
    for field in ['gap','endpoints_mod_144','n_mod_1008','shifts']:
        assert cases[0][field] == cases[1][field]
    assert [c['prime_ex'] for c in cases] == [4,0]
    a,b = 53,67
    assert Fraction(b-a,b+a) == Fraction(7,60)
    residual = (71**2-a*a)*(71**2-b*b)
    assert residual == 1232064
    return dict(phase_checks=rows, common_factorial_band=[720,5040],
                matched_phase_examples=cases, spine_3551_candidate_71_residual=residual)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = json.dumps(audit(),indent=2) + '\n'
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end='')
