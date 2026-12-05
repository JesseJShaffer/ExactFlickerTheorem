"""Small exact arithmetic checks; these are separate from the Lean evidence."""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import json


def least_factor(n):
    if n < 2:
        return n
    for q in range(2, n + 1):
        if n % q == 0:
            return q
    raise AssertionError('unreachable')


def prime(n):
    return n >= 2 and least_factor(n) == n


def main():
    E, M, p, r = 1060, 530, 7, 29
    earlier = [q for q in range(r) if prime(q)]
    # The high-owner joint mod-12 carrier retains both product endpoints as units.
    joint = [k for k in range(p, (M - 1) // p + 1)
             if 3 <= p * k <= M - 1 and least_factor(p * k) == p
             and gcd(p * k, 12) == 1 and gcd(E - p * k, 12) == 1]
    raw = [k for k in joint if E - p * k >= r * r and (E - p * k) % r == 0]
    vetoes = {q: [k for k in raw if (E - p * k) % q == 0] for q in earlier}
    floor = max(0, len(raw) - sum(map(len, vetoes.values())))
    assert raw == [23] and floor == 1 and 23 * 23 <= M - 1 < 29 * 29
    reciprocal_sum = sum((Fraction(1, q) for q in earlier), Fraction(0))
    assert reciprocal_sum > 1
    period = lcm(12, 7, 11)
    assert period == 924 and least_factor(7 * 11) == 7 and least_factor(7 * 935) == 5
    result = {
        'evidence_level': 'exact finite Python arithmetic; not additional Lean theorems',
        'raw_floor_counterexample': {
            'E': E, 'M': M, 'lower_owner': p, 'reflected_source': r,
            'previous_prime': 23, 'raw_cofactors': raw, 'vetoes': vetoes,
            'raw_floor': floor, 'lower_product': 161, 'reflected_product': 899,
            'reflected_factorization': [29, 31],
            'prime_reciprocal_sum_below_r': str(reciprocal_sum),
            'conclusion': 'A reciprocal sum greater than one does not force every exact clipped floor to vanish.'},
        'period_example': {'E': 13134, 'M': 6567, 'p': 7, 'r': 11,
                           'proposed_period': period, 'cofactors': [11, 935],
                           'lower_least_factors': [7, 5]},
        'large_target_scan_performed': False,
        'uniform_positive_margin_asserted': False}
    output = Path(__file__).resolve().parents[1] / 'Verification/SmallCounterexamples.json'
    output.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'result': 'passed', 'output': str(output), 'raw_floor': floor}))


if __name__ == '__main__':
    main()
