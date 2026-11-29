"""Exact positive-axis Mellin certificates from one quadratic-character period."""

import argparse
import csv
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, isqrt


def fundamental(d):
    if d in (0, 1):
        return False
    if d % 4 == 1:
        core = abs(d)
    elif d % 4 == 0 and (d // 4) % 4 in (2, 3):
        core = abs(d // 4)
    else:
        return False
    return all(core % (j*j) for j in range(2, isqrt(core) + 1))


def kronecker(d, n):
    """Quadratic reciprocity, including the ramified and conductor-two rows."""
    sign = 1
    while n % 2 == 0:
        if d % 2 == 0:
            return 0
        if d % 8 in (3, 5):
            sign = -sign
        n //= 2
    a = d % n
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        if a % 4 == n % 4 == 3:
            sign = -sign
        a, n = n % a, a
    return sign if n == 1 else 0


def primitive_polynomial(character):
    """Remove powers of 1-x by exact division, keeping ascending degree."""
    poly = list(character)
    while poly[-1] == 0:
        poly.pop()
    zeros = 0
    while sum(poly) == 0:
        partial = 0
        for j, value in enumerate(poly):
            partial += value
            poly[j] = partial
        assert poly.pop() == 0
        zeros += 1
    return zeros, poly


def period(d):
    q = abs(d)
    character = [kronecker(d, n) for n in range(1, q+1)]
    assert character[0] == 1 and sum(character) == 0
    parity = 1 if d > 0 else -1
    for n in range(1, q):
        assert character[q-n-1] == parity * character[n-1]
        assert bool(character[n-1]) == (gcd(n, q) == 1)
    return character


def positive_certificate(d, character):
    zeros, poly = primitive_polynomial(character)
    assert zeros >= (2 if d > 0 else 1)
    m = len(poly) - 1
    # Coefficients of (1+t)^m Q(t/(1+t)). One Pascal row per monomial.
    transformed = [0] * (m+1)
    for j, a in enumerate(poly):
        if a:
            weight = 1
            for k in range(m-j+1):
                transformed[j+k] += a * weight
                weight = weight * (m-j-k) // (k+1)
    assert transformed[0] == 1 and transformed[-1] == sum(poly)
    # Independent inverse substitution at each coefficient, in the other basis.
    for j, a in enumerate(poly):
        recovered = sum((-1)**(j-k) * comb(m-k, j-k) * transformed[k]
                        for k in range(j+1))
        assert recovered == a
    return min(transformed) >= 0


def strip_floor(character):
    """Directed lower bound valid on [1-1/(1100 log(3q)), 1]."""
    q = len(character)
    cutoff = 16*q
    assert cutoff <= (3*q)**2
    scale = 2**32
    positive = negative = prefix = lowest = 0
    for j, value in enumerate(character, start=1):
        prefix += value
        lowest = min(lowest, prefix)
        for n in range(j, cutoff+1, q):
            if value == 1:
                positive += scale // n
            elif value == -1:
                negative += (scale+n-1) // n
    assert prefix == 0
    return (Fraction(549*positive - 550*negative, 549*scale)
            + Fraction(550*lowest, 549*cutoff))


def abel_boxes(character, periods=16):
    """Enclose L(s)/s throughout [1/2,1] by monotonicity of x^(-s-1)."""
    scale = 2**48
    cutoff = periods * len(character)
    prefixes = []
    partial = 0
    for value in character:
        partial += value
        prefixes.append(partial)
    assert partial == 0
    debit = max(0, -min(prefixes))
    # A(floor x) on the unit cells [0,1), ... , [q-1,q).
    q = len(character)
    cells = [0, *prefixes[:-1]]
    total = sum(cells)
    primitive = minimum = 0
    for weight in cells:
        primitive += q*weight-total
        minimum = min(minimum, primitive)
    assert primitive == 0
    tail_nonnegative = total >= 0 and total*cutoff + minimum >= 0

    @lru_cache(None)
    def roots(s):
        if s == 1:
            return [(scale//n, scale//n+1) for n in range(1, cutoff+1)]
        if s == Fraction(1, 2):
            lows = (isqrt(scale**2//n) for n in range(1, cutoff+1))
            return [(a, a+1) for a in lows]
        step = Fraction(1, s.denominator)
        lower, upper = roots(s-step), roots(s+step)
        return [(isqrt(a*c), isqrt(b*d)+1)
                for (a, b), (c, d) in zip(lower, upper, strict=True)]

    @lru_cache(None)
    def parts(s):
        enclosures = roots(s)
        positive = negative = 0
        for n in range(1, cutoff):
            left_low, left_high = enclosures[n-1]
            right_low, right_high = enclosures[n]
            weight = prefixes[(n-1) % len(prefixes)]
            if weight > 0:
                positive += weight * max(0, left_low-right_high)
            elif weight < 0:
                negative += weight * (left_high-right_low)
        if not tail_nonnegative:
            negative -= debit * enclosures[-1][1]
        return Fraction(positive, scale)/s, Fraction(negative, scale)/s

    def cover(lo, hi, depth):
        floor = parts(hi)[0] + parts(lo)[1]
        if floor > 0:
            return [(lo, hi, floor)]
        if depth == 0:
            return []
        mid = (lo+hi)/2
        left, right = cover(lo, mid, depth-1), cover(mid, hi, depth-1)
        return left + right if left and right else []

    result = cover(Fraction(1, 2), Fraction(1), 8)
    roots.cache_clear()
    parts.cache_clear()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--receipts', action='store_true', help='emit the full exact coverage CSV')
    args = parser.parse_args()
    cases = [d for d in range(-256, 257) if fundamental(d)]
    counts = Counter()
    pending = []
    strip = []
    rows = []
    for d in cases:
        character = period(d)
        proved = positive_certificate(d, character)
        strip.append((strip_floor(character), d))
        counts['positive' if d > 0 else 'negative', proved] += 1
        if not proved:
            pending.append(d)
        else:
            rows.append((d, 'polynomial', '', '', '', '', strip[-1][0]))
    floor, worst = min(strip)
    strip_by_d = {d: f for f, d in strip}
    boxes = []
    for d in pending:
        character = period(d)
        for periods in (16, 64, 256):
            leaves = abel_boxes(character, periods)
            if leaves:
                boxes.append((min(b for _, _, b in leaves), d, periods, len(leaves)))
                rows.extend((d, 'abel', periods, lo, hi, b, strip_by_d[d]) for lo, hi, b in leaves)
                break
        else:
            rows.append((d, 'unresolved', '', '', '', '', strip_by_d[d]))
    if args.receipts:
        writer = csv.writer(sys.stdout, lineterminator='\n')
        writer.writerow(('discriminant', 'method', 'periods', 's_lower', 's_upper',
                         'L_over_s_floor', 'near_one_L_floor'))
        writer.writerows(sorted(rows))
        return
    for sign in ('negative', 'positive'):
        print(sign, 'certified', counts[sign, True], 'unresolved', counts[sign, False])
    print('unresolved by polynomial test', *pending)
    print('positive strip bounds', sum(f > 0 for f, _ in strip), '/', len(strip))
    print('least certified strip floor', floor, 'at discriminant', worst)
    print('additional closed half-intervals', len(boxes), '/', len(pending))
    if boxes:
        print('total dyadic boxes', sum(row[3] for row in boxes),
              'largest period count', max(row[2] for row in boxes))
        print('least L(s)/s box floor, discriminant, periods, boxes', *min(boxes))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
