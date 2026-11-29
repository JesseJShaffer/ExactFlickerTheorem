"""Check the adaptive factorial cutoff and the reflected signed rows at physical addresses."""

from fractions import Fraction
from math import isqrt, prod

from check_squarefree_owners import clear, divisor_rows, squarefree_sign
from check_two_window_prime_floor import LOG_TWO, SCALE, log_int_bounds, tent


def add_weight(pair, factor, lo, hi):
    if factor < 0:
        lo, hi = hi, lo
    pair[0] += factor * lo
    pair[1] += factor * hi


def select_cut(a, y, rows, primes):
    # Six times the mean value of log(t) under the normalized tent.
    log_lo, log_hi = log_int_bounds(a)
    mean_lo = 6*log_lo + 20*LOG_TWO[0] - 9*SCALE
    mean_hi = 6*log_hi + 20*LOG_TWO[1] - 9*SCALE
    available = set(primes)
    partial = Fraction(0)
    full = Fraction(0)
    missing = Fraction(0)
    for d in range(1, 2*y + 1):
        partial += Fraction(rows.get(d, 0), d)
        full += Fraction(squarefree_sign(d, primes), d)
        if d > y and d in available:
            missing += Fraction(1, d)
        assert partial == full + missing
        if d < y:
            continue
        numerator, denominator = partial.as_integer_ratio()
        if numerator > 0 and numerator * mean_lo >= 6 * denominator * SCALE:
            assert d > y and rows[d] == 1
            return d, partial
        assert numerator <= 0 or numerator * mean_hi < 6 * denominator * SCALE
    raise ValueError(f"no crossing on tested anchor {a}")


def prime_sources(n, small):
    factors = []
    left = n
    for p in small:
        if p*p > left:
            break
        if left % p == 0:
            factors.append(p)
            while left % p == 0:
                left //= p
    if left > 1:
        factors.append(left)
    return factors


def balanced_pair_correction(n, radical, factors, cut):
    """Rebuild an even-rank correction from pairs whose two divisors reach the head."""
    correction = 0
    repeats = n // radical
    for d, sign in divisor_rows(factors, cut, lambda _: 1):
        e = radical // d
        if d >= e or e > cut:
            continue
        first = 1
        for p in factors:
            if d % p == 0:
                power = p
                while n % (power * p) == 0:
                    power *= p
                first *= power
        second = n // first
        assert first % d == 0 and second % e == 0
        assert first <= cut * repeats and second <= cut * repeats
        correction -= sign
    return correction


def replay(a, primes):
    y = isqrt(4*a)
    small = [p for p in primes if p <= y]
    rows = dict(divisor_rows(small, 2*y, lambda _: 1))
    cut, mass = select_cut(a, y, rows, primes)
    marks = [0] * (3*a - 1)
    for d, sign in rows.items():
        if d > cut:
            continue
        for n in range((a // d + 1)*d, 4*a, d):
            marks[n-a-1] += sign

    head, prime_total, easy, remaining = ([0, 0] for _ in range(4))
    three_negative = four_negative = 0
    repeat_limit = max(1, a.bit_length()-1)**6
    for n, head_mark in enumerate(marks, a+1):
        factors = prime_sources(n, small)
        its_prime = len(factors) == 1 and factors[0] == n
        tail = int(its_prime) - head_mark
        rad_small = prod(p for p in factors if p <= y)
        if rad_small <= cut:
            assert tail == 0
        else:
            assert factors[-1] <= y
            rank = len(factors)
            # Exact strict complement e*cut < rad_small includes lower seam e=1.
            comp = divisor_rows(factors, (rad_small - 1)//cut, lambda _: 1)
            assert tail == (-1)**rank * sum(sign for _, sign in comp)
            if rank >= 4 and n//rad_small <= repeat_limit:
                p = factors[0]
                strip = [(u, sign) for u, sign in divisor_rows(factors[1:], cut, lambda _: 1)
                         if cut < p*u]
                assert tail == -sum(sign for _, sign in strip)
                for u, _ in strip:
                    v = rad_small // (p*u)
                    assert u <= cut and v*cut < 4*a and p**4 <= n
            if rank == 2:
                assert tail == 1
            if rank == 3:
                pair_count = sum(rad_small // p <= cut for p in factors)
                assert tail == 2 - pair_count
                if tail < 0:
                    assert rad_small**2 <= cut**3
                    three_negative += 1
            if rank >= 4 and rank % 2 == 0:
                assert balanced_pair_correction(n, rad_small, factors, cut) == tail
                if rank == 4 and tail < 0:
                    four_negative += 1
        lo, hi = log_int_bounds(n)
        weight = tent(a, n)
        add_weight(head, weight * head_mark, lo, hi)
        if its_prime:
            add_weight(prime_total, weight, lo, hi)
        if tail:
            group = easy if len(factors) <= 3 or n//rad_small > repeat_limit else remaining
            add_weight(group, weight * tail, lo, hi)

    # The signed rows independently enclose the same prime mass.
    assert head[0]+easy[0]+remaining[0] <= prime_total[1]
    assert head[1]+easy[1]+remaining[1] >= prime_total[0]
    integral_lo = a*a*(6*log_int_bounds(a)[0]+20*LOG_TWO[0]-9*SCALE)/Fraction(2)
    integral_hi = a*a*(6*log_int_bounds(a)[1]+20*LOG_TWO[1]-9*SCALE)/Fraction(2)
    v_upper = 6*log_int_bounds(4*a)[1] + 8*SCALE
    err = Fraction(cut*(cut+1)*v_upper, 16)
    assert head[1] - mass*integral_lo <= err
    assert mass*integral_hi - head[0] <= err
    def enclose(pair):
        return f"[{pair[0]//SCALE},{-(-pair[1]//SCALE)}]"
    offset = 3*a*a*SCALE
    return cut, enclose([u-offset for u in head]), enclose(easy), enclose(remaining), three_negative, four_negative


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for replay")
    anchors = [420*m**4 for m in range(1, 5)]
    primes = []
    for n in range(2, 2*isqrt(4*anchors[-1])+1):
        if clear(n, primes):
            primes.append(n)
    print("A | D | head minus 3A^2 | <=3 or repeat-heavy | remaining | negative rank-3 rows | negative rank-4 rows")
    for a in anchors:
        print(" | ".join(map(str, (a, *replay(a, primes)))))


if __name__ == "__main__":
    main()
