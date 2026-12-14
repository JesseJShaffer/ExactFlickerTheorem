"""Check the compact prime window, its square-frontier source expansion and integer comparison."""

from bisect import bisect_right
from functools import lru_cache
from math import factorial, isqrt, prod

from check_squarefree_owners import clear, divisor_rows


SCALE = 1 << 80
TERMS = 32


def log_ratio_bounds(num, den):
    """Enclose SCALE * log((1+z)/(1-z)) for z=num/den in [0,1/3]."""
    assert 0 <= 3 * num <= den
    if num == 0:
        return 0, 0
    power = SCALE * num // den
    square_num, square_den = num * num, den * den
    lower = 0
    for j in range(TERMS):
        lower += 2 * (power // (2 * j + 1))
        power = power * square_num // square_den
    # Each power loses < 9/8 units to previous floors, each summand < 5.
    # The omitted positive series is at most 2*SCALE*(1/3)^(2*TERMS+1)/(1-1/9).
    assert 9 * SCALE < 4 * 3**(2 * TERMS + 1)
    return lower, lower + 5 * TERMS + 1


LOG_TWO = log_ratio_bounds(1, 3)


@lru_cache(maxsize=None)
def log_int_bounds(n):
    k = n.bit_length() - 1
    unit = 1 << k
    lo, hi = log_ratio_bounds(n - unit, n + unit)
    return k * LOG_TWO[0] + lo, k * LOG_TWO[1] + hi


def tent(a, n):
    return max(0, min(2 * (n - a), 4 * a - n))


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def top_source_pairs(x, h, primes, allow_squares):
    y = isqrt(x)
    head = y - h
    assert (head + 1)**3 > x
    pairs = []
    for p in primes[bisect_right(primes, head):bisect_right(primes, y)]:
        start = bisect_right(primes, p - int(allow_squares))
        for q in primes[start:bisect_right(primes, x // p)]:
            pairs.append(p * q)
    assert len(pairs) == len(set(pairs)) <= 3 * h**2
    return set(pairs)


def check_tail(a, primes):
    base = isqrt(isqrt(a))
    stage = 1
    while factorial(stage + 1) <= base:
        stage += 1
    small = primes[:bisect_right(primes, stage)]
    wave = prod(small)
    lanes = prod(p - 1 for p in small)
    sharp_h = base * wave // lanes
    sharp = top_source_pairs(a, sharp_h, primes, False)
    assert wave <= base <= sharp_h
    assert len(sharp) <= 8 * base**2
    x = 4 * a
    y = isqrt(x)
    h = cube_root(a)
    raw = top_source_pairs(x, h, primes, True)
    # A composite at the right endpoint has zero tent weight.
    tent_hits = {n for n in raw if a < n < x}
    source_head = primes[:bisect_right(primes, y-h)]
    start = max(a + 1, (y-h+1)**2)
    physical_primes = set(primes[bisect_right(primes, start-1):bisect_right(primes, x-1)])
    head_clear_composites = {n for n in range(start, x)
                             if n not in physical_primes and clear(n, source_head)}
    assert tent_hits == head_clear_composites
    total_weight = sum(tent(a, n) for n in tent_hits)
    assert total_weight**2 <= 36 * x * h**6
    return sharp_h, len(sharp), len(tent_hits), total_weight


def check_frontier(a, primes):
    y = isqrt(4 * a)
    small = primes[:bisect_right(primes, y)]
    marks = [0] * (3 * a - 1)
    for d, sign in divisor_rows(small, 4 * a - 1, lambda _: 1):
        for n in range((a // d + 1) * d, 4 * a, d):
            marks[n - a - 1] += sign
    prime_set = set(primes[bisect_right(primes, a):bisect_right(primes, 4 * a)])
    assert all(mark == int(a + 1 + i in prime_set) for i, mark in enumerate(marks))
    for n in range(a, 4 * a + 1):
        assert tent(a, n) == max(4*a-n, 0) - 3*max(2*a-n, 0) + 2*max(a-n, 0)


def rows(a, primes):
    lo = hi = 0
    above = bisect_right(primes, a)
    end = bisect_right(primes, 4 * a - 1)
    for p in primes[above:end]:
        weight = tent(a, p)
        log_lo, log_hi = log_int_bounds(p)
        lo += weight * log_lo
        hi += weight * log_hi
    exponent = 3 * a**3 - 2 * a**2 * isqrt(a)
    bound_lo, bound_hi = log_ratio_bounds(1, 2 * a + 1)
    margin_lo, margin_hi = lo - exponent * bound_hi, hi - exponent * bound_lo
    return end - above, margin_lo, margin_hi


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for replay")
    anchors = [420 * m**4 for m in range(1, 6)]
    primes = []
    for n in range(2, 4 * anchors[-1] + 1):
        if clear(n, primes):
            primes.append(n)
    for a in list(range(4, 97)) + anchors[:3]:
        check_frontier(a, primes)
    # For small A compare against the actual integer product and integer powers.
    for a in range(4, 33):
        exponent = 3 * a**3 - 2 * a**2 * isqrt(a)
        product = 1
        for p in primes[bisect_right(primes, a):bisect_right(primes, 4 * a)]:
            product *= p**tent(a, p)
        _, lo, hi = rows(a, primes)
        assert lo > 0 or hi < 0
        assert (product * a**exponent >= (a + 1)**exponent) == (lo > 0)
    print("96 physical square-cutoff replays; 29 independent integer comparisons")
    print("A,primes_in_open_window,log_margin_floor,log_margin_ceiling,sharp_tail_width,sharp_tail_pairs,tent_tail_composites,tent_tail_weight")
    for a in anchors:
        count, lo, hi = rows(a, primes)
        assert lo > 0
        print(",".join(map(str, (a, count, lo // SCALE, -(-hi // SCALE), *check_tail(a, primes)))))


if __name__ == "__main__":
    main()
