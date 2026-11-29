"""Check complex Gamma anchor divisors and enclose the infinite radial trace."""

from fractions import Fraction
from math import comb, isqrt

from check_reciprocal_prime_step import UNIT, arctan_interval, inverse_even_zeta
from check_split_window import clear
from check_squarefree_owners import squarefree_sign


def primes_through(limit):
    primes = []
    for n in range(2, limit + 1):
        if clear(n, primes):
            primes.append(n)
    return primes


def prime_step(rows, p, marker, limit):
    """Dilate the old divisor list at p and p², retaining the physical clip."""
    result = dict(rows)
    for d, coeff in rows.items():
        if d*p <= limit and marker != 1:
            result[d*p] = (marker - 1) * coeff
        if d*p*p <= limit and marker != 0:
            result[d*p*p] = -marker * coeff
    return result


def check_orders():
    limit = 1024
    sources = primes_through(limit)
    steps = orders = 0
    for marker in (-1, 0, 1, 2):
        rows = {1: 1}
        expected = [1] * (limit + 1)
        for p in sources:
            rows = prime_step(rows, p, marker, limit)
            for n in range(p, limit + 1, p):
                expected[n] *= 0 if n % (p*p) == 0 else marker
            actual = [0] * (limit + 1)
            for d, coeff in rows.items():
                for n in range(d, limit + 1, d):
                    actual[n] += coeff
            assert actual[1:] == expected[1:]
            steps += 1
            orders += limit
        if marker == -1:
            assert all(actual[n] == squarefree_sign(n, sources) for n in range(1, limit + 1))
    return steps, orders


def fixed_bounds(value):
    num, den = value.as_integer_ratio()
    return UNIT*num//den, -(-UNIT*num//den)


def signed_add(bounds, coeff, lo, hi):
    if coeff < 0:
        lo, hi = hi, lo
    bounds[0] += coeff*lo
    bounds[1] += coeff*hi


def gamma_radius_bounds(m):
    """R_m = pi² [m binom(2m,m)/4^m]^4, bounded by Machin's identity."""
    a, b = arctan_interval(5), arctan_interval(239)
    pi_lo, pi_hi = 16*a[0] - 4*b[1], 16*a[1] - 4*b[0]
    coeff = Fraction(m*comb(2*m, m), 4**m)**4
    return fixed_bounds(coeff*pi_lo**2)[0], fixed_bounds(coeff*pi_hi**2)[1]


def radial_enclosure(m, depth):
    """Enclose S(R_m) at the actual Gamma radius using a rational observation point."""
    cap = 2*m*m
    prime_list = primes_through(isqrt(cap))
    rad_lo, rad_hi = gamma_radius_bounds(m)
    radius = Fraction(rad_lo, UNIT)
    assert 0 < radius <= m*m and 0 <= rad_hi-rad_lo < UNIT//10**60
    sq = radius**2
    clipped = [0, 0]
    moments = [[0, 0] for _ in range(depth)]
    for n in range(1, cap+1):
        sign = squarefree_sign(n, prime_list)
        if not sign:
            continue
        lo, hi = fixed_bounds(sq/(sq+n*n))
        signed_add(clipped, sign, lo, hi)
        denominator = 1
        for bounds in moments:
            denominator *= n*n
            signed_add(bounds, sign, UNIT//denominator, -(-UNIT//denominator))

    # Work with rational endpoints until the very last rounding. UNIT is 2^384.
    lo, hi = (Fraction(value, UNIT) for value in clipped)
    for j, (head_lo, head_hi) in enumerate(moments, 1):
        inv_lo, inv_hi = inverse_even_zeta(2*j)
        tail_lo, tail_hi = inv_lo-head_hi, inv_hi-head_lo
        factor = (-1)**(j-1)*sq**j/UNIT
        if factor < 0:
            tail_lo, tail_hi = tail_hi, tail_lo
        lo += factor*tail_lo
        hi += factor*tail_hi
    error = sq**(depth+1) / ((2*depth+1)*cap**(2*depth+1))
    error += 4*Fraction(rad_hi - rad_lo, UNIT)  # |S'| <= pi < 4.
    return lo-error, hi+error


def missing_prime_bias(m):
    """Bound log |H_W|² - log |H|² from the positive moment and the fourth-order error."""
    cutoff = m**3
    euler = Fraction(1)
    for p in primes_through(cutoff):
        euler *= Fraction(p*p-1, p*p)
    inv_lo, inv_hi = (Fraction(i, UNIT) for i in inverse_even_zeta(2))
    moment_lo = euler**2/inv_hi - inv_hi
    moment_hi = euler**2/inv_lo - inv_lo
    assert moment_lo > 0
    rad_lo, rad_hi = (Fraction(i, UNIT) for i in gamma_radius_bounds(m))
    error = Fraction(10, 9)*rad_hi**4/(3*cutoff**3)
    return max(0, rad_lo**2*moment_lo-error), rad_hi**2*moment_hi+error


def test_complex_charts():
    """Supplement the exact checks with a high-precision test away from the real axis."""
    import mpmath as mp

    with mp.workdps(65):
        def base(z):
            return mp.exp(mp.euler*z)*mp.rgamma(1-z)

        def gamma_product(rows, z):
            return mp.fprod(base(z/d)**coeff for d, coeff in rows.items())

        checks = 0
        for w in (mp.mpc("1.25", ".5"), mp.mpc("2.1", "-.75")):
            z = mp.gamma(1+w)
            rows = {1: 1}
            for p in (2, 3, 5, 7):
                expected = gamma_product(rows, z)*gamma_product(rows, z/(p*p))
                expected /= gamma_product(rows, z/p)**2
                rows = prime_step(rows, p, -1, max(rows)*p*p)
                value = gamma_product(rows, z)
                assert abs(value/expected-1) < mp.mpf("1e-52")
                # Reflection in the imaginary axis chart measures the same signed orders.
                r = abs(z)
                log_norm = mp.log(abs(gamma_product(rows, mp.j*r)))
                reflected = mp.fsum(coeff*mp.log(mp.sinh(mp.pi*r/d)/(mp.pi*r/d))/2
                                    for d, coeff in rows.items())
                assert abs(log_norm-reflected) < mp.mpf("1e-52")
                checks += 1
        for m in (1, 2):
            r = (mp.gamma(m+mp.mpf(".5"))/mp.gamma(m))**4
            rows = {1: 1}
            for p in primes_through(m**3):
                rows = prime_step(rows, p, -1, max(rows)*p*p)
            finite = 2*mp.log(abs(gamma_product(rows, mp.j*r)))
            # Independent clipped full product with an unsigned log-tail allowance.
            cap = 5000
            sources = primes_through(isqrt(cap))
            sharp = mp.fsum(squarefree_sign(n, sources)*mp.log1p((r/n)**2)
                            for n in range(1, cap+1))
            lo, hi = missing_prime_bias(m)
            lower, upper = (mp.mpf(v.numerator)/v.denominator for v in (lo, hi))
            assert lower < finite-sharp-r*r/cap <= finite-sharp+r*r/cap < upper
    return checks


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    steps, orders = check_orders()
    print(f"{steps} successive source/marker steps and {orders} integer orders agree")
    print(f"{test_complex_charts()} nonreal Gamma products and reflection checks agree")
    print("m,physical_cap,depth,lower_S_times_1000000,upper_S_times_1000000,"
          "lower_log_bias_times_1000,upper_log_bias_times_1000")
    for m in (1, 2, 3, 4, 8, 12):
        depth = m.bit_length() + 5
        lower, upper = radial_enclosure(m, depth)
        assert lower <= upper and upper-lower < Fraction(1, 100)
        bias_lo, bias_hi = missing_prime_bias(m)
        print(f"{m},{2*m*m},{depth},{int(lower*10**6//1)},{-int(-upper*10**6//1)},"
              f"{int(bias_lo*1000//1)},{-int(-bias_hi*1000//1)}")


if __name__ == "__main__":
    main()
