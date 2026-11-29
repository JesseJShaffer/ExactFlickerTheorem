"""Audit signed smooth prime updates and quartic clips using integer arithmetic."""

from fractions import Fraction
from functools import cache
from math import comb, factorial, isqrt, prod

from check_split_window import clear
from check_squarefree_owners import squarefree_sign


@cache
def direct(wave, cap, order):
    value = Fraction(0)
    for n in range(1, min(wave, cap) + 1):
        if wave % n:
            continue
        sign = (-1)**sum(n % p == 0 for p in (2, 3, 5, 7, 11))
        inv = Fraction(1, n*n)
        value += sign * inv * (1 - inv)**order
    return value


def check_updates():
    wave, checks, signs = 1, 0, 0
    for p in (2, 3, 5, 7, 11):
        for cap in sorted({0, 1, p - 1, p, p + 1, 29, 30, 31, 101, 211, wave * p}):
            for order in range(9):
                mean = sum(comb(order, j) * (p*p-1)**(order-j) * direct(wave, cap//p, j)
                           for j in range(order+1)) / Fraction((p*p)**order)
                assert direct(wave*p, cap, order) == direct(wave, cap, order) - mean / (p*p)
                checks += 1
                if 4*order <= p*p and p <= cap:
                    assert Fraction(1, 18) <= mean <= Fraction(61, 36)
                    signs += 1
        wave *= p
    # The finite Euler/binomial expression is independent of physical row enumeration.
    for order in range(9):
        total = sum((-1)**j * comb(order, j)
                    * prod(1-Fraction(1, p**(2*j+2)) for p in (2, 3, 5, 7, 11))
                    for j in range(order+1))
        assert total == direct(wave, wave, order)
    tails = 0
    alphabet = (2, 3, 5, 7, 11)
    for index in range(1, len(alphabet)):
        old = alphabet[:index]
        p, w = old[-1], prod(old)
        for k in range(1, 9):
            estimate = direct(w, w, k)
            for h in range(1, k+2):
                j = h-1
                def moment(ps):
                    return prod(1-Fraction(1, q**(2*j+2)) for q in ps)
                estimate += (-1)**j*comb(k,j)*(moment(alphabet)-moment(old))
                error = 2*Fraction(comb(k,h), (2*h+1)*p**(2*h+1))
                assert abs(direct(wave, wave, k) - estimate) <= error
                tails += 1
    return checks, signs, tails


UNIT = 1 << 384


def multiply(a, b):
    return a[0]*b[0]//UNIT, -(-(a[1]*b[1])//UNIT)


def weight_interval(n, order):
    """Outward enclosure of n^-2 (1-n^-2)^order in units of 1/UNIT."""
    sq = n*n
    base = (UNIT*(sq-1)//sq, -(-(UNIT*(sq-1))//sq))
    power = (UNIT, UNIT)
    while order:
        if order % 2:
            power = multiply(power, base)
        order //= 2
        if order:
            base = multiply(base, base)
    return power[0]//sq, -(-power[1]//sq)


def arctan_interval(q):
    total = sum(Fraction((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(60))
    return total, total + Fraction(1, 121*q**121)


@cache
def bernoulli(n):
    if n == 0:
        return Fraction(1)
    return -sum(comb(n+1,j)*bernoulli(j) for j in range(n)) / (n+1)


@cache
def inverse_even_zeta(exponent):
    # Machin's identity and the signed next term in the arctangent series.
    a, b = arctan_interval(5), arctan_interval(239)
    pi_lo, pi_hi = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    constant = 2*factorial(exponent) / abs(bernoulli(exponent))
    lo = UNIT * constant / (2*pi_hi)**exponent
    hi = UNIT * constant / (2*pi_lo)**exponent
    return lo.numerator//lo.denominator, -(-hi.numerator//hi.denominator)


def corrected_interval(k, cap, h, primes):
    moment_lo = [0]*h
    moment_hi = [0]*h
    low = high = 0
    for n in range(1, cap+1):
        sign = squarefree_sign(n, primes)
        if not sign:
            continue
        lo, hi = weight_interval(n, k)
        low += lo if sign == 1 else -hi
        high += hi if sign == 1 else -lo
        square, denominator = n*n, n*n
        for j in range(h):
            lo, hi = UNIT//denominator, -(-UNIT//denominator)
            moment_lo[j] += lo if sign == 1 else -hi
            moment_hi[j] += hi if sign == 1 else -lo
            denominator *= square
    for j in range(h):
        lo, hi = inverse_even_zeta(2*j+2)
        lo, hi = lo-moment_hi[j], hi-moment_lo[j]
        coeff = (-1)**j * comb(k,j)
        low += coeff*(lo if coeff >= 0 else hi)
        high += coeff*(hi if coeff >= 0 else lo)
    denominator = (2*h+1)*cap**(2*h+1)
    remainder = -(-(UNIT*comb(k,h))//denominator)
    return low-remainder, high+remainder


def all_sources_at_most(n, cutoff, primes):
    for p in primes:
        if n <= cutoff:
            return True
        if p > cutoff or p*p > n:
            break
        while n % p == 0:
            n //= p
    return n <= cutoff


def check_clips():
    for n in (1, 2, 3, 6, 15, 30, 31):
        for k in (0, 1, 2, 5, 16, 41):
            lo, hi = weight_interval(n, k)
            exact = UNIT * Fraction((n*n-1)**k, (n*n)**(k+1))
            assert lo <= exact <= hi
    multipliers = (2, 4, 8, 12, 16, 24)
    primes = []
    for n in range(2, isqrt(8 * max(multipliers)**3) + 1):
        if clear(n, primes):
            primes.append(n)
    for k in range(1, 8):
        v = isqrt(4*k-1)+1
        left, right = corrected_interval(k, v, 1, primes)
        tighter_lo, tighter_hi = corrected_interval(k, v, k+1, primes)
        assert left <= tighter_lo <= tighter_hi <= right
    print("m,k,T,m^3_signed_micro_interval,m^3_unsigned_micro_interval,"
          "m^3_stage_p_le_V_micro_interval,V,h,m^3_infinite_signed_micro_interval,"
          "m^3_infinite_signed_nano_interval_using_h_plus_5")
    for m in multipliers:
        cap, k = 8*m**3, 420*m**4
        signed_lo = signed_hi = unsigned_lo = unsigned_hi = 0
        stage_lo = stage_hi = late_prime_lo = late_prime_hi = 0
        v = isqrt(4*k-1)+1
        for n in range(1, cap+1):
            sign = squarefree_sign(n, primes)
            if not sign:
                continue
            lo, hi = weight_interval(n, k)
            unsigned_lo += lo
            unsigned_hi += hi
            if sign == 1:
                signed_lo += lo
                signed_hi += hi
            else:
                signed_lo -= hi
                signed_hi -= lo
            if all_sources_at_most(n, v, primes):
                stage_lo += lo if sign == 1 else -hi
                stage_hi += hi if sign == 1 else -lo
            elif clear(n, primes):
                late_prime_lo += UNIT//(n*n)
                late_prime_hi += -(-UNIT//(n*n))
        def show(lower, upper, units=10**6):
            scale = units*m**3
            return f"[{lower*scale//UNIT},{-(-upper*scale//UNIT)}]"
        assert 18*(stage_hi-signed_lo) >= late_prime_lo
        assert 36*(stage_lo-signed_hi) <= 61*late_prime_hi
        h = 1 + ((m-1).bit_length()+1)//2
        assert 4**(h-1) >= m and (h == 1 or 4**(h-2) < m)
        inf_lo, inf_hi = corrected_interval(k, v, h, primes)
        fine_lo, fine_hi = corrected_interval(k, v, h+5, primes)
        assert inf_lo <= fine_hi and fine_lo <= inf_hi
        assert inf_lo <= inf_hi and inf_lo <= signed_hi + Fraction(UNIT,cap)
        assert signed_lo - Fraction(UNIT,cap) <= inf_hi
        print(f"{m},{k},{cap},{show(signed_lo,signed_hi)},{show(unsigned_lo,unsigned_hi)},"
              f"{show(stage_lo,stage_hi)},{v},{h},{show(inf_lo,inf_hi)},"
              f"{show(fine_lo,fine_hi,10**9)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions for certificate replay")
    updates, signs, tails = check_updates()
    print(f"{updates} rational updates, {signs} forced-sign checks, {tails} tail comparisons "
          "and 9 Euler differences passed.")
    check_clips()
