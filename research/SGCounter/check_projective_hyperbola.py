"""Exact replay of the factor conic, its reciprocal image, and Gaussian cofactor rows."""

from collections import Counter
from fractions import Fraction
from math import isqrt

from check_gaussian_species import (
    canonical, chi4, divisors, gaussian_factors, multiply, norm, prime_sources,
    quotient, representatives,
)


def quadratic_fields(z):
    x, y = z
    return x*x-y*y, 2*x*y


def reciprocal(gamma, z):
    x, y = z
    a, b = multiply(gamma, (x, -y))
    return Fraction(-a, norm(z)), Fraction(-b, norm(z))


def direction(z):
    """Angular double on the unit circle, retaining rational coordinates."""
    f, g = quadratic_fields(z)
    return Fraction(f, norm(z)), Fraction(g, norm(z))


def project_reciprocal(n, x, y, height):
    """Affine image of [x:y:height] under the homogenized J_n, wherever x²+y²>0."""
    den = x*x+y*y
    return Fraction(-n*x*height, den), Fraction(n*y*height, den)


def replay_factor_conic(limit):
    rows = half_integral = on_circle = 0
    for n in range(1, limit + 1):
        pairs = {(d, n//d) for d in divisors(n) if d*d <= n}
        recovered = set()
        for y2 in range(n):
            x2 = isqrt(4*n + y2*y2)
            if x2*x2-y2*y2 == 4*n and (x2-y2) % 2 == 0:
                recovered.add(((x2-y2)//2, (x2+y2)//2))
        assert pairs == recovered
        for d, u in pairs:
            z = Fraction(u+d, 2), Fraction(u-d, 2)
            x, y = z
            assert x-y == d and x+y == u
            assert (x.denominator == y.denominator == 1) == ((d-u) % 2 == 0)
            if n % 4 == 2:
                assert x.denominator == y.denominator == 2
            half_integral += x.denominator == 2
            for sign, point in ((1, z), (-1, (-y, x))):
                f, g = quadratic_fields(point)
                assert f == sign * n
                w = reciprocal((n, 0), point)
                assert w == project_reciprocal(n, 2*point[0], 2*point[1], 2)
                fw, gw = quadratic_fields(w)
                assert norm(w)**2 == sign*n*fw
                assert reciprocal((n, 0), w) == point
                assert norm(point)*norm(w) == n*n
                assert norm(w) <= n <= norm(point)
                assert (norm(point) == n) == (d == u)
                assert norm(direction(point)) == 1
                assert direction(w) == (direction(point)[0], -direction(point)[1])
                # Directional gradient products for N, Re(z²) and Im(z²).
                a, b = point
                assert (2*a)*(2*b) + (-2*b)*(2*a) == 0
                assert (2*a)*(2*a) + (2*b)*(-2*b) == 4*f != 0
                assert (2*a)*(2*b) + (2*b)*(2*a) == 4*g
            # Raw factor chart Im((d+iu)²) = 2n gives the rotated lemniscate.
            raw = d, u
            assert quadratic_fields(raw)[1] == 2*n
            raw_recip = reciprocal((n, 0), raw)
            assert 2*norm(raw_recip)**2 == -n*quadratic_fields(raw_recip)[1]
            assert reciprocal((n, 0), (d, 0)) == (-u, 0)
            assert reciprocal((n, 0), (0, d)) == (0, u)
            on_circle += d == u
            rows += 1
    assert on_circle == isqrt(limit)
    return rows, half_integral, on_circle


def replay_infinity():
    # At Z=0 the homogeneous factor equation reduces to d*u=0.
    axes = set()
    tangents = set()
    for a in range(-3, 4):
        for b in range(-3, 4):
            if not (a or b) or a*b:
                continue
            axes.add((int(bool(a)), int(bool(b)), 0))
            # [X:Y:Z']=[u+d:u-d:2Z]. The two distinct real branches at infinity
            # map under [X:Y:Z'] -> [-nXZ':nYZ':X²+Y²] to the affine origin.
            x, y = a+b, b-a
            tangents.add(Fraction(y, x))
            assert x*x-y*y == 0 and norm((x, y)) > 0
            assert project_reciprocal(1, x, y, 0) == (0, 0)
    assert axes == {(1, 0, 0), (0, 1, 0)}
    assert tangents == {-1, 1}


def replay_norm_circles(limit):
    orbits = Counter(norm(z) for z in representatives(limit))
    raw_counts = Counter()
    side = isqrt(limit)
    for a in range(-side, side+1):
        for b in range(-side, side+1):
            n = norm((a, b))
            if 0 < n <= limit:
                raw_counts[n] += 1
    for n in range(1, limit+1):
        coefficient = sum(chi4(d) for d in divisors(n))
        assert orbits[n] == coefficient
        assert raw_counts[n] == 4*coefficient
    return sum(orbits.values()), sum(raw_counts.values())


def replay_gaussian_cofactors(side):
    addresses = hits = smaller = 0
    for a in range(-side, side+1):
        for b in range(-side, side+1):
            gamma = a, b
            if gamma == (0, 0):
                continue
            addresses += 1
            # For a Gaussian divisor alpha, N(alpha) <= N(gamma).
            bound = isqrt(norm(gamma))
            for x in range(-bound, bound+1):
                for y in range(-bound, bound+1):
                    alpha = x, y
                    if not (0 < norm(alpha) <= norm(gamma)):
                        continue
                    j = reciprocal(gamma, alpha)
                    beta = quotient(gamma, alpha)
                    integral = all(t.denominator == 1 for t in j)
                    assert integral == (beta is not None)
                    if beta is None:
                        continue
                    assert multiply(alpha, beta) == gamma
                    assert j == tuple(-t for t in beta)
                    assert reciprocal(gamma, j) == alpha
                    assert norm(alpha)*norm(beta) == norm(gamma)
                    assert (norm(alpha) <= norm(beta)) == (norm(alpha)**2 <= norm(gamma))
                    smaller += norm(alpha) <= norm(beta)
                    hits += 1

    # gamma=(1+i)(2+i)3; each factor has a distinct prime norm or inert prime type.
    factors = ((1, 1), (2, 1), (3, 0))
    sources = prime_sources(10)
    gamma = multiply(multiply(factors[0], factors[1]), factors[2])
    assert gaussian_factors(gamma, sources) == dict.fromkeys(factors, 1)
    j = reciprocal(gamma, factors[0])
    assert gamma == (3, 9) and j == (-6, -3)
    assert gaussian_factors(canonical(j), sources) == {factors[1]: 1, factors[2]: 1}
    assert norm(j) == 45 > norm(factors[2]) == 9
    assert reciprocal((30, 0), (2, 0)) == (-15, 0)
    return addresses, hits, smaller


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for replay")
    limit = 256
    rows, halves, axis = replay_factor_conic(limit)
    replay_infinity()
    circles, lattice = replay_norm_circles(10000)
    gamma, pairs, smaller = replay_gaussian_cofactors(4)
    print(f"n=1..{limit}: {rows} unordered factor rows, {halves} half-integral midpoints, "
          f"{axis} diagonal contacts")
    print("both signed hyperbolas and the raw product chart satisfy their reciprocal quartics")
    print("projective infinity: two factor directions, two midpoint slopes, one image node")
    print(f"norms 1..10000: {circles} unit orbits and {lattice} signed, ordered lattice points")
    print(f"{gamma} Gaussian targets: {pairs} ordered divisor rows; "
          f"{smaller} rows meet the fourth-root smaller-factor cutoff")
    print("LPF reversal: 30/2=15 (GPF 5); (3+9i)/(1+i)=6+3i (largest prime factor 3)")


if __name__ == "__main__":
    main()
