"""Exact projective-coordinate checks. Run python3 -B and compare stdout with the receipt."""

import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ImaginaryPrimePulseGenerator"))
from verify_2d_prime_generator import gauss_add, gauss_conj, gauss_mul, gauss_norm, gauss_sub

ZERO, ONE, I = (0, 0), (1, 0), (0, 1)
ORIGIN, INFINITY = (ZERO, ONE), (ONE, ZERO)


def neg(z):
    return -z[0], -z[1]


def ratio(p, q):
    if q == ZERO:
        raise ValueError("A finite affine chart requires a nonzero denominator")
    x, y = gauss_mul(p, gauss_conj(q))
    return Fraction(x, gauss_norm(q)), Fraction(y, gauss_norm(q))


def equivalent(u, v):
    p, q = u
    r, s = v
    return gauss_mul(p, s) == gauss_mul(q, r)


def sphere(u):
    p, q = u
    denominator = gauss_norm(p) + gauss_norm(q)
    if denominator == 0:
        raise ValueError("The homogeneous pair [0:0] is invalid")
    y, z = gauss_mul(p, gauss_conj(q))
    return tuple(Fraction(v, denominator) for v in
                 (gauss_norm(q) - gauss_norm(p), 2*y, 2*z))


def test_circle():
    pivots = {(0, 1): (1, 0), (1, 0): (-1, 0), (1, 1): (0, 1), (-1, 1): (0, -1)}
    n = finite = at_infinity = 0
    for p, q in product(range(-32, 33), repeat=2):
        if p == q == 0:
            continue
        n += 1
        x, y, z = sphere(((p, 0), (q, 0)))
        assert z == 0 and x*x + y*y == 1
        assert sphere(((q, 0), (p, 0))) == (-x, y, 0)
        if (p, q) in pivots:
            assert (x, y) == pivots[p, q]
        if q:
            t = Fraction(p, q)
            assert (x, y) == ratio((1, t), (1, -t))
            finite += 1
        else:
            assert (x, y) == (-1, 0)
            at_infinity += 1
        if p:
            s = Fraction(q, p)
            assert (x, y) == ((s*s-1)/(1+s*s), 2*s/(1+s*s))
    return {"valid_integer_pairs": n, "affine_chart_checks": finite,
            "infinity_representatives": at_infinity}


def test_sphere(points):
    classes = {}
    for u in points:
        p, q = u
        x, y, z = sphere(u)
        assert x*x + y*y + z*z == 1
        assert sphere((q, p)) == (-x, y, -z)
        if q == ZERO:
            assert x == -1 and equivalent(u, INFINITY)
        else:
            assert (y/(1+x), z/(1+x)) == ratio(p, q)
        if p != ZERO:
            assert (y/(1-x), -z/(1-x)) == ratio(q, p)
        previous = classes.setdefault((x, y, z), u)
        assert equivalent(previous, u)
        for k in (I, (1, 1), (-2, 3)):
            scaled = gauss_mul(k, p), gauss_mul(k, q)
            assert equivalent(u, scaled) and sphere(scaled) == (x, y, z)
    try:
        sphere((ZERO, ZERO))
    except ValueError:
        pass
    else:
        raise AssertionError("[0:0] was accepted")
    return {"gaussian_pairs": len(points), "distinct_projective_points": len(classes),
            "scaled_representative_checks": 3*len(points), "invalid_pair_rejected": True}


def act(matrix, u):
    a, b, c, d = matrix
    p, q = u
    return (gauss_add(gauss_mul(a, p), gauss_mul(b, q)),
            gauss_add(gauss_mul(c, p), gauss_mul(d, q)))


def det(matrix):
    a, b, c, d = matrix
    return gauss_sub(gauss_mul(a, d), gauss_mul(b, c))


def test_matrices(points):
    nonsingular = singular = 0
    for matrix in product((ZERO, ONE, neg(ONE), I, neg(I)), repeat=4):
        a, b, c, d = matrix
        if det(matrix) == ZERO:
            row = (a, b) if (a, b) != (ZERO, ZERO) else (c, d)
            kernel_point = (row[1], neg(row[0])) if row != (ZERO, ZERO) else ORIGIN
            assert act(matrix, kernel_point) == (ZERO, ZERO)
            singular += 1
        else:
            pole = (neg(d), c)
            assert act(matrix, pole) != (ZERO, ZERO)
            assert equivalent(act(matrix, pole), INFINITY)
            assert act(matrix, INFINITY) == (a, c)
            nonsingular += 1

    maps = [(ZERO, ONE, ONE, ZERO), (ZERO, neg(ONE), ONE, ZERO),
            (ONE, I, ZERO, ONE), (ONE, I, ONE, neg(I)), ((2, 0), ONE, ONE, (3, 0))]
    assert act(maps[0], ORIGIN) == INFINITY and act(maps[0], INFINITY) == ORIGIN
    assert act(maps[3], (I, ONE))[1] == ZERO and equivalent(act(maps[3], INFINITY), (ONE, ONE))
    finite_pole_hits = 0
    for m in maps:
        a, b, c, d = m
        adj = (d, neg(b), neg(c), a)
        for u in points:
            p, q = u
            image = act(m, u)
            assert image != (ZERO, ZERO) and equivalent(act(adj, image), u)
            if q != ZERO:
                z = ratio(p, q)
                numerator = gauss_add(gauss_mul(a, z), b)
                denominator = gauss_add(gauss_mul(c, z), d)
                if denominator == ZERO:
                    assert equivalent(image, INFINITY)
                    finite_pole_hits += 1
                else:
                    assert ratio(*image) == ratio(numerator, denominator)
    return {"small_matrices": nonsingular+singular, "nonsingular_poles_checked": nonsingular,
            "singular_matrices_with_invalid_image": singular, "round_trips": len(maps)*len(points),
            "finite_pole_hits_in_round_trips": finite_pole_hits}


if __name__ == "__main__":
    gaussian = list(product(range(-2, 3), repeat=2))
    points = [u for u in product(gaussian, repeat=2) if u != (ZERO, ZERO)]
    print(json.dumps({"circle": test_circle(), "sphere": test_sphere(points),
                      "mobius": test_matrices(points)}, indent=2))
