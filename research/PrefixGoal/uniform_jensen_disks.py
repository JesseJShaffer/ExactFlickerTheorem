"""Count roots of the complete rescaled Jensen polynomial on nested disks at every degree >= 13."""
import argparse
import json
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm
from pathlib import Path

from sympy import Poly, hermite_prob, symbols

HERE = Path(__file__).resolve().parent
BASE = 13
HIGH_ORDER = 48
HIGH_SCALE = 2**480
HIGH_PANELS = 1024
HIGH_SOURCE_BITS = 480


def convolve(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def bernstein(points):
    """Convert power coefficients on [0,1] to Bernstein coefficients times degree factorial."""
    n = len(points)-1
    return [sum(points[k]*comb(i, k)*(factorial(n)//comb(n, k)) for k in range(i+1))
            for i in range(n+1)]


def split(points):
    """de Casteljau halves, each on its own unit interval with one common positive scale."""
    left, right = [], []
    while points:
        shift = len(points)-1
        left.append(points[0] << shift)
        right.append(points[-1] << shift)
        points = [a+b for a, b in zip(points, points[1:])]
    return left, right[::-1]


def positive_rect(chart, depth=0):
    if min(map(min, chart)) > 0:
        return 1
    if depth >= 24 or max(map(max, chart)) <= 0:
        raise ValueError("Could not certify the circle boundary over this parameter rectangle")
    if depth % 2 == 0:
        halves = [split(row) for row in chart]
        return sum(positive_rect([row[side] for row in halves], depth+1) for side in (0, 1))
    cols = [split(col) for col in zip(*chart)]
    return sum(positive_rect(list(zip(*(col[side] for col in cols))), depth+1) for side in (0, 1))


def boundary(radius_coeffs, error):
    """Certify |P(v,R exp(iθ))|²-error²>0 for 0<=v<=1 and every angle."""
    # Integerize all coefficient polynomials in v and the error with the same scale.
    den = lcm(error.denominator, *(x.denominator for row in radius_coeffs for x in row))
    rows = [[int(x*den) for x in row] for row in radius_coeffs]
    integral_error = int(error*den)
    n = len(rows)-1
    mv = 2*max(len(row)-1 for row in rows)
    coefficients = [[0]*(n+1) for _ in range(mv+1)]
    coefficients[0][0] = -integral_error**2
    chebyshev = [[1], [-1, 2]]
    for j in range(2, n+1):
        row = convolve([-2, 4], chebyshev[-1])
        for k, old in enumerate(chebyshev[-2]):
            row[k] -= old
        chebyshev.append(row)
    for i, a in enumerate(rows):
        for j in range(i+1):
            overlap = convolve(a, rows[j])
            multiplier = 1 if i == j else 2
            for v, coeff in enumerate(overlap):
                for u, t in enumerate(chebyshev[i-j]):
                    coefficients[v][u] += multiplier*coeff*t
    u_chart = [bernstein(row) for row in coefficients]
    chart = list(zip(*(bernstein(col) for col in zip(*u_chart))))
    return positive_rect(chart)


def pi_lower():
    def arc(q, terms):
        return sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(terms))
    low = F(3141592653, 10**9)
    if 16*arc(5, 8)-4*arc(239, 3) <= low:
        raise ValueError("Machin lower bound failed")
    return low


def tail_bound(fam, radius, coeffs):
    """Subtract the known positive Taylor head from a rigorous upper bound at Y>R."""
    conductor = {"xi": 1, "chi4": 4, "chi12": 12}[fam]
    parity = int(fam == "chi4")
    candidates = []
    for s in range(6+parity, 65, 2):
        power = (s+parity)//2
        y = F(2*s-1, 2)**2
        if y <= radius:
            continue
        upper = (conductor/pi_lower())**power * factorial(power-1)
        upper *= 1+F(1, 2**s)*(1+F(2, s-1))
        if fam == "xi":
            upper *= F(s*(s-1), 2)
        residual = upper-sum(lo*y**k for k, (lo, _) in enumerate(coeffs))
        if residual <= 0:
            raise ValueError("Completed-function majorant lies below the known Taylor head")
        candidates.append((residual*(radius/y)**len(coeffs), s))
    return min(candidates)


def disk_count(coeff):
    """Schur reduction at an exact reference point, allowing nonreal roots elsewhere."""
    den = lcm(*(x.denominator for x in coeff))
    row = [int(den*x) for x in coeff]
    inside = 0
    while len(row) > 1:
        first, last = row[0], row[-1]
        if last == 0:
            row.pop()
            continue
        if abs(first) == abs(last):
            raise ValueError("Schur pivot is tied; use another certified reference point")
        if abs(first) < abs(last):
            row = [last*a-first*b for a, b in zip(row, reversed(row))][1:]
            inside += 1
        else:
            row = [first*a-last*b for a, b in zip(row, reversed(row))][:-1]
        common = gcd(*row)
        row = [x//common for x in row]
    if row[0] == 0:
        raise ValueError("Identically zero Schur remainder")
    return inside


def disk_inputs(fam, boxes, scale, radius):
    coeffs = [(F(lo, scale*factorial(k)), F(hi, scale*factorial(k)))
              for k, (lo, hi) in enumerate(boxes)]
    error, s = tail_bound(fam, radius, coeffs)
    error += sum((hi-lo)*radius**k/2 for k, (lo, hi) in enumerate(coeffs))
    return coeffs, error, s


def fixed_disk_count(fam, boxes, scale, radius, start_degree):
    """Transfer a reference circle at inverse degree zero to a full degree tail."""
    if radius <= 0 or start_degree < 1:
        raise ValueError("Need a positive radius and starting degree")
    coeffs, error, _ = disk_inputs(fam, boxes, scale, radius)
    head = [(a+b)*radius**k/2 for k, (a, b) in enumerate(coeffs)]
    debit = sum(comb(k, 2)*value for k, value in enumerate(head))
    cells = boundary([[value] for value in head], error+debit/start_degree)
    return disk_count(head), cells


def certify(fam, boxes, scale, radius, shrink=0, anchor=BASE):
    if not 0 <= shrink < radius or anchor < 1:
        raise ValueError("Need a positive starting degree and radius throughout")
    coeffs, error, s = disk_inputs(fam, boxes, scale, radius)
    # Round upward to a compact rational error used throughout the whole disk.
    units = 10**12
    error = F(-(-error.numerator*units//error.denominator), units)
    falling = [F(1)]
    radial_power = [F(1)]
    rows = []
    for k, (lo, hi) in enumerate(coeffs):
        rows.append([p*(lo+hi)/2 for p in convolve(falling, radial_power)])
        if k:
            falling = convolve(falling, [1, F(-k, anchor)])
        radial_power = convolve(radial_power, [radius, -shrink] if shrink else [radius])
    cells = boundary(rows, error)
    count = disk_count([row[0] for row in rows])
    if disk_count([sum(row) for row in rows]) != count:
        raise ValueError("The exact Schur counts differ across the homotopy")
    # Independent Sturm cross-check when the known degree-13 reference is available.
    if anchor == BASE:
        t = symbols("t")
        base = Poly.from_list([sum(row) for row in reversed(rows)], gens=t)
        if (base.degree() != BASE or base.gcd(base.diff()).degree() != 0
                or len(base.intervals()) != BASE or base.count_roots(-1, 1) != count):
            raise ValueError("Reference Sturm and Schur counts disagree")
    return count, s, error, cells


def multiple_root_controls():
    """Check the leading rescaled polynomial exactly for a multiple negative root at -2."""
    x = symbols("x")
    for m in range(1, 10):
        # F(z)=(z+2)^m, d^(-1/2)=step, z=-2+step*x.
        coefficients = [0]*(m+1)
        for k in range(m+1):
            weights = [1]
            for j in range(k):
                weights = convolve(weights, [1, 0, -j])
            for power, weight in enumerate(weights[:m+1]):
                for ell in range(min(k, m-power)+1):
                    coefficients[power+ell] += (comb(m, k)*2**(m-k)*weight*comb(k, ell)*
                                                (-2)**(k-ell)*x**ell)
        coefficients[m] -= 2**m*hermite_prob(m, x/2)
        if any(not Poly(poly, x).is_zero for poly in coefficients):
            raise ValueError("Multiple-root Hermite comparison failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-moments", action="store_true")
    args = parser.parse_args()
    multiple_root_controls()
    low = json.loads((HERE/"finite_prefix_nodes.json").read_text())
    high = json.loads((HERE/"disk_moments48.json").read_text())
    if args.replay_moments:
        from moment_certificates import coefficients
        if coefficients(HIGH_ORDER, HIGH_PANELS, HIGH_SCALE, HIGH_SOURCE_BITS) != high:
            raise ValueError("The 49-moment packet did not reproduce")
    for family, boxes in high.items():
        factor = HIGH_SCALE//low["scale"]
        if len(boxes) != HIGH_ORDER+1 or any(not 0 < a <= b for a, b in boxes):
            raise ValueError("Invalid moment packet")
        if any(not a*factor <= x <= y <= b*factor
               for (a, b), (x, y) in zip(low["boxes"][family], boxes)):
            raise ValueError("Extended quadrature disagrees with an earlier moment")
    charts = {
        "xi": [(240, 0, False), (480, 145, True), (650, 205, True), (965, 392, True)],
        "chi4": [(45, 0, False), (110, 0, False), (174, 0, True), (282, 80, True),
                 (350, 85, True), (470, 142, True)],
        "chi12": [(24, 0, False), (52, 0, False), (84, 0, True), (135, 28, True),
                  (180, 35, True), (245, 55, True), (290, 68, True)],
    }
    for fam, radii in charts.items():
        last_min = last_max = 0
        for expected, (radius, shrink, extended) in enumerate(radii, 1):
            if not (radius-shrink > last_min and radius > last_max):
                raise ValueError("Annuli cross as the degree varies")
            last_min, last_max = radius-shrink, radius
            boxes, scale = (high[fam], HIGH_SCALE) if extended else (low["boxes"][fam], low["scale"])
            count, s, error, cells = certify(fam, boxes, scale, radius, shrink)
            if count != expected:
                raise ValueError("Documented root count changed")
            print(f"{fam:5s} radius={radius}-{shrink}v count={count} s={s} "
                  f"error<={error} rectangles={cells}")
    for fam, radius, degree, expected in (("xi", 990, 2**58, 4), ("chi4", 480, 2**59, 6)):
        count, cells = fixed_disk_count(fam, high[fam], HIGH_SCALE, radius, degree)
        if count != expected:
            raise ValueError("Fixed-radius degree-tail count changed")
        print(f"{fam:5s} radius={radius} d>={degree} count={count} rectangles={cells}")


if __name__ == "__main__":
    main()
