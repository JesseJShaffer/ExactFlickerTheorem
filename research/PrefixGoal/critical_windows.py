"""Bound both endpoints of the admissible Jensen coefficient window over exact rationals."""
import argparse
import ast
import json
import re
from fractions import Fraction
from math import ceil, comb, factorial, floor, prod
from pathlib import Path

from sympy import Poly, Rational, oo, symbols

HERE = Path(__file__).resolve().parent
T = symbols("t")
DISPLAY_SCALE = 10**21


def polynomial_range(boxes, x):
    """Horner enclosure for descending coefficient intervals on a real interval."""
    low, high = 0, 0
    for a, b in boxes:
        products = (low*x[0], low*x[1], high*x[0], high*x[1])
        low, high = min(products)+a, max(products)+b
    return low, high


def weighted(boxes, degree):
    return [(comb(degree, k)*a, comb(degree, k)*b)
            for k, (a, b) in enumerate(boxes)]


def critical_window(boxes, degree):
    previous = weighted(boxes[:degree], degree-1)
    primitive = weighted(boxes[:degree], degree) + [(0, 0)]
    midpoint = Poly.from_list([a+b for a, b in previous], gens=T)
    estimates = midpoint.intervals(eps=Rational(1, 2**82))
    if len(estimates) != degree-1 or any(m != 1 for _, m in estimates):
        raise ValueError("The midpoint derivative lacks simple real roots")

    cuts = []
    last_right = None
    for index, ((a, b), _) in enumerate(estimates, 1):
        center = Fraction(round(Fraction((a+b)/2)*2**80), 2**80)
        # For ordered critical points the sign on the right follows from the leading term.
        rising = (degree-1-index) % 2 == 0
        for power in range(78, -1, -1):
            radius = Fraction(1, 2**power)
            left, right = center-radius, center+radius
            if right >= 0 or (last_right is not None and left <= last_right):
                raise ValueError("Critical enclosures overlap or leave the negative half-line")
            left_values = polynomial_range(previous, (left, left))
            right_values = polynomial_range(previous, (right, right))
            if rising and left_values[1] < 0 < right_values[0]:
                break
            if not rising and right_values[1] < 0 < left_values[0]:
                break
        else:
            raise ValueError("Could not certify critical endpoint signs")
        last_right = right
        pmin, pmax = polynomial_range(previous, (left, right))
        error = degree*radius*max(abs(pmin), abs(pmax))
        blo, bhi = polynomial_range(primitive, (center, center))
        # B' = degree * P, hence this encloses -B(actual critical point).
        cuts.append((index, rising, -bhi-error, -blo+error))

    top_low, top_high = boxes[degree]
    top_ref = Fraction(top_low+top_high, 2)
    lowers = [row for row in cuts if not row[1]]
    uppers = [row for row in cuts if row[1]]
    lower = max(row[2] for row in lowers), max(row[3] for row in lowers)
    upper = min(row[2] for row in uppers), min(row[3] for row in uppers)
    if not lower[1] < top_low <= top_high < upper[0]:
        raise ValueError("Actual top coefficient is not certified strictly inside")

    def enclose(values):
        return [floor(DISPLAY_SCALE*values[0]/top_ref), ceil(DISPLAY_SCALE*values[1]/top_ref)]

    return {
        "critical_count": len(cuts),
        "lower": enclose(lower), "upper": enclose(upper),
        "coefficient": enclose((top_low, top_high)),
        "possible_lower_indices": [i for i, _, _, hi in lowers if hi >= lower[0]],
        "possible_upper_indices": [i for i, _, lo, _ in uppers if lo <= upper[1]],
    }


def historical_corners(family, boxes, scale):
    tag = {"xi": "Xi", "chi4": "Chi4", "chi12": "Chi12"}[family]
    owner = HERE.parents[1]/"RiemannHypothesis"/"Research"/(tag+"Row0Deg9To12JensenTheorem.lean")
    match = re.search(r"private def \w*moms13 : List .*? := (\[.*?\])", owner.read_text(), re.S)
    old = ast.literal_eval(match[1])
    if len(old) != 13:
        raise ValueError("Historical coefficient length changed")
    bands = [[Fraction(a*factorial(k), 10**36*factorial(2*k)) for a in pair]
             for k, pair in enumerate(old)]
    bands += [[Fraction(a, scale) for a in pair] for pair in boxes[13:]]
    counts = {}
    constant_fiber = []
    for degree in range(13, 17):
        pair_counts = []
        for flip in (0, 1):
            coeff = [comb(degree, k)*bands[k][(k+flip) % 2] for k in range(degree+1)]
            p = Poly.from_list(coeff, gens=T)
            roots = p.intervals()
            if any(right > 0 or mult != 1 for (_, right), mult in roots) or p.gcd(p.diff()).degree() != 0:
                raise ValueError("Corner root assumptions changed")
            pair_counts.append(len(roots))
            if degree == 13:
                # Fix the 13 old coefficients, vary the actual new constant throughout its band.
                poly_boxes = [(v, v) for v in coeff[:-1]]+[bands[13]]
                criticals = p.diff().intervals(eps=Rational(1, 2**82))
                if len(criticals) != degree-1 or any(m != 1 for _, m in criticals):
                    raise ValueError("Historical degree-12 corner has a nonsimple critical chart")
                missed = []
                for index, ((a, b), _) in enumerate(criticals, 1):
                    low, high = polynomial_range(poly_boxes, (Fraction(a), Fraction(b)))
                    if low <= 0 <= high:
                        raise ValueError("Thirteenth moment band might cross an extremum")
                    rising = (degree-1-index) % 2 == 0
                    if (low > 0) == rising:
                        missed.append(index)
                if degree-2*len(missed) != len(roots):
                    raise ValueError("Wrong extrema disagree with exact root isolation")
                constant_fiber.append(missed)
        counts[str(degree)] = pair_counts
    return counts, constant_fiber


def shifted_checks(boxes):
    """Run the same extension rule along every positive shift supported by this packet."""
    checked = 0
    least = None
    for shift in range(1, len(boxes)-5):
        for degree in range(5, len(boxes)-shift):
            row = critical_window(boxes[shift:], degree)
            room = min(row["coefficient"][0]-row["lower"][1],
                       row["upper"][0]-row["coefficient"][1])
            if room <= 0:
                raise ValueError("Rounded bounds lost strict separation on a shifted row")
            checked += 1
            if least is None or room < least[0]:
                least = (room, degree, shift)
    return {"rows": checked, "minimum_relative_room_floor": least[0],
            "binding_degree": least[1], "binding_shift": least[2]}


def boundary_controls():
    """Test the closed conditions, and the defect count when all criticals are simple."""
    controls = [[-3, -1], [-8, -7, -2, -1], [-2, -2, -2], [-5, -2, -2, -1],
                [-6, -6, -2, -2], [-4]]
    cases = 0
    for roots in controls:
        p = Poly(prod(T-r for r in roots), T)
        base = p.integrate()*(p.degree()+1)
        levels = sorted({-base.eval(r) for r in roots})
        constants = [levels[0]-1, levels[-1]+1, *levels]
        constants += [(a+b)/2 for a, b in zip(levels, levels[1:])]
        for c in constants:
            f = base+c
            real_count = sum(mult*factor.count_roots(-oo, oo) for factor, mult in f.sqf_list()[1])
            missed = 0
            shared_ok = True
            for r in set(roots):
                if roots.count(r) > 1:
                    shared_ok = shared_ok and f.eval(r) == 0
                else:
                    missed += int(bool(f.eval(r)*p.diff().eval(r) > 0))
            if (real_count == f.degree()) != (shared_ok and missed == 0):
                raise ValueError("Closed-window condition disagrees with Sturm count")
            if len(set(roots)) == len(roots) and f.degree()-real_count != 2*missed:
                raise ValueError("Missed extrema disagree with nonreal multiplicity")
            cases += 1
    return cases


def kernel_and_defect_controls():
    """Check the critical-site recurrence and a genus-zero function with a persistent pair."""
    for n in (0, 1, 5, 17):
        b = Rational(2*n+1, 2)
        previous = Poly(1, T)
        for m in range(1, 18):
            coeff = [(-1)**k*comb(m, k)/prod((b+j for j in range(k)), start=Rational(1))
                     for k in range(m+1)]
            current = Poly.from_list(coeff[::-1], gens=T)
            if current*(m+b-1) != previous*Poly(m+b-1-T, T)+previous.diff()*Poly(T, T):
                raise ValueError("Terminating Laguerre recurrence failed")
            previous = current
    for d in range(2, 17):
        # Entire Taylor coefficients of (1+z^2)cosh(sqrt(z)).
        def gamma(k):
            coeff = Rational(1, factorial(2*k))
            if k >= 2:
                coeff += Rational(1, factorial(2*k-4))
            return factorial(k)*coeff
        p = Poly.from_list([comb(d, k)*gamma(k) for k in range(d+1)], gens=T)
        if p.gcd(p.diff()).degree() != 0 or p.count_roots(-oo, 0) != d-2:
            raise ValueError("Persistent-pair comparison disagrees with Sturm count")
    return {"laguerre_recurrences": 68, "persistent_pair_sturm_rows": 15}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = json.loads((HERE/"finite_prefix_nodes.json").read_text())
    result = {"relative_scale": DISPLAY_SCALE, "boundary_sturm_cases": boundary_controls(),
              "kernel_and_defect_controls": kernel_and_defect_controls(),
              "windows": {}, "positive_shift_tests": {}, "historical_corner_real_counts": {},
              "degree13_missed_extrema_for_entire_top_band": {}}
    for name, boxes in data["boxes"].items():
        result["windows"][name] = {str(d): critical_window(boxes, d) for d in range(13, 17)}
        result["positive_shift_tests"][name] = shifted_checks(boxes)
        corners, misses = historical_corners(name, boxes, data["scale"])
        result["historical_corner_real_counts"][name] = corners
        result["degree13_missed_extrema_for_entire_top_band"][name] = misses
    encoded = json.dumps(result, indent=2, sort_keys=True)+"\n"
    dest = HERE/"critical_windows.json"
    if args.check:
        if encoded != dest.read_text():
            raise ValueError("Recorded endpoint bounds differ from exact replay")
    else:
        dest.write_text(encoded)
    shifted = sum(row["rows"] for row in result["positive_shift_tests"].values())
    print(f"Verified 12 row-zero windows, {shifted} positive-shift windows and 24 historical corners, "
          f"with {result['boundary_sturm_cases']} exact boundary tests.")


if __name__ == "__main__":
    main()
