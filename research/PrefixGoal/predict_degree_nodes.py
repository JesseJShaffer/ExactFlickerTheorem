"""Test row-zero interior signs at sites selected using only the preceding moments."""
import argparse
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

from sympy import Poly, Rational, oo, symbols

ROOT = Path(__file__).resolve().parent


def critical_sites(previous):
    """Rational approximations to the critical sites of the reciprocal polynomial."""
    m = len(previous)
    t = symbols("t")
    # The missing factor m/2 and the common dyadic scale are positive.
    derivative = Poly(sum(comb(m-1, k)*(lo+hi)*t**(m-1-k)
                          for k, (lo, hi) in enumerate(previous)), t)
    intervals = derivative.intervals(eps=Rational(1, 10**11))
    if len(intervals) != m-1 or any(mult != 1 or right >= 0 for (_, right), mult in intervals):
        raise ArithmeticError("The preceding midpoint polynomial lacks separated negative roots")
    return [Fraction((left+right)/2) for (left, right), _ in intervals]


def certify(boxes, degree):
    sites = critical_sites(boxes[:degree])
    top_lo, top_hi = boxes[degree]
    lower_cuts, upper_cuts = [0], []
    for i, t in enumerate(sites, start=1):
        # A_m(t) = gamma_m - cut, so the sign is determined by one scalar at every site.
        weights = [-comb(degree, k)*t**(degree-k) for k in range(degree)]
        if (degree-i) % 2 == 0:
            lower_cuts.append(sum(max(w*a, w*b) for w, (a, b) in zip(weights, boxes)))
        else:
            upper_cuts.append(sum(min(w*a, w*b) for w, (a, b) in zip(weights, boxes)))
    gap = min(top_lo-max(lower_cuts), min(upper_cuts)-top_hi)
    if not (boxes[0][0] > 0 and top_lo > 0 and gap > 0):
        raise ArithmeticError(f"degree {degree} has insufficient signed separation")
    return {"sites": [str(t) for t in sites], "relative_room": str(gap/top_hi)}


def check_constant_perturbation():
    """Count every real root for the positive two-atom model in the proof report."""
    x = symbols("x")
    for d in range(1, 18):
        cosine_row = sum(comb(d, k)*Rational(4**k*factorial(k), factorial(2*k))*x**k
                         for k in range(d+1))
        p = Poly((1+cosine_row)/2+Rational(1, 25), x)
        expected = d if d <= 16 else 15
        if p.gcd(p.diff()).degree() != 0 or p.count_roots(-oo, 0) != expected:
            raise ArithmeticError(f"Constant perturbation guard failed at degree {d}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    opts = parser.parse_args()
    check_constant_perturbation()
    raw = json.loads((ROOT/"finite_prefix_nodes.json").read_text())
    runs = {name: {str(d): certify(boxes, d) for d in range(13, 17)}
            for name, boxes in raw["boxes"].items()}
    output = ROOT/"predicted_degree_nodes.json"
    encoded = json.dumps(runs, indent=2, sort_keys=True)+"\n"
    if opts.check:
        if output.read_text() != encoded:
            raise ValueError("Recorded critical sites or margins differ from replay")
    else:
        output.write_text(encoded)
    for name, rows in runs.items():
        print(name, [f"{float(Fraction(row['relative_room'])):.4g}" for row in rows.values()])
    print("Exact Sturm counts for the comparison model: all roots real through 16, 15 real roots at 17.")


if __name__ == "__main__":
    main()
