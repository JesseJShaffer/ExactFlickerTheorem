"""Price every positive-rank constraint in the normalized polynomial optimum."""
from fractions import Fraction
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
RECEIPTS = ROOT / "receipts"


def load(name):
    return json.loads((RECEIPTS / name).read_bytes())


def cardinal_prices(hist, nodes):
    """Return exact Lagrange quadrature weights and reprice all monomials."""
    prices = []
    for node in nodes:
        others = [s for s in nodes if s != node]
        denominator = prod(node - s for s in others)
        numerator = sum(mass * prod(r - s for s in others)
                        for r, mass in enumerate(hist) if mass)
        prices.append(Fraction(numerator, denominator))

    for exponent in range(len(nodes)):
        exact = sum(mass * r**exponent for r, mass in enumerate(hist))
        rebuilt = sum(price * node**exponent for node, price in zip(nodes, prices))
        assert rebuilt == exact, (nodes, exponent)
    return prices


def run():
    census = load("w3_census.json")["rows"]
    optimizers = load("w3_unbounded_roots.json")["rows"]
    cells = {}
    for row in optimizers:
        if row["spacing"] == 2:
            key = row["X"], row["d"], row["degree"]
            assert key not in cells
            cells[key] = row
    expected = {(x, d, k) for x in (10**6, 2*10**6, 10**7, 10**8, 10**9)
                for d in (12, 30, 42, 60, 90, 210) for k in (5, 7, 9, 11)}
    assert set(cells) == expected

    output = []
    nonzero_node_count = 0
    for (x, d, degree), row in sorted(cells.items()):
        hist = census[str(x)]["hist"][str(d)]
        assert all(isinstance(h, int) and h >= 0 for h in hist)
        starts = row["lexicographic_first_winner"]
        nodes = [0, 1] + [r for a in starts for r in (a, a + 1)]
        assert len(nodes) == degree + 1 and nodes == sorted(set(nodes))
        assert starts[0] >= 2 and all(b >= a + 2 for a, b in zip(starts, starts[1:]))
        prices = cardinal_prices(hist, nodes)
        assert all(v >= 0 for v in prices[1:])

        # The geode at zero is one; all its other interpolation-node values vanish.
        normalizer = prod(a * (a + 1) for a in starts)
        numerator = sum(h * (1-r) * prod((r-a)*(r-a-1) for a in starts)
                        for r, h in enumerate(hist))
        attained = Fraction(numerator, normalizer)
        assert attained == prices[0] == Fraction(row["exact_optimum_normalized"])
        assert -(-attained.numerator // attained.denominator) == row["integer_bound"]
        nonzero_node_count += degree
        output.append({"X": x, "d": d, "degree": degree, "nodes": nodes,
                       "quadrature_prices": list(map(str, prices)),
                       "attained_normalized_bound": str(attained),
                       "degree_ceiling_integer_lower": row["integer_bound"]})

    assert len(output) == 120 and nonzero_node_count == 960
    result = {
        "evidence_class": "CERTIFIED_FINITE",
        "rows": output,
        "certified_cells": len(output),
        "nonnegative_prices_at_positive_nodes": nonzero_node_count,
        "definition": "For every P of degree at most k with P(0)=1 and P(r)<=0 for positive integers: sum h(r) P(r) = c0 + sum_{i>0} ci P(ti) <= c0. The reported Geode attains c0. Monomials of degrees 0 through k are repriced exactly.",
        "scope": "Opened single-rank histograms; inequalities at the displayed positive integer nodes suffice for the upper certificate."
    }
    (RECEIPTS / "w3_polynomial_duals.json").write_text(
        json.dumps(result, sort_keys=True, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    run()
