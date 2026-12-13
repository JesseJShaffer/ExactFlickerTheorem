"""Exact finite ablation. Only the rational curves carry curvature claims."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, prod
from pathlib import Path
import json
import sys

LAST = 40322
LABELS = ("fLogQ", "pLogQ", "sqFlogQ", "sqPlogQ")


def pulse(x, d):
    return x // d - (x - 1) // d


def selector(A, p, e, t, r):
    """#040 wavesetDepthPulse_eq_dvd_indicator at x = A*t+r, differenced at e."""
    x = A * t + r
    depth = prod([p] * e)
    return pulse(x, depth) - pulse(x, depth * p)


def marks(size):
    """stagePrimeList via the first index above 1 passing every incorporated inverse pulse."""
    facts, wheels, bank = [1], [1], []
    counts = Counter()
    for k in range(1, size + 1):
        facts.append(facts[-1] * k)
        w = wheels[-1]
        candidate = 2
        while True:
            # Each candidate keeps physical address and phase. Index one is excluded.
            t, r = divmod(candidate, w)
            flags = [1 - pulse(w*t+r, p) for p in bank]
            counts["invFlickerZ"] += len(flags)
            assert flags == [selector(w, p, 0, t, r) for p in bank]
            counts["wavesetExactSelector"] += len(flags)
            if all(flags):
                break
            candidate += 1
        assert candidate <= w+1
        bank.append(candidate)
        wheels.append(w * candidate)
        counts["stagePrimorial"] += 1
        assert facts[k] == factorial(k)
        assert factorial(k+1) <= wheels[k] <= factorial(2*k)
        assert factorial(2*k) == comb(2*k, k) * facts[k] * facts[k]
    return (facts, wheels, [x*x for x in facts], [x*x for x in wheels]), counts


@lru_cache(None)
def patch(left, right, next_right):
    w, v = right - left, next_right - right
    assert v > w >= left > 0
    a = Q(2, 2*w-1) - Q(1, w)
    b = Q(1, w) - Q(2, 2*v-1)
    assert a > 0 and 0 < b < Q(1, w)
    return w, a, b


def on_rung(marks, k, x):
    w, a, b = patch(*marks[k:k+3])
    t = x - marks[k]
    assert 0 <= t <= w
    den = a*t + b*(w-t)
    chord = k + Q(t, w)
    value = chord + a*b*t*(w-t) / den
    # Independent evaluation from the left tangent with its quadratic remainder.
    assert value == k + Q(2, 2*w-1)*t - (a*t)*(a*t)/den
    return chord, value


def at(marks, x):
    k = bisect_right(marks, x) - 1
    chord, value = on_rung(marks, k, x)
    assert k <= value < k+1 and int(value) == k
    width = Q(1, marks[k+1]-marks[k])
    assert 0 <= value-chord <= width < Q(2, x)
    return k, chord, value


def triple_sign(history):
    a, b, c = history
    diff = c + a - 2*b
    return "negative" if diff < 0 else "positive" if diff > 0 else "zero"


def scan(ruler):
    hist = []
    bins = {tag: Counter() for tag in ("step_control", "chord_control", "smooth")}
    sample = {}
    for x in range(1, LAST+1):
        value = at(ruler, x)
        hist.append(value)
        if x < 3:
            continue
        for tag, col in zip(bins, zip(*hist)):
            bins[tag][triple_sign(col)] += 1
        assert hist[0][2] < hist[1][2] < hist[2][2]
        if x in (5, 6):
            sample[x-2] = [[str(v) for v in col] for col in zip(*hist)]
        hist.pop(0)
    assert bins["smooth"] == {"negative": LAST-2}
    assert set(bins["step_control"]) == {"negative", "zero", "positive"}
    assert bins["chord_control"]["zero"] > 0
    # Both descriptions at the same mark, plus rational probes on either side.
    joins = 0
    for k in range(2, len(ruler)-2):
        knot = ruler[k]
        assert on_rung(ruler, k-1, knot)[1] == on_rung(ruler, k, knot)[1] == k
        before = at(ruler, knot-Q(1,3))[2]
        after = at(ruler, knot+Q(1,5))[2]
        assert 0 < (after-k)*5 < (k-before)*3
        joins += 1
    return {"curvature": bins, "unequal_spacing_joins": joins, "columns_at_3_and_4": sample}


def euler_checks(rulers):
    facts, wheels, sqf, sqp = rulers
    p = Q(0)
    sums, g = [], []
    for n in facts:
        p += Q(1, n)
        sums.append(p)
        g.append(Q(1, n)-1)
    assert g[0] == g[1] == 0
    for k in range(1, len(g)-2):
        assert g[k] > g[k+1] and g[k]+g[k+2] > 2*g[k+1]
        assert (k+1)*(1+g[k+1]) == 1+g[k]
        assert 0 < sums[-1]-sums[k] <= Q(1, k*facts[k])
    for x in range(1, LAST+1):
        f, b, s, t = (bisect_right(v, x)-1 for v in rulers)
        assert f//2 <= b < f and f//2 <= s <= f
        assert s//2 <= t < s
        assert s == bisect_right(facts, isqrt(x))-1
        assert t == bisect_right(wheels, isqrt(x))-1
        assert 1+g[f+1] < Q(1, x) <= 1+g[f]
        assert Q(1, f*facts[f]) < Q(2, x)
    return len(g)-3


def probe():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rulers, counts = marks(42)
    results = {name: scan(ruler) for name, ruler in zip(LABELS, rulers)}
    counts["gLogQ_curvature"] = euler_checks(rulers)
    counts["euler_curve_pincer"] = LAST
    counts["curve_discrete_concavity"] = len(rulers)*(LAST-2)
    counts["rung_continuity_value"] = sum(row["unequal_spacing_joins"] for row in results.values())
    # An external prime at depth two, with its actual slot and quotient.
    A, p = rulers[1][4], 13
    t, r = divmod(2*p*p, A)
    x = A*t + r
    u, rem = divmod(x, p)
    readings = [selector(A, p, e, t, r) for e in range(4)]
    counts["wavesetExactSelector"] += len(readings)
    assert (x, t, r, u, rem) == (338, 1, 128, 26, 0) and readings == [0, 0, 1, 0]
    return {"all_checks_ok": True, "native_operator_receipts": counts,
            "positive_integer_range": [1, LAST], "triples_start": [1, LAST-2],
            "second_difference_order": "right + left - 2*middle, control only on step and chord",
            "columns": ["raw integer step", "affine chord", "curved rational envelope"],
            "paired": results, "first_wheels": rulers[1][:9],
            "address_check": {"A": A, "x": x, "t_wave": t, "r_slot": r,
                              "p": p, "u_cof": u, "rem": rem, "selectors_0_to_3": readings}}


if __name__ == "__main__":
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("receipt_curves.json")
    target.write_text(json.dumps(probe(), indent=2, sort_keys=True) + "\n")
