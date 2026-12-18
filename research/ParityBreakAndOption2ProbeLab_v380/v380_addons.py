#!/usr/bin/env python3
"""
Astra-Saito Synthetic Algebra & Regression Fixture Verifier (v3.80-research).
Stdlib only, zero kernel imports, zero target prime lookups, NFF-LAW-2c clean.
"""
from __future__ import annotations

import json
import time
from collections import Counter
from fractions import Fraction as Q
from heapq import heappop, heappush
from itertools import product
from math import comb
from pathlib import Path


def ceilrat(q: Q) -> int:
    return -(-q.numerator // q.denominator)


def support_floor(c1_lower: int, c2_upper: int) -> int:
    """Count distinct addresses. C2 counts UNORDERED collisions within each address."""
    a, b = Q(c1_lower), Q(c2_upper)
    if a < 0 or b < 0:
        raise ValueError("nonnegative inputs required")
    if not a:
        return 0
    t = int((a + 2 * b) // a)
    return max(0, ceilrat((2 * t * a - 2 * b) / (t * (t + 1))))


def dyadic_floor(c1_lower: int, c2_upper: int) -> int:
    """Only for multiplicities in {0, 1, 2, 4, 8, ...}."""
    a, b = Q(c1_lower), Q(c2_upper)
    if a < 0 or b < 0:
        raise ValueError("nonnegative inputs required")
    if not a:
        return 0
    t = 1 << (((a + 2 * b) // a).bit_length() - 1)
    return max(0, ceilrat(((3 * t - 1) * a - 2 * b) / (2 * t * t)))


def null_cost(m: int, weights, caps):
    """Minimum unnormalized quadratic cost to place m first owners. None means infeasible."""
    if len(weights) != len(caps) or type(m) is not int or m < 0:
        raise ValueError("bad dimensions")
    heap = []
    for i, (w, k) in enumerate(zip(weights, caps)):
        if type(k) is not int or k < 0 or not isinstance(w, (int, Q)) or w <= 0:
            raise ValueError("bad input")
        if k:
            heappush(heap, (Q(w), i))
    if sum(caps) < m:
        return None
    z = Q(0)
    used = [0] * len(weights)
    for _ in range(m):
        marginal, i = heappop(heap)
        z += marginal
        used[i] += 1
        if used[i] < caps[i]:
            heappush(heap, ((2 * used[i] + 1) * Q(weights[i]), i))
    return z


def crossing(m: int, hits, theta: Q):
    """Return the pre-hit, crossing strike and post-hit populations. Audit only."""
    if not (m > 0 and 0 < theta < 1):
        raise ValueError("bad start")
    r = m
    for i, k in enumerate(hits):
        if not 0 <= k <= r:
            raise ValueError("inconsistent strike")
        if r - k < theta * m:
            return i, r, k, r - k
        r -= k
    return None


def height(n: int, w: int) -> int:
    return max(0, (n + 1) ** 2 // w - n * n // w - 1)


def cubic(r: int, guard: int = 0) -> int:
    return (2 - r) * (4 - r) * (8 - r) - 21 * guard


def hall_deficiency(neighbors) -> int:
    return max(
        sum(bits) - len(set().union(*(s for bit, s in zip(bits, neighbors) if bit)))
        for bits in product((0, 1), repeat=len(neighbors))
    )


def run_synthetic_suite() -> dict:
    t0 = time.time()
    if not __debug__:
        raise RuntimeError("run without -O")
    out = Counter()
    for a in product(range(6), repeat=5):
        s = sum(a)
        b = sum(comb(x, 2) for x in a)
        base = ceilrat(Q(s * s, s + 2 * b)) if s else 0
        strong = support_floor(s, b)
        assert base <= strong <= sum(x > 0 for x in a)
        out["support_cases"] += 1
        out["stronger_than_rounded_PZ"] += int(strong > base)
    for ones, twos, fours, eights in product(range(8), repeat=4):
        s = ones + 2 * twos + 4 * fours + 8 * eights
        b = twos + 6 * fours + 28 * eights
        base = ceilrat(Q(s * s, s + 2 * b)) if s else 0
        strong = support_floor(s, b)
        dyadic = dyadic_floor(s, b)
        assert base <= strong <= dyadic <= ones + twos + fours + eights
        out["dyadic_cases"] += 1
        out["dyadic_beats_PZ"] += int(dyadic > base)
        out["dyadic_beats_integer"] += int(dyadic > strong)
    for weights in [(5, 7, 11), (5, 11, 23), (Q(3, 2), Q(7, 3), 5)]:
        for caps in product(range(4), repeat=3):
            costs = {}
            for x in product(*(range(k + 1) for k in caps)):
                z = sum(w * t * t for w, t in zip(weights, x))
                tot = sum(x)
                costs[tot] = min(z, costs.get(tot, z))
            for m in range(sum(caps) + 2):
                opt = null_cost(m, weights, caps)
                assert opt == costs.get(m)
                if opt is not None:
                    base = m * m / sum(Q(1, w) for w in weights)
                    assert opt >= base
                    out["strict_cost_gain"] += int(opt > base)
                out["cost_cases"] += 1
    assert crossing(10, [5, 1, 4], Q(1, 2)) == (1, 5, 1, 4)
    assert crossing(10, [10], Q(1, 2)) == (0, 10, 10, 0)
    assert crossing(10, [5, 0], Q(1, 2)) is None
    assert crossing(10, [4, 3, 3], Q(1, 2)) == (1, 6, 3, 3)
    out["stop_cases"] = 4
    for w, p in [(2, 3), (6, 5), (30, 7), (210, 11), (2310, 13)]:
        for n in range(3 * w * p // 2 - 3, 3 * w * p // 2 + 4):
            a_fn = lambda v: n * n // v + 1
            b_fn = lambda v: (n + 1) ** 2 // v
            v = w * p
            assert height(n, w) == p * height(n, v) + p * a_fn(v) - a_fn(w) + b_fn(w) - p * b_fn(v)
            if 2 * n >= 3 * v:
                assert height(n, w) >= 3 * p - 1
            out["seam_cases"] += 1
    assert height(35, 30) == 2 and height(35, 6) == 11 < 14
    assert 2310 == 2 * 3 * 5 * 7 * 11 and all(2309 % i for i in range(2, 49))
    z = cubic(1) + cubic(16)
    assert z == -1323 and (61 * z) % 64 == 1 and max(0, 61 * z) % 64 == 0
    assert cubic(1, 1) == 0
    for k in range(1, 16):
        assert cubic(2 ** k) % 64 == 0
    assert hall_deficiency([{1}, {1}, {2, 3}]) == 1
    assert 25 % 24 == 1 and 5 % 24 != 1 and 25 == 5 ** 2
    assert 1003 == 17 * 59 and 1003 % 3 == 1 and 17 % 3 != 1
    out["regression_groups"] = 4

    receipt = {
        "script": "v380_addons.py",
        "all_checks_ok": True,
        "elapsed_s": round(time.time() - t0, 4),
        "native_operator_receipts": {
            "exact_species_dyadic_tests": int(out["dyadic_cases"]),
            "integer_null_cost_tests": int(out["cost_cases"]),
            "seam_and_regression_tests": int(out["seam_cases"] + out["stop_cases"] + out["regression_groups"]),
        },
        "summary": dict(out),
    }
    return receipt


if __name__ == "__main__":
    res = run_synthetic_suite()
    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(res["summary"], sort_keys=True))
