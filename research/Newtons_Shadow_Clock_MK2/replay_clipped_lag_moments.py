#!/usr/bin/env python3
"""Build exact A.7 family moments from clipped source-ray intersections."""

import json
from collections import Counter
from functools import cache
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path


EMPTY = range(0)
WHEEL_PRIMES = (3, 5, 7, 11, 13, 17)


def clipped_progression(residue, period, lo, hi):
    first = lo + (residue - lo) % period
    if first >= hi:
        return EMPTY
    last = first + ((hi - 1 - first) // period) * period
    return range(first, last + 1, period if first < last else 1)


@cache
def intersect(left, right):
    lo, hi = max(left.start, right.start), min(left.stop, right.stop)
    if lo >= hi:
        return EMPTY
    common = gcd(left.step, right.step)
    offset = right.start - left.start
    if offset % common:
        return EMPTY
    reduced = right.step // common
    shift = (offset // common) * pow(left.step // common, -1, reduced) % reduced
    return clipped_progression(left.start + left.step * shift, left.step * reduced, lo, hi)


def source_parameters(source, stride):
    common = gcd(source, stride)
    period = source // common
    inverse = pow(stride // common, -1, period)
    return source, common, period, inverse


def guarded_ray(initial, stride, count, source):
    q, common, period, inverse = source
    if initial % common:
        return EMPTY
    onset = max(0, -((initial - q * q) // stride))
    residue = -(initial // common) * inverse % period
    return clipped_progression(residue, period, onset, count)


def exclude(terms, ray):
    removed = Counter()
    for previous, weight in terms.items():
        hit = intersect(previous, ray)
        if hit:
            removed[hit] += weight
    for hit, weight in removed.items():
        terms[hit] -= weight
        if not terms[hit]:
            del terms[hit]


def signed_lag_rays(bank, first_target, stride, count, early, late):
    early_params = [source_parameters(q, stride) for q in early]
    late_params = [source_parameters(q, stride) for q in late]
    wheel_params = [source_parameters(q, stride) for q in WHEEL_PRIMES]
    all_lags = range(count)
    signed = Counter()
    for a in bank:
        initial = first_target - a
        assert initial >= 17**2 and initial % 2 == 1 and stride % 2 == 0
        early_avoidance = Counter({all_lags: 1})
        for source in early_params:
            ray = guarded_ray(initial, stride, count, source)
            if ray:
                exclude(early_avoidance, ray)
        signed.update(early_avoidance)

        wheel_avoidance = Counter({all_lags: -1})
        for source in wheel_params:
            ray = guarded_ray(initial, stride, count, source)
            if ray:
                exclude(wheel_avoidance, ray)
        for source in late_params:
            ray = guarded_ray(initial, stride, count, source)
            if ray:
                for part, weight in wheel_avoidance.items():
                    hit = intersect(ray, part)
                    if hit:
                        signed[hit] += weight
    return {ray: weight for ray, weight in signed.items() if weight}


def clipped_moments(bank, first_target, stride, count, early, late):
    terms = signed_lag_rays(bank, first_target, stride, count, early, late).items()
    total = sum(weight * len(ray) for ray, weight in terms)
    squares = sum(
        left_weight * right_weight * len(intersect(left, right))
        for left, left_weight in terms for right, right_weight in terms
    )
    radius = isqrt((count - 1) * (count * squares - total * total))
    return {"count": count, "sum": total, "square_sum": squares,
            "floor": -((radius - total) // count), "nonzero_lag_terms": len(terms)}


def strict_frame():
    workbench = Path(__file__).resolve().parent
    results = json.loads((workbench / "full_lag_capacity_replay.json").read_text())
    frame = results["strict_extremis"]
    low, high = frame["lower_clip"]
    wave = run_path(str(workbench.parent / "5UP_FirstIncidence_ExactOwner_Research_v1.py"))["wave_primes_through"]
    bank = [a for a in wave(high) if a >= low]
    roots = [q for q in wave(results["source_horizon"]) if q > 2]
    early = [q for q in roots if q <= results["early_owner_cutoff"]]
    late = [q for q in roots if q > results["early_owner_cutoff"]]
    return results, frame, wave, bank, early, late


def run():
    _, frame, _, bank, early, late = strict_frame()
    moments = {}
    for family, bounds in frame["moments_by_family"].items():
        residue = int(family[1:])
        start = frame["first_target"]
        first = start + (residue - start) % 12
        count = (frame["last_target"] - first) // 12 + 1
        expected = bounds["cofactor_510510"]
        actual = clipped_moments(bank, first, 12, count, early, late)
        assert all(actual[key] == value for key, value in expected.items()), (family, actual, expected)
        moments[family] = actual
    return moments


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
