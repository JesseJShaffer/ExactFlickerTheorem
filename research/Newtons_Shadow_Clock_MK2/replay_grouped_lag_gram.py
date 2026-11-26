#!/usr/bin/env python3
"""Group the strict A.7 signed lag moments by exact return period."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, isqrt, lcm
from pathlib import Path

from replay_clipped_lag_moments import (
    clipped_progression,
    intersect,
    signed_lag_rays,
    strict_frame,
)


def grouped_rays(terms, count):
    groups = defaultdict(Counter)
    clipped = {}
    for ray, weight in terms.items():
        phase = ray.start % ray.step
        if len(ray) > 1 and ray == clipped_progression(phase, ray.step, 0, count):
            groups[ray.step][phase] += weight
        else:
            clipped[ray] = weight
    return groups, clipped


def residue_total(phases, modulus):
    totals = Counter()
    for phase, weight in phases.items():
        totals[phase % modulus] += weight
    return totals


def period_pair(d, e, left, right, count):
    common, period = gcd(d, e), lcm(d, e)
    whole_blocks, tail = divmod(count, period)
    complete = 0
    centered_complete = Fraction(0)
    if whole_blocks:
        left_totals, right_totals = residue_total(left, common), residue_total(right, common)
        block = sum(value * right_totals[phase] for phase, value in left_totals.items())
        complete = whole_blocks * block
        centered_complete = complete - Fraction(whole_blocks * sum(left.values()) * sum(right.values()), common)

    # Each tail starts at a joint return, so its phase origin is unchanged.
    left_tail = [(clipped_progression(r, d, 0, tail), w) for r, w in left.items()]
    right_tail = [(clipped_progression(r, e, 0, tail), w) for r, w in right.items()]
    end = sum(a * b * len(intersect(x, y))
              for x, a in left_tail if x for y, b in right_tail if y)
    return complete + end, centered_complete


def ray_total(terms):
    return sum(len(ray) * weight for ray, weight in terms.items())


def ray_pair(left, right):
    return sum(a * b * len(intersect(x, y)) for x, a in left.items() for y, b in right.items())


def clipped_phase_projection(clipped, modulus, phases):
    complete = defaultdict(Counter)
    remainder = Counter()
    for ray, weight in clipped.items():
        common = gcd(ray.step, modulus)
        turns, tail = divmod(len(ray), modulus // common)
        if turns:
            complete[common][ray.start % common] += turns * weight
        for j in range(tail):
            remainder[(ray.start + j * ray.step) % modulus] += weight
    return sum(weight * (remainder[phase] + sum(
        charges[phase % common] for common, charges in complete.items()
    )) for phase, weight in phases.items())


def clipped_square_sum(terms):
    points = {ray.start: weight for ray, weight in terms.items() if len(ray) == 1}
    longer = {ray: weight for ray, weight in terms.items() if len(ray) > 1}
    return (sum(weight**2 for weight in points.values()) + ray_pair(longer, longer)
            + 2 * sum(a * b for ray, a in longer.items() for s, b in points.items() if s in ray))


def lower_floor(count, total, discriminant):
    return -((isqrt((count - 1) * discriminant) - total) // count)


def grouped_moments(terms, count):
    groups, clipped = grouped_rays(terms, count)
    periodic = {
        clipped_progression(phase, d, 0, count): weight
        for d, phases in groups.items() for phase, weight in phases.items()
    }
    full_pairs, periodic_squared, complete_centered = 0, 0, Fraction(0)
    for d, e in combinations_with_replacement(sorted(groups), 2):
        value, centered = period_pair(d, e, groups[d], groups[e], count)
        multiplicity = 1 if d == e else 2
        periodic_squared += multiplicity * value
        complete_centered += multiplicity * centered
        full_pairs += int(lcm(d, e) <= count)

    periodic_total, clipped_total = ray_total(periodic), ray_total(clipped)
    clipped_squared = clipped_square_sum(clipped)
    total = periodic_total + clipped_total
    periodic_spread = count * periodic_squared - periodic_total**2
    clipped_spread = count * clipped_squared - clipped_total**2
    product = periodic_spread * clipped_spread
    cross_upper = isqrt(product)
    if cross_upper**2 < product:
        cross_upper += 1
    spread_upper = periodic_spread + clipped_spread + 2 * cross_upper
    mixed = sum(clipped_phase_projection(clipped, d, phases) for d, phases in groups.items())
    squares = periodic_squared + clipped_squared + 2 * mixed
    spread = count * squares - total**2
    assert spread <= spread_upper
    return {
        "count": count, "sum": total,
        "periods": sorted(groups), "clipped_terms": len(clipped),
        "complete_period_pairs": full_pairs,
        "complete_return_centered_energy": str(complete_centered),
        "periodic_spread": periodic_spread, "clipped_spread": clipped_spread,
        "mixed_spread": count * mixed - periodic_total * clipped_total,
        "square_sum": squares, "total_spread": spread, "floor": lower_floor(count, total, spread),
        "spread_upper_with_unsigned_cross_bound": spread_upper,
        "floor_with_unsigned_cross_bound": lower_floor(count, total, spread_upper),
    }


def quotient_terms(terms, phase):
    origin, period = phase.start, phase.step
    descendants = Counter()
    for native, weight in terms.items():
        ray = intersect(native, phase)
        if ray:
            start, last = (ray.start - origin) // period, (ray[-1] - origin) // period
            step = ray.step // period if len(ray) > 1 else 1
            descendants[range(start, last + 1, step)] += weight
    return {ray: w for ray, w in descendants.items() if w}


def partition_moments(terms, cells, parent):
    floors, unsigned_floors = [], []
    within = Fraction(0)
    for phase in cells:
        moments = grouped_moments(quotient_terms(terms, phase), len(phase))
        floors.append(moments["floor"])
        unsigned_floors.append(moments["floor_with_unsigned_cross_bound"])
        within += Fraction(moments["total_spread"], len(phase))
    energy = Fraction(parent["total_spread"], parent["count"])
    assert 0 <= within <= energy
    return {"minimum": min(floors), "child_floors": floors, "unsigned_minimum": min(unsigned_floors),
            "within_cell_centered_energy": str(within), "between_cell_centered_energy": str(energy - within)}


def run():
    results, frame, wave, old_bank, early, late = strict_frame()
    anchor = results["anchor"]
    expected = json.loads(Path(__file__).with_name("clipped_lag_moments_replay.json").read_text())
    reset_widths = (frame["reset_width"], 720)
    audits = {}
    for reset in reset_widths:
        lo, hi = 2 * reset + 1, frame["extremis_width"] - reset - 1
        assert lo <= hi and anchor + reset - lo < anchor - reset
        assert anchor + 2 - hi >= anchor - frame["extremis_width"] + reset
        bank = old_bank if reset == frame["reset_width"] else [a for a in wave(hi) if a >= lo]
        family_results, next_frame = {}, {}
        transfer = reset == 720
        if transfer:
            assert reset % 12 == 0 and anchor + 2 * reset - lo < anchor
            assert 6 * frame["factorial_stepOMC_anchor"] <= anchor and anchor + 2 * reset < 4 * anchor
        for family in expected:
            first = anchor + (int(family[1:]) or 12)
            count = (anchor + reset - first) // 12 + 1
            if transfer:
                shared = signed_lag_rays(bank, first, 12, 2 * count, early, late)
                terms = quotient_terms(shared, range(count))
                continued = quotient_terms(shared, range(count, 2 * count))
                next_moments = grouped_moments(continued, count)
                assert next_moments["square_sum"] == ray_pair(continued, continued)
                next_frame[family] = {
                    "whole_family_floor": next_moments["floor"],
                    "mod5_partition": partition_moments(
                        continued, [range(r, count, 5) for r in range(5)], next_moments,
                    ),
                }
            else:
                terms = signed_lag_rays(bank, first, 12, count, early, late)
            moments = grouped_moments(terms, count)
            assert moments["sum"] == ray_total(terms) and moments["square_sum"] == ray_pair(terms, terms)
            if reset == frame["reset_width"]:
                assert all(moments[key] == expected[family][key] for key in ("sum", "square_sum", "floor"))
            moments["phase_partitions"] = {
                p: partition_moments(terms, [range(r, count, p) for r in range(p)], moments)
                for p in (5, 7, 11) if count // p >= 3
            }
            if count % 5 == 0 and count // 5 >= 3:
                width = count // 5
                cells = [range(i, i + width) for i in range(0, count, width)]
                moments["five_contiguous_cells"] = partition_moments(terms, cells, moments)
            family_results[family] = moments
        audits[reset] = {"lower_clip": [lo, hi], "donors": len(bank), "families": family_results}
        if transfer:
            audits[reset]["next_frame_on_same_bank"] = {"anchor": anchor + reset, "families": next_frame}
    return audits


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
