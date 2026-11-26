#!/usr/bin/env python3
"""Replay four-step source exclusions and cofactor credits on MK.2 carriers."""

import csv
import json
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

import numpy as np


def gear_replay(research, wave_primes):
    source = research / "rank2_spatial_gap_bound"
    fib, square, lucas = run_path(str(source / "07_first_incidence_burau_capacity_predictor.py"))["build_dual_gears"](22)
    anchor = 210
    limit = 3_000_000
    with (source / "v07_first_incidence_all_gaps.csv").open() as file:
        starts = [int(row["first_incidence_p1"]) for row in csv.DictReader(file) if int(row["gap_g"]) >= 6]
    starts = [p for p in starts if gcd(p, anchor) == 1 and p + anchor * square[11] <= limit]
    assert len(starts) == 51
    roots = [q for q in wave_primes(isqrt(limit)) if anchor % q]
    result = {
        "anchors": len(starts),
        "four_step_comparisons": 0,
        "square_repeat_candidates_by_square_onset": 0,
        "square_repeat_candidates_after_anchor_condition": 0,
        "square_repeat_candidates_after_lucas_condition": 0,
        "actual_guarded_square_repeats": 0,
        "four_composite_cases": 0,
    }

    for p in starts:
        # Use the common genuine index range of the archived disjoint gears.
        for n in range(3, 8):
            epsilon = (-1) ** n
            x0, x4 = p + anchor * fib[n], p + anchor * fib[n + 4]
            y0, y4 = p + anchor * square[n], p + anchor * square[n + 4]
            coords = (x0, y0, x4, y4)
            assert len(set(coords)) == 4
            assert x0 % 12 == y0 % 12 and x4 % 12 == y4 % 12
            assert y4 - y0 == 3 * anchor * fib[n + 2] * lucas[n + 2]
            available = [q for q in roots if q * q <= y0]
            anchor_allowed = [
                q for q in available if (p + epsilon * anchor) % q == 0 or (5 * p - 9 * epsilon * anchor) % q == 0
            ]
            lucas_allowed = [q for q in anchor_allowed if (fib[n + 2] * lucas[n + 2]) % q == 0]
            actual = [q for q in available if y0 % q == 0 and y4 % q == 0]
            assert set(actual) <= set(lucas_allowed)
            lpfs = [next((q for q in roots if q * q <= x and x % q == 0), None) for x in coords]
            assert not any(q * q <= min(coords) and all(x % q == 0 for x in coords) for q in roots)

            result["four_step_comparisons"] += 1
            result["square_repeat_candidates_by_square_onset"] += len(available)
            result["square_repeat_candidates_after_anchor_condition"] += len(anchor_allowed)
            result["square_repeat_candidates_after_lucas_condition"] += len(lucas_allowed)
            result["actual_guarded_square_repeats"] += len(actual)
            if all(q is not None for q in lpfs):
                result["four_composite_cases"] += 1
                result.setdefault("first_four_composite_case", {"p0": p, "n": n, "coordinates": coords, "LPFs": lpfs})

    example = [19 + 30 * f for f in (fib[18], square[18], fib[22], square[22])]
    assert all(x >= 49 and gcd(x, 30) == 1 and x % 7 == 0 for x in example)
    assert any(x % 49 != 0 for x in example)
    result["sharp_external_7_example"] = {"p0": 19, "A": 30, "n": 18, "coordinates": example}
    return result


def cofactor_replay(research, wave_primes):
    from replay_tiled_forest import archived_branch

    branch = archived_branch(research)
    audit_file = Path(__file__).with_name("tiled_forest_10_factorial.json")
    binding_record = json.loads(audit_file.read_text())["bounds"]["forest"]
    target = binding_record["first_binding_target"]
    anchor = int(branch["H"])
    assert target % 12 == 4
    input_bank = np.array([a for a in wave_primes((anchor + 2) // 2) if a > anchor // 10 and a % 2])
    bank = input_bank[input_bank % 6 == 5]
    archived_bank = input_bank[np.gcd(target - input_bank, 2310) == 1]
    assert np.array_equal(archived_bank, bank[np.gcd(target - bank, 2310) == 1])
    assert len(archived_bank) == int(branch["bank"])
    mirrors = target - bank
    clip_lo, clip_hi = int(mirrors.min()), int(mirrors.max())
    z = 1
    while (z + 1) ** 3 <= clip_hi:
        z += 1
    assert 17 <= z

    sources = wave_primes(isqrt(clip_hi))
    rough = np.ones(len(bank), dtype=bool)
    for q in sources:
        if q <= z:
            assert q * q <= clip_lo
            rough &= mirrors % q != 0
    by_address = np.zeros(int(bank[-1]) + 1, dtype=bool)
    by_address[bank] = True
    wheel_counts = {w: 0 for w in (210, 2310, 30030, 510510)}
    owner_candidates = []
    for q in sources:
        if q <= z:
            continue
        lo = max(q, -(-clip_lo // q))
        candidates = np.arange(lo, clip_hi // q + 1)
        candidates = candidates[by_address[target - q * candidates]]
        for w in wheel_counts:
            wheel_counts[w] += int(np.count_nonzero(np.gcd(candidates, w) == 1))
        owner_candidates.append((q, candidates))

    # Upper-arm and cofactor prime labels are read only after prospective counts.
    sieve = run_path(str(research / "5UP_Newtons_Shadow_Clock_v2" / "shadow_clock_v2.py"))["sieve"]
    prime = sieve(clip_hi)
    survivor_count = int(prime[mirrors].sum())
    true_owned_products = np.concatenate([q * m[prime[m]] for q, m in owner_candidates])
    assert len(true_owned_products) == len(np.unique(true_owned_products))
    assert len(true_owned_products) == int(rough.sum()) - survivor_count
    rows = []
    for wheel, capacity in wheel_counts.items():
        classified_ghosts = sum(int(np.count_nonzero((np.gcd(m, wheel) == 1) & ~prime[m])) for _, m in owner_candidates)
        assert capacity == len(true_owned_products) + classified_ghosts
        rows.append({
            "wheel": wheel, "capacity": capacity, "ghosts": classified_ghosts,
            "margin": int(rough.sum()) - capacity,
        })
    return {
        "target": target,
        "lower_bank_size": len(bank),
        "archived_bank_size_after_absorption": len(archived_bank),
        "upper_clip": [clip_lo, clip_hi],
        "small_owner_cutoff": z,
        "rough_bank_size": int(rough.sum()),
        "owned_hits": len(true_owned_products),
        "witnesses": survivor_count,
        "wheel_bounds": rows,
    }


if __name__ == "__main__":
    research = Path(__file__).resolve().parents[1]
    wave_primes = run_path(str(research / "5UP_FirstIncidence_ExactOwner_Research_v1.py"))["wave_primes_through"]
    print(json.dumps({"gear_returns": gear_replay(research, wave_primes),
                      "cofactor_replay": cofactor_replay(research, wave_primes)}, indent=2))
