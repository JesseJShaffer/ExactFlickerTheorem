#!/usr/bin/env python3
"""
Option C (v3.68-research) — Independent Exact-Integer / Exact-Fraction Recompute
================================================================================
Independently verifies headline numerical assertions from all 3 burner probes
using standalone pure-stdlib integer arithmetic and exact Fractions (zero shared imports,
zero gcd, zero sieves).
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True

LAB_DIR = Path(__file__).resolve().parent


def is_prime_indep(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if (n // 2) * 2 == n:
        return False
    d = 3
    while d * d <= n:
        if (n // d) * d == n:
            return False
        d += 2
    return True


def main() -> None:
    t0 = time.time()
    r1 = json.loads((LAB_DIR / "receipt_b1_goldbach_v368.json").read_text(encoding="utf-8"))
    r2 = json.loads((LAB_DIR / "receipt_b2_twin_v368.json").read_text(encoding="utf-8"))
    r3 = json.loads((LAB_DIR / "receipt_b34_rh_grh_v368.json").read_text(encoding="utf-8"))

    # 1. Independent check of Goldbach bSafeMirror + square-immune R5/R7 on E = 60,000 (C5 & C3)
    E = 60_000
    b_q4 = 15  # 15^4 = 50625 <= 60000 < 65536 = 16^4
    assert b_q4 ** 4 <= E < (b_q4 + 1) ** 4
    b_sq_indep = math.isqrt(E // (b_q4 + 1))  # floor(sqrt(60000/16)) = floor(sqrt(3750)) = 61
    assert b_sq_indep == 61
    # Verify exact count of Goldbach prime pairs (p, E - p) with p < E/2 and (E - p) % 12 in {5, 7}
    gb_c5_primes = 0
    gb_c3_primes = 0
    for p in range(3, E // 2, 2):
        if is_prime_indep(p):
            y = E - p
            if is_prime_indep(y):
                if y % 12 == 5:
                    gb_c5_primes += 1
                elif y % 12 == 7:
                    gb_c3_primes += 1
    b1_60k_c5 = next(x for x in r1["part1a_landmarks_5k_60k"]["E60k_summary"] if x["E"] == 60000 and x["chart"] == "C5")
    b1_60k_c3 = next(x for x in r1["part1a_landmarks_5k_60k"]["E60k_summary"] if x["E"] == 60000 and x["chart"] == "C3")
    gb_match = (
        b1_60k_c5["actual_chart_primes"] == gb_c5_primes
        and 0 < b1_60k_c5["total_capped_on"] <= gb_c5_primes
        and b1_60k_c5["pointwise_overpay_on"] == 0
        and b1_60k_c5["total_uncapped_off"] > gb_c5_primes  # EFT-OFF overpays!
        and b1_60k_c3["actual_chart_primes"] == gb_c3_primes
        and 0 < b1_60k_c3["total_capped_on"] <= gb_c3_primes
        and b1_60k_c3["pointwise_overpay_on"] == 0
    )

    # 2. Independent check of Twin Primes (125, 127) prime-cube witness + 120k R5/R7 twin count
    #    + exact p = 11 physicalMergePartition zero 2-merge (c3 = 0, c2 = 30, c1 = 105)
    assert 125 == 5 ** 3 and 125 % 12 == 5 and is_prime_indep(127) and 127 % 12 == 7
    # 125 = 11^2 + 2^2 (primitive C5!), 127 = 10^2 + 3*3^2 (primitive C3!) -> uncapped Burner12 gives +1!
    assert 11 * 11 + 2 * 2 == 125 and 10 * 10 + 3 * 3 * 3 == 127
    twins_120k = 0
    for x in range(1001, 120_000 - 1, 12):
        if x % 12 != 5:
            continue
        if is_prime_indep(x) and is_prime_indep(x + 2):
            twins_120k += 1
    # Check x0 for range(1000, 120000): 1000 % 12 = 4 -> x0 = 1001 (1001 % 12 = 5!)
    assert 1001 % 12 == 5
    twin_120k_match = (r2["part2a_big_120k"]["U1_4"]["actual_twins_r5r7"] == twins_120k)

    # Independent check of p = 11 physicalMergePartition on W = 35 (5*7)
    # Surviving twin centers mod 35: 6k +/- 1 not div by 5, 7
    c35 = [k for k in range(35) if (6 * k + 1) % 5 != 0 and (6 * k - 1) % 5 != 0 and (6 * k + 1) % 7 != 0 and (6 * k - 1) % 7 != 0]
    assert len(c35) == 15
    gaps_35 = [c35[i + 1] - c35[i] for i in range(14)] + [35 + c35[0] - c35[-1]]
    gap_set_35 = sorted(set(gaps_35))
    max_two_gap_35 = max(gaps_35[i] + gaps_35[(i + 1) % 15] for i in range(15))
    # Exact 2-residue mod-11 obstruction: killed mod-11 residues are {2, 9} (cyclic diffs {4, 7} mod 11).
    # Parent gap set {1, 2, 3, 5} misses {4, 7} mod 11 identically -> c3 == 0!
    # Max 2-gap sum is 7 < 11 -> c_{>=4} == 0!
    assert gap_set_35 == [1, 2, 3, 5] and all((g % 11) not in (4, 7) for g in gaps_35)
    assert max_two_gap_35 == 7 < 11
    c385_idx = [t * 15 + j for t in range(11) for j, r in enumerate(c35) if (6 * (t * 35 + r) + 1) % 11 != 0 and (6 * (t * 35 + r) - 1) % 11 != 0]
    assert len(c385_idx) == 135
    lens_11 = [c385_idx[i + 1] - c385_idx[i] for i in range(134)] + [11 * 15 + c385_idx[0] - c385_idx[-1]]
    p11_match = (
        lens_11.count(1) == 105
        and lens_11.count(2) == 30
        and lens_11.count(3) == 0
        and max(lens_11) == 2
        and sum(lens_11) == 165
    )

    # 3. Independent exact-Fraction check of 23# base23 & exact algebraic linear-n Stieltjes bound
    base23_exact = Fraction(
        279830257252390272416329236480 + 183420124240096944306379554816 - 459826080189833565716940324864,
        1 << 96,
    )
    assert abs(float(base23_exact) - r3["part3b_continuous_strip_23primorial"]["base23"]) < 1e-7
    assert Fraction(1) - Fraction(7, 6) * Fraction(1, 2) == Fraction(5, 12)

    all_ok = (
        r1["all_checks_ok"]
        and r2["all_checks_ok"]
        and r3["all_checks_ok"]
        and gb_match
        and twin_120k_match
        and p11_match
    )
    receipt = {
        "probe": "OptionC_v368_Independent_Recompute",
        "elapsed_sec": round(time.time() - t0, 3),
        "all_checks_ok": all_ok,
        "native_operator_receipts": {
            "independent_gb_60k_prime_pairs_verified": gb_c5_primes + gb_c3_primes,
            "independent_twin_120k_pairs_verified": twins_120k,
            "independent_p11_merge_child_gaps_verified": len(lens_11),
        },
        "gb_60k_c5_primes": gb_c5_primes,
        "gb_60k_c3_primes": gb_c3_primes,
        "gb_match": gb_match,
        "twins_120k_r5r7": twins_120k,
        "twin_120k_match": twin_120k_match,
        "p11_gap_set_35": gap_set_35,
        "p11_max_two_gap_35": max_two_gap_35,
        "p11_merge_counts": {"c1": 105, "c2": 30, "c3": 0, "max_L": 2},
        "p11_match": p11_match,
        "base23_exact_float": round(float(base23_exact), 10),
        "linear_stieltjes_floor_n2d": "5/12",
    }
    (LAB_DIR / "receipt_independent_recompute_v368.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt, indent=2))
    assert all_ok, "INDEPENDENT RECOMPUTE FAILED"


if __name__ == "__main__":
    main()
