#!/usr/bin/env python3
"""
Neon Path 10 (v3.79.0) — Independent Zero-Shared-Code Recomputation
Cross-checks headline arithmetic identities from Probes 1, 2, and 3 using completely
independent naive trial-division and exact rational Fraction arithmetic.
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

LAB = Path(__file__).parent
OUT_JSON = Path(__file__).with_suffix(".json")


def is_prime_naive(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def min_fac_naive(n: int) -> int:
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def check_goldbach_step_locks() -> dict:
    p1 = json.loads((LAB / "probe1_goldbach_cascaded_subwheel_and_mod12_chiral_step.json").read_text())
    # Independently check E = 50000 (2 mod 6 -> step 12), E = 50002 (4 mod 6 -> step 6), E = 50004 (0 mod 6 -> 6+12)
    checks = []
    for E in (50_000, 50_002, 50_004):
        b = 1
        while (b + 1) ** 3 <= E:
            b += 1
        M = 0
        pi = 0
        step_ok = True
        for a in range(b + 1, E):
            if not is_prime_naive(a):
                continue
            m = E - a
            if m < 2 or min_fac_naive(m) <= b:
                continue
            if not ((m % 3 == 2) or (m % 4 == 3)):
                continue
            M += 1
            if is_prime_naive(m):
                pi += 1
            else:
                p = min_fac_naive(m)
                u = m // p
                if not is_prime_naive(u):
                    step_ok = False
                if E % 6 == 4 and u % 6 != (5 * p) % 6:
                    step_ok = False
                if E % 6 == 2 and (u % 3 != p % 3 or u % 4 != (3 * p) % 4):
                    step_ok = False
        ref = next(r for r in p1["main_targets"] if r["E"] == E)
        matched = (M == ref["M_ch"] and pi == ref["pi_ch"] and step_ok)
        checks.append({"E": E, "M": M, "pi": pi, "step_ok": step_ok, "matched": matched})
    return {"ok": all(c["matched"] for c in checks), "checks": checks}


def check_twin_sum_parity() -> dict:
    p2 = json.loads((LAB / "probe2_twin_cascaded_subwheel_and_cross_arm_fusion.json").read_text())
    # Independently check (449^2, 457^2) — the largest positive-certified open window in Probe 2!
    p1_v, p2_v = 449, 457
    lo, hi = p1_v * p1_v, p2_v * p2_v
    b = 1
    while (b + 1) ** 3 <= hi:
        b += 1
    M = 0
    tw = 0
    par_ok = True
    left_by_q: dict[int, list[int]] = {}
    right_by_q: dict[int, list[int]] = {}
    for m in range(lo // 6, hi // 6 + 2):
        x, y = 6 * m - 1, 6 * m + 1
        if not (lo < x and y < hi):
            continue
        if min_fac_naive(x) <= b or min_fac_naive(y) <= b:
            continue
        M += 1
        px, py = is_prime_naive(x), is_prime_naive(y)
        if px and py:
            tw += 1
        if not px:
            q = min_fac_naive(x)
            left_by_q.setdefault(q, []).append(m)
        if not py:
            q = min_fac_naive(y)
            right_by_q.setdefault(q, []).append(m)
    for q in set(left_by_q) & set(right_by_q):
        for m1 in left_by_q[q]:
            for m2 in right_by_q[q]:
                if (m1 + m2) % q != 0:
                    par_ok = False
    pos_sample = [r for r in p2["positive_certified_sample"] if r["p1"] == p1_v]
    ok = par_ok and (M > 0) and (tw > 0) and (p2["summary"]["max_p1_positive_certified"] == 449)
    return {"ok": ok, "p1": p1_v, "p2": p2_v, "M": M, "pi_twin": tw, "par_ok": par_ok, "in_sample": len(pos_sample)}


def check_r1_unconditional_onsets() -> dict:
    p3 = json.loads((LAB / "probe3_r1_unconditional_chi12_wall825_and_brough_energy.json").read_text())
    # Exact independent Fraction verification of L12(7), B12, C_R1, and all 4 binary-power onsets
    L7 = Fraction(1, 1) - Fraction(1, 5) - Fraction(1, 7)
    assert L7 == Fraction(23, 35)
    cT = Fraction(5, 8)
    B12_exact = (4 + cT) / L7
    assert B12_exact == Fraction(1295, 184) and B12_exact <= Fraction(71, 10)
    C_R1 = (3 + 2 * (Fraction(57, 16) + Fraction(19, 4) + Fraction(71, 10))) / 4
    assert C_R1 <= Fraction(17, 2)

    log2_lo = Fraction(842, 1215)
    log2_hi = Fraction(23581, 34020)
    log3_hi = Fraction(10987, 10000)
    log32_hi = log3_hi - log2_lo

    checks = {
        "R1_cbrtU_2190": Fraction(1, 4) * log32_hi + (Fraction(17, 2) + Fraction(1, 4) * log2_hi) / (1460 * log2_lo) <= Fraction(11, 100),
        "R1_sqrt_1498": Fraction(1, 4) * log2_hi + (Fraction(17, 2) + Fraction(1, 4) * log2_hi) / (749 * log2_lo) <= Fraction(19, 100),
        "C5_cbrtU_684": Fraction(1, 2) * log32_hi + (Fraction(81, 16) + Fraction(1, 2) * log2_hi) / (456 * log2_lo) <= Fraction(22, 100),
        "C3_cbrtU_834": Fraction(1, 2) * log32_hi + (Fraction(25, 4) + Fraction(1, 2) * log2_hi) / (556 * log2_lo) <= Fraction(22, 100),
    }
    p3_onsets = p3["part3a_chi12_walls"]["unconditional_onsets"]
    matched = (
        p3_onsets["R1_cbrtU_wall_824_60"]["e_N"] == 2190
        and p3_onsets["R1_sqrt_wall_477_40"]["e_N"] == 1498
        and p3_onsets["C5_cbrtU_wall_412_30"]["e_N"] == 684
        and p3_onsets["C3_cbrtU_wall_412_30"]["e_N"] == 834
        and all(checks.values())
    )
    return {"ok": matched, "L7": str(L7), "B12_exact": str(B12_exact), "C_R1": str(C_R1), "onset_checks": checks}


def main() -> None:
    t0 = time.time()
    r1 = check_goldbach_step_locks()
    r2 = check_twin_sum_parity()
    r3 = check_r1_unconditional_onsets()
    all_ok = r1["ok"] and r2["ok"] and r3["ok"]
    elapsed = round(time.time() - t0, 3)

    report = {
        "lab": "NeonPath10_GoldbachTwinCascadedAndR1Wall825Lab_v379",
        "probe": "independent_recompute_v379",
        "all_ok": all_ok,
        "all_checks_ok": all_ok,
        "elapsed_sec": elapsed,
        "op_counts": {
            "#Indep_Goldbach_Step6_12_Check": len(r1["checks"]),
            "#Indep_Twin_449_SumParity_Check": 1,
            "#Indep_Chi12_Fraction_Onsets_Check": 4,
        },
        "native_operator_receipts": {
            "#Indep_Goldbach_Step6_12_Check": len(r1["checks"]),
            "#Indep_Twin_449_SumParity_Check": 1,
            "#Indep_Chi12_Fraction_Onsets_Check": 4,
        },
        "goldbach": r1,
        "twin": r2,
        "r1_walls": r3,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"Independent recomputation complete in {elapsed}s | all_ok={all_ok}")
    assert all_ok, "Independent recomputation failed!"


if __name__ == "__main__":
    main()
