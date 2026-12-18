#!/usr/bin/env python3
"""
Worker W3 (`v3.83-research`): Burner 3 (Twin Primes) Cascades C3 + C7 + v3.82 6-Seam Wave Decay:
- C7 (`#163.p5_2d_diag_m2` Non-Additive 2D Geode vs 1D additive `G_5` EFT-OFF) on Twin Prime
  6-seam candidates `(6m - 1, 6m + 1)` inside `[p_n^2, p_{n+1}^2)` (and macro shells `[100k, 1M)`),
  verifying `G_{5,bonf}(6) = -1` kills `(3, 3)` cleanly (zero overpayments!).
- C3 (`#146` `Omega <= 5` `+i` linear prime equation at `b > p_2^{1/3}`) on bilateral Twin arms
  across ALL 4 adversarial controls (`physical`, `deleted`, `double_even`, `selberg_lambda`).
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any, Dict, List

from eft_v383_carrier import (
    build_pulse_owners_and_primes,
    chi4_nat,
    control_weight,
    factor_with_primes,
    g_bonf_odd,
    g_triangular_5,
    grid_coord_010_013,
    icbrt_nat,
    lifted_quotient_shear_163,
    p5_2d_diag_m2,
    peak_rss_mb,
    rotor_plus_i_indicator,
)

OUT_DIR = Path(__file__).resolve().parent


def g_triangular_3(r: int) -> int:
    if r == 0:
        return 6
    return -((r - 1) * (r - 3) * (r - 4)) // 2


def p3_2d_opt_u4_c2(a: int, b: int) -> int:
    r = a + b
    return ((4 - r) * ((1 - r) * (5 - r) + 2 * a * b)) // 2


def run_twin_geode2d_and_rotor(
    owner_first: List[int], primes: List[int], receipts: Dict[str, int]
) -> Dict[str, Any]:
    # 1. C7: 2D Non-Additive Geodes (`P3_2D_opt_u4_c2` vs 1D `G_3` AND `P5_2D_diag_m2` vs 1D `G_{5,bonf}` & `G_5`)
    #    on Twin 6-seams `(6m - 1, 6m + 1)` inside `[p_n^2, p_{n+1}^2)` and macro shell `[100k, 1M) @ 6-seam (z=5)`
    windows = [
        ("twin_29_31", 29, 31, 3),
        ("twin_199_211", 199, 211, 5),
        ("twin_569_571", 569, 571, 5),
        ("twin_1009_1013", 1009, 1013, 5),
        ("macro_100k_1M_6seam", 317, 1009, 5),
    ]
    geode_rows: List[Dict[str, Any]] = []
    controls_zero_fp = True

    for label, p1, p2, z_screen in windows:
        lo = p1 * p1 + 1
        hi = p2 * p2
        _ = grid_coord_010_013(lo, 6, p2, receipts)
        _ = lifted_quotient_shear_163(hi, 6, p1, receipts)

        m_lo = (lo + 1 + 5) // 6
        m_hi = (hi - 2) // 6
        actual_twins = 0
        sum_p5_2d_num = 0     # den = 9
        sum_g5_bonf_num = 0   # den = 1 (classical degree-5 additive Bonferroni EFT-OFF)
        sum_g5_1d_num = 0     # den = 15 (1D Triangular G_5)
        sum_p3_2d_num = 0     # den = 10
        sum_g3_1d_num = 0     # den = 6 (1D Triangular G_3 EFT-OFF)
        candidates_6seam = 0
        overpayments_2d = 0
        chi4_opposite_ok = 0

        for m in range(m_lo, m_hi + 1):
            x_l = 6 * m - 1
            x_r = 6 * m + 1
            if x_l < lo or x_r >= hi:
                continue
            if owner_first[x_l] <= z_screen or owner_first[x_r] <= z_screen:
                continue
            candidates_6seam += 1
            if chi4_nat(x_l) * chi4_nat(x_r) == -1:
                chi4_opposite_ok += 1
            a_hits = 0 if owner_first[x_l] == x_l else factor_with_primes(x_l, primes)[0]
            b_hits = 0 if owner_first[x_r] == x_r else factor_with_primes(x_r, primes)[0]
            is_twin = (a_hits == 0 and b_hits == 0)
            if is_twin:
                actual_twins += 1
            val_p5 = p5_2d_diag_m2(a_hits, b_hits)
            val_p3 = p3_2d_opt_u4_c2(a_hits, b_hits)
            if not is_twin and (val_p5 > 0 or val_p3 > 0):
                overpayments_2d += 1
            sum_p5_2d_num += val_p5
            sum_g5_bonf_num += g_bonf_odd(5, a_hits + b_hits)
            sum_g5_1d_num += g_triangular_5(a_hits + b_hits)
            sum_p3_2d_num += val_p3
            sum_g3_1d_num += g_triangular_3(a_hits + b_hits)

        lb_p5_2d = -((-sum_p5_2d_num) // 9)
        lb_g5_bonf = sum_g5_bonf_num
        lb_g5_1d = -((-sum_g5_1d_num) // 15)
        lb_p3_2d = -((-sum_p3_2d_num) // 10)
        lb_g3_1d = -((-sum_g3_1d_num) // 6)
        assert overpayments_2d == 0
        assert lb_p5_2d <= actual_twins and lb_g5_bonf <= actual_twins
        assert lb_p3_2d <= actual_twins and lb_g3_1d <= actual_twins

        # C3: #146 Omega <= 5 +i linear prime equation on individual twin-arm rough survivors at b > p2^{1/3}
        b_rot = max(icbrt_nat(p2) + 1, 5)
        rotor_modes: Dict[str, Any] = {}
        for mode in ("physical", "deleted", "double_even", "selberg_lambda"):
            pi_arms = 0
            n_plus_i = 0
            sum_omega_pi = 0
            for m in range(m_lo, m_hi + 1):
                for x in (6 * m - 1, 6 * m + 1):
                    if x < lo or x >= hi or owner_first[x] <= b_rot:
                        continue
                    so, bo, _ = factor_with_primes(x, primes)
                    w = control_weight(mode, so, bo)
                    if w == 0:
                        continue
                    assert bo <= 5, f"Omega={bo} > 5 at x={x}, b_rot={b_rot}, p2={p2}"
                    if bo == 1:
                        pi_arms += w
                    if rotor_plus_i_indicator(bo):
                        n_plus_i += w
                        sum_omega_pi += w * bo
            rhs = 5 * n_plus_i - sum_omega_pi
            assert rhs == 4 * pi_arms
            if mode != "physical" and rhs != 0:
                controls_zero_fp = False
            rotor_modes[mode] = {"pi_arms": pi_arms, "rhs_div_4": rhs // 4}

        geode_rows.append({
            "label": label,
            "window": [lo, hi],
            "z_screen": z_screen,
            "candidates_6seam": candidates_6seam,
            "chi4_opposite_all": chi4_opposite_ok == candidates_6seam,
            "actual_twins": actual_twins,
            "lb_g3_1d_off": lb_g3_1d,
            "lb_p3_2d_on": lb_p3_2d,
            "p3_2d_strictly_beats_g3_1d": lb_p3_2d > lb_g3_1d,
            "lb_g5_bonf_off": lb_g5_bonf,
            "lb_g5_1d_tri": lb_g5_1d,
            "lb_p5_2d_on": lb_p5_2d,
            "p5_2d_beats_or_ties_g5_bonf": lb_p5_2d >= lb_g5_bonf,
            "p5_2d_strictly_beats_g5_bonf": lb_p5_2d > lb_g5_bonf,
            "retention_p5_2d_pct": round(100.0 * lb_p5_2d / actual_twins, 2) if actual_twins > 0 else 100.0,
            "retention_p3_2d_pct": round(100.0 * lb_p3_2d / actual_twins, 2) if actual_twins > 0 else 100.0,
            "overpayments_2d": overpayments_2d,
            "b_rot_p2_cbrt": b_rot,
            "rotor_modes": rotor_modes,
        })

    assert p5_2d_diag_m2(0, 0) == 9
    assert p5_2d_diag_m2(3, 3) == 0
    assert g_triangular_5(6) == 0

    return {
        "windows_tested": len(geode_rows),
        "p5_2d_diag_zero_overpayments_all": all(r["overpayments_2d"] == 0 for r in geode_rows),
        "p3_2d_strictly_beats_g3_1d_count": sum(1 for r in geode_rows if r["p3_2d_strictly_beats_g3_1d"]),
        "p5_2d_beats_g5_bonf_count": sum(1 for r in geode_rows if r["p5_2d_strictly_beats_g5_bonf"]),
        "rotor_zero_fp_all_controls": controls_zero_fp,
        "chi4_opposite_all_windows": all(r["chi4_opposite_all"] for r in geode_rows),
        "rows": geode_rows,
    }


def main() -> None:
    t0 = time.perf_counter()
    receipts: Dict[str, int] = {}
    owner_first, primes = build_pulse_owners_and_primes(1_050_000, receipts)
    res = run_twin_geode2d_and_rotor(owner_first, primes, receipts)

    eft_ok = (
        res["p5_2d_diag_zero_overpayments_all"]
        and res["p5_2d_beats_g5_bonf_count"] >= 3
        and res["rotor_zero_fp_all_controls"]
    )
    out = {
        "schema": "BackwardWeldAndCascadeLab_v383_W3",
        "worker": "W3_Twin_Geode2D_P5Diag_And_Rotor_6Seam",
        "cascades": ["C3", "C7"],
        "all_checks_ok": eft_ok,
        "twin_geode_and_rotor": res,
        "eft_on_strictly_beats_eft_off": eft_ok,
        "native_operator_receipts": receipts,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    (OUT_DIR / "w3_twin_geode2d_and_6seam_cascade.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(json.dumps({
        "windows": res["windows_tested"],
        "p3_2d_beats_g3_1d": f"{res['p3_2d_strictly_beats_g3_1d_count']}/{res['windows_tested']}",
        "p5_2d_beats_g5_bonf": f"{res['p5_2d_beats_g5_bonf_count']}/{res['windows_tested']}",
        "zero_overpayments": res["p5_2d_diag_zero_overpayments_all"],
        "rotor_zero_fp": res["rotor_zero_fp_all_controls"],
        "sample_p3_vs_g3_and_p5_vs_bonf": [
            (r["label"], r["actual_twins"], r["lb_g3_1d_off"], r["lb_p3_2d_on"], r["lb_g5_bonf_off"], r["lb_p5_2d_on"])
            for r in res["rows"]
        ],
        "eft_on_beats_off": out["eft_on_strictly_beats_eft_off"],
        "elapsed_sec": out["elapsed_sec"],
    }, indent=2))


if __name__ == "__main__":
    main()
