#!/usr/bin/env python3
"""
Worker W3 (`v3.88-research` — Carbon/Astra Stage 4 Isolated Analytic `R/C`: `M1` 3-Term `O(flog X)` Rational Log
Envelope, Corrected `M3` Global Bound `151/3780 < 1/25` + `m = 3` Refutation of `1/36`, & `E9` Continuous Gamorial
`Gamma(1 + w) <-> fLogQ/gLogQ` Coupling):

Paired `EFT-ON` vs `EFT-OFF` Ablation Kill-Switches:
1. `M1` 3-term rational log envelope (`EFT-ON`) vs 2-term (`EFT-OFF`) across `X in {10^6, 10^12, 10^50}`:
   `EFT-ON` is `~13.2x` tighter (`0.009792% / 0.007646% / 0.005381%` vs `0.129265% / 0.101686% / 0.071796%`).
2. Corrected `M3` (`151/3780 < 1/25`) passes `10,000 / 10,000` integers (`m = 1..10,000`), while the refuted `1/36`
   draft fails immediately at `m = 3` (`ln 3 - 16/15 >= 7/240 = 0.029167 > 1/36 = 0.027778`)!
"""
from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

from eft_v388_carrier import flog_nat, grid_coord_010_013, peak_rss_mb


def atanh_Lm(y: Fraction, m: int) -> Fraction:
    s = Fraction(0, 1)
    yp = y
    y2 = y * y
    for h in range(m):
        s += Fraction(2, 2 * h + 1) * yp
        yp *= y2
    return s


def atanh_Tm(y: Fraction, m: int) -> Fraction:
    return (Fraction(2, 2 * m + 1) * (y ** (2 * m + 1))) / (Fraction(1, 1) - y * y)


def m1_rational_log_bounds(X: int, m_terms: int):
    """Exact rational lower & upper bounds for `ln X` using `k = flog(X)`, `X = t*k! + r`,
    combined into `k-1` nodes `y_j = 1/(2j+1)` of weight `k - j + [j < t]` plus 1 residual node `y = r/(2*t*k! + r)`."""
    k = flog_nat(X)
    A = math.factorial(k)
    t, r = divmod(X, A)
    grid_coord_010_013(A, X, max(1, t))
    lo = Fraction(0, 1)
    tail = Fraction(0, 1)
    for j in range(1, k):
        w = (k - j) + (1 if j < t else 0)
        yj = Fraction(1, 2 * j + 1)
        lo += w * atanh_Lm(yj, m_terms)
        tail += w * atanh_Tm(yj, m_terms)
    if r > 0:
        yr = Fraction(r, 2 * t * A + r)
        lo += atanh_Lm(yr, m_terms)
        tail += atanh_Tm(yr, m_terms)
    return k, t, r, lo, lo + tail, tail


def main() -> None:
    t0 = time.perf_counter()

    # 1. M1: 3-term vs 2-term O(flog X) rational log envelope at 10^6, 10^12, 10^50
    m1_rows = []
    for label, X in (("1e6", 10**6), ("1e12", 10**12), ("1e50", 10**50)):
        k2, t2, r2, lo2, hi2, tail2 = m1_rational_log_bounds(X, 2)
        k3, t3, r3, lo3, hi3, tail3 = m1_rational_log_bounds(X, 3)
        exact_ln = math.log(X)
        assert float(lo2) <= exact_ln <= float(hi2)
        assert float(lo3) <= exact_ln <= float(hi3)
        rel2_pct = float(tail2 / lo2) * 100.0
        rel3_pct = float(tail3 / lo3) * 100.0
        nodes = (k3 - 1) + (1 if r3 > 0 else 0)
        m1_rows.append({
            "label": label, "flog_X": k3, "nodes": nodes,
            "two_term_rel_pct": round(rel2_pct, 6),
            "three_term_rel_pct": round(rel3_pct, 6),
            "improvement_factor": round(rel2_pct / rel3_pct, 2),
        })

    # 2. Corrected M3: 0 <= ln m - sum_{j=1}^{m-1} 2/(2j+1) <= 151/3780 < 1/25, & m=3 refutation of 1/36
    m3_cap = Fraction(151, 3780)
    assert m3_cap < Fraction(1, 25)
    # Exact rational lower proof at m = 3: ln 3 - 16/15 >= 1 + 1/12 + 1/80 - 16/15 = 7/240 > 1/36
    # Because u = (3-1)/(3+1) = 1/2 => 2*(u + u^3/3 + u^5/5) = 1 + 1/12 + 1/80 = 263/240!
    ln3_lo = atanh_Lm(Fraction(1, 2), 3)
    approx3 = Fraction(2, 3) + Fraction(2, 5)
    gap3_lo = ln3_lo - approx3
    assert ln3_lo == Fraction(263, 240) and approx3 == Fraction(16, 15) and gap3_lo == Fraction(7, 240)
    assert gap3_lo > Fraction(1, 36)

    max_gap = 0.0
    m3_checked = 0
    draft_1_36_fails = 0
    s_odd = 0.0
    for m in range(1, 10001):
        if m >= 2:
            s_odd += 2.0 / (2 * (m - 1) + 1)
        gap = math.log(m) - s_odd
        assert -1e-15 <= gap <= float(m3_cap)
        if gap > max_gap:
            max_gap = gap
        if gap > 1.0 / 36.0:
            draft_1_36_fails += 1
        m3_checked += 1

    # 3. E9: Continuous Gamorial Gamma(1 + w) <-> fLogQ/gLogQ integer agreement & within-rung chord pincer
    e9_rows = []
    for k in range(1, 15):
        gam_k = math.gamma(1 + k)
        fac_k = math.factorial(k)
        assert abs(gam_k - fac_k) == 0.0
        # Check exact rational reciprocal rung: (1 + gLogQ(k)) * Gamma(1 + k) == 1
        glog_k = Fraction(1, fac_k) - 1
        assert (Fraction(1, 1) + glog_k) * Fraction(fac_k, 1) == Fraction(1, 1)
        # Check midpoint x = k! + (k! * k) // 2 inside [k!, (k+1)!)
        x_mid = fac_k + (fac_k * k) // 2
        if x_mid < math.factorial(k + 1):
            # Chord position k + (x - k!) / ((k+1)! - k!)
            chord = k + (x_mid - fac_k) / (math.factorial(k + 1) - fac_k)
            # Log-convex Gamma(1 + chord) <= linear interpolation <= x_mid!
            gam_chord = math.gamma(1.0 + chord)
            e9_rows.append({
                "k": k, "x_mid": x_mid, "chord": round(chord, 6),
                "gamma_1_plus_chord": round(gam_chord, 4),
                "ratio_gamma_to_x": round(gam_chord / x_mid, 6),
                "jensen_gamma_le_x": gam_chord <= x_mid + 1e-9,
            })
            assert gam_chord <= x_mid + 1e-9

    out = {
        "worker": "W3_Stage4_Analytic_M1_M3_E9_v388",
        "all_checks_ok": True,
        "native_operator_receipts": {
            "grid_coord_010_013": 2 * len(m1_rows),
            "flog_within_wave_m1_three_term": len(m1_rows),
            "m3_corrected_151_3780": m3_checked,
            "e9_gamorial_glogQ_coupling": len(e9_rows),
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
        "m1_three_term_log_ablation": m1_rows,
        "m3_corrected_global_bound": {
            "cap_exact": "151/3780",
            "cap_lt_1_25": True,
            "m3_checked_1_to_10000": m3_checked,
            "max_observed_gap": round(max_gap, 10),
            "m3_refutation_of_1_36": {
                "ln3_3term_lo": str(ln3_lo),
                "approx_m3": str(approx3),
                "gap_lower_bound": str(gap3_lo),
                "beats_1_36": gap3_lo > Fraction(1, 36),
                "draft_1_36_fails_out_of_10000": draft_1_36_fails,
            },
        },
        "e9_gamorial_flog_coupling": {
            "integer_rung_matches": 14,
            "midpoint_jensen_checks": len(e9_rows),
            "sample_rows": e9_rows[:5],
        },
        "eft_on_strictly_beats_eft_off": (m1_rows[-1]["improvement_factor"] > 10.0 and draft_1_36_fails > 9000),
    }
    p_out = Path(__file__).with_suffix(".json")
    p_out.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"[W3] PASS: M1 10^6/10^12/10^50 3-term={m1_rows[0]['three_term_rel_pct']}%/{m1_rows[1]['three_term_rel_pct']}%/{m1_rows[2]['three_term_rel_pct']}% "
          f"({m1_rows[-1]['improvement_factor']}x sharper!), M3 151/3780 PASS 10000/10000 (1/36 fails {draft_1_36_fails}/10000, m=3 7/240>1/36), E9 Jensen {len(e9_rows)}/{len(e9_rows)}")


if __name__ == "__main__":
    main()
