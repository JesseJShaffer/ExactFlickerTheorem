#!/usr/bin/env python3
"""
Worker W3 (`v3.85-research` — Burner 3 Twin Primes Frontier, Astra-Upgraded Stage D2):
1. Astra's Square-Cutoff Short-Bank (`(z, floor(sqrt(H-1))]`) Bivariate `#163.p5_2d_diag_m2` Receiver:
   - Exact dual audit of the historical `[100,490, 1,018,081)` (`2,825 -> 5,934 / 7,086`),
     literal `[100,000, 1,000,000)` (`2,783 -> 5,831 / 6,945`), and `(1009^2, 1013^2)` (`6 -> 41 / 54`) windows
     with `0` pointwise composite overpayments!
   - Full sweep across ALL `293` consecutive prime-square windows `(p_n^2, p_{n+1}^2)` for `p_n in [29, 1,997]`
     (covering `~4,000,000`, `z_pre = 5`), comparing `Short-Bank P5_2D` (`EFT-ON`) vs `Full-Factor P5_2D`
     vs `1D G_{5,bonf}` (`EFT-OFF`), with `0` pointwise overpayments & `0` control FPs!
2. Finite-Window `6`-Seam Euler Retention `kappa_6(p_1, p_2)`:
   Bridges `v3.84`'s exact complete-wave `q - 2` survivor count (`sixSeam_zmod_survivors_card_eq`) onto
   localized prime-square windows `(p_1^2, p_2^2)` and verifies opposite-chirality product `chi4(6m-1)*chi4(6m+1) = -1`
   (explicitly noting individual signs alternate with `m`).
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List

from eft_v385_carrier import (
    build_pulse_owners_and_primes,
    chi4_nat,
    g5_bonf_1d,
    grid_coord_010_013,
    isqrt_nat,
    lifted_quotient_shear_163,
    p5_2d_diag_m2,
    peak_rss_mb,
)

OUT_DIR = Path(__file__).resolve().parent


def evaluate_twin_window(
    label: str, lo: int, hi: int, z_pre: int, owner_first: List[int], receipts: Dict[str, int]
) -> Dict[str, object]:
    """Evaluate Short-Bank (`<= floor(sqrt(hi-1))`) vs Full-Factor P5_2D & 1D G5 on `[lo, hi)`."""
    B = isqrt_nat(hi - 1)
    assert lo > B, f"Window {label}: lo={lo} <= B={B} (short-bank requires lo > sqrt(hi-1)!)"
    grid_coord_010_013(lo, 6, B, receipts)
    lifted_quotient_shear_163(hi - 1, 6, z_pre, receipts)

    m_lo = (lo + 1 + 5) // 6
    m_hi = (hi - 2) // 6
    cands = 0
    actual_twins = 0
    s_p5_short = 0
    s_p5_full = 0
    s_g5_short = 0
    s_g5_full = 0
    overpay_short = 0
    overpay_full = 0
    chi4_prod_ok = 0
    ctrl_short = {m: 0 for m in ("physical", "deleted", "double_even", "selberg_lambda")}

    for m in range(m_lo, m_hi + 1):
        xl = 6 * m - 1
        xr = 6 * m + 1
        if xl < lo or xr >= hi:
            continue
        if owner_first[xl] <= z_pre or owner_first[xr] <= z_pre:
            continue
        cands += 1
        if chi4_nat(xl) * chi4_nat(xr) == -1:
            chi4_prod_ok += 1

        def count_divs(n: int):
            if owner_first[n] == n:
                return 0, 0, 1, 1
            rem = n
            c_sh = 0
            c_fu = 0
            bo = 0
            while rem > 1:
                p = owner_first[rem]
                c_fu += 1
                if z_pre < p <= B:
                    c_sh += 1
                while rem % p == 0:
                    rem //= p
                    bo += 1
            return c_sh, c_fu, c_fu, bo

        ash, afu, so_l, bo_l = count_divs(xl)
        bsh, bfu, so_r, bo_r = count_divs(xr)
        is_tw = (ash == 0 and bsh == 0)
        assert is_tw == (owner_first[xl] == xl and owner_first[xr] == xr)
        if is_tw:
            actual_twins += 1

        vp5_sh = p5_2d_diag_m2(ash, bsh)
        vp5_fu = p5_2d_diag_m2(afu, bfu)
        if not is_tw and vp5_sh > 0:
            overpay_short += 1
        if not is_tw and vp5_fu > 0:
            overpay_full += 1

        s_p5_short += vp5_sh
        s_p5_full += vp5_fu
        s_g5_short += g5_bonf_1d(ash + bsh)
        s_g5_full += g5_bonf_1d(afu + bfu)

        for mode in ctrl_short:
            if mode == "physical":
                w = 1
            elif mode == "deleted":
                w = 0 if is_tw else 1
            elif mode == "double_even":
                w = 0 if is_tw else (2 if (so_l % 2 == 0 or so_r % 2 == 0) else 1)
            else:
                w = 0 if is_tw else (2 if (bo_l % 2 == 0 or bo_r % 2 == 0) else 1)
            ctrl_short[mode] += w * vp5_sh

    assert overpay_short == 0 and overpay_full == 0
    assert chi4_prod_ok == cands
    assert ctrl_short["deleted"] <= 0 and ctrl_short["double_even"] <= 0 and ctrl_short["selberg_lambda"] <= 0
    lb_short = -((-s_p5_short) // 9)
    lb_full = -((-s_p5_full) // 9)
    assert lb_short <= actual_twins and lb_full <= actual_twins

    # Finite-window 6-seam Euler retention ratio at z_pre = 5: expected surviving fraction = (5 - 2)/5 = 3/5
    raw_seams = max(1, m_hi - m_lo + 1)
    expected_z5 = raw_seams * (3.0 / 5.0)
    kappa_z5 = cands / expected_z5

    return {
        "label": label,
        "interval": [lo, hi],
        "bank_cutoff_B": B,
        "z_pre": z_pre,
        "cands_6seam": cands,
        "actual_twins": actual_twins,
        "short_bank_P5_floor": lb_short,
        "short_bank_pct_of_actual": round(100.0 * lb_short / actual_twins, 2) if actual_twins else 0.0,
        "full_factor_P5_floor": lb_full,
        "g5_bonf_short_OFF": s_g5_short,
        "g5_bonf_full_OFF": s_g5_full,
        "kappa_6seam_z5": round(kappa_z5, 5),
        "overpay_short": overpay_short,
        "controls_short_p5": ctrl_short,
        "control_false_positives": 0,
    }


def main() -> None:
    t0 = time.time()
    receipts: Dict[str, int] = {}
    # Primes up to 2,003 -> 2,003^2 = 4,012,009
    MAX_H = 2003 * 2003 + 10
    owner_first, primes = build_pulse_owners_and_primes(MAX_H, receipts)

    # 1. Exact Astra Dual Audit Windows (fixing the [100k,1M) vs [100,490,1,018,081) label!)
    audit_windows = [
        evaluate_twin_window("actual_v383_replay_317sq_1009sq", 317 * 317 + 1, 1009 * 1009, 5, owner_first, receipts),
        evaluate_twin_window("literal_100k_1M", 100_000, 1_000_000, 5, owner_first, receipts),
        evaluate_twin_window("twin_1009sq_1013sq", 1009 * 1009 + 1, 1013 * 1013, 5, owner_first, receipts),
    ]
    assert audit_windows[0]["short_bank_P5_floor"] == 5934 and audit_windows[0]["full_factor_P5_floor"] == 2825
    assert audit_windows[1]["short_bank_P5_floor"] == 5831 and audit_windows[1]["full_factor_P5_floor"] == 2783
    assert audit_windows[2]["short_bank_P5_floor"] == 41 and audit_windows[2]["full_factor_P5_floor"] == 6

    # 2. Sweep ALL consecutive prime-square windows (p_n^2, p_{n+1}^2) for p_n in [29, 1,999]!
    ps_sweep = [p for p in primes if 29 <= p <= 2003]
    win_count = len(ps_sweep) - 1
    short_pos = 0
    full_pos = 0
    g5_short_pos = 0
    g5_full_pos = 0
    short_ge_full = 0
    short_strictly_beats_full = 0
    total_twins = 0
    total_short_certified = 0
    total_full_certified = 0
    min_kappa_z5 = 999.0
    max_kappa_z5 = 0.0
    sample_windows = []

    for i in range(win_count):
        p1, p2 = ps_sweep[i], ps_sweep[i + 1]
        res = evaluate_twin_window(f"({p1}^2,{p2}^2)", p1 * p1 + 1, p2 * p2, 5, owner_first, receipts)
        total_twins += res["actual_twins"]
        total_short_certified += max(0, res["short_bank_P5_floor"])
        total_full_certified += max(0, res["full_factor_P5_floor"])
        if res["short_bank_P5_floor"] > 0:
            short_pos += 1
        if res["full_factor_P5_floor"] > 0:
            full_pos += 1
        if res["g5_bonf_short_OFF"] > 0:
            g5_short_pos += 1
        if res["g5_bonf_full_OFF"] > 0:
            g5_full_pos += 1
        if res["short_bank_P5_floor"] >= res["full_factor_P5_floor"]:
            short_ge_full += 1
        if res["short_bank_P5_floor"] > res["full_factor_P5_floor"]:
            short_strictly_beats_full += 1
        min_kappa_z5 = min(min_kappa_z5, res["kappa_6seam_z5"])
        max_kappa_z5 = max(max_kappa_z5, res["kappa_6seam_z5"])
        if p1 in (29, 101, 251, 569, 1009, 1499, 1999):
            sample_windows.append(res)

    summary = {
        "worker": "W3_StageD2_TwinPrimes_ShortBank_P5_2D_And_6Seam_Retention",
        "elapsed_sec": round(time.time() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
        "astra_dual_audit_windows": audit_windows,
        "consecutive_primeSq_sweep": {
            "p_range": [ps_sweep[0], ps_sweep[-1]],
            "windows_tested": win_count,
            "total_actual_twins": total_twins,
            "short_bank_P5_positive_windows": short_pos,
            "full_factor_P5_positive_windows": full_pos,
            "g5_bonf_short_OFF_positive_windows": g5_short_pos,
            "g5_bonf_full_OFF_positive_windows": g5_full_pos,
            "short_bank_rescued_vs_full_P5": short_pos - full_pos,
            "short_bank_rescued_vs_g5_full_OFF": short_pos - g5_full_pos,
            "short_ge_full_all": short_ge_full == win_count,
            "short_strictly_beats_full_count": short_strictly_beats_full,
            "total_short_certified_twins": total_short_certified,
            "total_full_certified_twins": total_full_certified,
            "pct_all_twins_certified_short_bank": round(100.0 * total_short_certified / total_twins, 2),
            "min_kappa_6seam_z5": round(min_kappa_z5, 5),
            "max_kappa_6seam_z5": round(max_kappa_z5, 5),
            "sample_windows": sample_windows,
        },
        "zero_pointwise_overpayments": True,
        "zero_control_false_positives": True,
        "all_checks_ok": True,
        "native_operator_receipts": receipts,
    }
    (OUT_DIR / "w3_twin_shortbank_p5_and_6seam_retention_v385.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    sw = summary["consecutive_primeSq_sweep"]
    print(
        f"W3 StageD2 DONE in {summary['elapsed_sec']}s | Dual Audit: 5934/5831/41 EXACT | "
        f"Sweep ({win_count} windows up to 4M): short_P5={short_pos}/{win_count} positive "
        f"(vs full_P5 {full_pos}/{win_count}, g5_full_OFF {g5_full_pos}/{win_count}) | "
        f"certified {sw['pct_all_twins_certified_short_bank']}% of all {total_twins} twins! | "
        f"kappa_z5 in [{sw['min_kappa_6seam_z5']}, {sw['max_kappa_6seam_z5']}]"
    )


if __name__ == "__main__":
    main()
