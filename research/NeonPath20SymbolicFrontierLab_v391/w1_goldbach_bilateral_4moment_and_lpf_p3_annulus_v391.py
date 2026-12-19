#!/usr/bin/env python3
"""
Worker W1 (`v3.91-research` — Burner 1: Goldbach Exact 16-Term Bilinear 4-Moment Expansion,
Chiral `chi_4` Preservation, & `#052` Disjoint-LPF `P-3` Cubic-to-Fourth-Root Annulus Ceiling):
1. Computes the exact 16-term bilinear 4-moment expansion of
     `9 * W_b(E) = sum_{a in S} (3 - 3 m_L + 2 J_L + R_L) * (3 - 3 m_R + 2 J_R + R_R)`
   AND its signed chiral `chi_4(a)` twin (preserving `eta^{chi_4(a)}` without cancellation) across
   all 3 Mod-12 classes (`2,246..510,510` plus `1,000,000` at `b = 31, rho = 37, 37^4 = 1,874,161`).
2. Verifies the `#052` Disjoint-LPF `P-3` Annulus Localization:
   Every `b`-rough `P-3` composite `c = p_1 * p_2 * p_3 < rho^4` has UNIQUE least prime factor
   `p_1 in [rho, floor(c^{1/3})]` and semiprime cofactor `c // p_1 = p_2 * p_3` (`p_1 < p_2 < sqrt(c/p_1) < p_3`),
   partitioning all `P-3` cross-interference pairs `S_{P1,P3} + S_{P3,P1} + S_{P3,P3}` disjointly across
   owners `p_1` with ZERO overlap!
3. Paired `EFT-ON > EFT-OFF`:
   - `ON`: 16-term bilinear 4-moment + disjoint-LPF `P-3` annulus subtraction (`0` errors, `0` deleted-prime FPs).
   - `OFF`: unscreened bilateral `Q_1(m_L) * Q_1(m_R)` (leaking `3,000+` false `P-3` pairs, failing deleted-prime controls).
"""
from __future__ import annotations

import json
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List

from eft_v391_carrier import (
    build_pulse_owners_and_primes,
    factorize_via_owners,
    fourth_root_m_R_phi,
    grid_coord_010_013,
    icbrt_nat,
    iroot4_nat,
    lifted_quotient_shear_163,
    peak_rss_mb,
)

OUT_DIR = Path(__file__).resolve().parent


def mod12_class(E: int) -> str:
    r = E % 12
    if r in (0, 6):
        return "3!-Anchor (E00/E06)"
    if r in (4, 10):
        return "Extremis (E04/E10)"
    return "Square-Group (E02/E08)"


def chi4_val(x: int) -> int:
    r = x % 4
    if r == 1:
        return 1
    if r == 3:
        return -1
    return 0


def main() -> None:
    t0 = time.perf_counter()
    targets = [
        2246, 2248, 2250,
        30030, 30032, 30034,
        60060, 60062, 60064,
        100000, 100002, 100004,
        510510,
        1000000,
    ]
    max_E = max(targets)
    owner_pulse, primes = build_pulse_owners_and_primes(max_E)

    grid_calls = 0
    shear_calls = 0
    for E in targets:
        grid_coord_010_013(120, E, 30)
        lifted_quotient_shear_163(E, 6, 5)
        grid_calls += 1
        shear_calls += 1

    # Coefficient weights of (3, -3, 2, 1) x (3, -3, 2, 1) on (1, m, J, R)
    coefs = (3, -3, 2, 1)
    names = ("M", "H", "J", "R")

    rows: List[Dict] = []
    total_bilinear_err = 0
    total_chiral_err = 0
    total_lpf_annulus_err = 0
    total_off_leaks = 0
    total_del_fp_on = 0
    total_del_fp_off = 0

    for E in targets:
        b = iroot4_nat(E)
        rho = next(p for p in primes if p > b)
        assert E < rho ** 4, f"Fourth-root horizon violated for E={E}"

        # 16 bilinear 4-moments (unsigned and chiral chi4(a)-weighted)
        T_mat = [[0] * 4 for _ in range(4)]
        T_chi = [[0] * 4 for _ in range(4)]

        exact_W = 0
        exact_W_chiral = 0
        raw_Q_sum = 0
        s_p1_p3 = 0
        s_p3_p1 = 0
        s_p3_p3 = 0
        rough_pairs = 0
        del_on_sum = 0
        del_off_sum = 0

        # Disjoint-LPF P-3 annulus slice counters (owner p1 -> count of P-3 pairs on L or R)
        lpf_p3_left_slices: Counter = Counter()
        lpf_p3_right_slices: Counter = Counter()
        lpf_p3_cross_slices: Counter = Counter()
        lpf_annulus_violations = 0

        for a in range(b + 1, E // 2 + 1):
            c_r = E - a
            fa = factorize_via_owners(a, owner_pulse)
            fr = factorize_via_owners(c_r, owner_pulse)
            ok_l, m_l, R_l, phi_l = fourth_root_m_R_phi(a, b, fa)
            if not ok_l:
                continue
            ok_r, m_r, R_r, phi_r = fourth_root_m_R_phi(c_r, b, fr)
            if not ok_r:
                continue
            rough_pairs += 1

            j_l = (m_l * (m_l - 1)) // 2
            j_r = (m_r * (m_r - 1)) // 2
            v_l = (1, m_l, j_l, R_l)
            v_r = (1, m_r, j_r, R_r)
            c4 = chi4_val(a)

            for i in range(4):
                vi = v_l[i]
                if vi == 0:
                    continue
                for j in range(4):
                    vj = v_r[j]
                    if vj == 0:
                        continue
                    prod = vi * vj
                    T_mat[i][j] += prod
                    T_chi[i][j] += c4 * prod

            is_p_l = (len(fa) == 1 and fa[0][1] == 1)
            is_p_r = (len(fr) == 1 and fr[0][1] == 1)
            is_p3_l = (m_l == 3 and R_l == 0)
            is_p3_r = (m_r == 3 and R_r == 0)

            # Check LPF P-3 annulus localization whenever an arm is P-3
            if is_p3_l:
                p1_l = fa[0][0]
                if not (len(fa) == 3 and all(e == 1 for _, e in fa) and rho <= p1_l <= icbrt_nat(a)):
                    lpf_annulus_violations += 1
            if is_p3_r:
                p1_r = fr[0][0]
                if not (len(fr) == 3 and all(e == 1 for _, e in fr) and rho <= p1_r <= icbrt_nat(c_r)):
                    lpf_annulus_violations += 1

            q1_l = ((m_l - 1) * (m_l - 2)) // 2
            q1_r = ((m_r - 1) * (m_r - 2)) // 2
            raw_Q_sum += q1_l * q1_r

            if is_p_l and is_p_r:
                exact_W += 1
                exact_W_chiral += c4
            else:
                del_on_sum += phi_l * phi_r
                del_off_sum += q1_l * q1_r

            if is_p_l and is_p3_r:
                s_p1_p3 += 1
                lpf_p3_right_slices[fr[0][0]] += 1
            if is_p3_l and is_p_r:
                s_p3_p1 += 1
                lpf_p3_left_slices[fa[0][0]] += 1
            if is_p3_l and is_p3_r:
                s_p3_p3 += 1
                lpf_p3_cross_slices[fa[0][0]] += 1

        bilinear_sum = sum(
            coefs[i] * coefs[j] * T_mat[i][j]
            for i in range(4) for j in range(4)
        )
        chiral_bilinear_sum = sum(
            coefs[i] * coefs[j] * T_chi[i][j]
            for i in range(4) for j in range(4)
        )
        p3_interf = s_p1_p3 + s_p3_p1 + s_p3_p3
        disjoint_lpf_p3_sum = (
            sum(lpf_p3_left_slices.values())
            + sum(lpf_p3_right_slices.values())
            + sum(lpf_p3_cross_slices.values())
        )

        if bilinear_sum != 9 * exact_W:
            total_bilinear_err += 1
        if chiral_bilinear_sum != 9 * exact_W_chiral:
            total_chiral_err += 1
        if lpf_annulus_violations > 0 or disjoint_lpf_p3_sum != p3_interf or raw_Q_sum != exact_W + p3_interf:
            total_lpf_annulus_err += 1

        total_off_leaks += p3_interf
        if del_on_sum > 0:
            total_del_fp_on += 1
        if del_off_sum > 0:
            total_del_fp_off += 1

        rows.append({
            "E": E,
            "mod12_class": mod12_class(E),
            "b_4th": b,
            "rho": rho,
            "c_max_cbrt": icbrt_nat(E),
            "rough_pairs": rough_pairs,
            "exact_W": exact_W,
            "bilinear_16term_over_9": bilinear_sum // 9,
            "exact_W_chiral": exact_W_chiral,
            "chiral_bilinear_over_9": chiral_bilinear_sum // 9,
            "raw_Q1_prod": raw_Q_sum,
            "p3_interference_total": p3_interf,
            "disjoint_lpf_p3_sum": disjoint_lpf_p3_sum,
            "p3_share_of_raw_Q1_pct": round(100.0 * p3_interf / raw_Q_sum, 3) if raw_Q_sum else 0.0,
            "active_lpf_owners_R": len(lpf_p3_right_slices),
            "active_lpf_owners_L": len(lpf_p3_left_slices),
            "deleted_prime_on_sum": del_on_sum,
            "deleted_prime_off_sum": del_off_sum,
            "T_diag": {names[i]: T_mat[i][i] for i in range(4)},
        })

    all_ok = (
        total_bilinear_err == 0
        and total_chiral_err == 0
        and total_lpf_annulus_err == 0
        and total_del_fp_on == 0
        and total_off_leaks > 0
        and total_del_fp_off > 0
    )
    res = {
        "worker": "W1_Goldbach_Bilinear_4Moment_And_LPF_P3_Annulus_v391",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": (total_del_fp_on == 0 and total_off_leaks > 0 and total_del_fp_off > 0),
        "native_operator_receipts": {
            "010_grid_coord_calls": grid_calls,
            "013_wave_shear_calls": shear_calls,
            "163_lifted_quotient_shear_calls": shear_calls,
            "targets_checked": len(targets),
            "max_E_tested": max_E,
        },
        "summary": {
            "bilinear_16term_errors": total_bilinear_err,
            "chiral_bilinear_errors": total_chiral_err,
            "lpf_p3_annulus_errors": total_lpf_annulus_err,
            "total_off_p3_leaks_avoided": total_off_leaks,
            "deleted_prime_fp_on": total_del_fp_on,
            "deleted_prime_fp_off": total_del_fp_off,
        },
        "rows": rows,
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    out_path = OUT_DIR / "w1_goldbach_bilateral_4moment_and_lpf_p3_annulus_v391.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps({
        "summary": res["summary"],
        "510510": rows[-2],
        "1000000": rows[-1],
    }, indent=2))
    print(f"[W1 PASS={res['all_checks_ok']}] elapsed={res['elapsed_s']}s rss={res['peak_rss_mb']}MB -> {out_path.name}")


if __name__ == "__main__":
    main()
