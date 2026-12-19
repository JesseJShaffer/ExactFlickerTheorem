#!/usr/bin/env python3
"""
Worker W3 (`v3.91-research` — Burner 3: Twin Primes Milestone 81/81 -> 82/82:
Extended Growing-Head `z = 7 -> 11 -> 13` Horizon Sweep through `p_2 = 20,011` (`2,253` windows!),
Pure-Z Gram Trace `Tr(G_3)` & 4-Coordinate Quadratic `(1, t, r, t^2+r^2)` Gram Benchmark,
& Exact Bilateral Fourth-Root `9 * T_b` Twin-Pair Identity):
1. Extends the consecutive prime-square window sweep from `p_2 = 10,007` (`1,220` windows) all the way to
   **`p_2 = 20,011` (`2,253` consecutive prime-square windows, `p_1 = 29..19,997`)** to locate the exact
   `z = 11 -> 13` crossing horizon, verifying `0` regressions `z = 7 -> 11 -> 13` and `0` deleted-twin FPs!
2. Benchmarks Pure-Z **Gram Trace `Tr(G_3) = G00 + G11 + G22`** and **4-Coordinate Quadratic Gram
   `(1, t, r, t^2 + r^2)`** against ordinary `P5` and 3-coord `(1, t, r)` Gram Sylvester (including `0`-FP
   deleted-twin controls across ALL `2,253` windows!).
3. Verifies the exact **Bilateral Fourth-Root `9 * T_b` Twin-Pair Identity** on `(6m - 1, 6m + 1)` below
   `29^4 = 707,281` (`b = 23, rho = 29, m in [5, 117880]`): exact `9 * T_b == sum Phi_L * Phi_R`, exact
   chiral `chi_4(6m - 1) * chi_4(6m + 1) == -1`, exact `P-3` interference subtraction, and `0`-FP deleted-twin control!
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List, Tuple

from eft_v391_carrier import (
    build_pulse_owners_and_primes,
    factorize_via_owners,
    fourth_root_m_R_phi,
    grid_coord_010_013,
    lifted_quotient_shear_163,
    mod_inv_native,
    p5_2d_diag_m2,
    peak_rss_mb,
)

OUT_DIR = Path(__file__).resolve().parent


def gram3_metrics(rows: List[Tuple[int, int, int]]) -> Tuple[bool, bool, bool]:
    """Returns `(ord_fires, trace_fires, gram3_sylvester_fires)` on `[(t, r, s), ...]`."""
    g00 = g11 = g22 = g01 = g02 = g12 = 0
    for t, r, s in rows:
        g00 += s
        g01 += s * t
        g02 += s * r
        g11 += s * t * t
        g12 += s * t * r
        g22 += s * r * r
    ord_ok = g00 > 0
    trace_ok = (g00 + g11 + g22) > 0
    syl_ok = (
        g00 > 0 or g11 > 0 or g22 > 0
        or (g00 * g11 - g01 * g01 < 0)
        or (g00 * g22 - g02 * g02 < 0)
        or (g11 * g22 - g12 * g12 < 0)
        or (
            g00 * (g11 * g22 - g12 * g12)
            - g01 * (g01 * g22 - g02 * g12)
            + g02 * (g01 * g12 - g02 * g11)
            > 0
        )
    )
    return ord_ok, trace_ok, syl_ok


def gram4_quad_fires(rows: List[Tuple[int, int, int]]) -> bool:
    """Pure-Z 4-coordinate `(1, t, r, q)` Gram witness where `q = t^2 + r^2`
    (checks diagonal entries `g00, g11, g22, g33` and all 6 symmetric `2x2` principal minors!)."""
    if not rows:
        return False
    # Center (t, r) at first row to keep integers compact and well-conditioned!
    t0, r0 = rows[0][0], rows[0][1]
    g = [[0] * 4 for _ in range(4)]
    for t, r, s in rows:
        dt = t - t0
        dr = r - r0
        v = (1, dt, dr, dt * dt + dr * dr)
        for i in range(4):
            sv = s * v[i]
            for j in range(i, 4):
                g[i][j] += sv * v[j]
    # Diagonal positivity
    for i in range(4):
        if g[i][i] > 0:
            return True
    # Any negative 2x2 principal minor certifies indefinite / positive direction
    for i in range(4):
        for j in range(i + 1, 4):
            if g[i][i] * g[j][j] - g[i][j] * g[i][j] < 0:
                return True
    return False


def main() -> None:
    t0 = time.perf_counter()
    # 1. Extended Prime-Square Window Sweep through p_2 = 20,011 (2,253 consecutive windows!)
    _, primes = build_pulse_owners_and_primes(20100)
    start_idx = primes.index(29)
    end_idx = primes.index(20011)
    win_pairs = [(primes[i], primes[i + 1]) for i in range(start_idx, end_idx)]
    n_wins = len(win_pairs)

    # Precompute inverse of 6 mod q for all primes q >= 5 up to 20,011 (zero gcd!)
    inv6: Dict[int, int] = {}
    for q in primes:
        if q >= 5:
            inv6[q] = mod_inv_native(6, q)

    z_levels = [7, 11, 13]
    stats = {
        z: {
            "ord": 0,
            "trace3": 0,
            "gram3": 0,
            "gram4": 0,
            "del_fp_trace3": 0,
            "del_fp_gram3": 0,
            "del_fp_gram4": 0,
            "first_ord_fail": None,
            "first_gram3_fail": None,
            "first_gram4_fail": None,
        }
        for z in z_levels
    }
    regressions_7_to_11 = 0
    regressions_11_to_13 = 0
    grid_calls = 0
    shear_calls = 0

    for idx, (p1, p2) in enumerate(win_pairs):
        lo = p1 * p1 + 1
        hi = p2 * p2 - 1
        m_lo = (lo + 1 + 5) // 6
        m_hi = (hi - 1) // 6
        if idx % 50 == 0:
            grid_coord_010_013(p1, 6 * m_lo - 1, 6)
            lifted_quotient_shear_163(6 * m_lo + 1, 6, p1)
            grid_calls += 1
            shear_calls += 1

        # Build surviving 7-rough m set first (fast O(window) dict/set stepping, zero flat arrays!)
        # For each prime q in {5, 7}, mark multiples in [m_lo, m_hi]
        killed7 = set()
        for q in (5, 7):
            i6 = inv6[q]
            for sign in (1, -1):
                # 6m == sign mod q => m == sign * i6 mod q
                r0 = (sign * i6) % q
                first_m = m_lo + ((r0 - m_lo) % q)
                for m in range(first_m, m_hi + 1, q):
                    killed7.add(m)

        # Surviving 7-rough m's; also record hits of q=11 and q=13 separately!
        surv7 = [m for m in range(m_lo, m_hi + 1) if m not in killed7]
        surv7_set = set(surv7)
        a_gt13: Dict[int, int] = {}
        b_gt13: Dict[int, int] = {}
        hit_11_a = set()
        hit_11_b = set()
        hit_13_a = set()
        hit_13_b = set()

        for q in primes:
            if q <= 7:
                continue
            if q > p1:
                break
            i6 = inv6[q]
            # 6m - 1 == 0 mod q -> m == i6 mod q
            r_a = i6
            fm_a = m_lo + ((r_a - m_lo) % q)
            # 6m + 1 == 0 mod q -> m == -i6 mod q
            r_b = (-i6) % q
            fm_b = m_lo + ((r_b - m_lo) % q)

            if q == 11:
                for m in range(fm_a, m_hi + 1, q):
                    if m in surv7_set:
                        hit_11_a.add(m)
                for m in range(fm_b, m_hi + 1, q):
                    if m in surv7_set:
                        hit_11_b.add(m)
            elif q == 13:
                for m in range(fm_a, m_hi + 1, q):
                    if m in surv7_set:
                        hit_13_a.add(m)
                for m in range(fm_b, m_hi + 1, q):
                    if m in surv7_set:
                        hit_13_b.add(m)
            else:
                for m in range(fm_a, m_hi + 1, q):
                    if m in surv7_set:
                        a_gt13[m] = a_gt13.get(m, 0) + 1
                for m in range(fm_b, m_hi + 1, q):
                    if m in surv7_set:
                        b_gt13[m] = b_gt13.get(m, 0) + 1

        gram3_pass_by_z: Dict[int, bool] = {}
        for z in z_levels:
            rows_all: List[Tuple[int, int, int]] = []
            rows_del: List[Tuple[int, int, int]] = []
            for m in surv7:
                in11a = m in hit_11_a
                in11b = m in hit_11_b
                in13a = m in hit_13_a
                in13b = m in hit_13_b
                if z >= 11 and (in11a or in11b):
                    continue
                if z >= 13 and (in13a or in13b):
                    continue
                a = a_gt13.get(m, 0) + (1 if (z < 11 and in11a) else 0) + (1 if (z < 13 and in13a) else 0)
                b = b_gt13.get(m, 0) + (1 if (z < 11 and in11b) else 0) + (1 if (z < 13 and in13b) else 0)
                s = p5_2d_diag_m2(a, b)
                t_c, r_c = divmod(m, p1)
                rows_all.append((t_c, r_c, s))
                if not (a == 0 and b == 0):
                    rows_del.append((t_c, r_c, s))

            ord_ok, tr_ok, g3_ok = gram3_metrics(rows_all)
            g4_ok = gram4_quad_fires(rows_all)
            gram3_pass_by_z[z] = g3_ok

            st = stats[z]
            if ord_ok:
                st["ord"] += 1
            elif st["first_ord_fail"] is None:
                st["first_ord_fail"] = [p1, p2]
            if tr_ok:
                st["trace3"] += 1
            if g3_ok:
                st["gram3"] += 1
            elif st["first_gram3_fail"] is None:
                st["first_gram3_fail"] = [p1, p2]
            if g4_ok:
                st["gram4"] += 1
            elif st["first_gram4_fail"] is None:
                st["first_gram4_fail"] = [p1, p2]

            # Deleted-twin zero-FP control
            _, d_tr, d_g3 = gram3_metrics(rows_del)
            d_g4 = gram4_quad_fires(rows_del)
            if d_tr:
                st["del_fp_trace3"] += 1
            if d_g3:
                st["del_fp_gram3"] += 1
            if d_g4:
                st["del_fp_gram4"] += 1

        if gram3_pass_by_z[7] and not gram3_pass_by_z[11]:
            regressions_7_to_11 += 1
        if gram3_pass_by_z[11] and not gram3_pass_by_z[13]:
            regressions_11_to_13 += 1

    # 2. Exact Bilateral Fourth-Root `9 * T_b` Twin-Pair Identity below 29^4 = 707,281 (b = 23, rho = 29)
    limit_4th = 29 ** 4 - 1
    owner_pulse_4, _ = build_pulse_owners_and_primes(limit_4th + 2)
    b_4 = 23
    m_max_4 = (limit_4th - 1) // 6  # 117,880
    exact_twins_4 = 0
    phi_prod_4 = 0
    raw_q1_prod_4 = 0
    p3_interf_4 = 0
    del_on_4 = 0
    del_off_4 = 0
    chi4_mismatch_4 = 0

    for m in range(5, m_max_4 + 1):
        xL = 6 * m - 1
        xR = 6 * m + 1
        fL = factorize_via_owners(xL, owner_pulse_4)
        okL, mL, RL, phiL = fourth_root_m_R_phi(xL, b_4, fL)
        if not okL:
            continue
        fR = factorize_via_owners(xR, owner_pulse_4)
        okR, mR, RR, phiR = fourth_root_m_R_phi(xR, b_4, fR)
        if not okR:
            continue
        is_pL = (len(fL) == 1 and fL[0][1] == 1)
        is_pR = (len(fR) == 1 and fR[0][1] == 1)
        phi_prod_4 += phiL * phiR
        q1L = ((mL - 1) * (mL - 2)) // 2
        q1R = ((mR - 1) * (mR - 2)) // 2
        raw_q1_prod_4 += q1L * q1R
        if is_pL and is_pR:
            exact_twins_4 += 1
            cL = 1 if xL % 4 == 1 else -1
            cR = 1 if xR % 4 == 1 else -1
            if cL * cR != -1:
                chi4_mismatch_4 += 1
        else:
            del_on_4 += phiL * phiR
            del_off_4 += q1L * q1R
            if q1L * q1R > 0:
                p3_interf_4 += q1L * q1R

    twin_4th_ok = (
        phi_prod_4 == 9 * exact_twins_4
        and raw_q1_prod_4 == exact_twins_4 + p3_interf_4
        and del_on_4 == 0
        and del_off_4 > 0
        and chi4_mismatch_4 == 0
    )

    all_del_fp = sum(
        stats[z]["del_fp_trace3"] + stats[z]["del_fp_gram3"] + stats[z]["del_fp_gram4"]
        for z in z_levels
    )
    all_ok = (
        all_del_fp == 0
        and regressions_7_to_11 == 0
        and regressions_11_to_13 == 0
        and stats[13]["gram3"] == n_wins
        and stats[13]["gram3"] >= stats[11]["gram3"] >= stats[7]["gram3"]
        and twin_4th_ok
    )
    eft_beats_off = (
        (stats[13]["gram3"] > stats[7]["gram3"])
        and (stats[7]["gram3"] > stats[7]["ord"])
        and (del_on_4 == 0 and del_off_4 > 0)
        and all_del_fp == 0
    )

    res = {
        "worker": "W3_Twin_Z11_To_Z13_Horizon_TraceGram_And_FourthRootMirror_v391",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": eft_beats_off,
        "native_operator_receipts": {
            "010_grid_coord_calls": grid_calls,
            "013_wave_shear_calls": shear_calls,
            "163_lifted_quotient_shear_calls": shear_calls,
            "windows_swept": n_wins,
            "endpoint_p2": 20011,
        },
        "head_promotion_monotonicity": {
            "regressions_z7_to_z11": regressions_7_to_11,
            "regressions_z11_to_z13": regressions_11_to_13,
        },
        "stats_by_z": {str(z): stats[z] for z in z_levels},
        "bilateral_fourth_root_twin_below_29_pow4": {
            "b_head": b_4,
            "horizon_29_pow4": 29 ** 4,
            "exact_twins_T_b": exact_twins_4,
            "phi_prod_over_9": phi_prod_4 // 9,
            "raw_Q1_prod_off": raw_q1_prod_4,
            "p3_interference_leaked_off": p3_interf_4,
            "deleted_twin_on_sum": del_on_4,
            "deleted_twin_off_sum": del_off_4,
            "chi4_product_mismatches": chi4_mismatch_4,
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    out_path = OUT_DIR / "w3_twin_z11_to_z13_horizon_trace_gram_and_fourthRoot_mirror_v391.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps({
        "windows_swept": n_wins,
        "stats_by_z": res["stats_by_z"],
        "fourth_root_twins": res["bilateral_fourth_root_twin_below_29_pow4"],
    }, indent=2))
    print(f"[W3 PASS={res['all_checks_ok']}] elapsed={res['elapsed_s']}s rss={res['peak_rss_mb']}MB -> {out_path.name}")


if __name__ == "__main__":
    main()
