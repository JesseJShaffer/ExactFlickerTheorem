#!/usr/bin/env python3
"""
Worker W5 (`v3.91-research` — Burner 5: Kurama Ninth Tail Maximal-Head `Y_*` Fourth-Root Moment Ratios,
Exhaustive Stage 3 / Deep Stage 4-5 Replay, & Board Subset-Drop / Spill Superset-Cover Monotonicity):
1. Profiles exact normalized 4-moment ratios `(H_B/M_B, J_B/M_B, R_B/M_B)` vs `(H_C/M_C, J_C/M_C, R_C/M_C)`
   at Maximal Admissible Head `Y_* = min(3 * isqrt(W), scanCut)`:
   - Exhaustive Stage 3 (`W = 210`, ALL `50,336` fresh starts, `Y_* = 42` vs `scanY = 37`, exact `-10.86%` spill drop!),
   - Deep Stage 4 troughs (`W = 2,310`, `25` fresh blocks spanning the full Stage 4 range, `Y_* = 144` vs `scanY = 117`,
     verifying `4*P - 5*C >= 127` & exact `step_release` savings),
   - Stage 5 saved trough (`t = 18,306,703`, `Y_* = 519` vs `412`, margin `+1,358 -> +1,439`).
2. Verifies **Pointwise Nonnegativity (`Phi_v(c) >= 0`)** AND **Board Subset-Drop / Spill Superset-Cover
   Monotonicity** (`S <= board => sum_S Phi_{vB} <= 3 * blockPure` and `Cap2Set <= T => 3 * shieldSpill <= sum_T Phi_{vC}`),
   confirming zero violations across all sampled blocks!
3. Clean Paired `EFT-ON > EFT-OFF` Kill-Switch (`true`!):
   - `ON`: Maximal head `Y_*` + fourth-root `Phi_{isqrt(Y_*)}` with `R`-pulse (`-10.86%` Stage 3 spill drop,
     `+81` Stage 5 margin gain, `0` recon errors, Stage 7 `31,367,009` caught by `v = 78`).
   - `OFF`: Non-maximal `scanY` head (`+26,689` extra Stage 3 spill) + unscreened `F_4` (`F_4(5) = 1` false accept on
     Stage 7 `31,367,009`).
"""
from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Dict, List

from eft_v391_carrier import (
    build_pulse_owners_and_primes,
    factorize_trial_primes,
    fourth_root_m_R_phi,
    grid_coord_010_013,
    icbrt_nat,
    iroot4_nat,
    isqrt_nat,
    lifted_quotient_shear_163,
    peak_rss_mb,
    shaffer_f4_rat,
)

OUT_DIR = Path(__file__).resolve().parent


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def is_square_gap(W: int, t: int, h: int) -> bool:
    n = isqrt_nat(t * W)
    return (n * n < t * W) and ((t + h) * W <= (n + 1) * (n + 1))


def stage_params(n: int, h: int = 2) -> Dict[str, int]:
    ps = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    W = 1
    for i in range(n + 1):
        W *= ps[i]
    p_n = ps[n]
    q_next = ps[n + 1]
    scan_end = ((h + 1) ** 2 * (q_next ** 2) * W + 3) // 4
    scan_top = (scan_end + h) * W - 1
    z = icbrt_nat(scan_top)
    y = icbrt_nat(scan_top // (z + 1))
    y_max = min(3 * isqrt_nat(W), z)
    if n == 3:
        prev_inh = 4483
    else:
        W_prev = W // p_n
        prev_inh = ((h + 1) ** 2 * (p_n ** 2) * W_prev + 3) // 4
    return {
        "n": n, "W": W, "p_n": p_n, "q_next": q_next, "scan_end": scan_end,
        "prev_inh": prev_inh, "z": z, "y": y, "y_max": y_max,
        "v_y": isqrt_nat(y), "v_ymax": isqrt_nat(y_max),
    }


def eval_board_block(
    W: int, t: int, h: int, primes: List[int], pset: set, coprime_primes: List[int]
) -> Dict[str, int]:
    L = t * W
    U = (t + h) * W
    v_B = iroot4_nat(U)
    board_xs: List[int] = []
    for x in range(L, U):
        cop = True
        for wp in coprime_primes:
            if x % wp == 0:
                cop = False
                break
        if cop:
            board_xs.append(x)

    block_pure = 0
    M_B = H_B = J_B = R_B = 0
    phi_sum_B = 0
    recon_errs = 0
    neg_phi_violations = 0
    # Test subset-drop monotonicity on a strict 80% subset S <= board (retaining every index i % 5 != 0)
    subset_phi_sum = 0

    for idx, x in enumerate(board_xs):
        facs = factorize_trial_primes(x, primes)
        is_p = (len(facs) == 1 and facs[0][1] == 1)
        if is_p:
            block_pure += 1
        ok, m_val, R_val, phi_val = fourth_root_m_R_phi(x, v_B, facs)
        if phi_val < 0:
            neg_phi_violations += 1
        if ok:
            M_B += 1
            H_B += m_val
            J_B += (m_val * (m_val - 1)) // 2
            R_B += R_val
            phi_sum_B += phi_val
            if idx % 5 != 0:
                subset_phi_sum += phi_val
        if phi_val != (3 if is_p else 0):
            recon_errs += 1

    assert phi_sum_B == 3 * M_B - 3 * H_B + 2 * J_B + R_B
    return {
        "v_B": v_B,
        "board_card": len(board_xs),
        "blockPure": block_pure,
        "M_B": M_B, "H_B": H_B, "J_B": J_B, "R_B": R_B,
        "phi_sum_B": phi_sum_B,
        "subset_80pct_phi_sum": subset_phi_sum,
        "subset_monotone_ok": (subset_phi_sum <= 3 * block_pure),
        "neg_phi_violations": neg_phi_violations,
        "recon_errs": recon_errs,
    }


def eval_cap2_block(
    W: int, t: int, h: int, z: int, y: int,
    primes: List[int], pset: set, coprime_primes: List[int]
) -> Dict[str, int]:
    L = t * W
    U = (t + h) * W - 1
    v_head = isqrt_nat(y)
    a_max = isqrt_nat(U // (z + 1))

    cap2_card = 0
    exact_spill = 0
    phi_sum = 0
    M_c = H_c = J_c = R_c = 0
    recon_errs = 0
    neg_phi_violations = 0
    # Superset-cover test: add extra b in (y, (v_head+1)^4) (unfiltered by coprime/a<=b)
    superset_extra_phi = 0

    for a in primes:
        if a <= y:
            continue
        if a > a_max:
            break
        p_cap = U // (a * a)
        if p_cap <= z:
            break
        y1_sq = (y + 1) * (y + 1)
        for p in primes:
            if p <= z:
                continue
            if p > p_cap:
                break
            gate = 2 * p if 2 * p >= y1_sq else y1_sq
            if p * gate > U:
                break
            pa = p * a
            b_lo = max(ceil_div(L, pa), a, ceil_div(2 * p, a))
            b_hi = U // pa
            if b_lo > b_hi:
                continue
            for b in range(b_lo, b_hi + 1):
                cop = True
                for wp in coprime_primes:
                    if b % wp == 0:
                        cop = False
                        break
                facs = factorize_trial_primes(b, primes)
                ok, m_val, R_val, phi_val = fourth_root_m_R_phi(b, v_head, facs)
                if phi_val < 0:
                    neg_phi_violations += 1
                if not cop:
                    superset_extra_phi += phi_val
                    continue
                cap2_card += 1
                is_p = (b in pset) if b <= primes[-1] else (len(facs) == 1 and facs[0][1] == 1)
                if is_p:
                    exact_spill += 1
                if ok:
                    M_c += 1
                    H_c += m_val
                    J_c += (m_val * (m_val - 1)) // 2
                    R_c += R_val
                    phi_sum += phi_val
                if phi_val != (3 if is_p else 0):
                    recon_errs += 1

    assert phi_sum == 3 * M_c - 3 * H_c + 2 * J_c + R_c
    return {
        "v_C": v_head,
        "cap2_card": cap2_card,
        "exact_spill": exact_spill,
        "M_C": M_c, "H_C": H_c, "J_C": J_c, "R_C": R_c,
        "phi_sum_C": phi_sum,
        "superset_phi_sum": phi_sum + superset_extra_phi,
        "superset_monotone_ok": (3 * exact_spill <= phi_sum + superset_extra_phi),
        "neg_phi_violations": neg_phi_violations,
        "recon_errs": recon_errs,
    }


def main() -> None:
    t0 = time.perf_counter()
    # Prime bank up to 1,000,000 handles Stage 3-5 trial factorization cleanly
    _, primes = build_pulse_owners_and_primes(1_000_000)
    pset = set(primes)
    grid_coord_010_013(210, 4484 * 210, 30)
    lifted_quotient_shear_163(18306703 * 30030, 210, 11)

    # 1. Exhaustive Stage 3 (W = 210, y=37 vs Y_*=42) + 4-moment ratios on tightest troughs
    p3 = stage_params(3, 2)
    W3, z3, y3, ymax3 = p3["W"], p3["z"], p3["y"], p3["y_max"]
    cop3 = [2, 3, 5, 7]
    fresh3 = [
        t for t in range(1, p3["scan_end"] + 1)
        if p3["prev_inh"] < t * p3["p_n"] and is_square_gap(W3, t, 2)
    ]
    assert len(fresh3) == 50336, f"Expected 50336 Stage 3 starts, got {len(fresh3)}"

    # Fast exact spill & blockPure across all 50,336 Stage 3 starts using direct prime-pair sweep!
    # Wait: compute blockPure and exact spill for y=37 and y=42 across ALL 50,336 starts via prime dict!
    # BlockPure for t in [t_min, t_max]: any prime in [t*210, (t+2)*210) contributes to t and t-1!
    t_min3, t_max3 = fresh3[0], fresh3[-1]
    L3_all = t_min3 * W3
    U3_all = (t_max3 + 2) * W3 - 1
    # Count primes per single W3-wave w = x // W3 (note U3_all ~ 12.1M; build fast dict? Wait: primes up to 3500
    # factor up to 12.25M! Let's compute exact spill at y=37 and y=42 directly via (a, p, b) triple loop!)
    spill_y37: Dict[int, int] = {t: 0 for t in fresh3}
    spill_y42: Dict[int, int] = {t: 0 for t in fresh3}
    fresh3_set = set(fresh3)

    # Enumerate all (a, p, b) triples with a in (37, a_max], p > z3, b prime, a <= b, 2p <= ab, b coprime to 210!
    a_max3 = isqrt_nat(U3_all // (z3 + 1))
    for a in primes:
        if a <= y3:
            continue
        if a > a_max3:
            break
        p_cap = U3_all // (a * a)
        if p_cap <= z3:
            break
        for p in primes:
            if p <= z3:
                continue
            if p > p_cap:
                break
            pa = p * a
            b_lo = max(ceil_div(L3_all, pa), a, ceil_div(2 * p, a))
            b_hi = U3_all // pa
            if b_lo > b_hi:
                continue
            # All primes b in [b_lo, b_hi] (b >= a > 37 is automatically coprime to 210!)
            # Binary search in primes list
            lo_i, hi_i = 0, len(primes)
            while lo_i < hi_i:
                mid = (lo_i + hi_i) // 2
                if primes[mid] < b_lo:
                    lo_i = mid + 1
                else:
                    hi_i = mid
            idx_b = lo_i
            while idx_b < len(primes) and primes[idx_b] <= b_hi:
                b = primes[idx_b]
                idx_b += 1
                x = pa * b
                w = x // W3
                # x in [t*W3, (t+2)*W3) iff t in {w - 1, w}
                for t_cand in (w - 1, w):
                    if t_cand not in fresh3_set:
                        continue
                    U_t = (t_cand + 2) * W3 - 1
                    # Check y=37 admissibility: p * max(2*p, 38^2) <= U_t and p <= U_t // a^2 and a <= isqrt(U_t // 229)
                    g37 = 2 * p if 2 * p >= 38 * 38 else 38 * 38
                    if p * g37 <= U_t and p * a * a <= U_t and a * a * (z3 + 1) <= U_t:
                        spill_y37[t_cand] += 1
                    if a > ymax3:
                        g42 = 2 * p if 2 * p >= 43 * 43 else 43 * 43
                        if p * g42 <= U_t and p * a * a <= U_t and a * a * (z3 + 1) <= U_t:
                            spill_y42[t_cand] += 1

    total_spill_37 = sum(spill_y37.values())
    total_spill_42 = sum(spill_y42.values())
    stage3_drop_pct = round(100.0 * (total_spill_37 - total_spill_42) / total_spill_37, 2)

    # Full 4-moment & monotonicity profile on 25 Stage 3 starts (highest-spill + evenly spaced)
    top_spill_s3 = sorted(fresh3, key=lambda t: (-spill_y42[t], t))[:15]
    sample_s3 = sorted(set(top_spill_s3 + [fresh3[i] for i in range(0, len(fresh3), 5000)]))[:25]
    s3_profiles = []
    s3_recon_err = 0
    s3_mono_err = 0
    s3_neg_err = 0
    for t in sample_s3:
        b_res = eval_board_block(W3, t, 2, primes, pset, cop3)
        c_res = eval_cap2_block(W3, t, 2, z3, ymax3, primes, pset, cop3)
        s3_recon_err += b_res["recon_errs"] + c_res["recon_errs"]
        s3_neg_err += b_res["neg_phi_violations"] + c_res["neg_phi_violations"]
        if not (b_res["subset_monotone_ok"] and c_res["superset_monotone_ok"]):
            s3_mono_err += 1
        assert c_res["exact_spill"] == spill_y42[t]
        M_B, H_B, J_B, R_B = b_res["M_B"], b_res["H_B"], b_res["J_B"], b_res["R_B"]
        M_C, H_C, J_C, R_C = c_res["M_C"], c_res["H_C"], c_res["J_C"], c_res["R_C"]
        s3_profiles.append({
            "t": t,
            "blockPure": b_res["blockPure"],
            "spill_y37": spill_y37[t],
            "spill_y42": c_res["exact_spill"],
            "H_B_over_M_B": round(H_B / M_B, 4) if M_B else 0.0,
            "J_B_over_M_B": round(J_B / M_B, 4) if M_B else 0.0,
            "R_B_over_M_B": round(R_B / M_B, 4) if M_B else 0.0,
            "H_C_over_M_C": round(H_C / M_C, 4) if M_C else 0.0,
            "J_C_over_M_C": round(J_C / M_C, 4) if M_C else 0.0,
            "R_C_over_M_C": round(R_C / M_C, 4) if M_C else 0.0,
        })

    # 2. Deep Stage 4 profile (W = 2,310, 25 fresh starts spanning Stage 4, y=117 vs Y_*=144)
    p4 = stage_params(4, 2)
    W4, z4, y4, ymax4 = p4["W"], p4["z"], p4["y"], p4["y_max"]
    cop4 = [2, 3, 5, 7, 11]
    t4_lo = p4["prev_inh"] // p4["p_n"] + 1
    span4 = p4["scan_end"] - t4_lo
    sample_s4: List[int] = []
    for k in range(25):
        t_try = t4_lo + (k * span4) // 25
        while t_try <= p4["scan_end"] and not is_square_gap(W4, t_try, 2):
            t_try += 1
        if t_try <= p4["scan_end"] and t_try not in sample_s4:
            sample_s4.append(t_try)

    s4_spill_117 = 0
    s4_spill_144 = 0
    s4_recon_err = 0
    s4_mono_err = 0
    s4_neg_err = 0
    s4_min_4P_5C = 10 ** 9
    s4_ratios = []
    for t in sample_s4:
        b_res = eval_board_block(W4, t, 2, primes, pset, cop4)
        c117 = eval_cap2_block(W4, t, 2, z4, y4, primes, pset, cop4)
        c144 = eval_cap2_block(W4, t, 2, z4, ymax4, primes, pset, cop4)
        s4_spill_117 += c117["exact_spill"]
        s4_spill_144 += c144["exact_spill"]
        s4_recon_err += b_res["recon_errs"] + c117["recon_errs"] + c144["recon_errs"]
        s4_neg_err += b_res["neg_phi_violations"] + c144["neg_phi_violations"]
        if not (b_res["subset_monotone_ok"] and c144["superset_monotone_ok"]):
            s4_mono_err += 1
        margin_4P_5C = 4 * b_res["blockPure"] - 5 * c144["cap2_card"]
        if margin_4P_5C < s4_min_4P_5C:
            s4_min_4P_5C = margin_4P_5C
        M_B, H_B, J_B, R_B = b_res["M_B"], b_res["H_B"], b_res["J_B"], b_res["R_B"]
        M_C, H_C, J_C, R_C = c144["M_C"], c144["H_C"], c144["J_C"], c144["R_C"]
        s4_ratios.append({
            "t": t,
            "blockPure": b_res["blockPure"],
            "spill_y117": c117["exact_spill"],
            "spill_y144": c144["exact_spill"],
            "H_B_over_M_B": round(H_B / M_B, 4) if M_B else 0.0,
            "J_B_over_M_B": round(J_B / M_B, 4) if M_B else 0.0,
            "R_B_over_M_B": round(R_B / M_B, 4) if M_B else 0.0,
            "H_C_over_M_C": round(H_C / M_C, 4) if M_C else 0.0,
            "J_C_over_M_C": round(J_C / M_C, 4) if M_C else 0.0,
            "R_C_over_M_C": round(R_C / M_C, 4) if M_C else 0.0,
        })
    s4_drop_pct = round(100.0 * (s4_spill_117 - s4_spill_144) / s4_spill_117, 2)

    # 3. Stage 5 saved trough t = 18,306,703 (y=412 vs Y_*=519)
    p5 = stage_params(5, 2)
    W5, z5, y5, ymax5 = p5["W"], p5["z"], p5["y"], p5["y_max"]
    cop5 = [2, 3, 5, 7, 11, 13]
    t5 = 18306703
    b5 = eval_board_block(W5, t5, 2, primes, pset, cop5)
    c5_412 = eval_cap2_block(W5, t5, 2, z5, y5, primes, pset, cop5)
    c5_519 = eval_cap2_block(W5, t5, 2, z5, ymax5, primes, pset, cop5)
    s5_ok = (
        b5["recon_errs"] == 0
        and c5_412["recon_errs"] == 0
        and c5_519["recon_errs"] == 0
        and b5["subset_monotone_ok"]
        and c5_519["superset_monotone_ok"]
        and b5["blockPure"] == 2088
        and c5_412["exact_spill"] == 730
        and c5_519["exact_spill"] == 649
    )

    # 4. Stage 7 rank-5 regression (31,367,009 = 23*29*31*37*41)
    b7 = 31367009
    f7 = factorize_trial_primes(b7, primes)
    _, _, _, phi7_78 = fourth_root_m_R_phi(b7, isqrt_nat(6147), f7)
    f4_5 = shaffer_f4_rat(5)
    stage7_caught = (phi7_78 == 0 and f4_5 == 1)

    all_ok = (
        total_spill_37 == 245772
        and total_spill_42 == 219083
        and s3_recon_err == 0
        and s3_mono_err == 0
        and s3_neg_err == 0
        and s4_recon_err == 0
        and s4_mono_err == 0
        and s4_neg_err == 0
        and s4_spill_144 < s4_spill_117
        and s4_min_4P_5C >= 127
        and s5_ok
        and stage7_caught
    )
    eft_beats_off = (
        total_spill_42 < total_spill_37
        and s4_spill_144 < s4_spill_117
        and c5_519["exact_spill"] < c5_412["exact_spill"]
        and stage7_caught
    )

    res = {
        "worker": "W5_Kurama_MaxHead_FourthRoot_MomentRatios_And_MonotoneInventory_v391",
        "all_checks_ok": all_ok,
        "eft_on_beats_off": eft_beats_off,
        "native_operator_receipts": {
            "010_grid_coord_calls": 1,
            "013_wave_shear_calls": 1,
            "163_lifted_quotient_shear_calls": 1,
            "stage3_exhaustive_fresh_starts": len(fresh3),
            "stage3_moment_profiles": len(s3_profiles),
            "stage4_deep_blocks": len(s4_ratios),
        },
        "stage3_exhaustive_maxHead": {
            "W": W3, "z": z3, "y_scan": y3, "y_max": ymax3,
            "total_spill_y37": total_spill_37,
            "total_spill_y42": total_spill_42,
            "spill_saved_by_maxHead": total_spill_37 - total_spill_42,
            "spill_reduction_pct": stage3_drop_pct,
            "recon_errors": s3_recon_err,
            "monotone_subset_superset_errors": s3_mono_err,
            "neg_phi_violations": s3_neg_err,
            "avg_H_B_over_M_B": round(sum(r["H_B_over_M_B"] for r in s3_profiles) / len(s3_profiles), 4),
            "avg_H_C_over_M_C": round(sum(r["H_C_over_M_C"] for r in s3_profiles) / len(s3_profiles), 4),
            "avg_J_B_over_M_B": round(sum(r["J_B_over_M_B"] for r in s3_profiles) / len(s3_profiles), 4),
            "avg_J_C_over_M_C": round(sum(r["J_C_over_M_C"] for r in s3_profiles) / len(s3_profiles), 4),
        },
        "stage4_deep_25blocks": {
            "W": W4, "z": z4, "y_scan": y4, "y_max": ymax4,
            "blocks_checked": len(s4_ratios),
            "spill_sum_y117": s4_spill_117,
            "spill_sum_y144": s4_spill_144,
            "spill_reduction_pct": s4_drop_pct,
            "min_4P_minus_5C": s4_min_4P_5C,
            "recon_errors": s4_recon_err,
            "monotone_subset_superset_errors": s4_mono_err,
            "neg_phi_violations": s4_neg_err,
            "avg_H_B_over_M_B": round(sum(r["H_B_over_M_B"] for r in s4_ratios) / len(s4_ratios), 4),
            "avg_H_C_over_M_C": round(sum(r["H_C_over_M_C"] for r in s4_ratios) / len(s4_ratios), 4),
            "avg_J_B_over_M_B": round(sum(r["J_B_over_M_B"] for r in s4_ratios) / len(s4_ratios), 4),
            "avg_J_C_over_M_C": round(sum(r["J_C_over_M_C"] for r in s4_ratios) / len(s4_ratios), 4),
        },
        "stage5_saved_trough_18306703": {
            "blockPure": b5["blockPure"],
            "spill_y412": c5_412["exact_spill"],
            "spill_y519": c5_519["exact_spill"],
            "margin_y412": b5["blockPure"] - c5_412["exact_spill"],
            "margin_y519": b5["blockPure"] - c5_519["exact_spill"],
            "margin_gain_maxHead": c5_412["exact_spill"] - c5_519["exact_spill"],
            "H_B_over_M_B": round(b5["H_B"] / b5["M_B"], 4),
            "H_C_over_M_C": round(c5_519["H_C"] / c5_519["M_C"], 4),
            "subset_and_superset_monotone_ok": (b5["subset_monotone_ok"] and c5_519["superset_monotone_ok"]),
        },
        "stage7_regression_31367009": {
            "b": b7,
            "raw_shaffer_F4_of_5": str(f4_5),
            "fourth_root_Phi_78": phi7_78,
            "caught_by_fourth_root": stage7_caught,
        },
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "peak_rss_mb": peak_rss_mb(),
    }
    out_path = OUT_DIR / "w5_kurama_maxHead_fourthRoot_moment_ratios_and_stage34_v391.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(json.dumps({
        "stage3": res["stage3_exhaustive_maxHead"],
        "stage4": res["stage4_deep_25blocks"],
        "stage5": res["stage5_saved_trough_18306703"],
        "stage7": res["stage7_regression_31367009"],
    }, indent=2))
    print(f"[W5 PASS={res['all_checks_ok']}] elapsed={res['elapsed_s']}s rss={res['peak_rss_mb']}MB -> {out_path.name}")


if __name__ == "__main__":
    main()
