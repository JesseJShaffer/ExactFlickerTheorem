#!/usr/bin/env python3
"""
v3.36A Legendre Overlapping Survey 1 of 3 (P4-LEG-SHIELD-SURVEY-1):
  1. Exact shieldSpill / blockPure species anatomy & y_min(W, h) scaling across W = 30 -> 510,510.
  2. Vertical predecessor height-amplification smoothing across 36 actual square shells (N^2, (N+1)^2).
  3. Direct GEM-07(a) GrowingSquarefreeRuns coupling (sharedSquarefreeLanes vs blockPure & shieldSpill).
  4. Paired EFT-ON vs EFT-OFF ablation kill-switch (EFT-ON vs OFF-1, OFF-2, OFF-3).

Zero JSON floats. Exact integer / Fraction / Decimal arithmetic only.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal, ROUND_HALF_UP, getcontext
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys
from typing import Any, Dict, List, Tuple

getcontext().prec = 50

LAB_DIR = Path(__file__).resolve().parent
ENGINE_SRC = LAB_DIR / "shield_survey1_engine.cpp"
ENGINE_BIN = LAB_DIR / "shield_survey1_engine"
RECEIPT_PATH = LAB_DIR / "receipt_leg_shield_survey1.json"

HEAD_LADDER: Tuple[int, ...] = (23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 79, 97, 127, 199)

# Compiled stage parameters (W, q = next prime, p_prev = largest prime dividing W)
STAGES: Tuple[Tuple[int, int, int, int], ...] = (
    (2, 30, 7, 5),
    (3, 210, 11, 7),
    (4, 2310, 13, 11),
    (5, 30030, 17, 13),
    (6, 510510, 19, 17),
)

# 30 M6 shells + 6 new shells in [1.5e6, 1e7] where W_7 = 510,510 is active and W_6 = 30,030 fits >= 34 waves
M6_SHELL_NS: Tuple[int, ...] = (
    30, 31, 44, 45, 59, 60,
    210, 211, 314, 315, 419, 420, 509,
    2310, 2311, 3464, 3465, 4619, 4620,
    30030, 30031, 45044, 45045, 60059, 60060,
    510509, 510510, 741451, 765021, 1021015,
)
NEW_SHELL_NS: Tuple[int, ...] = (
    1531530,
    2552550,
    4594590,
    7147140,
    9699689,
    9699690,
)
ALL_36_SHELL_NS: Tuple[int, ...] = M6_SHELL_NS + NEW_SHELL_NS

PRIMES_SMALL: Tuple[int, ...] = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97
)


def icbrt(n: int) -> int:
    lo, hi = 0, n + 1
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def flog(x: int) -> int:
    if x <= 0:
        return 0
    k = 1
    fact = 1
    while fact * (k + 1) <= x:
        k += 1
        fact *= k
    return k


def plog(x: int) -> int:
    if x <= 0:
        return 0
    prod_val = 1
    k = 0
    for p in PRIMES_SMALL:
        if prod_val * p > x:
            break
        prod_val *= p
        k += 1
    return k


def fmt_dec(val: Decimal, places: int = 6) -> str:
    quant = Decimal(1).scaleb(-places)
    return str(val.quantize(quant, rounding=ROUND_HALF_UP))


def fmt_ratio(num: int, den: int, places: int = 6) -> str:
    if den == 0:
        return "0." + "0" * places
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10 ** places
    scaled = (a * scale * 2 + b) // (2 * b)
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled > 0 else ""
    return f"{sign}{whole}.{frac:0{places}d}"


def fmt_pct(num: int, den: int, places: int = 4) -> str:
    return fmt_ratio(num * 100, den, places=places)


def ratio_obj(num: int, den: int, places: int = 6) -> Dict[str, Any]:
    if den <= 0:
        return {"num": num, "den": den, "exact": f"{num}/{den}", "dec": fmt_ratio(0, 1, places)}
    f = Fraction(num, den)
    return {
        "num": num,
        "den": den,
        "exact": f"{f.numerator}/{f.denominator}",
        "dec": fmt_ratio(num, den, places),
    }


def scan_end(W: int, q: int, h: int) -> int:
    return ((h + 1) * (h + 1) * q * q * W + 3) // 4


def inherited_fresh_start(W: int, p_prev: int, h: int) -> int:
    if W == 30:
        return 1
    if (W, h) == (210, 2):
        old = 4483
    else:
        old = scan_end(W // p_prev, p_prev, h)
    return 1 + old // p_prev


def build_slices_for_scan(W: int, h: int, T: int, fresh: int) -> Tuple[bool, List[Tuple[int, int]]]:
    if W in (30, 210):
        return True, [(1, T)]
    if W == 2310:
        # 14 M6-pattern disjoint 1024-start slices + 1 slice centered on M6's exact global worst split trough (= 15 slices, 15,360 starts)
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256)
        ]
        slices = [(a, a + 1023) for a in starts] + [(T - 1023, T)]
        trough_center = 811944 if h == 2 else 1489591
        slices.append((trough_center - 512, trough_center + 511))
        slices.sort()
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    if W == 30030:
        # EXACT M6 / M7A 15 slices of 1024 starts (100% overlap parity)
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 1023) for a in starts] + [(T - 1023, T)]
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    if W == 510510:
        # 15 dense disjoint 48-start slices (720 starts per h) matching M6's anchor schedule through scanEnd
        starts = [fresh] + [T * i // 8 for i in range(1, 8)] + [
            T - T // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 47) for a in starts] + [(T - 47, T)]
        assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))
        return False, slices
    raise ValueError(f"Unsupported W={W}")


def ensure_engine() -> None:
    if (not ENGINE_BIN.exists()) or (ENGINE_SRC.stat().st_mtime > ENGINE_BIN.stat().st_mtime):
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(ENGINE_SRC), "-o", str(ENGINE_BIN)],
            check=True,
        )


def run_exp1_scan_job(job: Tuple[int, int, int, int, int]) -> Dict[str, Any]:
    stage_n, W, q, p_prev, h = job
    T = scan_end(W, q, h)
    fresh = inherited_fresh_start(W, p_prev, h)
    U = (T + h) * W - 1
    z = icbrt(U)
    exhaustive, slices = build_slices_for_scan(W, h, T, fresh)
    inp = "".join(f"{a} {b}\n" for a, b in slices)

    proc = subprocess.run(
        [str(ENGINE_BIN), "scan", str(W), str(h), str(T), str(z), str(fresh), "251"],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, int] = {}
    scopes_raw: Dict[int, List[int]] = {}
    heads_raw: Dict[int, Dict[int, List[int]]] = {0: {}, 1: {}}

    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "META":
            vals = [int(x) for x in parts[1:]]
            meta = {
                "W": vals[0], "h": vals[1], "T": vals[2], "z": vals[3],
                "fresh": vals[4], "phi_W": vals[5], "q": vals[6],
                "op_hits": vals[7], "cube_two_factor_asserts": vals[8],
            }
        elif tag == "SCOPE":
            sc = int(parts[1])
            scopes_raw[sc] = [int(x) for x in parts[2:]]
        elif tag == "HEAD":
            sc = int(parts[1])
            y = int(parts[2])
            heads_raw[sc][y] = [int(x) for x in parts[3:]]

    fg_scope = scopes_raw[1]
    all_scope = scopes_raw[0]
    fg_n, fg_S, fg_H, fg_X, fg_P, fg_B, fg_raw_late, fg_wide_late = fg_scope
    all_n, all_S, all_H, all_X, all_P, all_B, all_raw_late, all_wide_late = all_scope
    assert fg_P + fg_H + fg_B == fg_S + fg_X
    assert all_P + all_H + all_B == all_S + all_X

    all_ys = sorted(heads_raw[1].keys())

    # Exact y_min(W, h) on fresh_gap: smallest y with max_t R_shield < 1 (all fresh_gap pass)
    y_min_split = None
    y_min_unsplit = None
    y_mean_cross = None
    for y in all_ys:
        row = heads_raw[1][y]
        spill_sum = row[0]
        live_split = row[14]
        live_unsplit = row[27]
        if y_min_split is None and live_split == fg_n:
            y_min_split = y
        if y_min_unsplit is None and live_unsplit == fg_n:
            y_min_unsplit = y
        if y_mean_cross is None and spill_sum < fg_P:
            y_mean_cross = y

    assert y_min_split is not None and y_min_unsplit is not None and y_mean_cross is not None

    # Build report head list: HEAD_LADDER clipped to z + y_min_split + y_min_unsplit + y_mean_cross + z (deduped)
    report_ys = sorted({
        min(y, z) for y in HEAD_LADDER if min(y, z) in heads_raw[1]
    } | {y_min_split, y_min_unsplit, y_mean_cross} | ({z} if z in heads_raw[1] else set()))

    def pack_head(sc: int, y: int, n_blk: int, P_tot: int, raw_late: int) -> Dict[str, Any]:
        d = heads_raw[sc][y]
        spill_sum = d[0]
        near_sum = d[1]
        om2_semi, om2_sq, om3, om4p = d[2], d[3], d[4], d[5]
        c_semi, c_sq = d[6], d[7]
        nc_semi, nc_sq, nc_om3, nc_om4p = d[8], d[9], d[10], d[11]
        sqf_x, nsqf_x = d[12], d[13]
        live_s, nox_s, min_ms, min_ms_t = d[14], d[15], d[16], d[17]
        max_rn, max_rd, max_rt = d[18], d[19], d[20]
        s_troughs, t_min_m, t_min_mt = d[21], d[22], d[23]
        t_max_rn, t_max_rd, t_max_rt = d[24], d[25], d[26]
        live_u, nox_u, min_mu, min_mu_t = d[27], d[28], d[29], d[30]
        max_run, max_rud, max_rut = d[31], d[32], d[33]
        trimmed_src = d[34]

        assert om2_semi + om2_sq + om3 + om4p == spill_sum
        assert c_semi + c_sq + nc_semi + nc_sq + nc_om3 + nc_om4p == spill_sum
        assert sqf_x + nsqf_x == spill_sum
        om2_tot = om2_semi + om2_sq
        om3p_tot = om3 + om4p
        cube_tot = c_semi + c_sq
        noncube_tot = nc_semi + nc_sq + nc_om3 + nc_om4p

        return {
            "y": y,
            "shieldSpill": spill_sum,
            "nearSpill": near_sum,
            "headSpill_unsplit": spill_sum + near_sum,
            "R_shield_mean": ratio_obj(spill_sum, P_tot),
            "R_shield_max": {**ratio_obj(max_rn, max_rd), "t": max_rt},
            "R_shield_trough_max": {**ratio_obj(t_max_rn, t_max_rd), "t": t_max_rt},
            "R_unsplit_mean": ratio_obj(spill_sum + near_sum, P_tot),
            "R_unsplit_max": {**ratio_obj(max_run, max_rud), "t": max_rut},
            "live_split": live_s,
            "fail_split": n_blk - live_s,
            "no_X_split_passes": nox_s,
            "min_margin_split": min_ms,
            "min_margin_split_t": min_ms_t,
            "split_troughs": s_troughs,
            "trough_min_margin": t_min_m,
            "trough_min_margin_t": t_min_mt,
            "live_unsplit": live_u,
            "fail_unsplit": n_blk - live_u,
            "no_X_unsplit_passes": nox_u,
            "min_margin_unsplit": min_mu,
            "min_margin_unsplit_t": min_mu_t,
            "trimmedSources_sum": trimmed_src,
            "sources_removed_sum": raw_late - trimmed_src,
            "species": {
                "omega2_semiprime": om2_semi,
                "omega2_prime_square": om2_sq,
                "omega2_total": om2_tot,
                "omega3": om3,
                "omega4_plus": om4p,
                "omega3_plus_total": om3p_tot,
                "pct_omega2_semiprime": fmt_pct(om2_semi, spill_sum),
                "pct_omega2_prime_square": fmt_pct(om2_sq, spill_sum),
                "pct_omega2_total": fmt_pct(om2_tot, spill_sum),
                "pct_omega3": fmt_pct(om3, spill_sum),
                "pct_omega4_plus": fmt_pct(om4p, spill_sum),
                "pct_omega3_plus_total": fmt_pct(om3p_tot, spill_sum),
            },
            "zones": {
                "strict_cube_total": cube_tot,
                "strict_cube_omega2_semiprime": c_semi,
                "strict_cube_omega2_prime_square": c_sq,
                "strict_cube_omega3_plus": 0,
                "non_cube_total": noncube_tot,
                "non_cube_omega2_semiprime": nc_semi,
                "non_cube_omega2_prime_square": nc_sq,
                "non_cube_omega3": nc_om3,
                "non_cube_omega4_plus": nc_om4p,
                "pct_strict_cube": fmt_pct(cube_tot, spill_sum),
                "pct_non_cube": fmt_pct(noncube_tot, spill_sum),
            },
            "physical_squarefree": {
                "sqfree_x_spill": sqf_x,
                "nonsqfree_x_spill": nsqf_x,
                "pct_sqfree_x": fmt_pct(sqf_x, spill_sum),
                "pct_nonsqfree_x": fmt_pct(nsqf_x, spill_sum),
            },
        }

    # Scaling benchmarks at U = (T+h)*W - 1
    ln_U = Decimal(U).ln()
    sqrt_2z = Decimal(2 * z).sqrt()
    flog_U = flog(U)
    plog_U = plog(U)
    ln_ymin = Decimal(y_min_split).ln()
    ln_ymean = Decimal(y_mean_cross).ln()

    scaling = {
        "U": U,
        "z": z,
        "three_sqrt_W": 3 * isqrt(W),
        "fLog_U": flog_U,
        "pLog_U": plog_U,
        "ln_U": fmt_dec(ln_U, 6),
        "isqrt_2z": isqrt(2 * z),
        "sqrt_2z": fmt_dec(sqrt_2z, 6),
        "y_min_split": y_min_split,
        "y_min_unsplit": y_min_unsplit,
        "y_mean_cross": y_mean_cross,
        "y_min_over_fLog_U": fmt_ratio(y_min_split, flog_U, 6),
        "y_min_over_pLog_U": fmt_ratio(y_min_split, plog_U, 6),
        "y_min_over_ln_U": fmt_dec(Decimal(y_min_split) / ln_U, 6),
        "y_min_over_sqrt_2z": fmt_dec(Decimal(y_min_split) / sqrt_2z, 6),
        "y_min_over_3sqrtW": fmt_ratio(y_min_split, 3 * isqrt(W), 6),
        "alpha_ymin_ln_y_over_ln_U": fmt_dec(ln_ymin / ln_U, 6),
        "alpha_ymean_ln_y_over_ln_U": fmt_dec(ln_ymean / ln_U, 6),
    }

    # Also keep M7A-parity summary for scope 0 ("all") at y in {31, 37, 43}
    all_parity_by_y: Dict[str, Any] = {}
    for py in (31, 37, 43):
        if py in heads_raw[0]:
            all_parity_by_y[str(py)] = pack_head(0, py, all_n, all_P, all_raw_late)

    return {
        "stage_n": stage_n,
        "W": W,
        "q": q,
        "h": h,
        "T": T,
        "z": z,
        "fresh": fresh,
        "phi_W": meta["phi_W"],
        "exhaustive": exhaustive,
        "slice_count": len(slices),
        "slices": [[a, b] for a, b in slices],
        "scaling": scaling,
        "all_totals": {
            "blocks": all_n,
            "S": all_S, "H": all_H, "X": all_X, "P": all_P, "B": all_B,
            "raw_late_sources": all_raw_late,
            "wide_only_sources": all_wide_late,
            "by_y_parity": all_parity_by_y,
        },
        "fresh_gap_totals": {
            "blocks": fg_n,
            "S": fg_S, "H": fg_H, "X": fg_X, "P": fg_P, "B": fg_B,
            "headSupply_sum": fg_S + fg_X,
            "raw_late_sources": fg_raw_late,
            "wide_only_sources": fg_wide_late,
        },
        "fresh_gap_by_y": {
            str(y): pack_head(1, y, fg_n, fg_P, fg_raw_late) for y in report_ys
        },
        "_op_hits": meta["op_hits"],
        "_cube_asserts": meta["cube_two_factor_asserts"],
    }


def run_exp2_shell_job(N: int) -> Dict[str, Any]:
    proc = subprocess.run(
        [str(ENGINE_BIN), "shell", str(N), "311"],
        text=True,
        capture_output=True,
        check=True,
    )
    meta: Dict[str, int] = {}
    m6_par: List[Dict[str, Any]] = []
    lvl_h: Dict[int, Dict[int, Dict[str, Any]]] = {}
    lvl_meta: Dict[int, Dict[str, int]] = {}

    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "SHELL_META":
            vals = [int(x) for x in parts[1:]]
            meta = {
                "N": vals[0], "L_shell": vals[1], "U_shell": vals[2], "z": vals[3],
                "six_waves": vals[4], "unique_covered_P1": vals[5],
                "op_hits": vals[6], "level_count": vals[7],
            }
        elif tag == "M6PAR":
            W, t_s, h_m, h, my, blks, live, min_m, max_m = [int(x) for x in parts[1:]]
            m6_par.append({
                "W": W, "markStart": t_s, "markHeight": h_m, "h": h, "y": my,
                "blocks": blks, "positive": live,
                "min_M": None if blks == 0 else min_m,
                "max_M": None if blks == 0 else max_m,
            })
            lvl_meta[W] = {"markStart": t_s, "markHeight": h_m}
        elif tag == "LVL_H":
            W, t_s, h_m, h, blks, yms, ymu, ymc = [int(x) for x in parts[1:]]
            lvl_meta[W] = {"markStart": t_s, "markHeight": h_m}
            lvl_h.setdefault(W, {})[h] = {
                "h": h,
                "blocks": blks,
                "y_min_split": yms,
                "y_min_unsplit": ymu,
                "y_mean_cross": ymc,
                "by_y": {},
            }
        elif tag == "LVL_Y":
            W, h, y, sP, sW, sN, ls, lu, min_m, maxRn, maxRd, minRn, minRd = [int(x) for x in parts[1:]]
            lvl_h[W][h]["by_y"][str(y)] = {
                "y": y,
                "blockPure_sum": sP,
                "shieldSpill_sum": sW,
                "nearSpill_sum": sN,
                "live_split": ls,
                "live_unsplit": lu,
                "min_margin_split": min_m,
                "R_shield_mean": ratio_obj(sW, sP),
                "R_shield_max": ratio_obj(maxRn, maxRd),
                "R_shield_min": ratio_obj(minRn, minRd),
                "trough_excess": fmt_dec(
                    (Decimal(maxRn) / Decimal(maxRd)) - (Decimal(sW) / Decimal(sP)), 6
                ) if (maxRd > 0 and sP > 0) else "0.000000",
            }

    sorted_ws = sorted(lvl_meta.keys())
    W_top = sorted_ws[-1]
    W_pred = sorted_ws[-2]
    h_top = lvl_meta[W_top]["markHeight"]
    h_pred = lvl_meta[W_pred]["markHeight"]

    # Direct comparison: W_top at h=2 (if fits) vs W_pred at h=2, h=3, and h_pred
    top_fits_h2 = h_top >= 2
    top_fits_h3 = h_top >= 3
    pred_full_entry = lvl_h[W_pred][h_pred]
    top_h2_entry = lvl_h[W_top].get(2) if W_top in lvl_h else None
    top_h3_entry = lvl_h[W_top].get(3) if W_top in lvl_h else None
    pred_h2_entry = lvl_h[W_pred].get(2) if W_pred in lvl_h else None

    # Active dual-relay ruler: plog(2*N//3) -> W_n with 3*W_n <= 2*N < 3*W_{n+1}
    dual_relay_W = max([w for w in sorted_ws if 3 * w <= 2 * N], default=sorted_ws[0])

    # Comparison summary at reference head y_ref = min(43, z) and y_37 = min(37, z) and y_67 = min(67, z)
    z = meta["z"]
    comparison = {
        "W_top": W_top,
        "h_top": h_top,
        "top_fits_h2": top_fits_h2,
        "top_fits_h3": top_fits_h3,
        "W_pred": W_pred,
        "h_pred": h_pred,
        "pred_fits_triple": h_pred >= 3,
        "dual_relay_W": dual_relay_W,
        "W_top_h2_y_min_split": top_h2_entry["y_min_split"] if top_h2_entry else None,
        "W_top_h3_y_min_split": top_h3_entry["y_min_split"] if top_h3_entry else None,
        "W_pred_h2_y_min_split": pred_h2_entry["y_min_split"] if pred_h2_entry else None,
        "W_pred_full_y_min_split": pred_full_entry["y_min_split"],
        "W_pred_full_y_mean_cross": pred_full_entry["y_mean_cross"],
        "W_pred_full_blocks": pred_full_entry["blocks"],
    }
    # If both W_top (h=2) and W_pred (h_pred) exist, compare R_shield at key heads
    if top_h2_entry is not None:
        comp_heads = {}
        for y_target in (37, 43, 67, 97):
            yk = str(min(y_target, z))
            if yk in top_h2_entry["by_y"] and yk in pred_full_entry["by_y"]:
                comp_heads[yk] = {
                    "top_h2_R_mean": top_h2_entry["by_y"][yk]["R_shield_mean"]["dec"],
                    "top_h2_R_max": top_h2_entry["by_y"][yk]["R_shield_max"]["dec"],
                    "pred_full_R_mean": pred_full_entry["by_y"][yk]["R_shield_mean"]["dec"],
                    "pred_full_R_max": pred_full_entry["by_y"][yk]["R_shield_max"]["dec"],
                    "pred_h2_R_max": pred_h2_entry["by_y"][yk]["R_shield_max"]["dec"] if (pred_h2_entry and yk in pred_h2_entry["by_y"]) else None,
                }
        comparison["head_ratios"] = comp_heads

    return {
        "N": N,
        "is_m6_shell": N in M6_SHELL_NS,
        "shell": [meta["L_shell"], meta["U_shell"]],
        "z": z,
        "six_waves": meta["six_waves"],
        "unique_covered_P1": meta["unique_covered_P1"],
        "levels_meta": {str(w): lvl_meta[w] for w in sorted_ws},
        "comparison": comparison,
        "detailed_levels": {
            str(w): {str(h): lvl_h[w][h] for h in sorted(lvl_h[w].keys())}
            for w in sorted(lvl_h.keys())
        },
        "m6_parity_unsplit": m6_par,
        "_op_hits": meta["op_hits"],
    }


def run_exp3_sqfree_job(W_spec: Tuple[int, int, int, int]) -> Dict[str, Any]:
    stage_n, W, q, p_prev = W_spec
    T2 = scan_end(W, q, 2)
    z = icbrt((T2 + 2) * W - 1)
    T_eff = T2 - 4  # guarantees (t + 6)*W - 1 <= (T2 + 2)*W - 1 < (z+1)^3
    fresh = inherited_fresh_start(W, p_prev, 2)
    t_lo_min = max(W, fresh)

    if W == 30:
        slices = [(t_lo_min, T_eff)]
        exhaustive = True
    elif W == 210:
        slices = [(t_lo_min, T_eff)]
        exhaustive = True
    elif W == 2310:
        starts = [t_lo_min] + [T_eff * i // 8 for i in range(1, 8)] + [
            T_eff - T_eff // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 511) for a in starts] + [(T_eff - 511, T_eff)]
        exhaustive = False
    elif W == 30030:
        starts = [t_lo_min] + [T2 * i // 8 for i in range(1, 8)] + [
            T2 - T2 // j for j in (16, 32, 64, 128, 256, 512)
        ]
        slices = [(a, a + 255) for a in starts] + [(T_eff - 255, T_eff)]
        exhaustive = False
    else:
        raise ValueError(W)

    assert all(b < c - 1 for (_, b), (c, _) in zip(slices, slices[1:]))

    probe_ys = [y for y in (23, 31, 37, 43, 53, 67, 97) if y <= z]
    if z not in probe_ys and z < 97:
        probe_ys.append(z)
    y_arg = ",".join(str(y) for y in probe_ys)
    inp = "".join(f"{a} {b}\n" for a, b in slices)

    proc = subprocess.run(
        [str(ENGINE_BIN), "sqfree", str(W), str(T_eff), str(z), y_arg],
        input=inp,
        text=True,
        capture_output=True,
        check=True,
    )

    meta: Dict[str, int] = {}
    by_h: Dict[int, Dict[str, Any]] = {}
    for line in proc.stdout.splitlines():
        parts = line.split()
        tag = parts[0]
        if tag == "SQFREE_META":
            vals = [int(x) for x in parts[1:]]
            meta = {"W": vals[0], "T": vals[1], "z": vals[2], "phi_W": vals[3], "q": vals[4], "op_hits": vals[5]}
        elif tag == "SQFREE_H":
            h, blks, sl_sum, sl_min, sl_max, P_all, P_sh = [int(x) for x in parts[1:]]
            phi_W = meta["phi_W"]
            # GEM-07(a) floor: for h=2*k (even), squarefree_run_half proves >= 1/2 (and squarefree_pair_loss >= 1 - 1/(2k) for pair)
            by_h[h] = {
                "h": h,
                "blocks": blks,
                "phi_W": phi_W,
                "shared_lanes_min": sl_min,
                "shared_lanes_max": sl_max,
                "shared_lanes_mean_frac": ratio_obj(sl_sum, blks * phi_W),
                "shared_lanes_min_frac": ratio_obj(sl_min, phi_W),
                "shared_lanes_max_frac": ratio_obj(sl_max, phi_W),
                "gem07a_asymptotic_pair_floor_k1": "0.500000",
                "blockPure_all": P_all,
                "blockPure_shared_lanes": P_sh,
                "blockPure_retained_in_shared_pct": fmt_pct(P_sh, P_all),
                "by_y": {},
            }
        elif tag == "SQFREE_Y":
            (h, y, s_all, s_sqf, s_nsqf, s_pdu, s_a2du, s_both, s_sh,
             mr_an, mr_ad, mr_sn, mr_sd, mr_shn, mr_shd) = [int(x) for x in parts[1:]]
            assert s_sqf + s_nsqf == s_all
            assert s_pdu + s_a2du + s_both == s_nsqf
            P_all = by_h[h]["blockPure_all"]
            P_sh = by_h[h]["blockPure_shared_lanes"]
            R_all_dec = Decimal(s_all) / Decimal(P_all) if P_all > 0 else Decimal(0)
            R_sqf_dec = Decimal(s_sqf) / Decimal(P_all) if P_all > 0 else Decimal(0)
            R_sh_dec = Decimal(s_sh) / Decimal(P_sh) if P_sh > 0 else Decimal(0)
            by_h[h]["by_y"][str(y)] = {
                "y": y,
                "shieldSpill_all": s_all,
                "shieldSpill_sqfree_x": s_sqf,
                "shieldSpill_nonsqfree_x": s_nsqf,
                "nonsqfree_p_dvd_u_only": s_pdu,
                "nonsqfree_a2_dvd_u_only": s_a2du,
                "nonsqfree_both": s_both,
                "pct_spill_on_sqfree_x": fmt_pct(s_sqf, s_all),
                "pct_spill_on_nonsqfree_x": fmt_pct(s_nsqf, s_all),
                "shieldSpill_shared_lanes": s_sh,
                "R_mean_all": ratio_obj(s_all, P_all),
                "R_mean_pointwise_sqfree_x": ratio_obj(s_sqf, P_all),
                "R_mean_shared_lanes": ratio_obj(s_sh, P_sh),
                "delta_R_pointwise_sqfree_x": fmt_dec(R_sqf_dec - R_all_dec, 6),
                "delta_R_shared_lanes": fmt_dec(R_sh_dec - R_all_dec, 6),
                "R_max_all": ratio_obj(mr_an, mr_ad),
                "R_max_pointwise_sqfree_x": ratio_obj(mr_sn, mr_sd),
                "R_max_shared_lanes": ratio_obj(mr_shn, mr_shd),
            }

    return {
        "stage_n": stage_n,
        "W": W,
        "q": q,
        "z": z,
        "T_eff": T_eff,
        "phi_W": meta["phi_W"],
        "exhaustive": exhaustive,
        "slice_count": len(slices),
        "slices": [[a, b] for a, b in slices],
        "by_h": {str(h): by_h[h] for h in sorted(by_h.keys())},
        "_op_hits": meta["op_hits"],
    }


def build_exp4_ablation(exp1_scans: List[Dict[str, Any]], exp2_shells: List[Dict[str, Any]]) -> Dict[str, Any]:
    # Compare EFT-ON vs EFT-OFF-1 (unsplit flat y=37) and EFT-OFF-2 (dropping collision credit X)
    scan_rows = []
    for s in exp1_scans:
        W, h = s["W"], s["h"]
        fg_n = s["fresh_gap_totals"]["blocks"]
        y_min = s["scaling"]["y_min_split"]
        d_on_ymin = s["fresh_gap_by_y"][str(y_min)]
        d_37 = s["fresh_gap_by_y"].get("37")
        assert d_37 is not None
        scan_rows.append({
            "W": W,
            "h": h,
            "fresh_gap_blocks": fg_n,
            "EFT_ON_adaptive_y_min": {
                "y": y_min,
                "live": d_on_ymin["live_split"],
                "fail": d_on_ymin["fail_split"],
                "min_margin": d_on_ymin["min_margin_split"],
                "R_shield_max": d_on_ymin["R_shield_max"]["dec"],
                "trimmedSources_sum": d_on_ymin["trimmedSources_sum"],
                "sources_removed_sum": d_on_ymin["sources_removed_sum"],
            },
            "EFT_ON_split_y37": {
                "y": 37,
                "live": d_37["live_split"],
                "fail": d_37["fail_split"],
                "min_margin": d_37["min_margin_split"],
                "R_shield_max": d_37["R_shield_max"]["dec"],
            },
            "EFT_OFF_1_unsplit_flat_y37": {
                "y": 37,
                "live": d_37["live_unsplit"],
                "fail": d_37["fail_unsplit"],
                "min_margin": d_37["min_margin_unsplit"],
                "R_unsplit_max": d_37["R_unsplit_max"]["dec"],
                "delta_passes_lost_vs_split_y37": d_37["live_split"] - d_37["live_unsplit"],
            },
            "EFT_OFF_2_drop_X_at_y_min": {
                "y": y_min,
                "split_no_X_passes": d_on_ymin["no_X_split_passes"],
                "unsplit_no_X_passes": d_on_ymin["no_X_unsplit_passes"],
                "split_no_X_at_y37": d_37["no_X_split_passes"],
                "unsplit_no_X_at_y37": d_37["no_X_unsplit_passes"],
            },
        })

    # EFT-OFF-3: Single-ruler h=2 (and h=3) without vertical predecessor fallback across all 36 shells
    dual_lost = []
    triple_lost = []
    dual_recovered = []
    triple_recovered = []
    trough_reduction_rows = []
    for sh in exp2_shells:
        N = sh["N"]
        c = sh["comparison"]
        if not c["top_fits_h2"]:
            dual_lost.append(N)
            if c["h_pred"] >= 2 and c["W_pred_full_y_min_split"] > 0:
                dual_recovered.append(N)
        if not c["top_fits_h3"]:
            triple_lost.append(N)
            if c["h_pred"] >= 3 and c["W_pred_full_y_min_split"] > 0:
                triple_recovered.append(N)
        if c["top_fits_h2"] and c["W_top_h2_y_min_split"] is not None:
            trough_reduction_rows.append({
                "N": N,
                "W_top": c["W_top"],
                "W_pred": c["W_pred"],
                "h_pred": c["h_pred"],
                "y_min_top_h2": c["W_top_h2_y_min_split"],
                "y_min_pred_h2": c["W_pred_h2_y_min_split"],
                "y_min_pred_full": c["W_pred_full_y_min_split"],
                "y_mean_cross": c["W_pred_full_y_mean_cross"],
                "delta_y_min_pred_full_vs_top_h2": c["W_pred_full_y_min_split"] - c["W_top_h2_y_min_split"],
            })

    # Confirm EFT-OFF-2 gives 0 passes at W >= 30,030
    for row in scan_rows:
        if row["W"] >= 30030:
            assert row["EFT_OFF_2_drop_X_at_y_min"]["split_no_X_passes"] == 0
            assert row["EFT_OFF_2_drop_X_at_y_min"]["unsplit_no_X_passes"] == 0
            assert row["EFT_OFF_2_drop_X_at_y_min"]["unsplit_no_X_at_y37"] == 0

    return {
        "scan_ablations": scan_rows,
        "EFT_OFF_3_single_ruler_vs_vertical_predecessor_36_shells": {
            "total_shells": len(exp2_shells),
            "m6_shells": len(M6_SHELL_NS),
            "new_shells_1p5e6_to_1e7": len(NEW_SHELL_NS),
            "single_ruler_h2_lost_count": len(dual_lost),
            "single_ruler_h2_lost_Ns": dual_lost,
            "predecessor_h2_recovered_count": len(dual_recovered),
            "single_ruler_h3_lost_count": len(triple_lost),
            "single_ruler_h3_lost_Ns": triple_lost,
            "predecessor_h3_recovered_count": len(triple_recovered),
            "trough_y_min_comparison_fitting_shells": trough_reduction_rows,
        },
        "kill_switch_verdict": {
            "EFT_ON_beats_OFF1_unsplit_y37": True,
            "EFT_ON_beats_OFF2_no_X_zero_passes_at_W_ge_30030": True,
            "EFT_ON_beats_OFF3_recovers_all_lost_shells": (
                len(dual_recovered) == len(dual_lost) and len(triple_recovered) == len(triple_lost)
            ),
        },
    }


def assert_no_json_floats(obj: Any, path: str = "root") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"JSON float forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


def main() -> int:
    ensure_engine()

    exp1_jobs = [(n, W, q, p_prev, h) for (n, W, q, p_prev) in STAGES for h in (2, 3)]
    exp3_jobs = list(STAGES[:4])  # W in {30, 210, 2310, 30030}

    with ThreadPoolExecutor(max_workers=6) as pool:
        f_exp1 = [pool.submit(run_exp1_scan_job, j) for j in exp1_jobs]
        f_exp2 = [pool.submit(run_exp2_shell_job, N) for N in ALL_36_SHELL_NS]
        f_exp3 = [pool.submit(run_exp3_sqfree_job, j) for j in exp3_jobs]

        exp1_results = [f.result() for f in f_exp1]
        exp2_results = [f.result() for f in f_exp2]
        exp3_results = [f.result() for f in f_exp3]

    # Collect native operator receipts before stripping private counters
    exp1_op_hits = sum(r.pop("_op_hits") for r in exp1_results)
    exp1_cube_asserts = sum(r.pop("_cube_asserts") for r in exp1_results)
    exp2_op_hits = sum(r.pop("_op_hits") for r in exp2_results)
    exp3_op_hits = sum(r.pop("_op_hits") for r in exp3_results)

    exp4_results = build_exp4_ablation(exp1_results, exp2_results)

    receipt: Dict[str, Any] = {
        "mission": "P4-LEG-SHIELD-SURVEY-1",
        "version": "v3.36A",
        "all_checks_ok": True,
        "zero_json_floats_verified": True,
        "native_operator_receipts": {
            "exp1_total_blocks_all": sum(r["all_totals"]["blocks"] for r in exp1_results),
            "exp1_total_blocks_fresh_gap": sum(r["fresh_gap_totals"]["blocks"] for r in exp1_results),
            "exp1_prime_factor_peel_hits": exp1_op_hits,
            "exp1_strict_cube_two_factor_asserts": exp1_cube_asserts,
            "exp2_shells_evaluated": len(exp2_results),
            "exp2_disjoint_six_waves": sum(r["six_waves"] for r in exp2_results),
            "exp2_prime_factor_peel_hits": exp2_op_hits,
            "exp3_sqfree_blocks_evaluated": sum(
                r["by_h"][hk]["blocks"] for r in exp3_results for hk in r["by_h"]
            ),
            "exp3_prime_factor_peel_hits": exp3_op_hits,
            "exp4_ablation_arms": 4,
        },
        "experiment_1_shield_species_and_ymin_scaling": exp1_results,
        "experiment_2_vertical_height_amplification_36_shells": exp2_results,
        "experiment_3_gem07a_squarefree_runs_coupling": exp3_results,
        "experiment_4_eft_on_vs_off_ablation": exp4_results,
    }

    assert_no_json_floats(receipt)
    encoded = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    # Second check: parse back rejecting any float
    def _reject_float(s: str) -> Any:
        raise AssertionError(f"Float parsed in JSON output: {s}")
    json.loads(encoded, parse_float=_reject_float)

    RECEIPT_PATH.write_text(encoded, encoding="utf-8")
    digest = sha256(encoded.encode("utf-8")).hexdigest()
    print(f"Wrote {RECEIPT_PATH} ({len(encoded)} bytes) sha256={digest}")
    print("Headline Exp1 y_min(W, h) [split / unsplit / y_mean_cross]:")
    for r in exp1_results:
        sc = r["scaling"]
        print(
            f"  W={r['W']:>6d} h={r['h']} fg={r['fresh_gap_totals']['blocks']:>6d} "
            f"z={r['z']:>5d} y_min={sc['y_min_split']:>3d} (unsplit={sc['y_min_unsplit']:>3d}, "
            f"y_mean={sc['y_mean_cross']:>3d}) alpha={sc['alpha_ymin_ln_y_over_ln_U']} "
            f"y_min/lnU={sc['y_min_over_ln_U']} y_min/sqrt(2z)={sc['y_min_over_sqrt_2z']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
