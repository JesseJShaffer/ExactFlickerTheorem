#!/usr/bin/env python3
"""
12_first_incidence_symbolic_gap_law_probe.py
============================================
Joins first_incidence_norm_lab/first_incidence_map.csv with
rsc_two_pattern_lab/rsc_two_pattern_full_audit.csv to test direct symbolic
laws on the prime gap g:
  1) W_1S(p1, g) = ln(p1) - ln(ln(p1)) + (1/2)*ln(S_tilde(g)) vs W_2S
  2) Exact-finite log-free rational dyadic law:
       g ~ (123/256) * (b2(p1) - b2(bitlen(p1)) + (1/2)*b2(S_tilde(g)) - 19/8)^2
  3) Exact two-sided rational envelope checks (zero float in envelope test)
  4) Tests whether interior shielding (K/K_exp, d_K_all, d_P2, d_SQ, clash)
     explains the small-g transient (+1.00 -> +2.03) and maximal-gap shift.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent
RAT_LN2_SQ = Fraction(123, 256)   # 0.48046875 vs (ln 2)^2 = 0.48045301
RAT_C_DY = Fraction(19, 8)        # 2.375 bits


def odd_prime_factors(n: int) -> List[int]:
    fs: List[int] = []
    while (n & 1) == 0:
        n >>= 1
    d = 3
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        fs.append(n)
    return fs


def exact_S_tilde(g: int) -> Fraction:
    f = Fraction(1, 1)
    for p in odd_prime_factors(g):
        f *= Fraction(p - 1, p - 2)
    return f


def exact_b2_int(n: int) -> Fraction:
    k = n.bit_length() - 1
    lo = 1 << k
    return Fraction(k, 1) + Fraction(n - lo, lo)


def exact_b2_frac(q: Fraction) -> Fraction:
    return exact_b2_int(q.numerator) - exact_b2_int(q.denominator)


def exact_B1_dyadic(p1: int, S: Fraction) -> Fraction:
    """Pure rational B1 = b2(p1) - b2(bit_length(p1)) + (1/2)*b2(S)."""
    return exact_b2_int(p1) - exact_b2_int(p1.bit_length()) + Fraction(1, 2) * exact_b2_frac(S)


def ols_fit(X: np.ndarray, y: np.ndarray) -> Tuple[np.ndarray, float]:
    coef, *_ = np.linalg.lstsq(X, y, rcond=None)
    res = y - X @ coef
    return coef, float(np.sqrt(np.mean(res ** 2)))


def pearson_r(a: np.ndarray, b: np.ndarray) -> float:
    if a.size < 3 or np.std(a) == 0.0 or np.std(b) == 0.0:
        return 0.0
    return float(np.corrcoef(a, b)[0, 1])


def main() -> None:
    parser = argparse.ArgumentParser(description="Symbolic prime-gap law probe (Suite Script 12)")
    parser.add_argument(
        "--map-csv",
        type=Path,
        default=HERE / "first_incidence_norm_lab" / "first_incidence_map.csv",
    )
    parser.add_argument(
        "--rsc-csv",
        type=Path,
        default=HERE / "rsc_two_pattern_lab" / "rsc_two_pattern_full_audit.csv",
    )
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=HERE / "symbolic_gap_law_lab",
    )
    parser.add_argument("--min-g", type=int, default=12)
    args = parser.parse_args()

    t0 = time.perf_counter()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    rsc_by_g: Dict[int, Dict[str, str]] = {}
    if args.rsc_csv.is_file():
        with args.rsc_csv.open("r", encoding="utf-8") as fh:
            for rec in csv.DictReader(fh):
                rsc_by_g[int(rec["g"])] = rec

    rows: List[Dict[str, object]] = []
    with args.map_csv.open("r", encoding="utf-8") as fh:
        for rec in csv.DictReader(fh):
            g = int(rec["g"])
            if g < args.min_g:
                continue
            contig = int(rec["in_contiguous_frontier"])
            ismax = int(rec["ismax"])
            p1 = int(rec["p1_str"])
            S = exact_S_tilde(g)
            B1 = exact_B1_dyadic(p1, S)

            # Pure-rational exact dyadic gap prediction and two-sided envelope checks
            B1_shift = B1 - RAT_C_DY
            g_hat_dy_rat = RAT_LN2_SQ * B1_shift * B1_shift if B1_shift > 0 else Fraction(0, 1)
            lo_arg = B1 - Fraction(5, 1)
            lo_bound_rat = RAT_LN2_SQ * lo_arg * lo_arg if lo_arg > 0 else Fraction(0, 1)
            hi_bound_rat = RAT_LN2_SQ * (B1 + Fraction(4, 1)) ** 2
            hi_bound_tight_rat = RAT_LN2_SQ * (B1 + Fraction(2, 1)) ** 2

            in_env_m5_p4 = (lo_bound_rat <= Fraction(g, 1) <= hi_bound_rat)
            in_env_m5_p2 = (lo_bound_rat <= Fraction(g, 1) <= hi_bound_tight_rat)

            u = math.log(p1)
            sg = math.sqrt(g)
            Sf = float(S)
            W_1S = u - math.log(u) + 0.5 * math.log(Sf)
            W_2S = u - 2.0 * math.log(u) + 0.5 * math.log(Sf)
            delta_W1S = W_1S - sg
            delta_W2S = W_2S - sg
            ratio_analytic = g / ((W_1S - 2.0) ** 2) if W_1S > 2.0 else float("nan")
            ratio_dyadic = float(Fraction(g, 1) / g_hat_dy_rat) if g_hat_dy_rat > 0 else float("nan")

            row: Dict[str, object] = {
                "g": g,
                "contig": contig,
                "ismax": ismax,
                "p1_str": str(p1),
                "p1_bitlen": p1.bit_length(),
                "S_exact": f"{S.numerator}/{S.denominator}",
                "u_ln_p1": round(u, 6),
                "sqrt_g": round(sg, 6),
                "W_1S": round(W_1S, 6),
                "W_2S": round(W_2S, 6),
                "delta_W1S": round(delta_W1S, 6),
                "delta_W2S": round(delta_W2S, 6),
                "B1_dyadic_float": round(float(B1), 6),
                "delta_B1_bits": round(float(B1) - sg / math.log(2.0), 6),
                "ratio_g_over_W1Sm2_sq": round(ratio_analytic, 6),
                "ratio_g_over_Gdy_sq": round(ratio_dyadic, 6),
                "in_exact_rat_env_m5_p4": int(in_env_m5_p4),
                "in_exact_rat_env_m5_p2": int(in_env_m5_p2),
            }
            if g in rsc_by_g:
                r = rsc_by_g[g]
                for key in (
                    "K_over_Kexp", "clash_sqrtp_over_H", "log10_clash",
                    "P2_frac", "P3_frac", "P4p_frac", "SQ_frac", "even_omega_frac",
                    "d_K_all", "d_P2", "d_P4p", "d_SQ", "prim210_frac", "qmax_over_sqrtp",
                    "pattern",
                ):
                    row[key] = r.get(key, "")
            rows.append(row)

    contig_rows = [r for r in rows if r["contig"] == 1]
    post_rows = [r for r in contig_rows if int(r["g"]) >= 500]
    rsc_joined = [r for r in contig_rows if r.get("K_over_Kexp", "") != ""]

    # 1. Band-by-band convergence summary
    band_defs = [
        (12, 200), (202, 500), (502, 800), (802, 1100),
        (1102, 1350), (1352, 1584), (1590, 1854),
    ]
    band_summary = []
    for lo, hi in band_defs:
        sub = [r for r in rows if lo <= int(r["g"]) <= hi]
        if not sub:
            continue
        band_summary.append({
            "band": f"[{lo}, {hi}]",
            "n": len(sub),
            "mean_delta_W1S": round(float(np.mean([float(r["delta_W1S"]) for r in sub])), 5),
            "mean_delta_W2S": round(float(np.mean([float(r["delta_W2S"]) for r in sub])), 5),
            "mean_delta_B1_bits": round(float(np.mean([float(r["delta_B1_bits"]) for r in sub])), 5),
            "mean_ratio_analytic": round(float(np.mean([float(r["ratio_g_over_W1Sm2_sq"]) for r in sub])), 5),
            "median_ratio_analytic": round(float(np.median([float(r["ratio_g_over_W1Sm2_sq"]) for r in sub])), 5),
            "mean_ratio_dyadic": round(float(np.mean([float(r["ratio_g_over_Gdy_sq"]) for r in sub])), 5),
            "std_ratio_dyadic": round(float(np.std([float(r["ratio_g_over_Gdy_sq"]) for r in sub])), 5),
        })

    # 2. Half-split slope convergence check
    def slope_check(sub: List[Dict[str, object]], col: str) -> float:
        s = np.array([float(r["sqrt_g"]) for r in sub])
        w = np.array([float(r[col]) for r in sub])
        c, _ = ols_fit(np.column_stack([s, np.ones_like(s)]), w)
        return round(float(c[0]), 6)

    early = [r for r in contig_rows if int(r["g"]) <= 800]
    late = [r for r in contig_rows if int(r["g"]) > 800]

    # 3. Shielding / transient coupling audit (joins Script 11 interior features to delta_W1S)
    shield_audit: Dict[str, object] = {"joined_n": len(rsc_joined)}
    if len(rsc_joined) >= 20:
        dW = np.array([float(r["delta_W1S"]) for r in rsc_joined])
        sg_a = np.array([float(r["sqrt_g"]) for r in rsc_joined])
        Krat = np.array([float(r["K_over_Kexp"]) for r in rsc_joined])
        dK = np.array([float(r["d_K_all"]) for r in rsc_joined])
        dP2 = np.array([float(r["d_P2"]) for r in rsc_joined])
        dSQ = np.array([float(r["d_SQ"]) for r in rsc_joined])
        lclash = np.array([float(r["log10_clash"]) for r in rsc_joined])
        ismax_a = np.array([int(r["ismax"]) for r in rsc_joined])

        # Does K/K_exp + d_K_all explain delta_W1S across ALL g (including small-g transient)
        # AND inside the post-transient regime g >= 500?
        X_all = np.column_stack([np.ones_like(dW), 1.0 / sg_a, Krat, dK, dP2])
        c_all, rmse_all = ols_fit(X_all, dW)

        mask_hi = np.array([int(r["g"]) >= 500 for r in rsc_joined])
        shield_audit.update({
            "corr_all_delta_W1S_vs_K_over_Kexp": round(pearson_r(dW, Krat), 5),
            "corr_all_delta_W1S_vs_d_K_all": round(pearson_r(dW, dK), 5),
            "corr_all_delta_W1S_vs_d_P2": round(pearson_r(dW, dP2), 5),
            "corr_all_delta_W1S_vs_log10_clash": round(pearson_r(dW, lclash), 5),
            "corr_g500p_delta_W1S_vs_K_over_Kexp": round(pearson_r(dW[mask_hi], Krat[mask_hi]), 5),
            "corr_g500p_delta_W1S_vs_d_K_all": round(pearson_r(dW[mask_hi], dK[mask_hi]), 5),
            "corr_g500p_delta_W1S_vs_d_P2": round(pearson_r(dW[mask_hi], dP2[mask_hi]), 5),
            "corr_g500p_delta_W1S_vs_d_SQ": round(pearson_r(dW[mask_hi], dSQ[mask_hi]), 5),
            "multivar_fit_all": {
                "terms": ["const", "1/sqrt_g", "K_over_Kexp", "d_K_all", "d_P2"],
                "coefs": [round(float(x), 5) for x in c_all],
                "rmse_nats": round(rmse_all, 5),
            },
            "maximal_vs_nonmaximal_g500p": {
                "n_max": int(np.sum(mask_hi & (ismax_a == 1))),
                "mean_delta_W1S_max": round(float(np.mean(dW[mask_hi & (ismax_a == 1)])), 5),
                "mean_K_over_Kexp_max": round(float(np.mean(Krat[mask_hi & (ismax_a == 1)])), 5),
                "n_nonmax": int(np.sum(mask_hi & (ismax_a == 0))),
                "mean_delta_W1S_nonmax": round(float(np.mean(dW[mask_hi & (ismax_a == 0)])), 5),
                "mean_K_over_Kexp_nonmax": round(float(np.mean(Krat[mask_hi & (ismax_a == 0)])), 5),
            },
        })

    # Write detailed CSV
    out_csv = args.out_dir / "symbolic_gap_law_audit.csv"
    fieldnames = list(rows[0].keys())
    with out_csv.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(rows)

    summary = {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "total_rows": len(rows),
        "contiguous_rows": len(contig_rows),
        "post_transient_g500p_rows": len(post_rows),
        "slope_convergence": {
            "W_1S_early_12_800": slope_check(early, "W_1S"),
            "W_1S_late_802_1584": slope_check(late, "W_1S"),
            "W_2S_early_12_800": slope_check(early, "W_2S"),
            "W_2S_late_802_1584": slope_check(late, "W_2S"),
        },
        "exact_rational_envelope_contiguous": {
            "m5_p4_pass": sum(int(r["in_exact_rat_env_m5_p4"]) for r in contig_rows),
            "m5_p2_pass": sum(int(r["in_exact_rat_env_m5_p2"]) for r in contig_rows),
            "total": len(contig_rows),
        },
        "post_transient_g500p_ratios": {
            "analytic_mean": round(float(np.mean([float(r["ratio_g_over_W1Sm2_sq"]) for r in post_rows])), 5),
            "analytic_std": round(float(np.std([float(r["ratio_g_over_W1Sm2_sq"]) for r in post_rows])), 5),
            "dyadic_mean": round(float(np.mean([float(r["ratio_g_over_Gdy_sq"]) for r in post_rows])), 5),
            "dyadic_std": round(float(np.std([float(r["ratio_g_over_Gdy_sq"]) for r in post_rows])), 5),
        },
        "band_summary": band_summary,
        "shielding_transient_audit": shield_audit,
    }

    out_json = args.out_dir / "symbolic_gap_law_summary.json"
    with out_json.open("w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)

    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()