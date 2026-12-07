#!/usr/bin/env python3
"""
09_first_incidence_derivative_normalizer.py (v2 — Exact SQLite allgaps.sql Parser)
==================================================================================
Maps exact first-incidence prime gaps g -> p1(g), constructs windowed and
envelope derivative curves, and tests coordinate normalizations:
  1) Parameter-free Wolf/Cramer coordinate: W(g) = ln(p1) - ln(ln(p1)) vs sqrt(g)
  2) Log-free exact-finite dyadic coordinate: W2(g) = b2(p1) - b2(bit_length(p1)) vs sqrt(g)
  3) Exact rational singular-series factor S_tilde(g) = prod_{p|g, p>=3} (p-1)/(p-2)
  4) Mod-6, gcd(g, 30), and gcd(g, 210) primorial-divisibility residual stratification

Fixes vs v1:
  - Raises Python 3.11+ int string digit cap via sys.set_int_max_str_digits(0).
  - Loads allgaps.sql via native sqlite3 against the exact `gaps` table schema.
  - Filters strictly on proven first occurrences (`isfirst = 'F'`) by default so
    7,000+ digit CRT-constructed first-known records (`isfirst != 'F'`) never
    contaminate the true first-incidence derivative curve.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import sqlite3
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

# Lift Python 3.11+ 4300-digit int-str conversion limit for large allgaps.sql entries
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# =============================================================================
# 1. EXACT RATIONAL & LOG-FREE DYADIC PRIMITIVES
# =============================================================================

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


def exact_singular_multiplier(g: int) -> Fraction:
    """Exact rational odd-prime Hardy-Littlewood multiplier prod_{p|g, p>=3} (p-1)/(p-2)."""
    f = Fraction(1, 1)
    for p in odd_prime_factors(g):
        f *= Fraction(p - 1, p - 2)
    return f


def exact_dyadic_b2(n: int) -> Fraction:
    """
    Pure rational log-free dyadic scale:
      b2(n) = k + (n - 2^k) / 2^k, where k = bit_length(n) - 1.
    """
    if n <= 0:
        raise ValueError("n must be positive")
    k = n.bit_length() - 1
    lo = 1 << k
    return Fraction(k, 1) + Fraction(n - lo, lo)


def exact_W2_dyadic(p1: int) -> Fraction:
    """Log-free second-order normalized coordinate: b2(p1) - b2(bit_length(p1))."""
    return exact_dyadic_b2(p1) - exact_dyadic_b2(p1.bit_length())


# =============================================================================
# 2. DATA SOURCES: RAM-BOUNDED SEGMENTED SIEVE OR EXACT SQLITE allgaps.sql
# =============================================================================

def segmented_sieve_first_incidences(
    limit: int, seg_size: int = 8_000_000
) -> Dict[int, Dict[str, object]]:
    """RAM-bounded segmented odd-only sieve returning exact first_inc[g] metadata."""
    root = math.isqrt(limit) + 1
    base_flags = np.ones((root // 2 + 1), dtype=np.bool_)
    base_flags[0] = False
    for i in range(1, math.isqrt(root) // 2 + 1):
        if base_flags[i]:
            p = 2 * i + 1
            base_flags[(p * p) // 2 :: p] = False
    base_primes = [2 * i + 1 for i in np.nonzero(base_flags)[0]]

    raw_first: Dict[int, int] = {1: 2}
    max_set: set[int] = set()
    best_g = 0
    prev_p = 2

    low = 3
    if (low & 1) == 0:
        low += 1
    while low <= limit:
        high = min(low + 2 * seg_size - 2, limit)
        if (high & 1) == 0:
            high -= 1
        n_odds = (high - low) // 2 + 1
        seg = np.ones(n_odds, dtype=np.bool_)

        for p in base_primes:
            p2 = p * p
            if p2 > high:
                break
            start = max(p2, ((low + p - 1) // p) * p)
            if (start & 1) == 0:
                start += p
            if start <= high:
                seg[(start - low) // 2 :: p] = False

        idx = np.nonzero(seg)[0]
        if idx.size > 0:
            seg_primes = low + 2 * idx
            g0 = int(seg_primes[0]) - prev_p
            if g0 not in raw_first:
                raw_first[g0] = prev_p
            if g0 > best_g:
                best_g = g0
                max_set.add(g0)

            if seg_primes.size > 1:
                diffs = np.diff(seg_primes)
                uniq_g, first_pos = np.unique(diffs, return_index=True)
                for g_val, pos in zip(uniq_g.tolist(), first_pos.tolist()):
                    if g_val not in raw_first:
                        raw_first[g_val] = int(seg_primes[pos])
                seg_max = int(diffs.max())
                if seg_max > best_g:
                    for g_val in diffs.tolist():
                        if g_val > best_g:
                            best_g = g_val
                            max_set.add(g_val)
            prev_p = int(seg_primes[-1])

        low = high + 2

    out: Dict[int, Dict[str, object]] = {}
    for g, p1 in raw_first.items():
        if g >= 2 and (g & 1) == 0:
            out[g] = {
                "p1": p1,
                "ismax": 1 if g in max_set else 0,
                "isfirst": "F",
                "gapcert": "C",
            }
    return out


def parse_allgaps_sql(
    sql_path: Path,
    include_unproven_first: bool = False,
    max_digits: int = 0,
) -> Tuple[Dict[int, Dict[str, object]], Dict[str, int]]:
    """
    Load Prime Gap List `allgaps.sql` cleanly into in-memory SQLite3.
    By default keeps ONLY strictly proven first occurrences (`isfirst = 'F'`)
    with exact integer `startprime` values.
    """
    raw_sql = sql_path.read_text(encoding="utf-8", errors="ignore")
    conn = sqlite3.connect(":memory:")
    conn.executescript(raw_sql)

    query = (
        "SELECT gapsize, ismax, primecat, isfirst, gapcert, primedigits, startprime "
        "FROM gaps WHERE gapsize >= 2 AND (gapsize % 2) = 0 ORDER BY gapsize ASC"
    )
    rows = conn.execute(query).fetchall()
    conn.close()

    stats = {
        "total_even_rows_in_sql": len(rows),
        "kept_proven_first": 0,
        "kept_unproven_first": 0,
        "skipped_unproven_first": 0,
        "skipped_non_integer_expr": 0,
        "skipped_over_max_digits": 0,
    }

    records: Dict[int, Dict[str, object]] = {}
    for g_raw, ismax_raw, pcat_raw, isfirst_raw, gcert_raw, pdigs_raw, sp_raw in rows:
        g = int(g_raw)
        isfirst = str(isfirst_raw or "").strip().upper()
        gcert = str(gcert_raw or "").strip().upper()
        ismax = int(ismax_raw or 0)

        if not include_unproven_first and isfirst != "F":
            stats["skipped_unproven_first"] += 1
            continue

        if isinstance(sp_raw, bytes):
            sp_str = sp_raw.decode("ascii", errors="ignore").strip()
        else:
            sp_str = str(sp_raw or "").strip()

        if not sp_str.isdigit():
            stats["skipped_non_integer_expr"] += 1
            continue

        if max_digits > 0 and len(sp_str) > max_digits:
            stats["skipped_over_max_digits"] += 1
            continue

        p_val = int(sp_str)
        if p_val <= g:
            continue

        prev = records.get(g)
        if prev is None or p_val < int(prev["p1"]):
            records[g] = {
                "p1": p_val,
                "ismax": ismax,
                "isfirst": isfirst,
                "gapcert": gcert,
            }
            if isfirst == "F":
                stats["kept_proven_first"] += 1
            else:
                stats["kept_unproven_first"] += 1

    return records, stats


# =============================================================================
# 3. DERIVATIVE CURVE CONSTRUCTION, NORMALIZATION & PRIMORIAL STRATIFICATION
# =============================================================================

def _cv_stats(values: List[float]) -> Dict[str, float]:
    if not values:
        return {"mean": 0.0, "std": 0.0, "cv_pct": 0.0}
    arr = np.array(values, dtype=float)
    m = float(arr.mean())
    s = float(arr.std(ddof=1)) if len(arr) > 1 else 0.0
    cv = (100.0 * s / abs(m)) if m != 0.0 else 0.0
    return {"mean": round(m, 5), "std": round(s, 5), "cv_pct": round(cv, 2)}


def _fit_and_stratify(rows: List[Dict[str, object]], min_g_fit: int) -> Dict[str, object]:
    fit_rows = [r for r in rows if int(r["g"]) >= min_g_fit]
    if len(fit_rows) < 5:
        return {"error": f"Too few points >= {min_g_fit} (n={len(fit_rows)})"}

    g_arr = np.array([float(r["g"]) for r in fit_rows])
    s_arr = np.array([float(r["sqrt_g"]) for r in fit_rows])
    u_arr = np.array([float(r["ln_p1"]) for r in fit_rows])
    W_arr = np.array([float(r["W_analytic"]) for r in fit_rows])
    W2_arr = np.array([float(r["W2_dyadic_float"]) for r in fit_rows])
    lnS_arr = np.array([math.log(float(r["S_float"])) for r in fit_rows])

    X_full = np.column_stack([s_arr, np.log(g_arr), lnS_arr, np.ones_like(s_arr)])
    beta_full, *_ = np.linalg.lstsq(X_full, u_arr, rcond=None)
    resid_full = u_arr - X_full @ beta_full

    X_lin = np.column_stack([s_arr, np.ones_like(s_arr)])
    beta_W, *_ = np.linalg.lstsq(X_lin, W_arr, rcond=None)
    resid_W = W_arr - X_lin @ beta_W

    beta_W2, *_ = np.linalg.lstsq(X_lin, W2_arr, rcond=None)
    resid_W2 = W2_arr - X_lin @ beta_W2

    def group_resid(key_fn) -> Dict[str, Dict[str, float]]:
        buckets: Dict[str, List[Tuple[float, float]]] = {}
        for r, rw, rw2 in zip(fit_rows, resid_W.tolist(), resid_W2.tolist()):
            k = str(key_fn(int(r["g"])))
            buckets.setdefault(k, []).append((rw, rw2))
        out_g: Dict[str, Dict[str, float]] = {}
        for k in sorted(buckets.keys()):
            vals_w = np.array([x[0] for x in buckets[k]])
            vals_w2 = np.array([x[1] for x in buckets[k]])
            out_g[k] = {
                "n": len(vals_w),
                "mean_resid_W": round(float(vals_w.mean()), 4),
                "std_resid_W": round(float(vals_w.std(ddof=1)) if len(vals_w) > 1 else 0.0, 4),
                "mean_resid_W2": round(float(vals_w2.mean()), 4),
            }
        return out_g

    return {
        "n_points": len(fit_rows),
        "g_range": [int(fit_rows[0]["g"]), int(fit_rows[-1]["g"])],
        "fit_ln_p1_full": {
            "a_sqrt_g": round(float(beta_full[0]), 5),
            "b_ln_g": round(float(beta_full[1]), 5),
            "c_ln_S": round(float(beta_full[2]), 5),
            "d_const": round(float(beta_full[3]), 5),
            "rmse": round(float(np.sqrt(np.mean(resid_full**2))), 5),
        },
        "fit_W_analytic_vs_sqrt_g": {
            "slope": round(float(beta_W[0]), 5),
            "intercept": round(float(beta_W[1]), 5),
            "rmse": round(float(np.sqrt(np.mean(resid_W**2))), 5),
            "r2": round(
                float(1.0 - np.sum(resid_W**2) / np.sum((W_arr - W_arr.mean()) ** 2)), 6
            ),
        },
        "fit_W2_dyadic_vs_sqrt_g": {
            "slope": round(float(beta_W2[0]), 5),
            "intercept": round(float(beta_W2[1]), 5),
            "rmse": round(float(np.sqrt(np.mean(resid_W2**2))), 5),
            "r2": round(
                float(1.0 - np.sum(resid_W2**2) / np.sum((W2_arr - W2_arr.mean()) ** 2)), 6
            ),
        },
        "primorial_divisibility_residuals": {
            "by_g_mod_6": group_resid(lambda g: f"mod6={g % 6}"),
            "by_gcd_g_30": group_resid(lambda g: f"gcd30={math.gcd(g, 30)}"),
            "by_gcd_g_210": group_resid(lambda g: f"gcd210={math.gcd(g, 210)}"),
        },
    }


def analyze_and_export(
    records: Dict[int, Dict[str, object]],
    loader_stats: Dict[str, int],
    outdir: Path,
    bin_width: int = 40,
    min_g_fit: int = 12,
) -> None:
    if not records:
        raise RuntimeError("No valid even prime-gap records loaded.")

    outdir.mkdir(parents=True, exist_ok=True)

    max_contig = 0
    if 2 in records:
        max_contig = 2
        while (max_contig + 2) in records:
            max_contig += 2

    all_even_gaps = sorted(records.keys())

    rows: List[Dict[str, object]] = []
    for g in all_even_gaps:
        rec = records[g]
        p1 = int(rec["p1"])
        S_frac = exact_singular_multiplier(g)
        W2_frac = exact_W2_dyadic(p1)
        u = math.log(p1)
        W = u - math.log(u) if u > 1.0 else u
        bitlen = p1.bit_length()
        rows.append(
            {
                "g": g,
                "in_contiguous_frontier": 1 if g <= max_contig else 0,
                "ismax": int(rec["ismax"]),
                "isfirst": str(rec["isfirst"]),
                "gapcert": str(rec["gapcert"]),
                "sqrt_g": round(math.sqrt(g), 6),
                "mod6": g % 6,
                "gcd30": math.gcd(g, 30),
                "gcd210": math.gcd(g, 210),
                "p1_str": str(p1),
                "p1_bitlen": bitlen,
                "S_exact": f"{S_frac.numerator}/{S_frac.denominator}",
                "S_float": round(float(S_frac), 6),
                "ln_p1": round(u, 6),
                "W_analytic": round(W, 6),
                "W2_dyadic_float": round(float(W2_frac), 6),
                "W2_dyadic_num": str(W2_frac.numerator) if bitlen <= 256 else "OVER_256B",
                "W2_dyadic_den": str(W2_frac.denominator) if bitlen <= 256 else "OVER_256B",
            }
        )

    map_csv = outdir / "first_incidence_map.csv"
    with map_csv.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    contig_rows = [r for r in rows if int(r["in_contiguous_frontier"]) == 1]
    target_rows = contig_rows if len(contig_rows) >= 10 else rows

    bins: List[Dict[str, float]] = []
    start_g = min_g_fit
    max_g_bin = int(target_rows[-1]["g"])
    while start_g <= max_g_bin:
        seg = [r for r in target_rows if start_g <= int(r["g"]) < start_g + bin_width]
        if len(seg) >= 3:
            bins.append(
                {
                    "g_lo": float(seg[0]["g"]),
                    "g_hi": float(seg[-1]["g"]),
                    "g_mid": float(np.mean([float(r["g"]) for r in seg])),
                    "s_mid": float(np.mean([float(r["sqrt_g"]) for r in seg])),
                    "u_mean": float(np.mean([float(r["ln_p1"]) for r in seg])),
                    "W_mean": float(np.mean([float(r["W_analytic"]) for r in seg])),
                    "W2_mean": float(np.mean([float(r["W2_dyadic_float"]) for r in seg])),
                    "n": float(len(seg)),
                }
            )
        start_g += bin_width

    deriv_rows: List[Dict[str, float]] = []
    for i in range(len(bins) - 1):
        b1, b2 = bins[i], bins[i + 1]
        dg = b2["g_mid"] - b1["g_mid"]
        ds = b2["s_mid"] - b1["s_mid"]
        deriv_rows.append(
            {
                "g_center": round(0.5 * (b1["g_mid"] + b2["g_mid"]), 2),
                "sqrt_g_center": round(0.5 * (b1["s_mid"] + b2["s_mid"]), 4),
                "du_dg": round((b2["u_mean"] - b1["u_mean"]) / dg, 6),
                "du_dsqrtg": round((b2["u_mean"] - b1["u_mean"]) / ds, 5),
                "dW_dsqrtg": round((b2["W_mean"] - b1["W_mean"]) / ds, 5),
                "dW2_dsqrtg": round((b2["W2_mean"] - b1["W2_mean"]) / ds, 5),
            }
        )

    deriv_csv = outdir / "normalized_derivative_curve.csv"
    if deriv_rows:
        with deriv_csv.open("w", newline="", encoding="utf-8") as fh:
            writer = csv.DictWriter(fh, fieldnames=list(deriv_rows[0].keys()))
            writer.writeheader()
            writer.writerows(deriv_rows)

    summary = {
        "loader_stats": loader_stats,
        "max_contiguous_even_gap": max_contig,
        "contiguous_even_count": len(contig_rows),
        "total_loaded_even_gaps": len(rows),
        "max_loaded_even_gap": int(rows[-1]["g"]),
        "contiguous_frontier_analysis": _fit_and_stratify(contig_rows, min_g_fit),
        "all_loaded_proven_analysis": _fit_and_stratify(rows, min_g_fit),
        "derivative_stability_contiguous": {
            "bin_width": bin_width,
            "num_derivative_steps": len(deriv_rows),
            "raw_du_dg": _cv_stats([r["du_dg"] for r in deriv_rows]),
            "du_dsqrtg": _cv_stats([r["du_dsqrtg"] for r in deriv_rows]),
            "dW_dsqrtg": _cv_stats([r["dW_dsqrtg"] for r in deriv_rows]),
            "dW2_dsqrtg": _cv_stats([r["dW2_dsqrtg"] for r in deriv_rows]),
        },
    }

    summary_path = outdir / "derivative_normalization_summary.json"
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(json.dumps(summary, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(
        description="First-Incidence Gap Derivative Normalizer (v2 Exact SQLite)"
    )
    parser.add_argument("--mode", choices=("sieve", "sql"), default="sql")
    parser.add_argument("--limit", type=int, default=500_000_000, help="Sieve upper limit")
    parser.add_argument("--sql-path", type=Path, default=Path("allgaps.sql"))
    parser.add_argument(
        "--include-unproven-first",
        action="store_true",
        help="Also include first-known CRT gaps (isfirst != 'F') in addition to proven first occurrences",
    )
    parser.add_argument(
        "--max-digits",
        type=int,
        default=0,
        help="Optional digit cap on startprime when --include-unproven-first is enabled (0 = no cap)",
    )
    parser.add_argument("--outdir", type=Path, default=Path("first_incidence_norm_lab"))
    parser.add_argument("--bin-width", type=int, default=40)
    args = parser.parse_args()

    t0 = time.monotonic()
    if args.mode == "sieve":
        recs = segmented_sieve_first_incidences(args.limit)
        lstats = {"sieve_limit": args.limit, "kept_proven_first": len(recs)}
    else:
        recs, lstats = parse_allgaps_sql(
            args.sql_path,
            include_unproven_first=args.include_unproven_first,
            max_digits=args.max_digits,
        )

    print(f"[LOADED] {len(recs)} even gaps in {time.monotonic() - t0:.2f}s")
    analyze_and_export(recs, lstats, outdir=args.outdir, bin_width=args.bin_width)


if __name__ == "__main__":
    main()