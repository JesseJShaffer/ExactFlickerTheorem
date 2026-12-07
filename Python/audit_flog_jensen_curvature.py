#!/usr/bin/env python3
"""
audit_flog_jensen_curvature.py

Audits the second-difference curvature match between exact-rational `flog`
scaling and continuous `log` concavity thresholds for Jensen polynomials
(GORZ scaling / Pólya RH gate).

- Exact side: `fractions.Fraction` for `flog`, second differences, and Turán
  discriminants (zero floating-point drift).
- Reference side: `math.log` for continuous Δ² log and GORZ δ(n) comparison.
- Output: Streamed CSV ledger + JSON summary report.
"""

import argparse
import csv
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Iterator, Tuple


# ---------------------------------------------------------------------------
# 1. Exact-Rational `flog` (Factorial-Bracketed Linear Interpolation)
#    Swap this function if your ES_Zeros kernel uses a different flog variant.
# ---------------------------------------------------------------------------

def exact_flog(x: Fraction) -> Fraction:
    """
    Exact rational factorial-logarithm for x >= 1.
    Finds integer k such that k! <= x < (k+1)! and returns:
        k + (x - k!) / ((k+1)! - k!) = k + (x - k!) / (k * k!)

    For 0 < x < 1, uses exact reciprocal symmetry: flog(x) = -flog(1/x).
    """
    if x <= 0:
        raise ValueError(f"flog domain requires x > 0, got {x}")
    if x < 1:
        return -exact_flog(Fraction(1, 1) / x)
    if x == 1:
        return Fraction(0, 1)

    k = 1
    fact_k = 1
    while True:
        next_fact = fact_k * (k + 1)
        if x < next_fact:
            break
        k += 1
        fact_k = next_fact

    span = fact_k * k  # (k+1)! - k!
    return Fraction(k, 1) + (x - fact_k) / span


def exact_log_float(x: Fraction) -> float:
    """High-range float log(x) for exact Fractions with large numerators/denominators."""
    return math.log(x.numerator) - math.log(x.denominator)


# ---------------------------------------------------------------------------
# 2. Sequence Generators (Exact Fraction)
# ---------------------------------------------------------------------------

def seq_inv_factorial(n_max: int) -> Iterator[Tuple[int, Fraction]]:
    """Baseline log-concave sequence: gamma(n) = 1 / n!"""
    fact = 1
    for n in range(n_max + 2):
        if n > 0:
            fact *= n
        yield n, Fraction(1, fact)


def seq_inv_double_factorial_sq(n_max: int) -> Iterator[Tuple[int, Fraction]]:
    """
    Stronger decay proxy mimicking xi-function Taylor coefficient growth:
    gamma(n) = 1 / (n! * (n+1)!)
    """
    fact = 1
    for n in range(n_max + 2):
        if n > 0:
            fact *= n
        yield n, Fraction(1, fact * fact * (n + 1))


def seq_from_csv(path: Path) -> Iterator[Tuple[int, Fraction]]:
    """
    Load exact rational coefficients from a CSV with columns: n, num, den
    (or n, value where value is an integer or 'num/den' string).
    """
    with path.open("r", newline="", encoding="utf-8") as f:
        reader = csv.DictReader(f)
        for row in reader:
            n = int(row["n"])
            if "num" in row and "den" in row:
                val = Fraction(int(row["num"]), int(row["den"]))
            else:
                val = Fraction(row["value"].strip())
            yield n, val


# ---------------------------------------------------------------------------
# 3. Curvature Audit Engine
# ---------------------------------------------------------------------------

def run_audit(
    seq_iter: Iterator[Tuple[int, Fraction]],
    out_csv: Path,
    out_json: Path,
) -> None:
    fieldnames = [
        "n",
        "turan_positive",
        "d2_flog_exact",
        "d2_flog_float",
        "d2_log_float",
        "sign_match",
        "curvature_ratio_flog_over_log",
        "gorz_delta_flog",
        "gorz_delta_log",
        "delta_ratio",
    ]

    window = []
    stats = {
        "total_checked": 0,
        "turan_pass": 0,
        "sign_match_pass": 0,
        "sign_flips": [],
        "min_curvature_ratio": None,
        "max_curvature_ratio": None,
        "min_delta_ratio": None,
        "max_delta_ratio": None,
    }

    with out_csv.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        writer.writeheader()

        for n_curr, g_curr in seq_iter:
            window.append((n_curr, g_curr))
            if len(window) < 3:
                continue
            if len(window) > 3:
                window.pop(0)

            (n_prev, g_prev), (n_mid, g_mid), (n_next, g_next) = window

            # Exact Turán discriminant: g(n)^2 - g(n-1)*g(n+1) > 0
            turan_disc = g_mid * g_mid - g_prev * g_next
            turan_ok = turan_disc > 0

            # Exact flog second difference: Δ² flog(g(n))
            fl_prev = exact_flog(g_prev)
            fl_mid = exact_flog(g_mid)
            fl_next = exact_flog(g_next)
            d2_flog = fl_next - 2 * fl_mid + fl_prev
            d2_flog_f = float(d2_flog)

            # Continuous log second difference: Δ² log(g(n))
            lg_prev = exact_log_float(g_prev)
            lg_mid = exact_log_float(g_mid)
            lg_next = exact_log_float(g_next)
            d2_log_f = lg_next - 2.0 * lg_mid + lg_prev

            # Curvature sign match (both strictly negative = strictly log-concave)
            sign_match = (d2_flog < 0) and (d2_log_f < 0)

            curv_ratio = (d2_flog_f / d2_log_f) if d2_log_f != 0.0 else float("nan")
            delta_flog = math.sqrt(-0.5 * d2_flog_f) if d2_flog_f < 0 else float("nan")
            delta_log = math.sqrt(-0.5 * d2_log_f) if d2_log_f < 0 else float("nan")
            delta_ratio = (
                delta_flog / delta_log
                if (not math.isnan(delta_flog) and not math.isnan(delta_log) and delta_log != 0.0)
                else float("nan")
            )

            writer.writerow({
                "n": n_mid,
                "turan_positive": int(turan_ok),
                "d2_flog_exact": f"{d2_flog.numerator}/{d2_flog.denominator}",
                "d2_flog_float": f"{d2_flog_f:.12e}",
                "d2_log_float": f"{d2_log_f:.12e}",
                "sign_match": int(sign_match),
                "curvature_ratio_flog_over_log": f"{curv_ratio:.10f}",
                "gorz_delta_flog": f"{delta_flog:.12e}",
                "gorz_delta_log": f"{delta_log:.12e}",
                "delta_ratio": f"{delta_ratio:.10f}",
            })

            # Update summary stats
            stats["total_checked"] += 1
            if turan_ok:
                stats["turan_pass"] += 1
            if sign_match:
                stats["sign_match_pass"] += 1
            else:
                if len(stats["sign_flips"]) < 50:
                    stats["sign_flips"].append({
                        "n": n_mid,
                        "d2_flog": d2_flog_f,
                        "d2_log": d2_log_f,
                    })

            if not math.isnan(curv_ratio):
                if stats["min_curvature_ratio"] is None or curv_ratio < stats["min_curvature_ratio"][0]:
                    stats["min_curvature_ratio"] = [curv_ratio, n_mid]
                if stats["max_curvature_ratio"] is None or curv_ratio > stats["max_curvature_ratio"][0]:
                    stats["max_curvature_ratio"] = [curv_ratio, n_mid]

            if not math.isnan(delta_ratio):
                if stats["min_delta_ratio"] is None or delta_ratio < stats["min_delta_ratio"][0]:
                    stats["min_delta_ratio"] = [delta_ratio, n_mid]
                if stats["max_delta_ratio"] is None or delta_ratio > stats["max_delta_ratio"][0]:
                    stats["max_delta_ratio"] = [delta_ratio, n_mid]

    with out_json.open("w", encoding="utf-8") as jf:
        json.dump(stats, jf, indent=2)

    print(f"[DONE] Audited {stats['total_checked']} indices.")
    print(f"       Turán positive: {stats['turan_pass']}/{stats['total_checked']}")
    print(f"       Curvature sign match: {stats['sign_match_pass']}/{stats['total_checked']}")
    print(f"       Curvature ratio [min, max]: {stats['min_curvature_ratio']} .. {stats['max_curvature_ratio']}")
    print(f"       GORZ δ ratio   [min, max]: {stats['min_delta_ratio']} .. {stats['max_delta_ratio']}")
    print(f"       Ledger:  {out_csv}")
    print(f"       Summary: {out_json}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit flog vs log second-difference curvature.")
    parser.add_argument(
        "--mode",
        choices=["inv_fact", "inv_fact_sq", "csv"],
        default="inv_fact_sq",
        help="Coefficient source (default: inv_fact_sq).",
    )
    parser.add_argument("--n-max", type=int, default=200, help="Max index n for built-in sequences.")
    parser.add_argument("--input-csv", type=Path, help="Path to custom exact coefficients CSV.")
    parser.add_argument("--out-dir", type=Path, default=Path("flog_curvature_audit"), help="Output directory.")
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_csv = args.out_dir / f"curvature_ledger_{args.mode}.csv"
    out_json = args.out_dir / f"curvature_summary_{args.mode}.json"

    if args.mode == "inv_fact":
        seq = seq_inv_factorial(args.n_max)
    elif args.mode == "inv_fact_sq":
        seq = seq_inv_double_factorial_sq(args.n_max)
    else:
        if not args.input_csv:
            raise SystemExit("--input-csv is required when --mode=csv")
        seq = seq_from_csv(args.input_csv)

    run_audit(seq, out_csv, out_json)


if __name__ == "__main__":
    main()