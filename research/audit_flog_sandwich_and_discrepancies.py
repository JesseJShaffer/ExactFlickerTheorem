#!/usr/bin/env python3
"""
audit_flog_sandwich_and_discrepancies.py

Tier (C) NFF-LAW-2c+ Pure-Fraction Audit:
  1. Reproduces exact_flog second-difference sign matches vs. Turan positivity.
  2. Diagnoses every second-difference sign discrepancy (e.g. 61/200) via the
     exact decomposition Delta^2 flog(g_n) = -(Delta^2 k_n + Delta^2 theta_n).
  3. Verifies two unconditional pure-Q rational sandwich bounds (ZERO floats):
       (A) Direct Turan-ratio [1/1] Pade sandwich for -Delta^2 log(g_n) = log(1 + t_n)
       (B) Exact rational series sandwich for log(x_n) vs. piecewise-linear flog(x_n)
  4. Emits streamed CSV + strict zero-float JSON receipt with SHA-256 digests.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, Iterator, List, Tuple
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

# ---------------------------------------------------------------------------
# 1. Zero-Float JSON Custody Guard & Exact Rational Serialization
# ---------------------------------------------------------------------------

def frac_to_obj(f: Fraction) -> Dict[str, Any]:
    """Exact zero-float JSON representation of a rational number."""
    return {
        "num": f.numerator,
        "den": f.denominator,
        "str": f"{f.numerator}/{f.denominator}",
    }


def assert_no_json_floats(obj: Any, path: str = "$") -> None:
    """Hard gate: fail immediately if any float leaks into the JSON payload."""
    if isinstance(obj, float):
        raise AssertionError(f"Forbidden JSON float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for i, v in enumerate(obj):
            assert_no_json_floats(v, f"{path}[{i}]")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ---------------------------------------------------------------------------
# 2. Exact Rational `flog` Decomposition & Pure-Q Log Sandwich Bounds
# ---------------------------------------------------------------------------

def exact_flog_parts(x: Fraction) -> Tuple[int, Fraction, Fraction]:
    """
    For x >= 1, find unique integer k >= 1 with k! <= x < (k+1)! (k=0 if x==1)
    and return (k, theta, flog_val) where:
        theta = (x - k!) / (k * k!) in [0, 1)
        flog_val = k + theta
    """
    if x <= 0:
        raise ValueError(f"flog domain requires x > 0, got {x}")
    if x == 1:
        return 0, Fraction(0, 1), Fraction(0, 1)
    if x < 1:
        k, theta, fl = exact_flog_parts(Fraction(1, 1) / x)
        return -k, -theta, -fl

    k = 1
    fact_k = 1
    while True:
        next_fact = fact_k * (k + 1)
        if x < next_fact:
            break
        k += 1
        fact_k = next_fact

    span = fact_k * k  # (k+1)! - k!
    theta = (x - fact_k) / span
    return k, theta, Fraction(k, 1) + theta


def _rat_log_unit_interval(v: Fraction, terms: int = 12) -> Tuple[Fraction, Fraction]:
    """
    Exact rational bounds for log(v) when 1 <= v <= 2 using z = (v - 1)/(v + 1) in [0, 1/3]:
      2 * sum_{j=0}^{M-1} z^{2j+1}/(2j+1) <= log(v)
        <= lower + 2 * z^{2M+1} / ((2M+1) * (1 - z^2))
    """
    if v == 1:
        return Fraction(0, 1), Fraction(0, 1)
    z = (v - 1) / (v + 1)
    z2 = z * z
    z_pow = z
    acc = Fraction(0, 1)
    for j in range(terms):
        acc += z_pow / (2 * j + 1)
        z_pow *= z2
    lo = 2 * acc
    rem = (2 * z_pow) / ((2 * terms + 1) * (1 - z2))
    hi = lo + rem
    return lo, hi


_LN2_LO, _LN2_HI = _rat_log_unit_interval(Fraction(2, 1), terms=16)


def exact_rat_log_bounds(u: Fraction, terms: int = 12) -> Tuple[Fraction, Fraction]:
    """
    Unconditional pure-Fraction lower and upper bounds for log(u) for any u > 0.
    Uses exact power-of-2 reduction u = 2^e * v with 1 <= v < 2.
    """
    if u <= 0:
        raise ValueError(f"log domain requires u > 0, got {u}")
    if u == 1:
        return Fraction(0, 1), Fraction(0, 1)
    if u < 1:
        lo, hi = exact_rat_log_bounds(Fraction(1, 1) / u, terms=terms)
        return -hi, -lo

    # Find e >= 0 such that 1 <= u / 2^e < 2
    e = u.numerator.bit_length() - u.denominator.bit_length()
    if e < 0:
        e = 0
    v = u / Fraction(1 << e, 1)
    while v >= 2:
        v /= 2
        e += 1
    while v < 1:
        v *= 2
        e -= 1

    v_lo, v_hi = _rat_log_unit_interval(v, terms=terms)
    return e * _LN2_LO + v_lo, e * _LN2_HI + v_hi


def pade11_log1p_bounds(t: Fraction) -> Tuple[Fraction, Fraction]:
    """
    Unconditional [1/1] Pade rational sandwich for log(1 + t), valid for all t > 0:
        2*t / (2 + t) < log(1 + t) < t*(6 + t) / (6 + 4*t)
    """
    if t <= 0:
        raise ValueError(f"Pade [1/1] bound requires t > 0, got {t}")
    lo = (2 * t) / (2 + t)
    hi = (t * (6 + t)) / (6 + 4 * t)
    return lo, hi


# ---------------------------------------------------------------------------
# 3. Sequence Generators (Exact Fraction, Matching audit_flog_jensen_curvature.py)
# ---------------------------------------------------------------------------

def seq_inv_factorial(n_max: int) -> Iterator[Tuple[int, Fraction]]:
    """gamma(n) = 1 / n!"""
    fact = 1
    for n in range(n_max + 2):
        if n > 0:
            fact *= n
        yield n, Fraction(1, fact)


def seq_inv_double_factorial_sq(n_max: int) -> Iterator[Tuple[int, Fraction]]:
    """gamma(n) = 1 / (n! * (n+1)!)"""
    fact = 1
    for n in range(n_max + 2):
        if n > 0:
            fact *= n
        yield n, Fraction(1, fact * fact * (n + 1))


def seq_from_csv(path: Path) -> Iterator[Tuple[int, Fraction]]:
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
# 4. Discrepancy Classifier & Sandwich Audit Engine
# ---------------------------------------------------------------------------

def classify_discrepancy(d2_k: int, d2_theta: Fraction, d2_flog_x: Fraction) -> str:
    """
    For Turan-positive g_n < 1 (so x_n = 1/g_n > 1), sign match requires
    d2_flog_x = d2_k + d2_theta > 0 (equivalently Delta^2 flog(g_n) < 0).
    """
    if d2_flog_x > 0:
        return "MATCH"
    if d2_flog_x == 0:
        return "EXACT_ZERO_FLAT"
    if d2_k < 0:
        return "BRACKET_STUTTER_NEGATIVE"
    if d2_k == 0 and d2_theta < 0:
        return "SAWTOOTH_PHASE_DIP"
    return "OTHER_NEGATIVE"


def run_sandwich_audit(
    seq_iter: Iterator[Tuple[int, Fraction]],
    out_csv: Path,
    out_json: Path,
    seq_name: str,
    terms: int,
) -> Dict[str, Any]:
    t0 = time.monotonic()
    fieldnames = [
        "n",
        "turan_positive",
        "k_prev",
        "k_mid",
        "k_next",
        "d2_k",
        "d2_theta_exact",
        "d2_flog_g_exact",
        "flog_sign_match",
        "discrepancy_class",
        "turan_excess_t_exact",
        "pade_neg_d2_log_lo",
        "pade_neg_d2_log_hi",
        "pade_sign_match",
        "series_neg_d2_log_lo",
        "series_neg_d2_log_hi",
        "pade_inside_series_consistent",
        "flog_to_log_ratio_lo",
        "flog_to_log_ratio_hi",
    ]

    window: List[Tuple[int, Fraction]] = []
    class_counts: Counter[str] = Counter()
    discrepancy_samples: List[Dict[str, Any]] = []

    total_checked = 0
    turan_pass = 0
    flog_sign_pass = 0
    pade_sign_pass = 0
    pade_series_consistent = 0
    min_pade_width: Fraction | None = None
    max_pade_width: Fraction | None = None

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
            total_checked += 1

            # 1. Exact Turan positivity & excess t_n = g_n^2 / (g_{n-1} g_{n+1}) - 1
            turan_disc = g_mid * g_mid - g_prev * g_next
            turan_ok = turan_disc > 0
            if turan_ok:
                turan_pass += 1

            turan_ratio = (g_mid * g_mid) / (g_prev * g_next)
            t_excess = turan_ratio - 1

            # 2. Exact flog decomposition on x_n = 1 / g_n
            x_prev = Fraction(1, 1) / g_prev
            x_mid = Fraction(1, 1) / g_mid
            x_next = Fraction(1, 1) / g_next

            k_prev, th_prev, fl_x_prev = exact_flog_parts(x_prev)
            k_mid, th_mid, fl_x_mid = exact_flog_parts(x_mid)
            k_next, th_next, fl_x_next = exact_flog_parts(x_next)

            d2_k = k_next - 2 * k_mid + k_prev
            d2_theta = th_next - 2 * th_mid + th_prev
            d2_flog_x = fl_x_next - 2 * fl_x_mid + fl_x_prev
            d2_flog_g = -d2_flog_x

            # Exact log(-Delta^2 log(g_n)) = log(turan_ratio) via pure-Q series
            s_lo, s_hi = exact_rat_log_bounds(turan_ratio, terms=terms)
            true_neg_d2_log_pos = s_lo > 0

            flog_ok = (d2_flog_g < 0) == true_neg_d2_log_pos
            if flog_ok:
                flog_sign_pass += 1

            disc_class = classify_discrepancy(d2_k, d2_theta, d2_flog_x)
            class_counts[disc_class] += 1

            # 3. Direct [1/1] Pade rational sandwich on t_excess
            if t_excess > 0:
                p_lo, p_hi = pade11_log1p_bounds(t_excess)
                pade_ok = p_lo > 0
                if pade_ok:
                    pade_sign_pass += 1
                width = p_hi - p_lo
                if min_pade_width is None or width < min_pade_width:
                    min_pade_width = width
                if max_pade_width is None or width > max_pade_width:
                    max_pade_width = width
                # Check strict sandwich consistency: p_lo <= s_hi and s_lo <= p_hi
                consistent = (p_lo <= s_hi) and (s_lo <= p_hi)
            else:
                p_lo = Fraction(0, 1)
                p_hi = Fraction(0, 1)
                pade_ok = False
                consistent = False

            if consistent:
                pade_series_consistent += 1

            # 4. Pointwise flog(x_mid) / log(x_mid) rational collar
            lx_lo, lx_hi = exact_rat_log_bounds(x_mid, terms=terms)
            if lx_lo > 0:
                ratio_lo = fl_x_mid / lx_hi
                ratio_hi = fl_x_mid / lx_lo
            else:
                ratio_lo = Fraction(0, 1)
                ratio_hi = Fraction(0, 1)

            if disc_class != "MATCH" and len(discrepancy_samples) < 25:
                discrepancy_samples.append(
                    {
                        "n": n_mid,
                        "discrepancy_class": disc_class,
                        "k_triplet": [k_prev, k_mid, k_next],
                        "d2_k": d2_k,
                        "d2_theta": frac_to_obj(d2_theta),
                        "d2_flog_g": frac_to_obj(d2_flog_g),
                        "pade_neg_d2_log_lo": frac_to_obj(p_lo),
                        "pade_neg_d2_log_hi": frac_to_obj(p_hi),
                    }
                )

            writer.writerow(
                {
                    "n": n_mid,
                    "turan_positive": int(turan_ok),
                    "k_prev": k_prev,
                    "k_mid": k_mid,
                    "k_next": k_next,
                    "d2_k": d2_k,
                    "d2_theta_exact": f"{d2_theta.numerator}/{d2_theta.denominator}",
                    "d2_flog_g_exact": f"{d2_flog_g.numerator}/{d2_flog_g.denominator}",
                    "flog_sign_match": int(flog_ok),
                    "discrepancy_class": disc_class,
                    "turan_excess_t_exact": f"{t_excess.numerator}/{t_excess.denominator}",
                    "pade_neg_d2_log_lo": f"{p_lo.numerator}/{p_lo.denominator}",
                    "pade_neg_d2_log_hi": f"{p_hi.numerator}/{p_hi.denominator}",
                    "pade_sign_match": int(pade_ok),
                    "series_neg_d2_log_lo": f"{s_lo.numerator}/{s_lo.denominator}",
                    "series_neg_d2_log_hi": f"{s_hi.numerator}/{s_hi.denominator}",
                    "pade_inside_series_consistent": int(consistent),
                    "flog_to_log_ratio_lo": f"{ratio_lo.numerator}/{ratio_lo.denominator}",
                    "flog_to_log_ratio_hi": f"{ratio_hi.numerator}/{ratio_hi.denominator}",
                }
            )

    elapsed_ms = int((time.monotonic() - t0) * 1000)

    report: Dict[str, Any] = {
        "schema": "EFT_TierC_FlogSandwichAudit_v1",
        "zero_json_floats": True,
        "sequence": seq_name,
        "series_terms": terms,
        "elapsed_ms": elapsed_ms,
        "summary": {
            "total_checked": total_checked,
            "turan_positive_count": turan_pass,
            "flog_sign_match_count": flog_sign_pass,
            "flog_sign_discrepancy_count": total_checked - flog_sign_pass,
            "pade11_sign_match_count": pade_sign_pass,
            "pade_series_consistent_count": pade_series_consistent,
            "discrepancy_breakdown": dict(sorted(class_counts.items())),
            "min_pade11_collar_width": (
                frac_to_obj(min_pade_width) if min_pade_width is not None else None
            ),
            "max_pade11_collar_width": (
                frac_to_obj(max_pade_width) if max_pade_width is not None else None
            ),
        },
        "first_25_discrepancies": discrepancy_samples,
        "artifacts": {
            "csv_path": str(out_csv),
            "csv_sha256": sha256_file(out_csv),
            "script_sha256": sha256_file(Path(__file__).resolve()),
        },
    }

    assert_no_json_floats(report)
    out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Tier (C) pure-Fraction flog-to-log sandwich and discrepancy audit."
    )
    parser.add_argument(
        "--seq",
        choices=["inv_double_fact_sq", "inv_fact", "csv"],
        default="inv_double_fact_sq",
        help="Target sequence (default: inv_double_fact_sq).",
    )
    parser.add_argument("--n-max", type=int, default=200, help="Number of indices to audit.")
    parser.add_argument("--in-csv", type=Path, default=None, help="Input CSV if --seq csv.")
    parser.add_argument("--terms", type=int, default=12, help="Rational log series terms.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("."),
        help="Output directory for CSV and zero-float JSON receipt.",
    )
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    out_csv = args.out_dir / f"flog_sandwich_{args.seq}_n{args.n_max}.csv"
    out_json = args.out_dir / f"flog_sandwich_{args.seq}_n{args.n_max}.json"

    if args.seq == "inv_double_fact_sq":
        seq_iter = seq_inv_double_factorial_sq(args.n_max)
    elif args.seq == "inv_fact":
        seq_iter = seq_inv_factorial(args.n_max)
    else:
        if args.in_csv is None:
            raise SystemExit("--in-csv is required when --seq csv")
        seq_iter = seq_from_csv(args.in_csv)

    report = run_sandwich_audit(seq_iter, out_csv, out_json, args.seq, args.terms)
    s = report["summary"]
    print(f"Sequence: {args.seq} | Checked: {s['total_checked']} | Elapsed: {report['elapsed_ms']} ms")
    print(f"Turan positive:      {s['turan_positive_count']}/{s['total_checked']}")
    print(f"Raw flog sign match: {s['flog_sign_match_count']}/{s['total_checked']}")
    print(f"Pade [1/1] match:    {s['pade11_sign_match_count']}/{s['total_checked']}")
    print(f"Pade/Series agree:   {s['pade_series_consistent_count']}/{s['total_checked']}")
    print(f"Discrepancy classes: {s['discrepancy_breakdown']}")
    print(f"JSON receipt (0 floats verified): {out_json}")
    print(f"JSON SHA-256: {sha256_file(out_json)}")


if __name__ == "__main__":
    main()