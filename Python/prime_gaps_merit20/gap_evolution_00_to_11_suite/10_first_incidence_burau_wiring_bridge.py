#!/usr/bin/env python3
"""
10_first_incidence_burau_wiring_bridge.py
=========================================
Wires the equal-arc-length normalized first-incidence curve (W_2S / log-free W2_dyS)
directly into:
  1) research_crt_decollimation_qmax_tradeoff.py  -> audits whether residual scatter
     r_2S(g) correlates with LPF injectivity count K, de-collimation spread q_max/q_K,
     and CRT compression exponent alpha(g) across proven contiguous first-incidence gaps.
  2) 03c_burau_tensor_state_planner.py & 03b_stepback_merit20_ratchet.py -> auto-sizes
     (primorial_p, odd_divisor, shear_locks) to hit the predicted first-incidence bit
     window [b2_hat - sigma, b2_hat + sigma] without CRT digit blowup.
"""

from __future__ import annotations

import argparse
import bisect
import csv
import importlib.util
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

HERE = Path(__file__).resolve().parent


def _load_local_module(filename: str, mod_name: str):
    path = HERE / filename
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not load {path}")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


# =============================================================================
# 1. EXACT NORMALIZED FIRST-INCIDENCE MODEL (ANALYTIC W_2S + LOG-FREE W2_dyS)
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
    f = Fraction(1, 1)
    for p in odd_prime_factors(g):
        f *= Fraction(p - 1, p - 2)
    return f


def exact_dyadic_b2_int(n: int) -> Fraction:
    k = n.bit_length() - 1
    lo = 1 << k
    return Fraction(k, 1) + Fraction(n - lo, lo)


def exact_dyadic_b2_frac(q: Fraction) -> Fraction:
    return exact_dyadic_b2_int(q.numerator) - exact_dyadic_b2_int(q.denominator)


def fit_normalized_curve_from_csv(map_csv: Path, min_g: int = 12) -> Dict[str, object]:
    """Fit W_2S and log-free W2_dyS against sqrt(g) on the contiguous proven frontier."""
    rows: List[Dict[str, object]] = []
    with map_csv.open("r", encoding="utf-8") as fh:
        for rec in csv.DictReader(fh):
            g = int(rec["g"])
            if int(rec["in_contiguous_frontier"]) != 1 or g < min_g:
                continue
            p1 = int(rec["p1_str"])
            S = exact_singular_multiplier(g)
            u = math.log(p1)
            W_2S = u - 2.0 * math.log(u) + 0.5 * math.log(float(S))
            W2_dyS = float(
                exact_dyadic_b2_int(p1)
                - 2 * exact_dyadic_b2_int(p1.bit_length())
                + Fraction(1, 2) * exact_dyadic_b2_frac(S)
            )
            rows.append(
                {
                    "g": g,
                    "p1": p1,
                    "s": math.sqrt(g),
                    "S": S,
                    "u": u,
                    "W_2S": W_2S,
                    "W2_dyS": W2_dyS,
                }
            )

    s_arr = np.array([r["s"] for r in rows], dtype=float)
    w_arr = np.array([r["W_2S"] for r in rows], dtype=float)
    d_arr = np.array([r["W2_dyS"] for r in rows], dtype=float)

    X = np.column_stack([s_arr, np.ones_like(s_arr)])
    c_w, *_ = np.linalg.lstsq(X, w_arr, rcond=None)
    c_d, *_ = np.linalg.lstsq(X, d_arr, rcond=None)

    res_w = w_arr - X @ c_w
    res_d = d_arr - X @ c_d

    for r, rw, rd in zip(rows, res_w.tolist(), res_d.tolist()):
        r["resid_W_2S"] = rw
        r["resid_W2_dyS"] = rd

    return {
        "rows": rows,
        "W_2S_slope": float(c_w[0]),
        "W_2S_intercept": float(c_w[1]),
        "W_2S_rmse": float(np.sqrt(np.mean(res_w**2))),
        "W2_dyS_slope": float(c_d[0]),
        "W2_dyS_intercept": float(c_d[1]),
        "W2_dyS_rmse": float(np.sqrt(np.mean(res_d**2))),
    }


def predict_first_incidence_horizon(g: int, model: Dict[str, object]) -> Dict[str, object]:
    """Invert W_2S(g) = u - 2*ln(u) + (1/2)*ln(S) to get target ln(p1) & bit-length."""
    S = exact_singular_multiplier(g)
    rhs = (
        float(model["W_2S_slope"]) * math.sqrt(g)
        + float(model["W_2S_intercept"])
        - 0.5 * math.log(float(S))
    )
    u = max(4.0, rhs + 2.0 * math.log(max(4.0, rhs)))
    for _ in range(30):
        f = u - 2.0 * math.log(u) - rhs
        df_du = 1.0 - 2.0 / u
        u -= f / df_du
    sigma_u = float(model["W_2S_rmse"])
    return {
        "target_g": g,
        "gcd210": math.gcd(g, 210),
        "S_exact": f"{S.numerator}/{S.denominator}",
        "S_float": round(float(S), 6),
        "u_hat_ln_p1": round(u, 4),
        "u_band_1sigma": [round(u - sigma_u, 4), round(u + sigma_u, 4)],
        "bits_hat": round(u / math.log(2.0), 2),
        "digits_hat": round(u / math.log(10.0), 2),
    }


# =============================================================================
# 2. BRIDGE A: CORRELATE W_2S RESIDUALS WITH CRT DE-COLLIMATION SPREAD
# =============================================================================

def run_decollimation_residual_audit(
    model: Dict[str, object],
    max_p1_audit: int,
    outdir: Path,
) -> Dict[str, object]:
    """
    Reuses window_lpf_via_qshear from research_crt_decollimation_qmax_tradeoff.py
    across ALL proven contiguous first-incidence gaps with p1 <= max_p1_audit.
    """
    decoll = _load_local_module(
        "research_crt_decollimation_qmax_tradeoff.py", "crt_decollimation"
    )
    eligible = [r for r in model["rows"] if int(r["p1"]) <= max_p1_audit]
    if not eligible:
        return {"error": f"No contiguous proven gaps with p1 <= {max_p1_audit}"}

    max_B = max(int(r["p1"]) + int(r["g"]) - 2 for r in eligible)
    primes_pool = decoll.wave_horizon_primes(math.isqrt(max_B) + 2000)

    audit_rows: List[Dict[str, object]] = []
    for r in eligible:
        g = int(r["g"])
        p_lo = int(r["p1"])
        A = p_lo + 2
        B = p_lo + g - 2
        H = (B - A) // 2 + 1
        lpfs = decoll.window_lpf_via_qshear(A, B, primes_pool)
        r_h_owners = [q for q in lpfs if q >= H]
        K = len(r_h_owners)
        if K == 0:
            continue
        assert len(set(r_h_owners)) == K, f"Injectivity violated at g={g}, p1={p_lo}"
        idx_H = bisect.bisect_left(primes_pool, H)
        q_K = primes_pool[idx_H + K - 1]
        q_max = max(r_h_owners)
        ln_crt = sum(math.log(q) for q in r_h_owners)
        ln_B = math.log(B)
        audit_rows.append(
            {
                "g": g,
                "p1": p_lo,
                "H": H,
                "K_survivors": K,
                "q_K": q_K,
                "q_max": q_max,
                "spread_qmax_over_qK": round(q_max / q_K, 4),
                "ln_spread": round(math.log(q_max / q_K), 5),
                "alpha_crt": round(ln_B / ln_crt, 5),
                "resid_W_2S": round(float(r["resid_W_2S"]), 5),
                "resid_W2_dyS": round(float(r["resid_W2_dyS"]), 5),
            }
        )

    csv_path = outdir / "first_incidence_decollimation_residuals.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        writer = csv.DictWriter(fh, fieldnames=list(audit_rows[0].keys()))
        writer.writeheader()
        writer.writerows(audit_rows)

    res_arr = np.array([x["resid_W_2S"] for x in audit_rows], dtype=float)
    corr_summary = {"audited_gaps": len(audit_rows), "max_g_audited": audit_rows[-1]["g"]}
    for key in ("K_survivors", "ln_spread", "alpha_crt"):
        v = np.array([x[key] for x in audit_rows], dtype=float)
        c = float(np.corrcoef(res_arr, v)[0, 1]) if np.std(v) > 0 else 0.0
        corr_summary[f"corr_resid_W2S_vs_{key}"] = round(c, 5)
    return corr_summary


# =============================================================================
# 3. BRIDGE B: AUTO-SIZED BURAU TENSOR PLANNER FOR OPEN FIRST-INCIDENCE GAPS
# =============================================================================

def plan_burau_target_for_gap(
    g_target: int,
    model: Dict[str, object],
    multipliers: int = 3_145_728,
    odd_divisors: Tuple[int, ...] = (1, 3, 15, 105, 1155),
) -> Dict[str, object]:
    """
    Uses the inverted W_2S horizon u_hat(g) to select (p_m, odd_divisor, shear_locks)
    matching 03b_stepback_merit20_ratchet.estimate_ln_base(), then invokes
    03c_burau_tensor_state_planner.solve_bipartite_inner_tensor_state().
    """
    ratchet = _load_local_module("03b_stepback_merit20_ratchet.py", "stepback_ratchet")
    planner = _load_local_module("03c_burau_tensor_state_planner.py", "burau_planner")

    horizon = predict_first_incidence_horizon(g_target, model)
    u_target = float(horizon["u_hat_ln_p1"])

    candidates: List[Tuple[float, int, int, int, float]] = []
    for p_m in ratchet.PRIMES_LADDER:
        if p_m > 89:
            break
        for D in odd_divisors:
            for locks in range(4, 13):
                ln_base = ratchet.estimate_ln_base(p_m, D, locks, multipliers)
                # Prefer base slightly BELOW u_target so multipliers sweep through [u_hat - sigma, u_hat]
                err = abs(ln_base - (u_target - 0.3))
                candidates.append((err, p_m, D, locks, ln_base))

    candidates.sort(key=lambda x: x[0])
    top_configs: List[Dict[str, object]] = []
    radius = (g_target // 2) + 120
    corridor_r = g_target // 2

    for err, p_m, D, locks, ln_base in candidates[:3]:
        surv = planner.get_surviving_core_offsets(p_m, D, radius)
        idx = ratchet.PRIMES_LADDER.index(p_m)
        lock_primes = ratchet.PRIMES_LADDER[idx + 1 : idx + 1 + locks]
        pairing, union_hits, floor_gap = planner.solve_bipartite_inner_tensor_state(
            surv, lock_primes, -corridor_r, corridor_r
        )
        top_configs.append(
            {
                "primorial_p": p_m,
                "odd_divisor": D,
                "shear_locks": locks,
                "lock_primes": lock_primes,
                "est_ln_base": round(ln_base, 3),
                "delta_vs_u_hat": round(ln_base - u_target, 3),
                "bipartite_union_hits": union_hits,
                "guaranteed_floor_gap": floor_gap,
                "phase_pairing": pairing,
            }
        )

    return {"horizon": horizon, "recommended_burau_configs": top_configs}


def main() -> None:
    parser = argparse.ArgumentParser(description="First-Incidence Normalized Curve -> Burau Wiring Bridge")
    parser.add_argument(
        "--map-csv",
        type=Path,
        default=HERE / "first_incidence_norm_lab" / "first_incidence_map.csv",
    )
    parser.add_argument("--outdir", type=Path, default=HERE / "first_incidence_norm_lab")
    parser.add_argument(
        "--max-p1-audit",
        type=int,
        default=1_000_000_000_000,
        help="Upper p1 bound for Bridge A de-collimation residual audit (default 1e12, fast <5s)",
    )
    parser.add_argument(
        "--plan-gaps",
        type=str,
        default="1586,1614,1620",
        help="Comma-separated open target even gaps for Bridge B Burau auto-sizing",
    )
    parser.add_argument("--multipliers", type=int, default=3_145_728)
    args = parser.parse_args()

    args.outdir.mkdir(parents=True, exist_ok=True)
    model = fit_normalized_curve_from_csv(args.map_csv)

    decoll_stats = run_decollimation_residual_audit(
        model, max_p1_audit=args.max_p1_audit, outdir=args.outdir
    )

    gap_plans = [
        plan_burau_target_for_gap(int(g), model, multipliers=args.multipliers)
        for g in args.plan_gaps.split(",")
        if g.strip()
    ]

    report = {
        "normalized_model": {
            "W_2S_slope": round(float(model["W_2S_slope"]), 5),
            "W_2S_intercept": round(float(model["W_2S_intercept"]), 5),
            "W_2S_rmse_nats": round(float(model["W_2S_rmse"]), 5),
            "W2_dyS_slope": round(float(model["W2_dyS_slope"]), 5),
            "W2_dyS_intercept": round(float(model["W2_dyS_intercept"]), 5),
            "W2_dyS_rmse_bits": round(float(model["W2_dyS_rmse"]), 5),
        },
        "bridge_A_decollimation_audit": decoll_stats,
        "bridge_B_burau_target_plans": gap_plans,
    }

    out_json = args.outdir / "burau_first_incidence_wiring_report.json"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()