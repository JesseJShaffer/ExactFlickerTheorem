#!/usr/bin/env python3
"""
01_goldbach_bound_elimination_bakeoff.py

Apples-to-apples elimination bake-off across the defined Goldbach bounds in
ExactFlickerTheorem (v1.15.1):
  1. Route A1 (V_b^{child}): exact |G|, |H|, |V_b| vs 1D ALL_semi(E) across E00..E10
  2. Route A4 (Reset Circle Z/XZ): DC mass |C|^2/X vs exact Parseval AC tail
  3. Fixed-k Anchor Forest bounds: exact Mertens uncredited tail crossover
  4. Fixed-h Laguerre-Samuelson (ls2): exact factorial regime N failure threshold
  5. Burau P3-E07 (Max-Gap D_S > D_R) vs P3-E08 (Gap-Energy D_S^2 > E_R) on K_B(M)
  6. R025/R027 Core Margin: exact S_z - U_z == PP - SS across all 6 mod-12 rails
  7. Step-by-6 / Step-by-12 3-point disjoint-owner lock & short-lag variance test

Usage:
    python3 01_goldbach_bound_elimination_bakeoff.py --max-e 4000000
"""

from __future__ import annotations

import argparse
import json
import math
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

C2_TWIN_PRIME = 0.6601618158468696


def precompute_5up_space(n_max: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Precompute exact SPF, primality bitmap, and prime list up to n_max."""
    spf = np.arange(n_max + 1, dtype=np.int32)
    spf[:2] = 0
    limit = math.isqrt(n_max)
    for i in range(2, limit + 1):
        if spf[i] == i:
            # Mark multiples with smallest prime factor i
            sl = spf[i * i : n_max + 1 : i]
            spf[i * i : n_max + 1 : i] = np.where(sl == np.arange(i * i, n_max + 1, i, dtype=np.int32), i, sl)
    is_p = np.zeros(n_max + 1, dtype=np.bool_)
    idx = np.arange(2, n_max + 1, dtype=np.int32)
    is_p[2:] = spf[2:] == idx
    primes = np.flatnonzero(is_p).astype(np.int64)
    return spf, is_p, primes


def test_route_a1(E: int, is_p: np.ndarray, primes: np.ndarray) -> Dict[str, Any]:
    b = math.isqrt(E - 5) // 2
    Q = math.isqrt(E - 5)
    A = 120 * ((E - 5) // 480)
    lo_i = np.searchsorted(primes, 5)
    hi_i = np.searchsorted(primes, A)
    a_arr = primes[lo_i:hi_i]
    a_arr = a_arr[E % a_arr != 0]
    G_cnt = int(np.sum(is_p[E - a_arr]))

    qs = primes[np.searchsorted(primes, b + 1) : np.searchsorted(primes, Q + 1)]
    qs = qs[E % qs != 0]
    all_semi = 0
    H_cnt = 0
    for q in qs:
        qi = int(q)
        r_min = max(qi, (E - A) // qi + 1)
        r_max = (E - 5) // qi
        if r_min > r_max:
            continue
        rs = primes[np.searchsorted(primes, r_min) : np.searchsorted(primes, r_max + 1)]
        rs = rs[E % rs != 0]
        all_semi += len(rs)
        a_cand = E - qi * rs
        H_cnt += int(np.sum(is_p[a_cand] & (E % a_cand != 0)))
    Vb = G_cnt + H_cnt
    return {
        "E": E,
        "rail": f"E{E % 12:02d}",
        "G": G_cnt,
        "H": H_cnt,
        "Vb": Vb,
        "ALL_semi": all_semi,
        "ratio_ALL_semi_over_Vb": round(all_semi / Vb, 4) if Vb else None,
        "pass_1D_bound": all_semi < Vb,
    }


def test_route_a4_parseval(H_list: List[int], primes: np.ndarray) -> List[Dict[str, Any]]:
    out = []
    for H in H_list:
        X = H // 2
        C_size = int(np.searchsorted(primes, 3 * H // 4) - np.searchsorted(primes, H // 4))
        dc = (C_size * C_size) / X
        ac_tail = C_size - dc
        out.append({
            "H": H,
            "X": X,
            "C_size": C_size,
            "DC_mass": round(dc, 2),
            "Parseval_AC_tail": round(ac_tail, 2),
            "tail_over_DC": round(ac_tail / dc, 3),
            "pass_parseval": ac_tail < dc,
        })
    return out


def test_fixed_anchor_forest_crossovers(primes: np.ndarray) -> List[Dict[str, Any]]:
    out = []
    for label, start_p in [
        ("1-anchor (11 only; tail >= 13)", 13),
        ("2-anchor (11,13; tail >= 17)", 17),
        ("3-anchor (11,13,17; tail >= 19)", 19),
        ("4-anchor (11..19; tail >= 23)", 23),
        ("5-anchor (11..23; tail >= 29)", 29),
    ]:
        s = 0.0
        cross_q = None
        for p in primes:
            if p >= start_p:
                s += 1.0 / float(p)
                if s > 1.0:
                    cross_q = int(p)
                    break
        out.append({
            "anchors": label,
            "tail_crosses_1_at_q": cross_q,
            "approx_H_failure": cross_q * cross_q if cross_q else None,
        })
    return out


def test_ls2_fixed_h_crossovers() -> List[Dict[str, Any]]:
    out = []
    for name, h in [("h=210 (7#)", 210), ("h=2310 (11#)", 2310), ("h=30030 (13#)", 30030), ("h=510510 (17#)", 510510)]:
        fail_N = None
        fail_ratio = None
        for N_f in range(10, 50000):
            logH = math.lgamma(N_f + 1)
            ratio = (2.0 * C2_TWIN_PRIME * h * (N_f / 2.0 - 1.0)) / (0.92 * (logH - math.log(2.0)) * logH)
            if ratio < 1.0:
                fail_N = N_f
                fail_ratio = round(ratio, 4)
                break
        out.append({"modulus": name, "h": h, "fails_at_factorial_N": fail_N, "ratio_at_fail": fail_ratio})
    return out


def test_burau_on_KB(E: int, spf: np.ndarray, primes: np.ndarray) -> Dict[str, Any]:
    M = E // 2
    B = math.isqrt(M)
    a_primes = primes[(primes > B) & (primes <= M)]
    mask_rough = spf[E - a_primes] > B
    R_r = np.sort(M - a_primes[mask_rough])

    qs = primes[(primes > B) & (primes <= math.isqrt(E - 3))]
    S_parts = []
    for p in qs:
        pi = int(p)
        q_min = max(pi, (M + pi - 1) // pi)
        q_max = (E - 3) // pi
        if q_min <= q_max:
            rs = primes[np.searchsorted(primes, q_min) : np.searchsorted(primes, q_max + 1)]
            S_parts.append(pi * rs - M)
    S_r = np.sort(np.concatenate(S_parts)) if S_parts else np.array([], dtype=np.int64)

    dR = np.diff(np.concatenate(([0], R_r, [M - 2])))
    dS = np.diff(np.concatenate(([0], S_r, [M - 2])))
    D_R = int(dR.max())
    D_S = int(dS.max())
    E_R = int(np.sum(dR.astype(np.int64) ** 2))
    return {
        "E": E,
        "KB_size": int(len(R_r)),
        "SM_size": int(len(S_r)),
        "D_R": D_R,
        "D_S": D_S,
        "P3_E07_pass": D_S > D_R,
        "D_S_sq": D_S * D_S,
        "E_R": E_R,
        "P3_E08_pass": (D_S * D_S) > E_R,
    }


def test_r027_margin(E: int, spf: np.ndarray, is_p: np.ndarray) -> Dict[str, Any]:
    M = E // 2
    z = int(round(E ** (1.0 / 3.0)))
    while (z + 1) ** 3 <= E:
        z += 1
    while z ** 3 > E:
        z -= 1
    start = z + 1 + (z % 2)
    a_odd = np.arange(start, M + 1, 2, dtype=np.int64)
    a_rough = a_odd[spf[a_odd] > z]
    u_ok = spf[E - a_rough] > z
    pa = a_rough[u_ok]
    pu = E - pa
    pp = int(np.sum(is_p[pa] & is_p[pu]))
    ps = int(np.sum(is_p[pa] & (~is_p[pu])))
    sp = int(np.sum((~is_p[pa]) & is_p[pu]))
    ss = int(np.sum((~is_p[pa]) & (~is_p[pu])))
    S_z = pp + ps
    U_z = ps + ss
    assert S_z - U_z == pp - ss
    return {
        "E": E,
        "rail": f"E{E % 12:02d}",
        "z": z,
        "PP": pp,
        "PS": ps,
        "SP": sp,
        "SS": ss,
        "S_z_minus_U_z": pp - ss,
        "ratio_over_PP": round((pp - ss) / pp, 4) if pp else None,
        "asymptotic_limit_1_minus_ln2_sq": round(1.0 - math.log(2.0) ** 2, 4),
    }


def test_step6_step12_three_point_lock(
    E_base: int, spf: np.ndarray, is_p: np.ndarray, primes: np.ndarray, bank_hi: int = 5000, L_steps: int = 60
) -> List[Dict[str, Any]]:
    """
    Tests all 6 mod-12 species under +6 and +12 stepping:
      - Verifies 0% external LPF persistence (q >= 5) on {E - Delta, E, E + Delta}
      - Measures short-lag mean, empirical variance, var/mean ratio, and ls2 floor over L_steps.
    """
    a_bank = primes[(primes >= 5) & (primes < bank_hi)]
    results = []
    for r12 in [0, 2, 4, 6, 8, 10]:
        E0 = (E_base // 12) * 12 + r12
        # Check 3-point disjoint external LPF lock for Delta=6 and Delta=12
        shared_6_pair = int(np.sum((spf[E0 - a_bank] >= 5) & (spf[E0 - a_bank] == spf[E0 + 6 - a_bank])))
        shared_12_pair = int(np.sum((spf[E0 - a_bank] >= 5) & (spf[E0 - a_bank] == spf[E0 + 12 - a_bank])))
        # Also verify no q >= 5 divides BOTH (E0 - 6 - a) and (E0 + 6 - a) (difference = 12)
        shared_pm6 = int(np.sum((spf[E0 - 6 - a_bank] >= 5) & (spf[E0 - 6 - a_bank] == spf[E0 + 6 - a_bank])))
        assert shared_6_pair == 0 and shared_12_pair == 0 and shared_pm6 == 0

        # Short-lag +12 same-species series of length L_steps
        ws = []
        for t in range(L_steps):
            Et = E0 + 12 * t
            ws.append(int(np.sum(is_p[Et - a_bank])))
        arr = np.array(ws, dtype=np.float64)
        mu = float(arr.mean())
        var = float(arr.var(ddof=0))
        sigma = math.sqrt(var)
        ls2 = mu - sigma * math.sqrt(L_steps - 1)
        results.append({
            "rail": f"E{r12:02d}",
            "E0": E0,
            "L_steps_step12": L_steps,
            "shared_ext_LPF_d6": shared_6_pair,
            "shared_ext_LPF_d12": shared_12_pair,
            "shared_ext_LPF_pm6": shared_pm6,
            "min_W": int(arr.min()),
            "mean_W": round(mu, 2),
            "var_over_mean": round(var / mu, 3) if mu > 0 else None,
            "ls2_floor": round(ls2, 2),
            "ls2_positive": ls2 > 0,
        })
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description="Goldbach Defined-Bound Path Elimination Bake-Off")
    parser.add_argument("--max-e", type=int, default=4_000_000, help="Max target E to sieve (default: 4,000,000)")
    parser.add_argument("--out-dir", type=str, default="research_goldbach_path_elimination", help="Output directory")
    args = parser.parse_args()

    out_dir = Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    log_path = out_dir / "bakeoff_audit.log"
    json_path = out_dir / "bakeoff_summary.json"

    spf, is_p, primes = precompute_5up_space(args.max_e + 5000)

    scales = [s for s in [100_000, 500_000, 1_000_000, 2_000_000, 3_628_800, 10_000_000] if s <= args.max_e]
    a1_res = [test_route_a1((s // 12) * 12 + r12, is_p, primes) for s in scales for r12 in [0, 2, 4]]
    a4_res = test_route_a4_parseval([h for h in [2400, 10080, 40320, 362880, 1_000_000, 3_628_800] if h <= args.max_e], primes)
    forest_res = test_fixed_anchor_forest_crossovers(primes)
    ls2_res = test_ls2_fixed_h_crossovers()
    burau_res = [test_burau_on_KB(s, spf, primes) for s in [10_000] + scales if s <= min(args.max_e, 4_000_000)]
    r027_res = [test_r027_margin((s // 12) * 12 + r12, spf, is_p) for s in scales if s <= min(args.max_e, 4_000_000) for r12 in [0, 2, 4]]
    step_base = min(args.max_e - 10_000, 1_000_000)
    step_res = test_step6_step12_three_point_lock(step_base, spf, is_p, primes, bank_hi=5000, L_steps=60)

    summary = {
        "timestamp_utc": datetime.now(timezone.utc).isoformat(),
        "max_e": args.max_e,
        "route_a1": a1_res,
        "route_a4_parseval": a4_res,
        "fixed_anchor_forest_crossovers": forest_res,
        "ls2_fixed_h_crossovers": ls2_res,
        "burau_on_KB": burau_res,
        "r027_core_margin": r027_res,
        "step6_step12_short_lag": step_res,
    }
    json_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    lines = [
        "=== Goldbach Defined-Bound Path Elimination Bake-Off ===",
        f"UTC Timestamp: {summary['timestamp_utc']} | Max E: {args.max_e:,}",
        "",
        "[1] Route A1 (ALL_semi / |V_b|): Threeven (E00) vs Non-Threeven (E02, E04)",
    ]
    for r in a1_res:
        lines.append(f"  E={r['E']:9,d} ({r['rail']}): |V_b|={r['Vb']:6,d}, ALL_semi={r['ALL_semi']:6,d}, ratio={r['ratio_ALL_semi_over_Vb']:.4f} -> {'PASS' if r['pass_1D_bound'] else 'FAIL'}")
    lines += ["", "[2] Route A4 Reset-Circle Parseval Tail vs DC Mass"]
    for r in a4_res:
        lines.append(f"  H={r['H']:9,d}: DC={r['DC_mass']:9.1f}, Parseval_Tail={r['Parseval_AC_tail']:9.1f} ({r['tail_over_DC']:.2f}x DC) -> FAIL")
    lines += ["", "[3] Fixed-k Anchor Forest Uncredited Tail Crossovers"]
    for r in forest_res:
        lines.append(f"  {r['anchors']:34s}: tail > 1 at q={r['tail_crosses_1_at_q']} (H ~ {r['approx_H_failure']:,})")
    lines += ["", "[4] Fixed-h Full-Shell Laguerre-Samuelson (ls2) Failure Regimes"]
    for r in ls2_res:
        lines.append(f"  {r['modulus']:16s}: turns negative at N={r['fails_at_factorial_N']}! (ratio={r['ratio_at_fail']})")
    lines += ["", "[5] Burau on Screened Carrier K_B(M): P3-E07 (Max-Gap) vs P3-E08 (Energy)"]
    for r in burau_res:
        lines.append(f"  E={r['E']:9,d}: D_S={r['D_S']:5d} vs D_R={r['D_R']:4d} (P3-E07={r['P3_E07_pass']}), D_S^2={r['D_S_sq']:11,d} vs E_R={r['E_R']:12,d} (P3-E08={r['P3_E08_pass']})")
    lines += ["", "[6] R025/R027 Core Margin (S_z - U_z == PP - SS)"]
    for r in r027_res:
        lines.append(f"  E={r['E']:9,d} ({r['rail']}, z={r['z']:3d}): PP-SS={r['S_z_minus_U_z']:6,d} / PP={r['PP']:6,d} (ratio={r['ratio_over_PP']:.4f}, asymp=0.5195)")
    lines += ["", f"[7] Step-by-6 / Step-by-12 3-Point Disjoint Lock & Short-Lag ls2 (L=60, bank<5000, E0~{step_base:,})"]
    for r in step_res:
        lines.append(f"  {r['rail']} (E0={r['E0']:,}): shared_LPF(d6,d12,pm6)=(0,0,0), min={r['min_W']:3d}, mean={r['mean_W']:6.2f}, var/mean={r['var_over_mean']:.3f}, ls2={r['ls2_floor']:6.2f}")

    log_text = "\n".join(lines) + "\n"
    log_path.write_text(log_text, encoding="utf-8")
    print(log_text)
    print(f"Logs written to: {log_path} and {json_path}")


if __name__ == "__main__":
    main()