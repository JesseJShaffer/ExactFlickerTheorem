#!/usr/bin/env python3
"""
v15_measure_constraints.py
Exact segmented-sieve measurement of (H1) cell-mean constant c1, (H2) Fano dispersion C = Var(S)/mu_S,
Cauchy-Schwarz 2nd-moment certification ratio R2, Laguerre-Samuelson floor LS2, and X(t) cancellation
tolerance across 9!..13! for all 6 mod-12 even species and variable primorial steps h = 12, 420, 4620.
"""
import csv
import json
import math
import os
import time
from pathlib import Path
import numpy as np


def simple_sieve(limit: int) -> np.ndarray:
    s = np.ones(limit + 1, dtype=np.bool_)
    s[:2] = False
    for i in range(2, math.isqrt(limit) + 1):
        if s[i]:
            s[i * i : limit + 1 : i] = False
    return np.flatnonzero(s)


def segmented_sieve(lo: int, hi: int, base_primes: np.ndarray) -> np.ndarray:
    lo = max(2, lo)
    if hi < lo:
        return np.zeros(0, dtype=np.bool_)
    is_p = np.ones(hi - lo + 1, dtype=np.bool_)
    lim = math.isqrt(hi)
    for p in base_primes:
        p = int(p)
        if p > lim:
            break
        start = max(p * p, ((lo + p - 1) // p) * p)
        if start <= hi:
            is_p[start - lo :: p] = False
    return is_p


def primes_in_range(lo: int, hi: int, base_primes: np.ndarray) -> np.ndarray:
    arr = segmented_sieve(lo, hi, base_primes)
    return np.flatnonzero(arr) + max(2, lo)


def worst_residue_mod_4620(e_mod12: int) -> int:
    for r in range(4620):
        if r % 12 == e_mod12 and r % 5 == 1 and r % 7 == 1 and r % 11 == 1:
            return r
    raise ValueError(f"No residue found for E ≡ {e_mod12} (mod 12)")


def analyze_cell(
    E0: int,
    stride: int,
    J: int,
    base_primes: np.ndarray,
    rail_filter=None,
) -> dict:
    E1 = E0 + stride * (J - 1)
    z = math.isqrt(E0 // 2) + 1
    b = (E0 - 3) // z
    Q = primes_in_range(z, b, base_primes)
    if rail_filter is not None:
        Q = Q[np.isin(Q % 12, rail_filter)]

    u_lo = int(E0 - Q[-1])
    u_hi = int(E1 - Q[0])
    u_isp = segmented_sieve(u_lo, u_hi, base_primes)

    S_vals = np.empty(J, dtype=np.int64)
    for t in range(J):
        Et = E0 + stride * t
        S_vals[t] = int(np.sum(u_isp[(Et - Q) - u_lo]))

    k = int(len(Q))
    mu_S = float(S_vals.mean())
    var_S = float(S_vals.var(ddof=0))
    sig_S = math.sqrt(var_S)
    lnE = math.log(E0)
    c1 = mu_S * (lnE ** 2) / z
    C_fano = var_S / mu_S if mu_S > 0 else float("inf")
    ls2 = mu_S - sig_S * math.sqrt(J - 1) if J > 1 else mu_S
    R2 = (mu_S ** 2) / (var_S * (J - 1)) if (J > 1 and var_S > 0) else float("inf")

    X_vals = k - S_vals
    M1 = int(X_vals.sum())
    M2 = int((X_vals * X_vals).sum())
    rel_spread_X = (J * M2 - M1 * M1) / (J * M2) if M2 > 0 else 0.0

    return {
        "E0": E0,
        "E1": E1,
        "stride": stride,
        "J": J,
        "z": z,
        "Q_size": k,
        "min_S": int(S_vals.min()),
        "max_S": int(S_vals.max()),
        "mu_S": round(mu_S, 6),
        "var_S": round(var_S, 6),
        "c1": round(c1, 6),
        "C_fano": round(C_fano, 6),
        "LS2": round(ls2, 6),
        "R2": round(R2, 6) if math.isfinite(R2) else "inf",
        "rel_spread_X": rel_spread_X,
        "certified": bool(ls2 > 0),
    }


def main():
    out_dir = Path("v15_constraints_out")
    out_dir.mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    # Supports exact segmented sieving up to 1.5 * 13! ~ 9.34e9 (sqrt ~ 96,650)
    base_primes = simple_sieve(105_000)
    rows = []

    # Sweep E02 across 9!..13! (20 disjoint cells per rung, strides 420 & 4620)
    r_e02 = worst_residue_mod_4620(2)
    for N_f in [9, 10, 11, 12, 13]:
        H = math.factorial(N_f)
        for stride in [420, 4620]:
            for cell_idx in range(20):
                base = int((1.05 + 0.02 * cell_idx) * H)
                E0 = (base // stride) * stride + (r_e02 % stride)
                z = math.isqrt(E0 // 2) + 1
                if stride >= z:
                    continue
                J = max(3, min(150, z // stride))
                if (J - 1) * stride >= z:
                    J -= 1
                for label, rf in [("E02_full", None), ("E02_R7_only", [7])]:
                    rec = analyze_cell(E0, stride, J, base_primes, rail_filter=rf)
                    rec.update({"rung": f"{N_f}!", "family": label, "cell_idx": cell_idx})
                    rows.append(rec)

    # All 6 species comparison at 12! and 13! (Subframe 1, stride=420 and 4620)
    for N_f in [12, 13]:
        H = math.factorial(N_f)
        base = int(1.125 * H)
        for emod in [0, 2, 4, 6, 8, 10]:
            rw = worst_residue_mod_4620(emod)
            for stride in [420, 4620]:
                E0 = (base // 4620) * 4620 + rw
                z = math.isqrt(E0 // 2) + 1
                J = max(3, min(150, z // stride))
                if (J - 1) * stride >= z:
                    J -= 1
                rec = analyze_cell(E0, stride, J, base_primes)
                rec.update({"rung": f"{N_f}!", "family": f"E{emod:02d}_6fam", "cell_idx": 0})
                rows.append(rec)

    csv_path = out_dir / "v15_constraint_ledger.csv"
    with csv_path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)

    summary = {}
    for key_rung in ["9!", "10!", "11!", "12!", "13!"]:
        for fam in ["E02_full", "E02_R7_only"]:
            for stride in [420, 4620]:
                sub = [r for r in rows if r["rung"] == key_rung and r["family"] == fam and r["stride"] == stride]
                if not sub:
                    continue
                summary[f"{key_rung}_{fam}_h{stride}"] = {
                    "cells": len(sub),
                    "pass": sum(1 for r in sub if r["certified"]),
                    "c1_min": min(r["c1"] for r in sub),
                    "c1_max": max(r["c1"] for r in sub),
                    "C_med": float(np.median([r["C_fano"] for r in sub])),
                    "C_max": max(r["C_fano"] for r in sub),
                    "LS2_min": min(r["LS2"] for r in sub),
                }

    json_path = out_dir / "v15_constraint_summary.json"
    json_path.write_text(json.dumps(summary, indent=2))
    print(f"Done in {time.time() - t0:.2f}s. Wrote {len(rows)} records to {csv_path} and {json_path}.")
    for k, v in summary.items():
        print(f"  {k:24s}: pass={v['pass']:2d}/{v['cells']:2d} | c1_min={v['c1_min']:.3f} | C_med={v['C_med']:.3f} (max={v['C_max']:.3f}) | min_LS2={v['LS2_min']:+7.2f}")


if __name__ == "__main__":
    main()