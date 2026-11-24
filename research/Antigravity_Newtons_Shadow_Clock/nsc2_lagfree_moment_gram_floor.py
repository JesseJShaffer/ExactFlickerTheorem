#!/usr/bin/env python3
"""
Track NSC-2: Lag-Free Newton-Frozen Variance, F7-F13 Symbolic Gram Variance,
and Laguerre-Samuelson / Higher-Moment Floors Across N = 6..10.

Tests directly:
  1. Exact Laguerre-Samuelson 2nd-moment floor:
         min_t f(t) >= mu - sqrt((L - 1) * Var(f))
     and sharp 4th-moment / 6th-moment floors:
         min_t f(t) >= mu - (sum (f(t)-mu)^{2m} / (1 + (L-1)^{1-2m}))^{1/(2m)}
     across N = 6, 7, 8, 9, 10 and primorial strides h in {30, 210, 2310, 30030}
     for: (a) actual W(E_t) [theoretical ceiling of ANY moment method],
          (b) Newton-frozen raw shadow |F| - U(t),
          (c) Newton-frozen forest floor |F| - U(t) + C_T(t),
          (d) Square-Cutoff G0.5 (z_4 ~ B^{1/4}) forest floor.
  2. 100% LAG-FREE Symbolic Diagonal F7-F13 Gram Variance of U(t):
         mu_sym  = sum_{p > P_n} |F| / p
         var_sym = sum_{p > P_n} (1/p) * sum_{r=0}^{p-1} (R_p(r) - |F|/p)^2
     comparing var_sym directly against actual Var_t(U(t)) on clipped phase branches!
"""
from __future__ import annotations

import json
import math
import time
from pathlib import Path
import numpy as np


def sieve(n: int) -> np.ndarray:
    a = np.ones(n + 1, dtype=bool)
    a[:2] = False
    for p in range(2, math.isqrt(n) + 1):
        if a[p]:
            a[p * p :: p] = False
    return a


def moment_floors(vals: np.ndarray) -> dict:
    L = len(vals)
    v = vals.astype(np.float64)
    mu = float(v.mean())
    vmin = int(vals.min())
    if L <= 1:
        return {"L": L, "min": vmin, "mu": round(mu, 2), "sd": 0.0, "ls2": vmin, "m4": vmin, "m6": vmin}
    diff = v - mu
    var = float((diff * diff).mean())
    sd = math.sqrt(var)
    # Exact Laguerre-Samuelson 2nd-moment floor (strictly <= vmin!)
    ls2 = math.ceil(mu - math.sqrt((L - 1) * var) - 1e-12)
    # Exact 2m-th moment floor: sum |diff|^{2m} >= Delta^{2m} * (1 + (L-1)^{1-2m})
    s4 = float(np.sum(diff ** 4))
    m4 = math.ceil(mu - (s4 / (1.0 + (L - 1) ** (-3))) ** 0.25 - 1e-12)
    s6 = float(np.sum(diff ** 6))
    m6 = math.ceil(mu - (s6 / (1.0 + (L - 1) ** (-5))) ** (1.0 / 6.0) - 1e-12)
    # Guard float rounding
    ls2 = min(ls2, vmin)
    m4 = min(m4, vmin)
    m6 = min(m6, vmin)
    return {
        "L": L,
        "min": vmin,
        "mu": round(mu, 2),
        "sd": round(sd, 3),
        "cv_ratio_times_sqrtL": round((sd * math.sqrt(L - 1)) / mu, 4) if mu > 0 else None,
        "ls2": int(ls2),
        "m4": int(m4),
        "m6": int(m6),
    }


def symbolic_diagonal_gram(F: np.ndarray, tail: list[int], E_lo: int, E_hi: int) -> dict:
    """100% lag-free symbolic mean & diagonal F7-F13 Gram variance of raw strikes U(t) across primes p in tail."""
    nF = len(F)
    mu_unclipped = 0.0
    mu_guard_lo = 0.0
    mu_guard_hi = 0.0
    var_diag = 0.0
    for p in tail:
        # Guarded active subset of F at worst-case E_hi (upper bound on mean) and E_lo (lower bound)
        F_hi = F[F <= E_hi - p * p]
        F_lo = F[F <= E_lo - p * p]
        mu_unclipped += nF / p
        mu_guard_hi += len(F_hi) / p
        mu_guard_lo += len(F_lo) / p
        if len(F_hi) > 0:
            hist = np.bincount(F_hi % p, minlength=p).astype(np.float64)
            mean_r = len(F_hi) / p
            var_diag += float(np.mean((hist - mean_r) ** 2))
    return {
        "mu_U_unclipped": round(mu_unclipped, 2),
        "mu_U_guard_range": [round(mu_guard_lo, 2), round(mu_guard_hi, 2)],
        "var_diag_gram": round(var_diag, 2),
        "sd_diag_gram": round(math.sqrt(var_diag), 3),
    }


def analyze_branch(N: int, stride: int, phase: int, prime: np.ndarray):
    H = math.factorial(N)
    D = H // N
    B = np.flatnonzero(prime[D + 1 : (H + 2) // 2 + 1]) + D + 1
    B = B[B % 2 == 1].astype(np.int64)
    allE = np.arange(H + 2, H + D + 1, 2, dtype=np.int64)
    E = allE[allE % stride == phase]
    ps = [int(p) for p in np.flatnonzero(prime[: math.isqrt(H - 1) + 1]) if p > 2]
    F = B.copy()
    z = 0
    for p in ps:
        if stride % p != 0 or E[0] - B[-1] < p * p:
            break
        F = F[(E[0] - F) % p != 0]
        z += 1
    tail = ps[z:]
    L = len(E)

    # Exact strike counts via array lookup up to H
    raw_arr = np.zeros(H, dtype=np.int16)
    for p in tail:
        raw_arr[p * p :: p] += 1
    path_arr = np.zeros(H, dtype=np.int16)
    star_arr = np.zeros(H, dtype=np.int16)
    if len(tail) >= 2:
        p0 = tail[0]
        for i in range(len(tail) - 1):
            p, q = tail[i], tail[i + 1]
            if p * q < H:
                s = max(p * p, q * q)
                first = ((s + p * q - 1) // (p * q)) * (p * q)
                if first < H:
                    path_arr[first :: p * q] += 1
        for q in tail[1:]:
            if p0 * q < H:
                s = max(p0 * p0, q * q)
                first = ((s + p0 * q - 1) // (p0 * q)) * (p0 * q)
                if first < H:
                    star_arr[first :: p0 * q] += 1

    # G0.5 (z_4 ~ H^{1/4}) exact depth-3 setup
    z4 = 2
    for idx_p, p in enumerate(ps):
        if idx_p + 4 <= len(ps):
            if ps[idx_p] * ps[idx_p + 1] * ps[idx_p + 2] * ps[idx_p + 3] > H - 1:
                z4 = ps[idx_p - 1] if idx_p > 0 else 2
                break
    late_g05 = [p for p in ps if p > z4]
    rough_z4 = np.ones(H, dtype=bool)
    rough_z4[:2] = False
    for p in [2] + [q for q in ps if q <= z4]:
        rough_z4[p * p :: p] = False
    omega_late = np.zeros(H, dtype=np.int16)
    for p in late_g05:
        omega_late[p * p :: p] += 1
    gpath = np.zeros(H, dtype=np.int16)
    gstar = np.zeros(H, dtype=np.int16)
    if len(late_g05) >= 2:
        gp0 = late_g05[0]
        for i in range(len(late_g05) - 1):
            p, q = late_g05[i], late_g05[i + 1]
            if p * q < H:
                gpath[p * q :: p * q] += 1
        for q in late_g05[1:]:
            if gp0 * q < H:
                gstar[gp0 * q :: gp0 * q] += 1

    W_vals = np.empty(L, dtype=np.int64)
    U_vals = np.empty(L, dtype=np.int64)
    raw_lb_vals = np.empty(L, dtype=np.int64)
    forest_lb_vals = np.empty(L, dtype=np.int64)
    g05_for_vals = np.empty(L, dtype=np.int64)

    for idx_t, et in enumerate(E):
        m = int(et) - F
        W_vals[idx_t] = int(np.count_nonzero(prime[m]))
        u = int(raw_arr[m].sum())
        U_vals[idx_t] = u
        raw_lb_vals[idx_t] = len(F) - u
        cred = max(int(path_arr[m].sum()), int(star_arr[m].sum()))
        forest_lb_vals[idx_t] = len(F) - u + cred
        rm = m[rough_z4[m]]
        g05_for_vals[idx_t] = len(rm) - int(omega_late[rm].sum()) + max(int(gpath[rm].sum()), int(gstar[rm].sum()))

    sym = symbolic_diagonal_gram(F, tail, int(E[0]), int(E[-1]))
    emp_var_U = float(np.var(U_vals.astype(np.float64)))
    sym["emp_var_U"] = round(emp_var_U, 2)
    sym["emp_sd_U"] = round(math.sqrt(emp_var_U), 3)
    sym["var_ratio_emp_over_diag"] = round(emp_var_U / sym["var_diag_gram"], 4) if sym["var_diag_gram"] > 0 else None
    sym["lagfree_sym_ls2_raw"] = int(math.floor(len(F) - sym["mu_U_guard_range"][1] - math.sqrt(max(0, L - 1) * sym["var_diag_gram"])))

    return {
        "N": N,
        "stride": stride,
        "phase": phase,
        "L": L,
        "bank": len(F),
        "z4": z4,
        "actual_W": moment_floors(W_vals),
        "raw_newton": moment_floors(raw_lb_vals),
        "forest_newton": moment_floors(forest_lb_vals),
        "g05_forest": moment_floors(g05_for_vals),
        "symbolic_gram": sym,
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    maxH = math.factorial(10)
    prime = sieve(maxH)

    # Test ladder N=6..10 across progressively frozen primorial strides!
    cases = [
        (6, 30, 2),
        (7, 30, 2),
        (7, 210, 2),
        (8, 210, 32),
        (8, 210, 206),
        (9, 210, 92),
        (9, 2310, 92),
        (10, 210, 206),
        (10, 2310, 268),
        (10, 30030, 268),
    ]

    results = []
    for N, stride, phase in cases:
        res = analyze_branch(N, stride, phase, prime)
        results.append(res)
        w = res["actual_W"]
        fn = res["forest_newton"]
        g5 = res["g05_forest"]
        sg = res["symbolic_gram"]
        print(
            f"N={N:2d} h={stride:5d} ph={phase:4d} L={res['L']:4d} | "
            f"W: min={w['min']:5d} ls2={w['ls2']:6d} m4={w['m4']:6d} (sd*sqL/mu={w['cv_ratio_times_sqrtL']}) | "
            f"For: min={fn['min']:5d} ls2={fn['ls2']:6d} m4={fn['m4']:6d} | "
            f"G05: min={g5['min']:5d} ls2={g5['ls2']:6d} m4={g5['m4']:6d} | "
            f"Gram var_emp/diag={sg['var_ratio_emp_over_diag']}",
            flush=True,
        )

    out_path = out_dir / "nsc2_results.json"
    out_path.write_text(json.dumps({"elapsed_s": round(time.monotonic() - t0, 2), "cases": results}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
