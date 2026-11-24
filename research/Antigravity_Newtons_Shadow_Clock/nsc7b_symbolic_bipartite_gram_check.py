#!/usr/bin/env python3
"""
Track NSC-7b: 100% LAG-FREE Symbolic Mean & Diagonal Gram Floor of the
Static Fourth-Root Bipartite Bound L_bip(t) on 8!, 9!, and 10!.

Computes purely from F (ZERO lag loop!):
  - Symbolic mean mu_bip = |F| * prod_{p in P_early}(1 - 1/p) * (1 - sum_{p in (z, sqrt]} 1/p + sum_{p in A, q in B, pq <= B} 1/(p*q))
  - Symbolic diagonal Gram variance (exact residue-histogram energy across P_early + P_late + bipartite edges A x B)
and compares directly against exact empirical mu, sd, ls2, m4, and min on 8!, 9!, and 10!!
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


def icbrt(n: int) -> int:
    c = int(round(n ** (1.0 / 3.0)))
    while (c + 1) ** 3 <= n:
        c += 1
    while c ** 3 > n:
        c -= 1
    return c


def analyze_bipartite_lagfree_gram(N: int, stride: int, phase: int, p_mask: np.ndarray, all_primes: list[int]) -> dict:
    H = math.factorial(N)
    D = H // N
    B_hi = H - 1
    B_primes = np.flatnonzero(p_mask[D + 1 : (H + 2) // 2 + 1]) + D + 1
    B_primes = B_primes[B_primes % 2 == 1].astype(np.int64)
    allE = np.arange(H + 2, H + D + 1, 2, dtype=np.int64)
    E = allE[allE % stride == phase]
    F = B_primes.copy()
    z_abs = 0
    odd_ps = [p for p in all_primes if 3 <= p <= math.isqrt(B_hi)]
    for p in odd_ps:
        if stride % p != 0 or int(E[0]) - int(B_primes[-1]) < p * p:
            break
        F = F[(int(E[0]) - F) % p != 0]
        z_abs += 1
    tail = odd_ps[z_abs:]
    L = len(E)

    # Exact fourth-root z = isqrt(isqrt(B_hi)) and cube-root c = icbrt(B_hi)
    z = math.isqrt(math.isqrt(B_hi))
    c = icbrt(B_hi)
    P_early = [p for p in tail if p <= z]
    A_mid = [p for p in odd_ps if z < p <= c]
    B_hi_ps = [p for p in odd_ps if c < p <= math.isqrt(B_hi)]
    P_late = A_mid + B_hi_ps

    # --- 100% LAG-FREE SYMBOLIC MEAN & SINGULAR-SERIES-CORRECTED BUCHSTAB ESTIMATE ---
    dens_early = 1.0
    for p in P_early:
        dens_early *= (1.0 - 1.0 / p)
    nF = len(F)
    E_mid = (int(E[0]) + int(E[-1])) // 2

    # Note: for a fixed lower prime a in F, E - a is roughly uniform in [E_mid - a_max, E_mid - a_min],
    # and every prime p in P_late divides E - a with frequency ~ (len(F_p)/nF) / p,
    # while every bipartite pair (p, q) in A_mid x B_hi divides E - a with frequency ~ (len(F_{pq})/nF) / (p*q)
    # ONLY for mirrors >= p*q (here all mirrors >= I_lo ~ H/2, and pq <= B_hi; when pq > mirror it can't divide,
    # actually pq <= E_mid - a gives exact guarded fraction!).
    sum_inv_p = 0.0
    for p in P_late:
        Fp = F[F <= E_mid - p * p]
        sum_inv_p += (len(Fp) / nF) / p

    sum_inv_pq = 0.0
    for p in A_mid:
        for q in B_hi_ps:
            pq = p * q
            if pq > B_hi:
                break
            # Count mirrors in [E_mid - a_max, E_mid - a_min] >= pq (actually pq divides m >= pq!)
            # Since m >= E_mid - F[-1], if pq <= E_mid - F[-1] all F eligible, else F <= E_mid - pq!
            # Wait: m = E - a is ALWAYS divisible by pq only if m >= pq, and for p,q in A x B, pq <= c*sqrt(B) ~ B^{5/6},
            # so almost all mirrors satisfy m >= pq (and guard p^2, q^2 <= m is automatic since q <= sqrt(B) and m >= H/2 > B/2? Wait: q^2 can exceed H/2!).
            guard = max(pq, q * q)
            Fpq = F[F <= E_mid - guard]
            if len(Fpq) > 0:
                sum_inv_pq += (len(Fpq) / nF) / pq

    sym_factor = 1.0 - sum_inv_p + sum_inv_pq
    sym_mu_bip = nF * dens_early * sym_factor

    # Symbolic diagonal variance: P_early terms scaled by sym_factor + P_late terms (with bipartite reduction factor!)
    # Notice: each p in A_mid has net effective weight (1 - sum_{q in B} 1/q) in L_bip!
    # And each q in B_hi has net effective weight (1 - sum_{p in A} 1/p) in L_bip!
    # THAT'S WHY L_bip HAS MUCH LOWER VARIANCE THAN RAW G0.5!!
    sum_inv_A = sum(1.0 / p for p in A_mid)
    sum_inv_B = sum(1.0 / q for q in B_hi_ps)
    var_sym = 0.0
    for p in P_early:
        hist = np.bincount(F % p, minlength=p).astype(np.float64)
        scale = (dens_early / (1.0 - 1.0 / p)) * sym_factor
        var_sym += (scale ** 2) * float(np.mean((hist - nF / p) ** 2))
    for p in A_mid:
        Fp = F[F <= E_mid - p * p]
        if len(Fp) > 0:
            hist = np.bincount(Fp % p, minlength=p).astype(np.float64)
            eff_w = dens_early * (1.0 - sum_inv_B)
            var_sym += (eff_w ** 2) * float(np.mean((hist - len(Fp) / p) ** 2))
    for q in B_hi_ps:
        Fq = F[F <= E_mid - q * q]
        if len(Fq) > 0:
            hist = np.bincount(Fq % q, minlength=q).astype(np.float64)
            eff_w = dens_early * (1.0 - sum_inv_A)
            var_sym += (eff_w ** 2) * float(np.mean((hist - len(Fq) / q) ** 2))
    # Plus independent pair-channel fluctuation ~ (dens_early * nF) * sum_inv_pq (Poisson shot-noise of pq hits!)
    # Actually pq hits fluctuate by ~ nF * dens_early * sum_inv_pq across lags, which is small (~200-2000 vs 200,000), add it cleanly!
    var_pq_shot = nF * dens_early * sum_inv_pq
    var_sym_total = var_sym + var_pq_shot
    sd_sym = math.sqrt(var_sym_total)
    sym_ls2 = int(math.floor(sym_mu_bip - math.sqrt(max(0, L - 1) * var_sym_total)))

    # --- EXACT EMPIRICAL AUDIT ---
    rough = np.ones(H, dtype=bool)
    rough[:2] = False
    for p in all_primes:
        if p > z:
            break
        rough[p * p :: p] = False
    nA_arr = np.zeros(H, dtype=np.int16)
    nB_arr = np.zeros(H, dtype=np.int16)
    for p in A_mid:
        nA_arr[p * p :: p] += 1
    for q in B_hi_ps:
        nB_arr[q * q :: q] += 1

    bip_vals = np.empty(L, dtype=np.int64)
    act_vals = np.empty(L, dtype=np.int64)
    for i, et in enumerate(E):
        m = int(et) - F
        rm = m[rough[m]]
        a = nA_arr[rm].astype(np.int64)
        b = nB_arr[rm].astype(np.int64)
        bip_vals[i] = len(rm) - int((a + b).sum()) + int((a * b).sum())
        act_vals[i] = int(np.count_nonzero(p_mask[m]))
        assert bip_vals[i] <= act_vals[i]

    emp_mu = float(bip_vals.mean())
    emp_var = float(np.var(bip_vals.astype(np.float64)))
    emp_sd = math.sqrt(emp_var)
    emp_min = int(bip_vals.min())
    emp_ls2 = min(emp_min, int(math.ceil(emp_mu - math.sqrt(max(0, L - 1) * emp_var) - 1e-12)))

    return {
        "N": N, "stride": stride, "phase": phase, "L": L, "z": z, "c": c,
        "sym_mu": round(sym_mu_bip, 1), "emp_mu": round(emp_mu, 1),
        "sym_sd": round(sd_sym, 1), "emp_sd": round(emp_sd, 1),
        "var_ratio_emp_over_sym": round(emp_var / var_sym_total, 4),
        "sym_ls2": sym_ls2, "emp_ls2": emp_ls2, "emp_min": emp_min, "act_min": int(act_vals.min()),
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    p_mask = sieve(math.factorial(10))
    all_primes = [int(p) for p in np.flatnonzero(p_mask)]
    rows = []
    for N, h, ph in [(8, 210, 32), (9, 210, 92), (9, 2310, 92), (10, 2310, 268), (10, 30030, 268)]:
        r = analyze_bipartite_lagfree_gram(N, h, ph, p_mask, all_primes)
        rows.append(r)
        print(
            f"{N}! h={h:5d} ph={ph:4d} L={r['L']:3d} (z={r['z']:2d},c={r['c']:3d}) | "
            f"mu: sym={r['sym_mu']:7.1f} emp={r['emp_mu']:7.1f} | "
            f"sd: sym={r['sym_sd']:5.1f} emp={r['emp_sd']:5.1f} (var_r={r['var_ratio_emp_over_sym']}) | "
            f"LAG-FREE sym_ls2={r['sym_ls2']:+6d} emp_ls2={r['emp_ls2']:+6d} min={r['emp_min']:4d} (act={r['act_min']:4d})",
            flush=True,
        )
    out_path = out_dir / "nsc7b_results.json"
    out_path.write_text(json.dumps({"elapsed_s": round(time.monotonic() - t0, 2), "cases": rows}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
