#!/usr/bin/env python3
"""
Track NSC-2b: 100% LAG-FREE Symbolic G0.5 (z_4 ~ H^{1/4}) Mean & Diagonal Gram Variance Floor.

Tests whether applying F7-F13 diagonal Gram orthogonality DIRECTLY to the G0.5 (z_4-screened)
carrier produces a 100% LAG-FREE Laguerre-Samuelson lower bound:
    mu_G05 - sqrt((L - 1) * Var_G05) > 0
without looping over individual targets E_t!

Key idea:
  For a phase branch E_t = E_0 + h*t (0 <= t < L) with primes <= P_n already absorbed into F:
  Let z_4 be the G0.5 cutoff (product of 4 next primes > H - 1).
  Let P_early = {p prime : P_n < p <= z_4} (remaining small primes not yet absorbed into h)
  and P_late  = {p prime : z_4 < p <= sqrt(H - 1)}.
  For each target t, the G0.5 raw lower bound is:
      G05_raw(t) = |T_{z4}(t)| - sum_{p in P_late} |{a in T_{z4}(t) : p | E_t - a}|.
  Because T_{z4}(t) filters out primes in P_early, when h absorbs ALL primes <= z_4
  (i.e. z_4 <= P_n, so P_early = empty!), F itself IS T_{z4}(t) for EVERY lag t!
  Wait: CHECK THAT!!
    - At N = 8  (H = 40,320):    z_4 = 7   -> h = 210   = 7#   ALREADY ABSORBS ALL p <= z_4!!
    - At N = 9  (H = 362,880):   z_4 = 17  -> h = 510510 absorbs all, OR at h = 2310 only {13, 17} remain in P_early!
    - At N = 10 (H = 3,628,800): z_4 = 31  -> P_early = {13, 17, 19, 23, 29, 31} at h = 2310!
  Even when P_early is NON-EMPTY, every lag t has:
    - Exact symbolic average rough-bank size E_t[|T_{z4}(t)|] ~ |F| * prod_{p in P_early} (1 - 1/p)
    - Exact symbolic average late-strike sum E_t[S1_late(t)] ~ E_t[|T_{z4}|] * sum_{q in P_late} 1/q
    - Exact symbolic diagonal variance from P_early + P_late!
  This script compares the 100% lag-free symbolic G0.5 mean & diagonal variance against
  the exact empirical G0.5 mean, variance, and Laguerre-Samuelson floor across N = 7..10!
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


def analyze_g05_symbolic_gram(N: int, stride: int, phase: int, prime: np.ndarray) -> dict:
    H = math.factorial(N)
    D = H // N
    B = np.flatnonzero(prime[D + 1 : (H + 2) // 2 + 1]) + D + 1
    B = B[B % 2 == 1].astype(np.int64)
    allE = np.arange(H + 2, H + D + 1, 2, dtype=np.int64)
    E = allE[allE % stride == phase]
    ps = [int(p) for p in np.flatnonzero(prime[: math.isqrt(H - 1) + 1]) if p > 2]
    F = B.copy()
    z_abs = 0
    for p in ps:
        if stride % p != 0 or E[0] - B[-1] < p * p:
            break
        F = F[(E[0] - F) % p != 0]
        z_abs += 1
    absorbed = ps[:z_abs]
    tail = ps[z_abs:]
    L = len(E)

    # G0.5 cutoff z_4
    z4 = 2
    for idx_p in range(len(ps) - 3):
        if ps[idx_p] * ps[idx_p + 1] * ps[idx_p + 2] * ps[idx_p + 3] > H - 1:
            z4 = ps[idx_p - 1] if idx_p > 0 else 2
            break
    P_early = [p for p in tail if p <= z4]
    P_late = [p for p in tail if p > z4]

    # --- 100% LAG-FREE SYMBOLIC G0.5 ESTIMATES ---
    # Survival density across P_early: prod_{p in P_early} (1 - 1/p)
    dens_early = 1.0
    for p in P_early:
        dens_early *= (1.0 - 1.0 / p)
    nF = len(F)
    # Exact prime-harmonic weight of P_late (guarded average)
    sum_inv_late = 0.0
    var_late_diag = 0.0
    E_mid = int((int(E[0]) + int(E[-1])) // 2)
    for q in P_late:
        Fq = F[F <= E_mid - q * q]
        frac_q = len(Fq) / nF if nF > 0 else 0.0
        sum_inv_late += frac_q / q
        if len(Fq) > 0:
            hist = np.bincount(Fq % q, minlength=q).astype(np.float64)
            # Each q-strike survives P_early with probability dens_early
            var_late_diag += (dens_early ** 2) * float(np.mean((hist - len(Fq) / q) ** 2))

    # Variance of |T_{z4}(t)| induced by P_early residue histograms:
    # Changing residue mod p in P_early shifts |T_{z4}| by roughly (dens_early / (1 - 1/p)) * (R_p(r) - nF/p),
    # which in G05_raw = |T_{z4}| * (1 - sum_inv_late) scales by (1 - sum_inv_late)!
    var_early_diag = 0.0
    for p in P_early:
        hist = np.bincount(F % p, minlength=p).astype(np.float64)
        scale_p = (dens_early / (1.0 - 1.0 / p)) * (1.0 - sum_inv_late)
        var_early_diag += (scale_p ** 2) * float(np.mean((hist - nF / p) ** 2))

    mu_T_sym = nF * dens_early
    mu_raw_sym = mu_T_sym * (1.0 - sum_inv_late)
    var_raw_sym = var_early_diag + var_late_diag
    sd_raw_sym = math.sqrt(var_raw_sym)
    ls2_raw_sym = int(math.floor(mu_raw_sym - math.sqrt(max(0, L - 1) * var_raw_sym)))

    # --- EMPIRICAL AUDIT ON THE EXACT BRANCH ---
    rough_z4 = np.ones(H, dtype=bool)
    rough_z4[:2] = False
    for p in [2] + [q for q in ps if q <= z4]:
        rough_z4[p * p :: p] = False
    omega_late = np.zeros(H, dtype=np.int16)
    for q in P_late:
        omega_late[q * q :: q] += 1

    raw_vals = np.empty(L, dtype=np.int64)
    T_vals = np.empty(L, dtype=np.int64)
    for i, et in enumerate(E):
        m = int(et) - F
        rm = m[rough_z4[m]]
        T_vals[i] = len(rm)
        raw_vals[i] = len(rm) - int(omega_late[rm].sum())

    emp_mu = float(raw_vals.mean())
    emp_var = float(np.var(raw_vals.astype(np.float64)))
    emp_sd = math.sqrt(emp_var)
    emp_min = int(raw_vals.min())
    emp_ls2 = min(emp_min, int(math.ceil(emp_mu - math.sqrt(max(0, L - 1) * emp_var) - 1e-12)))

    return {
        "N": N,
        "stride": stride,
        "phase": phase,
        "L": L,
        "bank": nF,
        "z4": z4,
        "P_early": P_early,
        "n_P_late": len(P_late),
        "sum_inv_late": round(sum_inv_late, 4),
        "sym_mu_raw": round(mu_raw_sym, 2),
        "emp_mu_raw": round(emp_mu, 2),
        "sym_sd_raw": round(sd_raw_sym, 2),
        "emp_sd_raw": round(emp_sd, 2),
        "var_ratio_emp_over_sym": round(emp_var / var_raw_sym, 4) if var_raw_sym > 0 else None,
        "sym_ls2_raw": ls2_raw_sym,
        "emp_ls2_raw": emp_ls2,
        "emp_min_raw": emp_min,
        "exact_z4_absorbed": len(P_early) == 0,
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    prime = sieve(math.factorial(10))

    cases = [
        (7, 30, 2),
        (7, 210, 2),
        (8, 210, 32),
        (8, 210, 206),
        (9, 210, 92),
        (9, 2310, 92),
        (9, 30030, 92),
        (10, 2310, 268),
        (10, 30030, 268),
    ]
    rows = []
    for N, h, ph in cases:
        r = analyze_g05_symbolic_gram(N, h, ph, prime)
        rows.append(r)
        print(
            f"N={N:2d} h={h:5d} ph={ph:4d} L={r['L']:4d} z4={r['z4']:2d} early={len(r['P_early'])} | "
            f"mu: sym={r['sym_mu_raw']:7.1f} emp={r['emp_mu_raw']:7.1f} | "
            f"sd: sym={r['sym_sd_raw']:6.1f} emp={r['emp_sd_raw']:6.1f} (var_r={r['var_ratio_emp_over_sym']}) | "
            f"ls2: sym={r['sym_ls2_raw']:+6d} emp={r['emp_ls2_raw']:+6d} min={r['emp_min_raw']:5d}",
            flush=True,
        )

    out_path = out_dir / "nsc2b_results.json"
    out_path.write_text(json.dumps({"elapsed_s": round(time.monotonic() - t0, 2), "cases": rows}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
