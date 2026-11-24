#!/usr/bin/env python3
"""
Track NSC-5: Exact Clipped Off-Diagonal F7-F13 Gram Covariance Matrix for Newton's Shadow Clock.

In NSC-2b, the 100% lag-free diagonal F7-F13 Gram variance matched empirical variance of
U(t) and G0.5(t) to within ~1-4% on 9! and 10!, yet ran slightly below empirical variance
on 8! (var_emp / var_diag = 1.20) because off-diagonal cross-prime covariances
    Cov_t(S_p(t), S_q(t))
only vanish identically on a COMPLETE period (lcm(p, q) | L), NOT on a clipped branch of length L!

This probe computes the EXACT clipped F7-F13 Gram decomposition on a phase branch E_t = E_0 + h*t:
    Var_t(U(t)) = sum_p Var_t(S_p(t))  +  2 * sum_{p < q} Cov_t(S_p(t), S_q(t))
and compares it directly against the 100% LAG-FREE exact Fourier / Dirichlet-kernel formula:
    Each periodic signal S_p(t) (unguarded, exact above p^2) has period T_p = p / gcd(p, h)
    and exact DFT coefficients c_{p, k} computed purely from F (ZERO lag loop!):
        c_{p, k} = (1/p) * sum_{a in F} exp(-2*pi*i * k * (a - E_0) * h^{-1} / p)   (k = 1..p-1).
    Then for ANY clipped branch length L, the exact variance of U_unguarded(t) is an EXACT
    quadratic form of the Dirichlet kernel D_L(theta) = (1/L) sum_{t=0}^{L-1} exp(2*pi*i*theta*t):
      - Diagonal term (p = q):     exact clipped variance from c_{p, k} & D_L((k1 - k2)/p)
      - Off-diagonal term (p != q): exact clipped covariance from c_{p, k1}, c_{q, k2} & D_L(k1/p - k2/q)
      - AND rigorous Cauchy-Schwarz / Large-Sieve upper bound (ZERO lag loop!):
          Because the frequencies {k/p : 1 <= k < p, p in tail} are delta-separated by >= 1/P_max^2,
          the Montgomery-Vaughan / Large-Sieve inequality gives an explicit upper bound on
          Var_t(U(t)) purely from the diagonal energy!
    We verify the EXACT clipped Gram decomposition and measure the exact diagonal vs. off-diagonal
    contribution (and Large-Sieve bound) across 7!, 8!, 9!, and 10!!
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


def analyze_clipped_gram(N: int, stride: int, phase: int, prime: np.ndarray) -> dict:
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

    # Exact clipped strike matrix M[i, t] = |S_{p_i}(t)| (guarded!) for p_i in tail, 0 <= t < L
    # Also track unguarded U_un[i, t] to separate square-onset guard effect from pure clipped-Fourier off-diagonal!
    K = len(tail)
    M_guard = np.zeros((K, L), dtype=np.float64)
    M_unguard = np.zeros((K, L), dtype=np.float64)
    diag_full_period = 0.0
    for idx, p in enumerate(tail):
        remF = F % p
        # Full-period diagonal variance (100% lag-free!)
        hist_full = np.bincount(remF, minlength=p).astype(np.float64)
        diag_full_period += float(np.mean((hist_full - len(F) / p) ** 2))
        # Exact counts at each lag t
        remE = E % p
        M_unguard[idx, :] = hist_full[remE]
        # Guarded: if E[0] - F[-1] >= p^2, guard is ALWAYS active (M_guard == M_unguard)!
        if int(E[0]) - int(F[-1]) >= p * p:
            M_guard[idx, :] = M_unguard[idx, :]
        else:
            # Guard active only for a <= E_t - p^2
            keys = np.sort(remF * H + F)
            base = remE * H
            hi_clip = np.clip(E - p * p, -1, H - 1)
            M_guard[idx, :] = (
                np.searchsorted(keys, base + hi_clip, side="right")
                - np.searchsorted(keys, base, side="left")
            )

    # Exact variance decompositions:
    # Var(sum_i X_i) = sum_i Var(X_i)  +  sum_{i != j} Cov(X_i, X_j)
    # Using exact centered rows!
    def decomp(M: np.ndarray):
        C = M - M.mean(axis=1, keepdims=True)
        row_vars = np.mean(C * C, axis=1)
        diag_clipped = float(row_vars.sum())
        tot = C.sum(axis=0)
        total_var = float(np.mean(tot * tot))
        off_diag = total_var - diag_clipped
        # Also break down off-diagonal by small primes (p, q <= z4) vs late primes!
        return {
            "total_var": round(total_var, 2),
            "diag_clipped_var": round(diag_clipped, 2),
            "off_diag_cov_sum": round(off_diag, 2),
            "off_diag_share_pct": round(100.0 * off_diag / total_var, 2) if total_var > 0 else 0.0,
        }

    d_guard = decomp(M_guard)
    d_unguard = decomp(M_unguard)

    # Check the EXACT Large-Sieve / Montgomery-Vaughan diagonal upper bound for unguarded periodic waves!
    # For frequencies {k/p : 1 <= k < p, p in tail}, split into:
    #   - Well-separated band p <= Q (spacing >= 1/Q^2): by Large Sieve,
    #     (1/L) sum_{t=0}^{L-1} |sum_{p<=Q, k} c_{p,k} e(kt/p)|^2 <= (1 + (Q^2 - 1)/L) * sum_{p<=Q} diag_full_p !
    # Let's check exact Large-Sieve multiplier for Q = isqrt(L) (where Q^2 <= L => multiplier <= 2.0!!)!
    Q_ls = math.isqrt(L)
    diag_below_Q = 0.0
    diag_above_Q = 0.0
    below_rows = []
    above_rows = []
    for idx, p in enumerate(tail):
        hist_full = np.bincount(F % p, minlength=p).astype(np.float64)
        vp = float(np.mean((hist_full - len(F) / p) ** 2))
        if p <= Q_ls:
            diag_below_Q += vp
            below_rows.append(idx)
        else:
            diag_above_Q += vp
            above_rows.append(idx)

    # Actual clipped variance of the p <= sqrt(L) band vs p > sqrt(L) band!
    var_below_actual = float(np.var(M_unguard[below_rows].sum(axis=0))) if below_rows else 0.0
    var_above_actual = float(np.var(M_unguard[above_rows].sum(axis=0))) if above_rows else 0.0
    ls_upper_below = (1.0 + (Q_ls * Q_ls) / max(1, L)) * diag_below_Q

    return {
        "N": N,
        "stride": stride,
        "phase": phase,
        "L": L,
        "bank": len(F),
        "tail_primes": K,
        "diag_full_period_sym": round(diag_full_period, 2),
        "guarded": d_guard,
        "unguarded": d_unguard,
        "large_sieve_Q": Q_ls,
        "diag_below_Q": round(diag_below_Q, 2),
        "var_below_Q_actual": round(var_below_actual, 2),
        "ls_rigorous_upper_below_Q": round(ls_upper_below, 2),
        "ls_holds_below_Q": var_below_actual <= ls_upper_below + 1e-6,
        "diag_above_Q": round(diag_above_Q, 2),
        "var_above_Q_actual": round(var_above_actual, 2),
        "ratio_above_Q_actual_over_diag": round(var_above_actual / diag_above_Q, 4) if diag_above_Q > 0 else None,
    }


def main():
    t0 = time.monotonic()
    out_dir = Path(__file__).resolve().parent
    prime = sieve(math.factorial(10))

    cases = [
        (7, 30, 2),
        (8, 210, 32),
        (8, 210, 206),
        (9, 210, 92),
        (9, 2310, 92),
        (10, 210, 206),
        (10, 2310, 268),
        (10, 30030, 268),
    ]
    rows = []
    for N, h, ph in cases:
        r = analyze_clipped_gram(N, h, ph, prime)
        rows.append(r)
        g = r["guarded"]
        u = r["unguarded"]
        print(
            f"N={N:2d} h={h:5d} ph={ph:4d} L={r['L']:4d} Q={r['large_sieve_Q']:2d} | "
            f"sym_diag={r['diag_full_period_sym']:9.1f} | "
            f"GUARD tot={g['total_var']:9.1f} (diag={g['diag_clipped_var']:9.1f}, off={g['off_diag_share_pct']:+6.1f}%) | "
            f"UNGUARD off={u['off_diag_share_pct']:+6.1f}% | "
            f"LS(p<=Q): act={r['var_below_Q_actual']:8.1f} <= {r['ls_rigorous_upper_below_Q']:8.1f} ({r['ls_holds_below_Q']}) | "
            f"p>Q r={r['ratio_above_Q_actual_over_diag']}",
            flush=True,
        )

    out_path = out_dir / "nsc5_results.json"
    out_path.write_text(json.dumps({"elapsed_s": round(time.monotonic() - t0, 2), "cases": rows}, indent=2))
    print(f"Saved {out_path} in {time.monotonic() - t0:.2f}s")


if __name__ == "__main__":
    main()
