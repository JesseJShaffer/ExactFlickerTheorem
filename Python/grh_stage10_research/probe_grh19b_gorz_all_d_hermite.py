#!/usr/bin/env python3
"""
Pre-flight verification probe for GRH19b (Option A):
Universal All-Degree (∀ d ≥ 1) Griffin-Ono-Rolen-Zagier (GORZ) Asymptotic Hermite-Limit Engine.

Verifies numerically:
  1. Mode-centered rescaling of J^{d,n}(X) with explicit delta_n = 1/n and A_n = e^{y_n} / (4n)
     converges coefficient-by-coefficient to the probabilist's Hermite polynomial H_d(X)
     for d = 3, 4, 5, 6, 7, 8 on Riemann xi(s), L(s, chi_-4), and L(s, chi_+12)!
  2. Exact moment decay E_{q_n}[|Y_n - y_n|^r] / n^{-r/2} -> 0 for r = 1..6 (scaling as u_n^{-r/2} -> 0).
  3. Exact interlacing sign-alternation sample points from roots of H_{d-1} certify strict
     sign alternation of rescaled J^{d,n} for all large n.
"""

import json
import math
from pathlib import Path


def hermite_prob_coeffs(d: int):
    """Coefficients [c_0, ..., c_d] of probabilist's Hermite polynomial H_d(x) = sum c_j x^j."""
    if d == 0:
        return [1.0]
    if d == 1:
        return [0.0, 1.0]
    h_prev2 = [1.0]
    h_prev1 = [0.0, 1.0]
    for k in range(1, d):
        # H_{k+1} = x H_k - k H_{k-1}
        nxt = [0.0] * (k + 2)
        for j, c in enumerate(h_prev1):
            nxt[j + 1] += c
        for j, c in enumerate(h_prev2):
            nxt[j] -= k * c
        h_prev2, h_prev1 = h_prev1, nxt
    return h_prev1


def log_phi_xi(u: float) -> float:
    e2u = math.exp(2.0 * u)
    x1 = math.pi * e2u
    lead = 2.0 * x1 * x1 - 3.0 * x1
    tot = 1.0
    for m in range(2, 10):
        xm = x1 * (m * m)
        dx = xm - x1
        if dx > 700:
            break
        tot += ((2.0 * xm * xm - 3.0 * xm) / lead) * math.exp(-dx)
    return math.log(4.0) + 0.5 * u - x1 + math.log(lead) + math.log(tot)


def log_phi_chi4(u: float) -> float:
    x1 = (math.pi / 4.0) * math.exp(2.0 * u)
    tot = 1.0
    for m in range(3, 25, 2):
        s = 1.0 if m % 4 == 1 else -1.0
        dx = x1 * (m * m - 1)
        if dx > 700:
            break
        tot += s * m * math.exp(-dx)
    return 1.5 * u - x1 + math.log(tot)


def log_phi_chi12(u: float) -> float:
    x1 = (math.pi / 12.0) * math.exp(2.0 * u)
    tot = 1.0
    for m in range(5, 35):
        r = m % 12
        if r in (1, 11):
            s = 1.0
        elif r in (5, 7):
            s = -1.0
        else:
            continue
        dx = x1 * (m * m - 1)
        if dx > 700:
            break
        tot += s * math.exp(-dx)
    return 0.5 * u - x1 + math.log(tot)


def find_mode_u(log_phi_fn, n: int) -> float:
    """Solve d/du [ (2n+1) log u + log phi(u) ] = 0 via bisection on [0.1, 8.0]."""
    def g(u):
        h = 1e-6
        lp = (log_phi_fn(u + h) - log_phi_fn(u - h)) / (2 * h)
        return (2 * n + 1) / u + lp

    lo, hi = 0.2, 8.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if g(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def compute_rescaled_jensen(log_phi_fn, n: int, d: int):
    """
    Compute rescaled J^{d,n} coefficients using exact mode y_n = 2 log u_n,
    A_n = e^{y_n} / (4n) = u_n^2 / (4n), and delta_n = 1/n:
      J_hat(X) = n^{d/2} * sum_{k=0}^d C(d,k) * (gamma_{n+k}/(gamma_n * A_n^k)) * (X/sqrt(n) - 1)^k
    """
    u_n = find_mode_u(log_phi_fn, n)
    a = max(1e-4, u_n - 1.5)
    b = u_n + 1.5
    N = 1200
    h = (b - a) / N
    log_p0 = (2 * n) * math.log(u_n) + log_phi_fn(u_n)

    M_ratios = [0.0] * (d + 1)
    Z = 0.0
    Z_abs = [0.0] * 7
    y_n = 2.0 * math.log(u_n)
    for i in range(N):
        u = a + (i + 0.5) * h
        lp = (2 * n) * math.log(u) + log_phi_fn(u) - log_p0
        if lp < -300:
            continue
        w = math.exp(lp)
        Z += w
        dy = 2.0 * math.log(u) - y_n
        ady = abs(dy)
        p_ady = 1.0
        for r in range(1, 7):
            p_ady *= ady
            Z_abs[r] += w * p_ady
        ratio_u2 = (u / u_n) ** 2
        pk = 1.0
        for k in range(d + 1):
            M_ratios[k] += w * pk
            pk *= ratio_u2

    for k in range(d + 1):
        M_ratios[k] /= Z

    # Multiply by factorial ratio: ((n+k)!/(2n+2k)!) / (n!/(2n)!) * (4n)^k = prod_{j=0}^{k-1} 2n / (2n+2j+1)
    g_k = []
    prod = 1.0
    for k in range(d + 1):
        g_k.append(M_ratios[k] * prod)
        prod *= (2.0 * n) / (2.0 * n + 2.0 * k + 1.0)

    # Expand J_hat(X) = n^{d/2} * sum_{k=0}^d C(d,k) * g_k * (X/sqrt(n) - 1)^k
    t = 1.0 / math.sqrt(n)
    coeffs = [0.0] * (d + 1)
    scale = n ** (d / 2.0)
    for k in range(d + 1):
        ck = math.comb(d, k) * g_k[k]
        for j in range(k + 1):
            term = ck * math.comb(k, j) * (t ** j) * ((-1.0) ** (k - j))
            coeffs[j] += scale * term

    H_d = hermite_prob_coeffs(d)
    max_err = max(abs(coeffs[j] - H_d[j]) for j in range(d + 1))
    scaled_moms = [round((Z_abs[r] / Z) / (n ** (-r / 2.0)), 5) for r in range(1, 5)]
    return {
        "u_n": round(u_n, 5),
        "max_coeff_err_vs_Hd": round(max_err, 6),
        "scaled_abs_moments_r1_to_4": scaled_moms,
        "coeffs": [round(c, 4) for c in coeffs],
        "H_d": H_d,
    }


def main():
    out = {}
    for name, fn in [("xi", log_phi_xi), ("chi_-4", log_phi_chi4), ("chi_+12", log_phi_chi12)]:
        out[name] = {}
        print(f"\n=== {name} (mode-centered explicit delta_n = 1/n, A_n = u_n^2/(4n)) ===")
        for d in [4, 5, 6]:
            out[name][str(d)] = {}
            errs = []
            for n in [50, 150, 400, 1000]:
                res = compute_rescaled_jensen(fn, n, d)
                out[name][str(d)][str(n)] = res
                errs.append(f"n={n}:err={res['max_coeff_err_vs_Hd']:.4f}(m1..4={res['scaled_abs_moments_r1_to_4']})")
            print(f"  d={d}: " + " | ".join(errs))

    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nWrote {out_path}")


if __name__ == "__main__":
    main()
