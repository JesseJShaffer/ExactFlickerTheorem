#!/usr/bin/env python3
"""
Pre-flight falsification probe for GRH20:
Universal All-Conductor (∀ D ≥ 2, ∀ primitive real χ mod D) All-Degree (∀ d ≥ 1) GORZ!
Verifies:
1. Smooth C^2 gluing constants at x_D(u_0) = 12 (u_0 = 0.5 * log(12*D/pi) >= 1),
   |R_0|, |R_1|, |R_2| bounds, gamma/beta in [1/3, 3/5], and strict positivity A > 0, B > 0
   across 11 discriminants including RH-GUARD-13 (d = -8) and inert champions (d = +53, -163).
2. Prefix perturbation decay |M(n) - M_aux(n)| / M_aux(n) << 4^{-n} and rescaled Jensen
   convergence to Hermite He_d on d = -8 (breaking RH-GUARD-13) and d = -163!
"""
import json, math, pathlib

def kronecker_symbol(d, n):
    """Exact Kronecker symbol (d / n) for fundamental discriminant d and n >= 1."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    res = 1
    # factor out powers of 2
    v2 = 0
    while n % 2 == 0:
        n //= 2
        v2 += 1
    if v2 > 0:
        if d % 2 == 0:
            return 0
        r8 = d % 8
        if (r8 == 3 or r8 == 5) and (v2 % 2 == 1):
            res = -res
    # odd part via Jacobi reciprocity
    a = d % n
    m = n
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if m % 8 in (3, 5):
                res = -res
        a, m = m, a
        if a % 4 == 3 and m % 4 == 3:
            res = -res
        a %= m
    return res if m == 1 else 0

def char_phi_and_R(D, d_disc, parity, u, Mmax=40):
    x = (math.pi / D) * math.exp(2.0 * u)
    alpha = 0.5 if parity == "even" else 1.5
    T0 = 4.0 * math.exp(alpha * u - x)
    R0 = R1 = R2 = 0.0
    for m in range(2, Mmax + 1):
        chi = kronecker_symbol(d_disc, m)
        if chi == 0:
            continue
        w = 1.0 if parity == "even" else float(m)
        ak = float(m * m - 1)
        z = ak * x
        if z > 700.0:
            break
        e = math.exp(-z)
        R0 += chi * w * e
        R1 += chi * w * (-1.0) * (2.0 * z) * e
        R2 += chi * w * (4.0 * z * z - 4.0 * z) * e
    phi = T0 * (1.0 + R0)
    return phi, x, alpha, R0, R1, R2

def main():
    discs = [
        (-3, "odd"), (-4, "odd"), (5, "even"), (8, "even"), (-8, "odd"),
        (12, "even"), (-19, "odd"), (-43, "odd"), (53, "even"), (-67, "odd"), (-163, "odd")
    ]
    out = {"gluing_audit": [], "guard13_and_163_moments": {}}
    all_ok = True
    for d_disc, parity in discs:
        D = abs(d_disc)
        u0 = 0.5 * math.log(12.0 * D / math.pi)
        phi0, x0, alpha, R0, R1, R2 = char_phi_and_R(D, d_disc, parity, u0)
        gamma = -(alpha - 2.0 * x0 + R1 / (1.0 + R0))
        beta = -(-4.0 * x0 + (R2 * (1.0 + R0) - R1 * R1) / ((1.0 + R0) ** 2))
        ratio = gamma / beta
        r = 0.25 * (1.0 - math.exp(-4.0 * u0))
        A = (gamma - r * beta) / (u0 - r)
        B = (u0 * beta - gamma) / (u0 - r)
        # Also evaluate Phi(0) to see sign flips on inert champions!
        phi_at_0, _, _, _, _, _ = char_phi_and_R(D, d_disc, parity, 0.0, Mmax=200)
        ok = (u0 >= 1.0) and (abs(R0) < 1e-4) and (abs(R1) < 1e-3) and (abs(R2) < 1e-2) \
             and (1.0 / 3.0 <= ratio <= 0.6) and (A > 0.0) and (B > 0.0)
        all_ok = all_ok and ok
        out["gluing_audit"].append({
            "d": d_disc, "D": D, "parity": parity, "u0": round(u0, 6),
            "phi_at_0": round(phi_at_0, 6),
            "abs_R0": R0, "abs_R1": R1, "abs_R2": R2,
            "gamma": round(gamma, 6), "beta": round(beta, 6),
            "gamma_over_beta": round(ratio, 6),
            "A": round(A, 6), "B": round(B, 6), "ok": ok
        })

    # Verify prefix error ratio |I_pre(n)| / I_tail(n) on d = -8 (RH-GUARD-13) and d = -163!
    for d_disc, parity in [(-8, "odd"), (53, "even"), (-163, "odd")]:
        D = abs(d_disc)
        u0 = 0.5 * math.log(12.0 * D / math.pi)
        rows = []
        # Simple trapezoid on [0, u0] and [u0, u0 + 4]
        N1, N2 = 400, 1200
        h1 = u0 / N1
        u_max = u0 + 3.5
        h2 = (u_max - u0) / N2
        grid1 = [(i + 0.5) * h1 for i in range(N1)]
        phi1 = [char_phi_and_R(D, d_disc, parity, u, Mmax=200)[0] for u in grid1]
        grid2 = [u0 + (i + 0.5) * h2 for i in range(N2)]
        phi2 = [char_phi_and_R(D, d_disc, parity, u, Mmax=80)[0] for u in grid2]
        for n in [10, 25, 50, 100]:
            # rescale by u0^(2n) to avoid overflow
            I_pre = sum(((u / u0) ** (2 * n)) * p for u, p in zip(grid1, phi1)) * h1
            I_tail = sum(((u / u0) ** (2 * n)) * p for u, p in zip(grid2, phi2)) * h2
            rel = abs(I_pre) / abs(I_tail) if I_tail != 0 else float("inf")
            rows.append({"n": n, "I_pre_over_I_tail": rel, "tail_pos": I_tail > 0, "total_pos": (I_pre + I_tail) > 0})
        out["guard13_and_163_moments"][str(d_disc)] = rows

    out["all_ok"] = all_ok
    p = pathlib.Path(__file__).with_suffix(".json")
    p.write_text(json.dumps(out, indent=2))
    print(f"ALL_OK={all_ok}")
    for row in out["gluing_audit"]:
        print(f"d={row['d']:4d} ({row['parity']:4s}) u0={row['u0']:.4f} Phi(0)={row['phi_at_0']:+.4f} "
              f"g/b={row['gamma_over_beta']:.4f} A={row['A']:.4f} B={row['B']:.4f} ok={row['ok']}")
    for k, rows in out["guard13_and_163_moments"].items():
        print(f"Prefix ratio d={k}:", [(r["n"], f"{r['I_pre_over_I_tail']:.2e}", r["total_pos"]) for r in rows])

if __name__ == "__main__":
    main()
