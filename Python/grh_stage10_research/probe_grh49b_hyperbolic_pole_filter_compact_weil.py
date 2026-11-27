#!/usr/bin/env python3
"""Tier-(C) Step 1 Probe (GRH49b):
Batch 17 Symbolic Hyperbolic-Cosine Pole-Annihilating Filter across Fejer, Hann & Sonine
Generators on Multi-Dim Matrices (M = 2, 4, 8) and EFT Anchors {30, 210, 720, 900, 27720}.
"""
import json, math, pathlib
import numpy as np

OUT_JSON = pathlib.Path(__file__).with_suffix(".json")


def primes_up_to(N: int) -> list[int]:
    s = [True] * (N + 1)
    s[0] = s[1] = False
    for i in range(2, int(N**0.5) + 1):
        if s[i]:
            for j in range(i * i, N + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


def chi4(n: int) -> int:
    r = n % 4
    return 1 if r == 1 else (-1 if r == 3 else 0)


def von_mangoldt_pp(H: int):
    out = []
    for p in primes_up_to(H):
        lp = math.log(p)
        pm, e = p, 1
        while pm <= H:
            out.append((pm, p, e, lp))
            pm *= p
            e += 1
    return out


def phi_fejer(x: float, w: float) -> float:
    return max(0.0, 1.0 - 2.0 * abs(x) / w)


def phi_hann(x: float, w: float) -> float:
    return 0.5 * (1.0 + math.cos(2.0 * math.pi * x / w)) if abs(x) < 0.5 * w else 0.0


def phi_sonine(x: float, w: float) -> float:
    u = 2.0 * x / w
    return 1.0 - u * u if abs(u) < 1.0 else 0.0


def filtered_f(phi_fn, w: float, h: float, x: float) -> float:
    return phi_fn(x - h, w) - 2.0 * math.cosh(0.5 * h) * phi_fn(x, w) + phi_fn(x + h, w)


def verify_bilateral_annihilation(w: float = 0.25, h: float = 0.25) -> dict:
    # Exact Simpson/midpoint grid on [-w/2 - h - 0.05, w/2 + h + 0.05]
    L = 0.5 * w + h + 0.02
    N = 4000
    dx = 2.0 * L / N
    xs = [-L + (i + 0.5) * dx for i in range(N)]
    out = {}
    for name, fn in [("fejer", phi_fejer), ("hann", phi_hann), ("sonine", phi_sonine)]:
        ep = sum(filtered_f(fn, w, h, x) * math.exp(0.5 * x) for x in xs) * dx
        em = sum(filtered_f(fn, w, h, x) * math.exp(-0.5 * x) for x in xs) * dx
        l2 = sum(filtered_f(fn, w, h, x) ** 2 for x in xs) * dx
        out[name] = {"err_exp_plus": abs(ep), "err_exp_minus": abs(em), "L2_norm_sq": l2}
    return out


def build_autocorr_grid(phi_fn, w: float, h: float, grid_n: int = 800):
    supp_f = 0.5 * w + h
    xs = np.linspace(-supp_f, supp_f, grid_n + 1)
    dx = (2.0 * supp_f) / grid_n
    fvals = np.array([filtered_f(phi_fn, w, h, float(x)) for x in xs])
    # Exact R(u) = int f(x) f(x-u) dx for u in [0, 2*supp_f] using linear interp via fine grid
    return xs, dx, fvals, supp_f


def eval_R(xs, dx, fvals, u: float) -> float:
    # R(u) even
    u = abs(u)
    if u >= 2.0 * abs(xs[0]):
        return 0.0
    # shift x - u via np.interp (0 outside [-supp_f, supp_f])
    shifted = np.interp(xs - u, xs, fvals, left=0.0, right=0.0)
    return float(np.trapezoid(fvals * shifted, xs))


def digamma_half(a: float) -> float:
    # Exact digamma(a) for a in {0.25, 0.75} via recurrence + Euler
    # gamma = 0.5772156649015329; psi(1) = -gamma; psi(1/2) = -gamma - 2 ln 2;
    # psi(1/4) = -gamma - pi/2 - 3 ln 2; psi(3/4) = -gamma + pi/2 - 3 ln 2
    gamma = 0.5772156649015328606
    if abs(a - 0.25) < 1e-12:
        return -gamma - 0.5 * math.pi - 3.0 * math.log(2.0)
    if abs(a - 0.75) < 1e-12:
        return -gamma + 0.5 * math.pi - 3.0 * math.log(2.0)
    raise ValueError(a)


def weil_matrix_benchmark(H: int, M: int, gen_name: str, phi_fn, w: float = 0.25, h: float = 0.25, dt: float = 0.25):
    xs, dx, fvals, supp_f = build_autocorr_grid(phi_fn, w, h, grid_n=600)
    shifts = [(j - 0.5 * (M - 1)) * dt for j in range(M)]
    max_d = (M - 1) * dt
    total_supp = max_d + 2.0 * supp_f
    c_h_zero = (math.log(H) >= total_supp)

    # Precompute R(u) on dense u grid up to total_supp
    nu = max(300, int(total_supp / 0.005))
    u_grid = np.linspace(0.0, total_supp + 0.05, nu + 1)
    R_grid = np.array([eval_R(xs, dx, fvals, float(u)) for u in u_grid])

    def R_interp(u: float) -> float:
        ua = abs(u)
        return 0.0 if ua >= total_supp else float(np.interp(ua, u_grid, R_grid))

    R0 = R_grid[0]
    pp = von_mangoldt_pp(H)
    # Gamma integral 2 * ∫_0^∞ e^{-2 a u} (g(0) - g(u)) / (1 - e^{-2u}) du using fine midpoint
    u_gam = np.linspace(1e-5, 18.0, 3600)
    du_g = u_gam[1] - u_gam[0]
    denom = 1.0 - np.exp(-2.0 * u_gam)

    results = {}
    for label, Q, a_val, chi_fn in [("zeta", 1, 0.25, lambda n: 1), ("chi4", 4, 0.75, chi4)]:
        mat = np.zeros((M, M))
        psi_term = math.log(Q / math.pi) + digamma_half(a_val)
        wt_gam = 2.0 * np.exp(-2.0 * a_val * u_gam) / denom * du_g
        for j in range(M):
            for k in range(j, M):
                d = shifts[j] - shifts[k]
                g0 = 0.5 * (R_interp(-d) + R_interp(d))
                # Vectorize gamma integral
                g_u = 0.5 * (np.interp(np.abs(u_gam - d), u_grid, R_grid, right=0.0) +
                             np.interp(np.abs(u_gam + d), u_grid, R_grid, right=0.0))
                arch = g0 * psi_term + float(np.sum(wt_gam * (g0 - g_u)))
                psum = 0.0
                for n, _, _, lp in pp:
                    ln_n = math.log(n)
                    gu = 0.5 * (R_interp(ln_n - d) + R_interp(ln_n + d))
                    if gu != 0.0:
                        psum += (lp / math.sqrt(n)) * chi_fn(n) * gu
                val = arch - 2.0 * psum
                mat[j, k] = val
                mat[k, j] = val
        evals = np.linalg.eigvalsh(mat)
        results[label] = {
            "lambda_min": round(float(evals[0]), 6),
            "lambda_max": round(float(evals[-1]), 6),
            "pos_def": bool(evals[0] > 0.0),
        }
    return {
        "H": H,
        "M": M,
        "generator": gen_name,
        "total_supp": round(total_supp, 4),
        "C_H_zero": c_h_zero,
        **results,
    }


def main():
    annih = verify_bilateral_annihilation(w=0.25, h=0.25)
    # Test anchors 30, 210, 720, 900, 27720 across M=2,4,8 for Fejer, Hann, Sonine
    rows = []
    for H, M_list in [(30, [2, 4]), (210, [2, 4, 8]), (720, [2, 4, 8]), (900, [2, 4, 8]), (27720, [2, 4, 8])]:
        for M in M_list:
            for gen_name, fn in [("fejer", phi_fejer), ("hann", phi_hann), ("sonine", phi_sonine)]:
                rows.append(weil_matrix_benchmark(H, M, gen_name, fn, w=0.25, h=0.25, dt=0.25))

    annih_ok = all(v["err_exp_plus"] < 1e-6 and v["err_exp_minus"] < 1e-6 for v in annih.values())
    all_pos = all(r["zeta"]["pos_def"] and r["chi4"]["pos_def"] for r in rows)
    c_zero_ok = all((not r["C_H_zero"]) or (r["zeta"]["pos_def"] and r["chi4"]["pos_def"]) for r in rows)
    all_ok = annih_ok and all_pos and c_zero_ok

    payload = {
        "bilateral_annihilation_checks": annih,
        "multi_dim_benchmark_rows": rows,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"probe_grh49b: all_checks_ok={all_ok}, rows={len(rows)}, all_pos_def={all_pos}")
    for g, v in annih.items():
        print(f"  annih {g:>6}: err+={v['err_exp_plus']:.2e}, err-={v['err_exp_minus']:.2e}")
    for r in rows:
        if r["M"] in (4, 8) and r["H"] in (210, 720, 27720):
            print(f"  H={r['H']:>5}, M={r['M']}, {r['generator']:>6} (C_H=0:{r['C_H_zero']}): zeta_lmin={r['zeta']['lambda_min']:.6f}, chi4_lmin={r['chi4']['lambda_min']:.6f}")


if __name__ == "__main__":
    main()
