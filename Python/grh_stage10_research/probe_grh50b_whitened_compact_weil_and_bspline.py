#!/usr/bin/env python3
"""Tier-(C) Step 1 Probe (GRH50b):
Compare raw lambda_min(W) vs. Gram-whitened generalized eigenvalue mu_min = lambda_min(G^{-1/2} W G^{-1/2})
across M in {2, 4, 8, 16, 32}, generators {fejer, hann, bspline_c2, sonine}, and horizons {720, 900, 27720};
also verify C^2 B-spline bilateral annihilation, signed-tail negative-prefix recovery, and Toeplitz Lipschitz enclosure.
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


def phi_bspline_c2(x: float, w: float) -> float:
    # Centered cubic B-spline supported on [-w/2, w/2] (autocorrelation at w=1 is B_7(4x)/4)
    u = 4.0 * abs(x) / w
    if u < 1.0:
        return (2.0 / 3.0) - u * u + 0.5 * u * u * u
    if u < 2.0:
        return ((2.0 - u) ** 3) / 6.0
    return 0.0


def phi_sonine(x: float, w: float) -> float:
    u = 2.0 * x / w
    return 1.0 - u * u if abs(u) < 1.0 else 0.0


def filtered_f(phi_fn, w: float, h: float, x: float) -> float:
    return phi_fn(x - h, w) - 2.0 * math.cosh(0.5 * h) * phi_fn(x, w) + phi_fn(x + h, w)


def digamma_half(a: float) -> float:
    gamma = 0.5772156649015328606
    if abs(a - 0.25) < 1e-12:
        return -gamma - 0.5 * math.pi - 3.0 * math.log(2.0)
    if abs(a - 0.75) < 1e-12:
        return -gamma + 0.5 * math.pi - 3.0 * math.log(2.0)
    raise ValueError(a)


def build_R(phi_fn, w: float, h: float, total_supp: float):
    supp_f = 0.5 * w + h
    # Midpoint grid avoids trapezoid kink error at Fejer/Sonine corners
    N = 4000
    dx = (2.0 * supp_f) / N
    xs = np.array([-supp_f + (i + 0.5) * dx for i in range(N)])
    fvals = np.array([filtered_f(phi_fn, w, h, float(x)) for x in xs])
    ep = abs(float(np.sum(fvals * np.exp(0.5 * xs)) * dx))
    em = abs(float(np.sum(fvals * np.exp(-0.5 * xs)) * dx))
    nu = max(400, int(total_supp / 0.004))
    u_grid = np.linspace(0.0, total_supp + 0.05, nu + 1)
    R_grid = np.zeros_like(u_grid)
    for i, u in enumerate(u_grid):
        ua = abs(float(u))
        if ua < 2.0 * supp_f:
            shifted = np.interp(xs - ua, xs, fvals, left=0.0, right=0.0)
            R_grid[i] = float(np.sum(fvals * shifted) * dx)
    return u_grid, R_grid, ep, em


def toeplitz_lipschitz_check(a_row: np.ndarray, J: int = 128) -> dict:
    # Real symmetric Toeplitz T_{jk} = a(|j-k|)
    M = len(a_row)
    mat = np.zeros((M, M))
    for j in range(M):
        for k in range(M):
            mat[j, k] = a_row[abs(j - k)]
    lmin = float(np.linalg.eigvalsh(mat)[0])
    L_sym = 2.0 * sum(r * abs(float(a_row[r])) for r in range(1, M))
    thetas = [2.0 * math.pi * idx / J for idx in range(J)]
    vals = [float(a_row[0]) + 2.0 * sum(float(a_row[r]) * math.cos(r * th) for r in range(1, M)) for th in thetas]
    s_min_grid = min(vals)
    enclosure = s_min_grid - (2.0 * math.pi / J) * sum(r * abs(float(a_row[r])) for r in range(1, M))
    # Enclosure <= actual inf S(theta) <= lmin(T)
    return {
        "lambda_min": lmin,
        "symbol_grid_min": s_min_grid,
        "lipschitz_enclosure": enclosure,
        "enclosure_sound": bool(enclosure <= lmin + 1e-12),
    }


def main():
    w, h, dt = 0.25, 0.25, 0.25
    M_max = 32
    max_H = 27720
    max_supp = max(math.log(max_H) + 0.5, (M_max - 1) * dt + 2.0 * (0.5 * w + h))
    u_gam = np.linspace(1e-5, 18.0, 3600)
    du_g = u_gam[1] - u_gam[0]
    denom = 1.0 - np.exp(-2.0 * u_gam)
    pp_max = von_mangoldt_pp(max_H)

    gens = {
        "fejer": phi_fejer,
        "hann": phi_hann,
        "bspline_c2": phi_bspline_c2,
        "sonine": phi_sonine,
    }
    annih = {}
    rows = []
    lip_checks = []

    for gname, fn in gens.items():
        u_grid, R_grid, ep, em = build_R(fn, w, h, max_supp)
        annih[gname] = {"err_exp_plus": ep, "err_exp_minus": em}

        def R_interp(u: float) -> float:
            ua = abs(u)
            return 0.0 if ua >= u_grid[-1] else float(np.interp(ua, u_grid, R_grid))

        # Precompute Toeplitz diagonals a_G[r] and a_W[H][label][r] for r = 0..M_max-1
        a_G = np.array([R_interp(r * dt) for r in range(M_max)])
        for label, Q, a_val, chi_fn in [("zeta", 1, 0.25, lambda n: 1), ("chi4", 4, 0.75, chi4)]:
            psi_term = math.log(Q / math.pi) + digamma_half(a_val)
            wt_gam = 2.0 * np.exp(-2.0 * a_val * u_gam) / denom * du_g
            arch_diag = np.zeros(M_max)
            for r in range(M_max):
                d = r * dt
                g0 = 0.5 * (R_interp(-d) + R_interp(d))
                g_u = 0.5 * (np.interp(np.abs(u_gam - d), u_grid, R_grid, right=0.0) +
                             np.interp(np.abs(u_gam + d), u_grid, R_grid, right=0.0))
                arch_diag[r] = g0 * psi_term + float(np.sum(wt_gam * (g0 - g_u)))

            # Prime sums by horizon
            horizons = [30, 720, 900, 27720]
            psum_by_H = {H: np.zeros(M_max) for H in horizons}
            for n, _, _, lp in pp_max:
                ln_n = math.log(n)
                c_w = (lp / math.sqrt(n)) * chi_fn(n)
                for r in range(M_max):
                    d = r * dt
                    gu = 0.5 * (R_interp(ln_n - d) + R_interp(ln_n + d))
                    if gu != 0.0:
                        for H in horizons:
                            if n <= H:
                                psum_by_H[H][r] += c_w * gu

            for H in [720, 900, 27720]:
                a_W = arch_diag - 2.0 * psum_by_H[H]
                for M in [2, 4, 8, 16, 32]:
                    G_mat = np.array([[a_G[abs(j - k)] for k in range(M)] for j in range(M)])
                    W_mat = np.array([[a_W[abs(j - k)] for k in range(M)] for j in range(M)])
                    raw_lmin = float(np.linalg.eigvalsh(W_mat)[0])
                    g_lmin = float(np.linalg.eigvalsh(G_mat)[0])
                    L_chol = np.linalg.cholesky(G_mat)
                    Linv = np.linalg.inv(L_chol)
                    W_white = Linv @ W_mat @ Linv.T
                    mu_min = float(np.linalg.eigvalsh(W_white)[0])
                    c_h_zero = (math.log(H) >= (M - 1) * dt + 2.0 * (0.5 * w + h))
                    rows.append({
                        "generator": gname,
                        "L": label,
                        "H": H,
                        "M": M,
                        "C_H_zero": c_h_zero,
                        "G_lambda_min": round(g_lmin, 8),
                        "raw_lambda_min": round(raw_lmin, 8),
                        "whitened_mu_min": round(mu_min, 8),
                        "whitened_over_raw": round(mu_min / raw_lmin, 4) if raw_lmin > 0 else None,
                    })
                    if H == 27720 and M == 16:
                        lc = toeplitz_lipschitz_check(a_W[:M], J=256)
                        lc.update({"generator": gname, "L": label, "H": H, "M": M})
                        lip_checks.append(lc)

            # Signed-tail witness: small H prefix can go negative while full H stays positive
            if gname == "hann" and label == "zeta":
                M_st = 16
                a_pref = arch_diag[:M_st] - 2.0 * psum_by_H[30][:M_st]
                a_full = arch_diag[:M_st] - 2.0 * psum_by_H[27720][:M_st]
                W_pref = np.array([[a_pref[abs(j - k)] for k in range(M_st)] for j in range(M_st)])
                W_full = np.array([[a_full[abs(j - k)] for k in range(M_st)] for j in range(M_st)])
                signed_tail_witness = {
                    "generator": gname,
                    "M": M_st,
                    "H_prefix": 30,
                    "H_full": 27720,
                    "prefix_lambda_min": float(np.linalg.eigvalsh(W_pref)[0]),
                    "full_lambda_min": float(np.linalg.eigvalsh(W_full)[0]),
                }

    c_zero_rows = [r for r in rows if r["C_H_zero"]]
    c_nonzero_neg_rows = [r for r in rows if (not r["C_H_zero"]) and r["raw_lambda_min"] <= 0]
    all_c_zero_pos = (len(c_zero_rows) > 0) and all(r["raw_lambda_min"] > 0 and r["whitened_mu_min"] > 0 for r in c_zero_rows)
    annih_ok = all(v["err_exp_plus"] < 1e-6 and v["err_exp_minus"] < 1e-6 for v in annih.values())
    lip_ok = all(x["enclosure_sound"] for x in lip_checks)
    signed_tail_ok = (signed_tail_witness["prefix_lambda_min"] < 0 and signed_tail_witness["full_lambda_min"] > 0)
    all_ok = all_c_zero_pos and annih_ok and lip_ok and signed_tail_ok

    summary_M32 = [r for r in rows if r["M"] == 32 and r["H"] == 27720 and r["L"] == "zeta"]
    payload = {
        "bilateral_annihilation": annih,
        "whitened_vs_raw_rows": rows,
        "c_zero_rows_count": len(c_zero_rows),
        "all_c_zero_pos": all_c_zero_pos,
        "c_nonzero_neg_prefix_count": len(c_nonzero_neg_rows),
        "lipschitz_checks_H27720_M16": lip_checks,
        "signed_tail_recovery_witness": signed_tail_witness,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps({
        "rows_count": len(rows),
        "c_zero_rows_count": len(c_zero_rows),
        "all_c_zero_pos": all_c_zero_pos,
        "c_nonzero_neg_prefix_count": len(c_nonzero_neg_rows),
        "signed_tail_witness": signed_tail_witness,
        "H27720_M32_zeta": summary_M32,
        "all_checks_ok": all_ok,
    }, indent=2))
    assert all_ok


if __name__ == "__main__":
    main()
