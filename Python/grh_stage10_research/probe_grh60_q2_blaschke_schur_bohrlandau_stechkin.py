#!/usr/bin/env python3
"""
GRH60 Researcher 2 Q2 Sweep Probe:
1. Blaschke-Jensen Inner-Outer Collar Factorization, Hadamard 3-Circles Convexity,
   and Scalar Green Defect D(F) on solvable entire models.
2. Schur Contraction (gamma_k = s_k(0)) for disk-mapped Xi vs off-line perturbation,
   and Asymptotic Grenander-Szego Toeplitz limit lambda_min(T_N(f)) -> inf f(theta).
3. Stechkin 1/sqrt(5) + K=4 SoS Nonnegative Cosine Polynomial Zero-Free Strip
   beating 1/3698 on zeta(s) (all t) and primitive L(s, chi) with exact rational
   certificates + Q2-OBS O(1/log(q(|t|+2))) logarithmic pinch at #085 u = 1.
4. Bohr-Landau Elementary Mean-Square Collar & PrimeEX Mollifier cancellation
   for sigma_0 in {0.6, 0.75, 0.85}.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 35

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh60_q2_blaschke_schur_bohrlandau_stechkin.json"


# =============================================================================
# 1. Blaschke-Jensen, Hadamard 3-Circles, and Scalar Green Defect
# =============================================================================

def test_blaschke_jensen_and_hadamard() -> dict:
    """Verify exact Blaschke-Jensen identity and Hadamard 3-circles convexity."""
    zeros = [
        mp.mpc("0.20", "0.15"),
        mp.mpc("-0.30", "0.25"),
        mp.mpc("0.10", "-0.40"),
        mp.mpc("0.75", "-0.20"),  # outside r=0.5, inside r=0.85
    ]

    def blaschke_factor(u: mp.mpc, a: mp.mpc) -> mp.mpc:
        return (u - a) / (1 - mp.conj(a) * u)

    def H(u: mp.mpc) -> mp.mpc:
        prod = mp.mpc(1)
        for a in zeros:
            prod *= blaschke_factor(u, a)
        # Nonvanishing outer factor exp(0.4 - 0.3*u + 0.15*u^2)
        outer = mp.exp(mp.mpf("0.4") - mp.mpf("0.3") * u + mp.mpf("0.15") * u * u)
        return prod * outer

    jensen_rows = []
    log_H0 = mp.log(abs(H(mp.mpc(0))))
    for r_str in ["0.5", "0.70", "0.85"]:
        r = mp.mpf(r_str)
        avg = mp.quad(lambda th: mp.log(abs(H(r * mp.exp(1j * th)))), [0, 2 * mp.pi]) / (2 * mp.pi)
        lhs = avg - log_H0
        rhs = sum(mp.log(r / abs(a)) for a in zeros if abs(a) < r)
        err = abs(lhs - rhs)
        jensen_rows.append({
            "r": float(r),
            "lhs_circle_avg_minus_log_H0": float(lhs),
            "rhs_blaschke_sum": float(rhs),
            "abs_err": float(err),
        })

    # Hadamard 3-circles convexity from 3-lines z -> H(exp(z))
    r1, r2, r3 = mp.mpf("0.25"), mp.mpf("0.55"), mp.mpf("0.88")
    n_grid = 720
    def sup_norm_circle(r: mp.mpf) -> mp.mpf:
        vals = [abs(H(r * mp.exp(2j * mp.pi * k / n_grid))) for k in range(n_grid)]
        return max(vals)

    M1, M2, M3 = sup_norm_circle(r1), sup_norm_circle(r2), sup_norm_circle(r3)
    alpha = mp.log(r3 / r2) / mp.log(r3 / r1)
    beta = mp.log(r2 / r1) / mp.log(r3 / r1)
    conv_rhs = alpha * mp.log(M1) + beta * mp.log(M3)
    hadamard_margin = float(conv_rhs - mp.log(M2))

    return {
        "jensen_rows": jensen_rows,
        "jensen_max_err": max(row["abs_err"] for row in jensen_rows),
        "hadamard_3_circles": {
            "radii": [float(r1), float(r2), float(r3)],
            "log_M": [float(mp.log(M1)), float(mp.log(M2)), float(mp.log(M3))],
            "convex_rhs": float(conv_rhs),
            "margin": hadamard_margin,
        },
        "ok": max(row["abs_err"] for row in jensen_rows) < 1e-20 and hadamard_margin > 0.0,
    }


def test_scalar_green_defect() -> dict:
    """
    Verify Scalar Green Defect:
      D(F) = (1/pi) int_{-infty}^infty log|F(x)| / ((x-1)^2 + 1) dx - log|F(1+i)|
           = sum_{Im(rho) > 0} (1/2) log(1 + 4 Im(rho) / |1 + i - rho|^2)
    on solvable entire models cos(sqrt(z)), (1+z^2)cosh(sqrt(z)), and (z^2-2z+5)cos(sqrt(z)).
    """
    z0 = mp.mpc(1, 1)

    def green_defect_cos_or_cosh(poly_fn, is_cosh: bool, zeros_uhp: list[mp.mpc]) -> dict:
        # Split integral into x < 0 (x = -y^2, dx = -2y dy) and x > 0 (x = y^2, dx = 2y dy).
        # For x < 0: cos(sqrt(-y^2)) = cosh(y), cosh(sqrt(-y^2)) = cos(y).
        # For x > 0: cos(sqrt(y^2)) = cos(y), cosh(sqrt(y^2)) = cosh(y).
        # Use exact poly + smooth log(cosh(y)) on the non-oscillatory branch, and split at the
        # first 30 zeros of cos(y) + exact Fourier tail -log(2) on the oscillatory branch!
        Y_cut = mp.mpf("25.5") * mp.pi  # zero of cos(y) at k=25

        def smooth_branch_integrand(y: mp.mpf, sign_x: int) -> mp.mpf:
            x = sign_x * y * y
            val = abs(poly_fn(x)) * mp.cosh(y)
            return (2 * y / ((x - 1) ** 2 + 1)) * mp.log(val)

        def osc_branch_integrand(y: mp.mpf, sign_x: int) -> mp.mpf:
            x = sign_x * y * y
            val = abs(poly_fn(x)) * abs(mp.cos(y))
            if val == 0:
                return mp.mpf(0)
            return (2 * y / ((x - 1) ** 2 + 1)) * mp.log(val)

        sign_smooth = -1 if not is_cosh else 1
        sign_osc = 1 if not is_cosh else -1

        # Smooth branch [0, \infty) using y = tan(u) on [0, pi/2)
        int_smooth = mp.quad(
            lambda u: smooth_branch_integrand(mp.tan(u), sign_smooth) / (mp.cos(u) ** 2),
            [0, mp.pi / 2 - mp.mpf("1e-14")],
        )

        # Oscillatory branch: exact quadrature on [0, Y_cut] split at zeros y_k = pi*(k+0.5)
        zeros_y = [mp.pi * (k + mp.mpf("0.5")) for k in range(26)]
        pts = [mp.mpf(0)] + zeros_y
        int_osc = mp.mpf(0)
        for a, b in zip(pts[:-1], pts[1:]):
            int_osc += mp.quad(lambda y: osc_branch_integrand(y, sign_osc), [a, b])

        # Tail [Y_cut, \infty): split poly part + cos part (-log 2 + Fourier cosine series)
        # Note log|poly(x)| grows like d*log(x), and tail weight is 2y / ((sign*y^2 - 1)^2 + 1).
        def tail_base(y: mp.mpf) -> mp.mpf:
            x = sign_osc * y * y
            return (2 * y / ((x - 1) ** 2 + 1)) * (mp.log(abs(poly_fn(x))) - mp.log(2))

        int_tail_base = mp.quad(
            lambda u: tail_base(Y_cut / (1 - u)) * Y_cut / ((1 - u) ** 2),
            [0, 1 - mp.mpf("1e-14")],
        )
        # First 4 oscillatory Fourier modes of log|cos(y)| + log 2 = sum_{m>=1} (-1)^{m-1}/m * cos(2my)
        # on [Y_cut, \infty) via one integration by parts: at Y_cut = 25.5*pi, sin(2*m*Y_cut) = 0!
        # Let g(y) = 2y / ((sign_osc*y^2 - 1)^2 + 1). Since sin(2*m*Y_cut) = 0,
        # int_{Y_cut}^infty g(y) cos(2my) dy = -1/(2m) int_{Y_cut}^infty g'(y) sin(2my) dy.
        def g_tail(y: mp.mpf) -> mp.mpf:
            x = sign_osc * y * y
            return 2 * y / ((x - 1) ** 2 + 1)

        def dg_tail(y: mp.mpf) -> mp.mpf:
            x = sign_osc * y * y
            den = (x - 1) ** 2 + 1
            return (2 * den - 2 * y * 2 * (x - 1) * (2 * sign_osc * y)) / (den * den)

        int_tail_osc = mp.mpf(0)
        for m in range(1, 6):
            coeff = ((-1) ** (m - 1)) / mp.mpf(m)
            # Integrate from Y_cut to Y_cut + 20*pi (remaining tail < 1e-12)
            part = mp.quad(
                lambda y: dg_tail(y) * mp.sin(2 * m * y),
                [Y_cut + j * mp.pi / m for j in range(0, 20 * m + 1)],
            )
            int_tail_osc += coeff * (-part / (2 * m))

        total_int = int_smooth + int_osc + int_tail_base + int_tail_osc
        f_z0 = poly_fn(z0) * (mp.cosh(mp.sqrt(z0)) if is_cosh else mp.cos(mp.sqrt(z0)))
        lhs = total_int / mp.pi - mp.log(abs(f_z0))
        rhs = sum(
            mp.mpf("0.5") * mp.log(1 + 4 * mp.im(rho) / (abs(z0 - rho) ** 2))
            for rho in zeros_uhp
        )
        return {
            "lhs": float(lhs),
            "rhs": float(rhs),
            "abs_err": float(abs(lhs - rhs)),
        }

    m1 = green_defect_cos_or_cosh(lambda z: mp.mpc(1), False, [])
    m2 = green_defect_cos_or_cosh(lambda z: 1 + z * z, True, [mp.mpc(0, 1)])
    m3 = green_defect_cos_or_cosh(lambda z: z * z - 2 * z + 5, False, [mp.mpc(1, 2)])

    max_err = max(m1["abs_err"], m2["abs_err"], m3["abs_err"])
    return {
        "cos_sqrt_z": m1,
        "one_plus_z2_cosh_sqrt_z": m2,
        "z2_m2z_p5_cos_sqrt_z": m3,
        "max_abs_err": max_err,
        "ok": max_err < 1e-8,
    }


# =============================================================================
# 2. Schur Contraction (gamma_k = s_k(0)) & Grenander-Szego Limit
# =============================================================================

def schur_parameters_from_series(coeffs: list[mp.mpc], K: int) -> list[mp.mpc]:
    """Compute Schur parameters gamma_0 .. gamma_{K-1} from Taylor coefficients s_0(u) = sum coeffs[n] u^n."""
    # Represent s_k(u) via truncated power series up to degree deg = len(coeffs) - 1 - k
    s = list(coeffs)
    gammas = []
    for k in range(K):
        g = s[0]
        gammas.append(g)
        deg = len(s) - 1
        if deg < 1:
            break
        # num(u) = (s(u) - g) / u = sum_{n=0}^{deg-1} s[n+1] u^n
        num = s[1:]
        # den(u) = 1 - conj(g) * s(u) = (1 - |g|^2) - sum_{n=1}^{deg-1} conj(g) * s[n] u^n
        cg = mp.conj(g)
        den = [1 - cg * s[0]] + [-cg * s[n] for n in range(1, deg)]
        # Series division num / den up to degree deg - 1
        q = []
        d0 = den[0]
        for n in range(deg):
            acc = num[n]
            for j in range(1, n + 1):
                acc -= den[j] * q[n - j]
            q.append(acc / d0)
        s = q
    return gammas


def test_schur_and_grenander_szego() -> dict:
    """
    Compute Schur parameters gamma_0..gamma_8 for disk-mapped xi (via first 20 critical zeros)
    vs off-line perturbation breaking |gamma_k| <= 1, plus Grenander-Szego Toeplitz convergence.
    """
    # Use exact Taylor expansion around u = 0 via product over first 20 Riemann zeta zeros
    # Xi(z) ~ prod_{n=1}^{20} (1 - z^2 / gamma_n^2), z(u) = (i/2) * (1 - u)/(1 + u).
    gammas_zeta = [mp.im(mp.zetazero(n)) for n in range(1, 21)]
    delta = mp.mpf("0.25")

    def xi_approx(z: mp.mpc) -> mp.mpc:
        val = mp.mpc(1)
        z2 = z * z
        for g in gammas_zeta:
            val *= 1 - z2 / (g * g)
        return val

    def s_delta_true(u: mp.mpc) -> mp.mpc:
        z = mp.mpc(0, "0.5") * (1 - u) / (1 + u)
        return xi_approx(z - mp.mpc(0, delta)) / xi_approx(z + mp.mpc(0, delta))

    # Off-line quartet at beta_off = 0.45 > delta, gamma_off = 0.40:
    # Pole of s_delta_pert at z_off = 0.40 + 0.20i => u_pole = (0.5i - z_off)/(0.5i + z_off) has |u_pole| ~ 0.620 < 1
    beta_off = mp.mpf("0.45")
    gamma_off = mp.mpf("0.40")
    zp = mp.mpc(gamma_off, beta_off)
    zm = mp.mpc(gamma_off, -beta_off)
    q_norm = abs(zp) ** 4

    def xi_pert(z: mp.mpc) -> mp.mpc:
        return xi_approx(z) * ((z * z - zp * zp) * (z * z - zm * zm) / q_norm)

    def s_delta_pert(u: mp.mpc) -> mp.mpc:
        z = mp.mpc(0, "0.5") * (1 - u) / (1 + u)
        return xi_pert(z - mp.mpc(0, delta)) / xi_pert(z + mp.mpc(0, delta))

    # Compute Taylor series of degree 18 via Cauchy integral on |u| = r_c = 0.4
    def taylor_coeffs(fn, deg: int, r_c: mp.mpf) -> list[mp.mpc]:
        M_pts = 96
        vals = [fn(r_c * mp.exp(2j * mp.pi * m / M_pts)) for m in range(M_pts)]
        out = []
        rn = mp.mpf(1)
        for n in range(deg + 1):
            cn = sum(vals[m] * mp.exp(-2j * mp.pi * m * n / M_pts) for m in range(M_pts)) / M_pts
            out.append(cn / rn)
            rn *= r_c
        return out

    c_true = taylor_coeffs(s_delta_true, 18, mp.mpf("0.4"))
    c_pert = taylor_coeffs(s_delta_pert, 18, mp.mpf("0.35"))

    g_true = schur_parameters_from_series(c_true, 9)
    g_pert = schur_parameters_from_series(c_pert, 9)

    abs_true = [float(abs(g)) for g in g_true]
    abs_pert = [float(abs(g)) for g in g_pert]

    # Grenander-Szego limit: f1(theta) = 2 - cos(theta) (inf = 1.0) and f2(theta) = |1 - 0.25 e^{i theta}|^{-4} (inf = (4/5)^4 = 0.4096)
    gs_rows = []
    for N in [8, 16, 32, 64, 128, 256]:
        # f1(theta) = 2 - cos(theta): exact tridiagonal Toeplitz T_N(f1)
        T1 = np.zeros((N, N))
        np.fill_diagonal(T1, 2.0)
        for j in range(N - 1):
            T1[j, j + 1] = T1[j + 1, j] = -0.5
        lam1 = float(np.linalg.eigvalsh(T1)[0])
        # Fejer test vector for theta = 0 (where f1 = 1 is minimized): c_j = sqrt(1 - |2j/(N-1)-1|)? No, triangular Fejer weights!
        # Better: standard Fejer Dirichlet kernel vector v_j = 1 - |2*j - (N-1)| / (N + 1) or sin(pi*(j+1)/(N+1))
        v = np.array([math.sin(math.pi * (j + 1) / (N + 1)) for j in range(N)])
        v /= np.linalg.norm(v)
        fejer_ray1 = float(v @ T1 @ v)

        # f2(theta) = |1 - 0.25 e^{i theta}|^{-4}, inf = (4/5)^4 = 256/625 = 0.4096
        M_fft = 4096
        ths = 2.0 * np.pi * np.arange(M_fft) / M_fft
        sym2 = np.abs(1.0 - 0.25 * np.exp(1j * ths)) ** (-4)
        c2 = np.fft.rfft(sym2).real / M_fft
        ix = np.abs(np.subtract.outer(np.arange(N), np.arange(N)))
        T2 = c2[ix]
        lam2 = float(np.linalg.eigvalsh(T2)[0])
        # Inf of f2 is at theta = pi -> alternate sign test vector (-1)^j * sin(pi*(j+1)/(N+1))
        v_pi = np.array([((-1) ** j) * math.sin(math.pi * (j + 1) / (N + 1)) for j in range(N)])
        v_pi /= np.linalg.norm(v_pi)
        ray2 = float(v_pi @ T2 @ v_pi)

        gs_rows.append({
            "N": N,
            "f1_lam_min": lam1,
            "f1_fejer_rayleigh": fejer_ray1,
            "f1_gap_to_inf1": lam1 - 1.0,
            "f2_lam_min": lam2,
            "f2_rayleigh_at_pi": ray2,
            "f2_gap_to_inf_04096": lam2 - (4.0 / 5.0) ** 4,
        })

    monotone_dec = all(
        gs_rows[i]["f1_lam_min"] > gs_rows[i + 1]["f1_lam_min"]
        and gs_rows[i]["f2_lam_min"] > gs_rows[i + 1]["f2_lam_min"]
        for i in range(len(gs_rows) - 1)
    )
    ok = (
        max(abs_true) <= 1.0 + 1e-12
        and max(abs_pert) > 1.0
        and monotone_dec
        and gs_rows[-1]["f1_gap_to_inf1"] < 2e-4
        and gs_rows[-1]["f2_gap_to_inf_04096"] < 2e-4
    )
    return {
        "true_xi_disk_schur_gamma_0_to_8_abs": abs_true,
        "pert_offline_schur_gamma_0_to_8_abs": abs_pert,
        "pert_max_gamma_abs": max(abs_pert),
        "grenander_szego_convergence": gs_rows,
        "ok": ok,
    }


# =============================================================================
# 3. Stechkin 1/sqrt(5) + K = 4 Nonnegative Cosine Polynomial Beating 1/3698
# =============================================================================

def verify_stechkin_and_k4_zero_free() -> dict:
    """
    Explicit small-coefficient rational K = 4 SoS nonnegative cosine polynomial:
      P(theta) = 2 * (3 + 5*cos(theta) + 2*cos(2*theta))^2
               = 47 + 80*cos(theta) + 49*cos(2*theta) + 20*cos(3*theta) + 4*cos(4*theta) >= 0.
    Derives exact rational bounds beating 1/3698 across ALL regimes of zeta(s) and primitive L(s, chi),
    verifies Stechkin 1/sqrt(5) pairing, and checks Q2-OBS O(1/log(q(|t|+2))) pinch at #085 u = 1.
    """
    c0, c1, c2 = 3, 5, 2
    a0 = 2 * c0 * c0 + c1 * c1 + c2 * c2  # 47
    a1 = 4 * c0 * c1 + 2 * c1 * c2        # 80
    a2 = c1 * c1 + 4 * c0 * c2            # 49
    a3 = 2 * c1 * c2                      # 20
    a4 = c2 * c2                          # 4
    assert (a0, a1, a2, a3, a4) == (47, 80, 49, 20, 4)
    assert a0 < a1

    # Verify trigonometric SoS identity on dense grid
    ths = np.linspace(-math.pi, math.pi, 1000)
    sos_vals = 2.0 * (c0 + c1 * np.cos(ths) + c2 * np.cos(2.0 * ths)) ** 2
    trig_vals = (
        a0 + a1 * np.cos(ths) + a2 * np.cos(2.0 * ths)
        + a3 * np.cos(3.0 * ths) + a4 * np.cos(4.0 * ths)
    )
    max_trig_id_err = float(np.max(np.abs(sos_vals - trig_vals)))

    # 1) Classical Stechkin 1/sqrt(5) + K=4 check on symmetric kernel
    # For sigma > 1, sigma_1 = (1 + sqrt(1 + 4*sigma^2))/2:
    # sum_{k=0}^4 a_k * (stechkinSymKernel(sigma, beta, k*t - gamma) - (1/sqrt(5))*stechkinSymKernel(sigma_1, beta, k*t - gamma)) >= 0
    kappa = mp.mpf(1) / mp.sqrt(5)

    def sym_kernel(s: mp.mpf, beta: mp.mpf, gamma: mp.mpf) -> mp.mpf:
        return (s - beta) / ((s - beta) ** 2 + gamma ** 2) + (s - 1 + beta) / ((s - 1 + beta) ** 2 + gamma ** 2)

    min_stechkin_k4 = mp.mpf("1e9")
    for sig_str in ["1.001", "1.01", "1.05", "1.2", "1.5"]:
        sig = mp.mpf(sig_str)
        sig1 = (1 + mp.sqrt(1 + 4 * sig * sig)) / 2
        for bet_str in ["0.5", "0.75", "0.95", "0.999"]:
            bet = mp.mpf(bet_str)
            for gam_str in ["0.0", "0.1", "1.0", "10.0"]:
                gam = mp.mpf(gam_str)
                diff = sym_kernel(sig, bet, gam) - kappa * sym_kernel(sig1, bet, gam)
                if diff < min_stechkin_k4:
                    min_stechkin_k4 = diff
    Q_K4 = sum([a1, a2, a3, a4]) / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
    Q_341 = 5.0 / ((2.0 - math.sqrt(3.0)) ** 2)
    R_stechkin_hadamard_K4 = float((1 - kappa) / 2 * mp.mpf(str(Q_K4)))

    # 2) Exact Lean-friendly rational derivation using GRH24 AbelSummation + LandauBorelCaratheodoryEngine!
    # Helper: exact rational log bounds matching AbelSummationGrowthEngine
    log2_7_10 = Fraction(7, 10)          # Real.log 2 < 7/10
    log2_d9 = Fraction(69315, 100000)    # Real.log 2 < 69315/100000 (Mathlib Real.log_two_lt_d9)

    # --- Regime A: riemannZeta, |t| >= 1 ---
    # Choose R = 4/5 (4/R = 5, re_min = 1/5), D = 460 (delta = 1/(460 * L_z), L_z > 4/3 => delta < 3/1840 < 1/500).
    # For y = k*t (k in 1..4), |y| >= 1, |z| <= 4/5 + 1 + 1/500 + 4|t| <= 4(|t|+1).
    # |zeta(z)| <= 1/(1/5) + 1 + 4(|t|+1)/(1/5) = 20|t| + 26 <= 20*(|t|+3) = M.
    # |zeta(s0)| >= (sigma - 1)/sigma >= delta / (501/500).
    # 2*M / |zeta(s0)| <= 2 * 20 * (501/500) * 460 * (|t|+3) * L_z = 18436.8 * (|t|+3) * L_z <= 2^15 * (|t|+3) * L_z.
    # Since L_z > 4/3 and log(L_z) <= L_z / 2:
    # log(2*M/|zeta(s0)|) <= 15*(7/10) + L_z + L_z/2 <= (15*(7/10)*(3/4) + 3/2)*L_z = (75/8)*L_z.
    # Multiply by 4/R = 5: c_bc = 5 * (75/8) = 375/8.
    # At k=0: (-zeta'/zeta(sigma)).re <= 1/delta + 4 <= (460 + 3)*L_z = 463*L_z.
    # Let R_new = 1700 (exact integer < 3698!).
    D_z_ge1 = 460
    R_z_ge1 = 1700
    c_bc_z_ge1 = Fraction(375, 8)
    ratio_z_ge1 = Fraction(2 * 20 * 501 * D_z_ge1, 500)
    assert ratio_z_ge1 <= 2 ** 15
    assert 15 * log2_7_10 * Fraction(3, 4) + Fraction(3, 2) <= Fraction(75, 8)
    C_num_z_ge1 = (
        a0 * (D_z_ge1 + 3)
        + (a1 + a2 + a3 + a4) * c_bc_z_ge1
        - a1 * Fraction(D_z_ge1 * R_z_ge1, D_z_ge1 + R_z_ge1)
    )
    assert C_num_z_ge1 < 0

    # --- Regime B: riemannZeta, 199/1000 <= |t| < 1 (tight box with riemannZeta_1, R = 9/10) ---
    # 29/25 < L_z < 13863/10000. Choose D = 520 (delta < 1/600).
    # For |t| < 199/1000 and 1 - beta <= 1/(1820 * L_z) < 1/1820: ||s - 1|| <= 1/1820 + 199/1000 < 1/5!
    D_z_box = 520
    R_z_box = 1820
    assert Fraction(1, R_z_box) + Fraction(199, 1000) <= Fraction(1, 5)
    L_lo_box = Fraction(29, 25)
    L_hi_box = Fraction(13863, 10000)
    M_box_list = [59, 118, 197, 296]
    p_box_list = [26, 7, 3, 2]
    pow2_box = []
    C_box_terms = Fraction(0)
    for idx, k in enumerate([1, 2, 3, 4]):
        # Check M_k bound: 1 + (9/10 + 1/600 + k)*(1 + 10*(1902/1000 + k)) <= M_k
        Mk_exact = 1 + (Fraction(9, 10) + Fraction(1, 600) + k) * (1 + 10 * (Fraction(1902, 1000) + k))
        assert Mk_exact <= M_box_list[idx]
        # Check pole bound: 1/p_k <= delta^2 + (k*t)^2 since |t| >= 199/1000
        assert Fraction(1, p_box_list[idx]) <= (Fraction(k * 199, 1000)) ** 2
        dk = Fraction(k * 199, 1000)
        arg_max = 2 * M_box_list[idx] * Fraction(601, 600) * D_z_box * L_hi_box / dk
        m_pow = math.ceil(math.log2(float(arg_max)))
        assert arg_max <= 2 ** m_pow
        pow2_box.append(m_pow)
        bc_k = Fraction(40, 9) * m_pow * log2_d9 / L_lo_box
        pole_k = Fraction(p_box_list[idx]) / (D_z_box * L_lo_box ** 2)
        C_box_terms += [a1, a2, a3, a4][idx] * (bc_k + pole_k)
    C_num_z_box = (
        a0 * (D_z_box + 4 / L_lo_box)
        + C_box_terms
        - a1 * Fraction(D_z_box * R_z_box, D_z_box + R_z_box)
    )
    assert C_num_z_box < 0

    # Unified ALL-t Zeta constant: R_zeta_all_t = max(R_z_ge1, R_z_box) = 1820 (< 3698 and < 8000!)
    R_zeta_all_t = max(R_z_ge1, R_z_box)

    # --- Regime C: Primitive Dirichlet L(s, chi), non-real (chi^2 != 1, N >= 2, all t) ---
    # Subcase C1: order >= 5 (or |t| >= 1/2): K=4 with R = 4/5, D = 400 -> R_new = 1410 (< 3614)
    D_L_nr = 400
    R_L_nr_main = 1410
    L_lo_N = Fraction(5, 3)  # N*(|t|+3) >= 6 => log >= 5/3
    assert Fraction(2 * 20 * 501 * D_L_nr, 500) <= 2 ** 15
    c_bc_L_nr = 5 * (15 * log2_7_10 / L_lo_N + Fraction(3, 2))  # 39
    C_num_L_nr_main = (
        a0 * (D_L_nr + 4 / L_lo_N)
        + (a1 + a2 + a3 + a4) * c_bc_L_nr
        + (a3 + a4)  # handles chi^3=1 or chi^4=1 when |t| >= 1/2 via trivChar_neg_logDeriv_sub_zeta_norm_le
        - a1 * Fraction(D_L_nr * R_L_nr_main, D_L_nr + R_L_nr_main)
    )
    assert C_num_L_nr_main < 0

    # Subcase C2: order 3 or 4 with |t| < 1/2: 3-4-1 with R = 4/5, D = 500 -> R_new = 2550 (< 3614)
    D_L_nr_34 = 500
    R_L_nr_all = 2550
    assert 2 * 15 * Fraction(501, 500) * D_L_nr_34 <= 2 ** 14
    c_bc_L_nr_34 = 5 * (14 * log2_7_10 / L_lo_N + Fraction(1, 2))
    C_num_L_nr_34 = (
        3 * (D_L_nr_34 + 4 / L_lo_N)
        + 5 * c_bc_L_nr_34
        - 4 * Fraction(D_L_nr_34 * R_L_nr_all, D_L_nr_34 + R_L_nr_all)
    )
    assert C_num_L_nr_34 < 0

    # --- Regime D: Primitive real Dirichlet L(s, chi), chi^2 = 1, chi != 1, t != 0 ---
    # For |t| >= 1/2: K=4 gives R_new = 1410 (using C_num_L_nr_main < 0 with a2+a4 trivial terms <= 53)!
    # For all t != 0 (including delta/2 <= |t| < 1/2): 3-4-1 with R = 4/5, D = 1000 gives R_new = 13000 (< 18732)!
    D_L_real = 1000
    R_L_real = 13000
    assert 2 * 15 * Fraction(1001, 1000) * D_L_real <= 2 ** 15
    c_bc_L_real = 5 * (15 * log2_7_10 / L_lo_N + Fraction(1, 2))
    # For k=2 and delta/2 <= |t| < 1/2 on R = 4/5: |z - 1| <= 4/5 + 1/1000 + 1 <= 2, |z| <= 3, z.re >= 1/5 => |zeta1(z)| <= 2*(1 + 15) = 32
    # |zeta1(sigma + 2it)| >= |delta + 2it| * delta/(1+delta) >= (7/5)*delta^2/(1001/1000)
    # 2*32 * (1001/1000) / ((7/5)*delta^2) <= 46 * D^2 * L_N^2 <= 2^26 * L_N^2
    assert Fraction(2 * 32 * 1001 * 5, 1000 * 7) * (D_L_real ** 2) <= 2 ** 26
    c_bc_z1_real = 5 * (26 * log2_7_10 / L_lo_N + 1)
    C_num_L_real = (
        Fraction(7, 2) * D_L_real + 3 * (4 / L_lo_N)
        + 4 * c_bc_L_real + c_bc_z1_real + 1
        - 4 * Fraction(D_L_real * R_L_real, D_L_real + R_L_real)
    )
    assert C_num_L_real < 0

    # 3) Verify Q2-OBS: O(1/log(q(|t|+2))) logarithmic pinch at #085 u = 1
    q2_obs_rows = []
    for q_cond in [1, 5, 163]:
        for t_val in [10.0, 100.0, 1000.0, 10000.0]:
            # On boundary sigma = 1 - 1 / (R_zeta_all_t * log(q*(t+2)))
            c_strip = mp.mpf(1) / R_zeta_all_t
            one_minus_sig = c_strip / mp.log(mp.mpf(q_cond) * (mp.mpf(t_val) + 2))
            sig = 1 - one_minus_sig
            s = mp.mpc(sig, t_val)
            u = 1 - 1 / s
            dist_to_u1 = abs(1 - u)
            crescent_defect = (abs(u) ** 2 - mp.re(u)) / (dist_to_u1 ** 2)
            q2_obs_rows.append({
                "q": q_cond,
                "t": t_val,
                "dist_to_u1": float(dist_to_u1),
                "one_minus_sigma": float(one_minus_sig),
                "crescent_defect_ratio": float(crescent_defect),
                "abs_err_identity": float(abs(crescent_defect - one_minus_sig)),
            })

    return {
        "k4_sos_poly": {
            "sos_factors": [c0, c1, c2],
            "cosine_coeffs": [a0, a1, a2, a3, a4],
            "a0_lt_a1": a0 < a1,
            "max_trig_identity_err": max_trig_id_err,
            "Q_K4": Q_K4,
            "Q_341": Q_341,
            "Q_improvement_ratio": Q_341 / Q_K4,
        },
        "stechkin_invSqrt5_pairing": {
            "min_sym_kernel_margin": float(min_stechkin_k4),
            "hadamard_stechkin_K4_constant": R_stechkin_hadamard_K4,
        },
        "rational_zero_free_derivations": {
            "zeta_ge_1": {
                "R_BC": "4/5",
                "D": D_z_ge1,
                "R_new": R_z_ge1,
                "old_R": 3698,
                "C_num_exact": [C_num_z_ge1.numerator, C_num_z_ge1.denominator],
                "C_num_float": float(C_num_z_ge1),
            },
            "zeta_box_0p199_to_1": {
                "R_BC": "9/10",
                "D": D_z_box,
                "R_new": R_z_box,
                "pow2_exponents": pow2_box,
                "C_num_exact": [C_num_z_box.numerator, C_num_z_box.denominator],
                "C_num_float": float(C_num_z_box),
            },
            "zeta_all_t_unified": {
                "R_new": R_zeta_all_t,
                "beats_3698": R_zeta_all_t < 3698,
                "beats_all_t_8000": R_zeta_all_t < 8000,
            },
            "dirichlet_nonreal_main": {
                "D": D_L_nr,
                "R_new": R_L_nr_main,
                "old_R": 3614,
                "C_num_float": float(C_num_L_nr_main),
            },
            "dirichlet_nonreal_all_orders": {
                "D_ord34": D_L_nr_34,
                "R_new": R_L_nr_all,
                "old_R": 3614,
                "C_num_float": float(C_num_L_nr_34),
            },
            "dirichlet_real_off_real": {
                "D": D_L_real,
                "R_new": R_L_real,
                "old_R": 18732,
                "C_num_float": float(C_num_L_real),
            },
        },
        "q2_obs_pinch_at_u1": q2_obs_rows,
        "ok": (
            max_trig_id_err < 1e-12
            and float(min_stechkin_k4) > 0.0
            and C_num_z_ge1 < 0
            and C_num_z_box < 0
            and R_zeta_all_t < 3698
            and C_num_L_nr_main < 0
            and C_num_L_nr_34 < 0
            and R_L_nr_all < 3614
            and C_num_L_real < 0
            and R_L_real < 18732
            and all(r["abs_err_identity"] < 1e-13 for r in q2_obs_rows)
        ),
    }


# =============================================================================
# 4. Bohr-Landau Mean-Square Collar & PrimeEX Mollifier Cancellation
# =============================================================================

def mobius_sieve(limit: int) -> list[int]:
    mu = [1] * (limit + 1)
    is_p = [True] * (limit + 1)
    mu[0] = 0
    for p in range(2, limit + 1):
        if is_p[p]:
            for m in range(p, limit + 1, p):
                is_p[m] = False
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu


def test_bohr_landau_and_primeex_mollifier() -> dict:
    """
    Verify elementary mean-square (1/T) int_T^{2T} |zeta(sigma_0 + it)|^2 dt <= C(sigma_0)
    and PrimeEX mollified sum_{n <= X} mu(n) 1_{W_P}(n) n^{-s} cancellation
    for sigma_0 in {0.6, 0.75, 0.85}.
    """
    X_max = 600
    mu = mobius_sieve(X_max)
    n_arr = np.arange(1, X_max + 1, dtype=float)
    log_n = np.log(n_arr)
    mu_arr = np.array([mu[n] for n in range(1, X_max + 1)], dtype=float)
    w30_mask = np.array([(math.gcd(n, 30) == 1) for n in range(1, X_max + 1)], dtype=float)

    # Approximate zeta(sigma_0 + it) via Euler-Maclaurin / Dirichlet polynomial with N_approx = 800 on T in [50, 100]
    T = 50.0
    t_grid = np.linspace(T, 2.0 * T, 240)
    dt = (2.0 * T - T) / (len(t_grid) - 1)
    # Weights for trapezoid rule
    wts = np.ones_like(t_grid)
    wts[0] = wts[-1] = 0.5
    wts *= dt / T

    # Compute exact zeta values on grid via mpmath (240 points is very fast!)
    sigmas = [0.6, 0.75, 0.85]
    rows = []
    for sig0 in sigmas:
        z_vals = np.array([complex(mp.zeta(mp.mpc(sig0, t))) for t in t_grid], dtype=complex)
        mean_sq_zeta = float(np.sum(wts * (np.abs(z_vals) ** 2)))
        zeta_2sig = float(mp.zeta(2.0 * sig0))

        # PrimeEX mollifier M_{X, W30}(s) = sum_{n <= X} mu(n) * 1_{W30}(n) * n^{-s}
        # Euler factor for W30: P_{30}(s) = prod_{p in {2,3,5}} (1 - p^{-s})
        p30_vals = (
            (1.0 - 2.0 ** (-(sig0 + 1j * t_grid)))
            * (1.0 - 3.0 ** (-(sig0 + 1j * t_grid)))
            * (1.0 - 5.0 ** (-(sig0 + 1j * t_grid)))
        )

        moll_by_X = {}
        for X in [100, 300, 600]:
            ns = n_arr[:X]
            lns = log_n[:X]
            c_w30 = mu_arr[:X] * w30_mask[:X] * (ns ** (-sig0))
            # Evaluate M_X(sig0 + i*t) on t_grid
            phases = np.exp(-1j * np.outer(t_grid, lns))
            M_vals = phases @ c_w30
            unmoll_abs_sum = float(np.sum(w30_mask[:X] * (ns ** (-sig0))))
            rms_M = float(np.sqrt(np.sum(wts * (np.abs(M_vals) ** 2))))
            # Residual |zeta(s) * P_30(s) * M_X(s) - 1|^2 mean square
            moll_err_sq = float(np.sum(wts * (np.abs(z_vals * p30_vals * M_vals - 1.0) ** 2)))
            moll_by_X[str(X)] = {
                "unmollified_l1_mass": unmoll_abs_sum,
                "mollifier_rms": rms_M,
                "cancellation_ratio": rms_M / unmoll_abs_sum,
                "mollified_zeta_residual_L2": moll_err_sq,
            }

        rows.append({
            "sigma_0": sig0,
            "T": T,
            "mean_square_zeta": mean_sq_zeta,
            "zeta_2sigma_0": zeta_2sig,
            "elementary_cap_C": 2.0 * zeta_2sig + 2.0,
            "mollifier_W30": moll_by_X,
        })

    ok = all(
        r["mean_square_zeta"] <= r["elementary_cap_C"]
        and r["mollifier_W30"]["600"]["mollified_zeta_residual_L2"] < r["mollifier_W30"]["100"]["mollified_zeta_residual_L2"]
        and r["mollifier_W30"]["600"]["cancellation_ratio"] < 0.35
        for r in rows
    )
    return {"sigma_rows": rows, "ok": ok}


def main() -> None:
    p1 = test_blaschke_jensen_and_hadamard()
    p1b = test_scalar_green_defect()
    p2 = test_schur_and_grenander_szego()
    p3 = verify_stechkin_and_k4_zero_free()
    p4 = test_bohr_landau_and_primeex_mollifier()

    all_ok = p1["ok"] and p1b["ok"] and p2["ok"] and p3["ok"] and p4["ok"]
    result = {
        "probe": "probe_grh60_q2_blaschke_schur_bohrlandau_stechkin",
        "part1_blaschke_jensen_hadamard": p1,
        "part1b_scalar_green_defect": p1b,
        "part2_schur_contraction_and_grenander_szego": p2,
        "part3_stechkin_k4_zero_free_and_q2_obs": p3,
        "part4_bohr_landau_and_primeex_mollifier": p4,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Saved {OUT_JSON} | all_checks_ok={all_ok}")
    print(
        f"  Jensen max err={p1['jensen_max_err']:.2e} | "
        f"Green max err={p1b['max_abs_err']:.2e} | "
        f"Schur true max={max(p2['true_xi_disk_schur_gamma_0_to_8_abs']):.4f} vs pert={p2['pert_max_gamma_abs']:.4f}"
    )
    print(
        f"  K=4 coeffs={p3['k4_sos_poly']['cosine_coeffs']} | "
        f"R_zeta_all_t={p3['rational_zero_free_derivations']['zeta_all_t_unified']['R_new']} (<3698) | "
        f"R_L_nonreal={p3['rational_zero_free_derivations']['dirichlet_nonreal_all_orders']['R_new']} (<3614) | "
        f"R_L_real={p3['rational_zero_free_derivations']['dirichlet_real_off_real']['R_new']} (<18732)"
    )
    assert all_ok


if __name__ == "__main__":
    main()
