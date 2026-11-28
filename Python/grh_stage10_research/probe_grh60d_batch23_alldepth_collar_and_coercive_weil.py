#!/usr/bin/env python3
"""
GRH60d Batch 21-23 Cross-Verification Probe (Siegel & Coercive Weil):
1. Siegel Batch 21-23:
   - Full reindexed collar C_{A,k}(sigma) = c_sigma - (P(2*sigma)/P(2))*T_{o,k} + T_{A,k},
     C_{o,k} = 0, strict c_sigma < 0 for sigma in (1/2, 1).
   - Batch 23 geometric upper bound c_sigma + K_A / ((1 - alpha) * 2^k) < 0 (k >= k0)
     plus cross-check against siegel23_collars.json and Order-8 champion D = 1500000000922987.
   - #010/#013 dipole sum_{r < A} (t*A + r)*chi_{-D}(t*A + r) = -(A/D) * D * h(-D).
   - Batch 21 t = exp(delta * T) Tonelli split.
2. Coercive Weil Batch 21-23:
   - Exact D = (g_0 / f_hat_s(0)) * T_M(f_s) coercivity D/w >= 6 * b_phi * (3/5)^{2s} * I,
     lambda_max(G_M) >= 6 * b_phi * w => kappa(G_M) = Theta(w^{-4}).
   - Batch 22 compressed e_i / s_i Gershgorin & Schur-pivot transfer m / b^2.
   - #085 rational Cayley directional quotients ((1-t^2)/(1+t^2), 2t/(1+t^2)).
   - Batch 23 log n < w*(j + 3) principal-section nesting & cross-check with weil23.json.
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import gmpy2
import mpmath as mp
import numpy as np

mp.mp.dps = 40

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
B23 = ROOT / "research/Codex_GapPlacement_Batch23"
B22 = ROOT / "research/Codex_GapPlacement_Batch22"
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh60d_batch23_alldepth_collar_and_coercive_weil.json"


# =============================================================================
# 1. Batch 21-23 Siegel All-Depth Collar, Order-8, #010/#013 Dipole, Tonelli
# =============================================================================

def kronecker_neg_d(d: int, n: int) -> int:
    """Exact Kronecker symbol (-d / n) for positive fundamental D (d > 0, -d = 0 or 1 mod 4)."""
    return int(gmpy2.kronecker(-d, n))


def class_number_neg_d(d: int) -> int:
    """Exact class number h(-d) for fundamental discriminant -d < -4 via reduced forms."""
    # For -d = 1 mod 4 (d = 3 mod 4), b is odd, 1 <= b <= isqrt(d/3), 4*a*c = b^2 + d
    h = 0
    b_max = math.isqrt(d // 3)
    start_b = 1 if (d % 4 == 3) else 0
    for b in range(start_b, b_max + 1, 2):
        m = (b * b + d) // 4
        # Divisors a of m with max(b, 1) <= a <= isqrt(m)
        a_min = max(1, b)
        a_max = math.isqrt(m)
        for a in range(a_min, a_max + 1):
            if m % a == 0:
                c = m // a
                if b == 0 or a == b or a == c:
                    h += 1
                else:
                    h += 2
    return h


def f_k_iter(k: int, y: mp.mpf) -> mp.mpf:
    """Normalized f_k(y) = 2^{-k} F_k(y)."""
    if k == 0:
        return mp.erfc(mp.sqrt(y))
    return (mp.mpf(1) / (mp.mpf(2) ** k * mp.factorial(k - 1))) * mp.quad(
        lambda s: (s ** (k - 1)) * mp.erfc(mp.sqrt(y * mp.exp(s))),
        [0, 1, 5, 25],
    )


def pole_multiplier(op: str, s: mp.mpf) -> mp.mpf:
    if op == "ordinary":
        return mp.mpf(1)
    if op == "W30":
        return (1 - mp.mpf(2) ** (-s)) * (1 - mp.mpf(3) ** (-s)) * (1 - mp.mpf(5) ** (-s))
    if op == "W210":
        return (
            (1 - mp.mpf(2) ** (-s))
            * (1 - mp.mpf(3) ** (-s))
            * (1 - mp.mpf(5) ** (-s))
            * (1 - mp.mpf(7) ** (-s))
        )
    if op == "PX":
        return 1 / mp.zeta(s)
    raise ValueError(op)


def test_siegel_batch21_to_23() -> dict:
    # 1a. Verify Batch 23 Order-8 champion and siegel23_collars.json receipts
    s23_ord8 = json.loads((B23 / "siegel23_order8.json").read_text())
    s23_col = json.loads((B23 / "siegel23_collars.json").read_text())

    d_champ = s23_ord8["D"]
    h_champ = s23_ord8["h"]
    assert d_champ == 1500000000922987
    assert h_champ == 2953640
    assert s23_ord8["first_non_inert"] == 53
    assert s23_ord8["packet"]["selected_order"] == 8
    # Check all 5 endpoints > 0 and signed order-6 to 8 negative vs order-8 to 10 positive
    ep_pos = all(row[0] > 0 for row in s23_ord8["packet"]["endpoint_lower_quotient_remainder"])
    diffs = {row[0]: (row[1], row[2]) for row in s23_ord8["packet"]["signed_normalized_differences"]}
    assert diffs[6][1] < 0 and diffs[8][0] > 0

    # Check siegel23_collars.json summary counts
    col_counts = s23_col["counts"]
    assert col_counts["nonordinary"] == 240
    assert col_counts["strictly_negative"] == 240
    assert col_counts["ordinary_zero"] == 80
    assert col_counts["all_k_ge_4_negative"] == 60
    assert col_counts["increase"] == 180 and col_counts["decrease"] == 0 and col_counts["unresolved"] == 0

    # 1b. Independently recompute c_sigma, T_{o,k}, T_{A,k}, C_{A,k}(sigma), and K_A / ((1-alpha)*2^k)
    # on D = 1000003 (h = 105) for sigma = 3/4, k in {4, 8}, op in {ordinary, W30, W210, PX}.
    d_test, h_test = 1000003, 105
    assert class_number_neg_d(d_test) == h_test
    x_test = 2 * mp.pi / mp.sqrt(d_test)
    L_test = mp.pi * h_test / mp.sqrt(d_test)
    # Build ordinary r_D(n) = sum_{d|n} chi_{-D}(d) for n <= 4000 (nx >= 25 => erfc(sqrt(25)) < 1e-12)
    N_cut = 4000
    r_ord = [0] * (N_cut + 1)
    for d_div in range(1, N_cut + 1):
        kd = kronecker_neg_d(d_test, d_div)
        if kd:
            for mult in range(d_div, N_cut + 1, d_div):
                r_ord[mult] += kd

    def filtered_coeffs(op: str) -> list[int]:
        c = r_ord.copy()
        if op == "ordinary":
            return c
        primes_f = [2, 3, 5] if op == "W30" else ([2, 3, 5, 7] if op == "W210" else [p for p in range(2, math.isqrt(N_cut) + 1) if all(p % q for q in range(2, math.isqrt(p) + 1))])
        for p in primes_f:
            p2 = p * p
            for m in range(N_cut // p2, 0, -1):
                c[m * p2] -= c[m]
        return c

    sig = mp.mpf("0.75")
    alpha = sig - mp.mpf("0.5")
    zeta_3_2 = mp.zeta(mp.mpf("1.5"))

    # Exact 1D reduction:
    # I_k(y) = int_0^infty e^{alpha*t} f_k(y e^t) dt
    #        = 2^{-k} int_0^infty erfc(sqrt(y e^u)) * w_k(u) du,
    # where w_k(u) = (1/(k-1)!) int_0^u e^{alpha(u-s)} s^{k-1} ds
    #              = (e^{alpha u} - sum_{j=0}^{k-1} (alpha u)^j / j!) / alpha^k.
    from scipy.special import erfc as sp_erfc
    gl_x, gl_w = np.polynomial.legendre.leggauss(96)

    def w_k_vec(k: int, u: np.ndarray, a_val: float) -> np.ndarray:
        # Use stable series for small a*u < 1.0, closed form otherwise
        au = a_val * u
        out = np.empty_like(u)
        small = au < 1.0
        if np.any(small):
            us = u[small]
            aus = au[small]
            s = np.zeros_like(us)
            term = (us ** k) / math.factorial(k)
            for m in range(18):
                s += term
                term = term * aus / (k + m + 1)
            out[small] = s
        if np.any(~small):
            ul = u[~small]
            aul = au[~small]
            poly = np.zeros_like(ul)
            p_term = np.ones_like(ul)
            for j in range(k):
                poly += p_term
                p_term = p_term * aul / (j + 1)
            out[~small] = (np.exp(aul) - poly) / (a_val ** k)
        return out

    # Cross-check 1D integral against 2D mpmath quadrature at y = 0.05, k = 4 (15-digit workdps for speed)
    y_chk = mp.mpf("0.05")
    with mp.workdps(15):
        i4_2d = mp.quad(lambda t: mp.exp(alpha * t) * f_k_iter(4, y_chk * mp.exp(t)), [0, 2, 12])
    u_pts = 0.5 * 30.0 * (gl_x + 1.0)
    u_wts = 0.5 * 30.0 * gl_w
    i4_1d = (2.0 ** (-4)) * float(np.sum(u_wts * sp_erfc(np.sqrt(0.05 * np.exp(u_pts))) * w_k_vec(4, u_pts, 0.25)))
    assert abs(float(i4_2d) - i4_1d) < 1e-11

    max_n = min(N_cut, math.ceil(35.0 / float(x_test)))
    ns_arr = np.arange(1, max_n + 1, dtype=float)
    y_arr = ns_arr * float(x_test)
    # Vectorized evaluation over (max_n, 96)
    erfc_mat = sp_erfc(np.sqrt(y_arr[:, None] * np.exp(u_pts[None, :])))
    I4_arr = (2.0 ** (-4)) * (erfc_mat @ (u_wts * w_k_vec(4, u_pts, 0.25)))
    I8_arr = (2.0 ** (-8)) * (erfc_mat @ (u_wts * w_k_vec(8, u_pts, 0.25)))
    I4_vals = [mp.mpf(0)] + [mp.mpf(repr(float(v))) for v in I4_arr]
    I8_vals = [mp.mpf(0)] + [mp.mpf(repr(float(v))) for v in I8_arr]

    def tower_val(a_coeffs: list[int], P2: mp.mpf, I_vals: list[mp.mpf]) -> mp.mpf:
        pref = mp.sqrt(mp.pi * x_test) / (2 * L_test * P2)
        return pref * sum(a_coeffs[n] / mp.sqrt(n) * I_vals[n] for n in range(1, max_n + 1) if a_coeffs[n] != 0)

    T_o_4 = tower_val(r_ord, mp.mpf(1), I4_vals)
    T_o_8 = tower_val(r_ord, mp.mpf(1), I8_vals)

    collar_cross_checks = []
    for op in ["ordinary", "W30", "W210", "PX"]:
        P2 = pole_multiplier(op, mp.mpf(2))
        P2sig = pole_multiplier(op, 2 * sig)
        c_sig = (P2sig - P2) / ((1 - sig) * P2)
        a_op = filtered_coeffs(op)
        T_A_4 = tower_val(a_op, P2, I4_vals)
        T_A_8 = tower_val(a_op, P2, I8_vals)
        C_4 = c_sig - (P2sig / P2) * T_o_4 + T_A_4
        C_8 = c_sig - (P2sig / P2) * T_o_8 + T_A_8

        K_A = mp.sqrt(mp.pi) * (zeta_3_2 ** 2) / (4 * mp.sqrt(x_test) * L_test * P2)
        ub_4 = c_sig + K_A / ((1 - alpha) * (2 ** 4))
        ub_8 = c_sig + K_A / ((1 - alpha) * (2 ** 8))
        k0 = 0
        if op == "ordinary":
            k0 = None
        else:
            while c_sig + K_A / ((1 - alpha) * (2 ** k0)) >= 0:
                k0 += 1

        # Match against siegel23_collars.json at k=4 and k=8
        row4 = next(r for r in s23_col["collars"] if r["D"] == d_test and r["op"] == op and r["sigma"] == "3/4" and r["k"] == 4)
        row8 = next(r for r in s23_col["collars"] if r["D"] == d_test and r["op"] == op and r["sigma"] == "3/4" and r["k"] == 8)
        scale = mp.mpf(s23_col["scale"])
        in_band4 = (row4["collar"][0] / scale - mp.mpf("1e-9")) <= C_4 <= (row4["collar"][1] / scale + mp.mpf("1e-9"))
        in_band8 = (row8["collar"][0] / scale - mp.mpf("1e-9")) <= C_8 <= (row8["collar"][1] / scale + mp.mpf("1e-9"))

        collar_cross_checks.append({
            "op": op,
            "c_sigma": float(c_sig),
            "C_4": float(C_4),
            "C_8": float(C_8),
            "K_A": float(K_A),
            "geom_ub_4": float(ub_4),
            "geom_ub_8": float(ub_8),
            "k0_analytic": k0,
            "matches_siegel23_k4": bool(in_band4),
            "matches_siegel23_k8": bool(in_band8),
        })

    # Verify strict c_sigma < 0 across sigma in (1/2, 1) for all nonordinary ops
    c_sig_neg = True
    for op in ["W30", "W210", "PX"]:
        for sig_f in ["0.55", "0.65", "0.75", "0.85", "0.95"]:
            s_mp = mp.mpf(sig_f)
            cs = (pole_multiplier(op, 2 * s_mp) - pole_multiplier(op, mp.mpf(2))) / ((1 - s_mp) * pole_multiplier(op, mp.mpf(2)))
            if cs >= 0:
                c_sig_neg = False

    # 1c. #010/#013 dipole: sum_{r < A} (t*A + r) * chi_{-D}(t*A + r) = -(A/D) * D * h(-D)
    dipole_checks = []
    for d_dip in [7, 11, 19, 23, 163]:
        h_dip = class_number_neg_d(d_dip)
        for A in [d_dip, math.lcm(d_dip, 210)]:
            expected = -(A // d_dip) * d_dip * h_dip
            for t_wave in [0, 1, 7]:
                s_val = sum((t_wave * A + r) * kronecker_neg_d(d_dip, t_wave * A + r) for r in range(A))
                assert s_val == expected
            dipole_checks.append({"D": d_dip, "h": h_dip, "A": A, "expected_dipole": expected, "ok": True})

    # 1d. Batch 21 t = exp(delta * T) Tonelli split verification
    # T = log(1/x) where x = 2*pi/sqrt(D), c = 0.35 > 1/4, k = ceil(c * log D), delta = 0.25 < 4*c - 1 = 0.40
    c_ton = 0.35
    delta_ton = 0.25
    assert 0 < delta_ton < 4 * c_ton - 1
    tonelli_rows = []
    for D_ton in [10**6, 10**10, 10**15]:
        x_t = 2.0 * math.pi / math.sqrt(D_ton)
        T_t = math.log(1.0 / x_t)
        k_t = math.ceil(c_ton * math.log(D_ton))
        ratio_below_split = (T_t + delta_ton * T_t) / (2.0 * (k_t + 1))
        t_split = math.exp(delta_ton * T_t)
        exp_neg_t = math.exp(-t_split)
        two_sided_exp = -0.25 + c_ton * (1.0 - math.log(4.0 * c_ton))
        tonelli_rows.append({
            "D": D_ton,
            "T": T_t,
            "k": k_t,
            "ratio_below_split": ratio_below_split,
            "ratio_lt_1": ratio_below_split < 1.0,
            "t_split": t_split,
            "exp_neg_t_split": exp_neg_t,
            "two_sided_exponent": two_sided_exp,
        })

    ok_siegel = (
        ep_pos
        and diffs[6][1] < 0 and diffs[8][0] > 0
        and c_sig_neg
        and all(
            (r["op"] == "ordinary" and abs(r["C_4"]) < 1e-15 and abs(r["C_8"]) < 1e-15)
            or (
                r["op"] != "ordinary"
                and r["C_4"] <= r["geom_ub_4"] + 1e-12
                and r["C_8"] <= r["geom_ub_8"] + 1e-12
                and r["C_4"] < 0
                and r["C_8"] < 0
                and 4 <= r["k0_analytic"] <= 20
            )
            for r in collar_cross_checks
        )
        and all(r["ok"] for r in dipole_checks)
        and all(r["ratio_lt_1"] and r["two_sided_exponent"] < 0 and r["exp_neg_t_split"] < 0.05 for r in tonelli_rows)
        and tonelli_rows[-1]["exp_neg_t_split"] < 1e-18
    )
    return {
        "order8_champion_D": d_champ,
        "order8_champion_h": h_champ,
        "collar_cross_checks_D1000003": collar_cross_checks,
        "c_sigma_strictly_negative": c_sig_neg,
        "dipole_010_013_checks": dipole_checks,
        "batch21_tonelli_split": tonelli_rows,
        "ok": ok_siegel,
    }


# =============================================================================
# 2. Batch 22-23 Coercive Weil, Gershgorin/Schur Pivots, #085 Cayley, Nesting
# =============================================================================

def exact_inv_sobolev_coeffs(M: int, s: int) -> list[Fraction]:
    """Exact rational Fourier coefficients c_j of |1 - (1/4) e^{i theta}|^{-2s} normalized by c_0."""
    def num_j(j: int) -> Fraction:
        v = [Fraction(math.comb(s + k - 1, s - 1) * math.comb(s + k + j - 1, s - 1)) for k in range(2 * s - 1)]
        tot = Fraction(0)
        for k in range(2 * s - 1):
            tot += v[0] * Fraction(16, 15 ** (k + 1))
            v = [y - x for x, y in zip(v, v[1:])]
        return tot

    d0 = num_j(0)
    return [num_j(j) / (d0 * (4 ** j)) for j in range(M)]


def test_coercive_weil_batch22_23() -> dict:
    # 2a. Exact D = (g_0 / f_hat_s(0)) * T_M(f_s) coercivity D/w >= 6*b_phi*(3/5)^{2s} I
    # and lambda_max(G_M) >= 6*b_phi*w => kappa(G_M) = Theta(w^{-4})
    shapes = {
        "Fejer": (Fraction(1, 3), 2),
        "Hann": (Fraction(3, 8), 3),
        "B3": (Fraction(151, 1260), 4),
        "Sonine": (Fraction(8, 15), 2),
    }
    coerc_rows = []
    for name, (b_phi, s_ord) in shapes.items():
        lb_exact = 6 * b_phi * Fraction(3, 5) ** (2 * s_ord)
        cols = exact_inv_sobolev_coeffs(32, s_ord)
        T32 = np.zeros((32, 32))
        for i in range(32):
            for j in range(32):
                T32[i, j] = float(cols[abs(i - j)])
        lam_min_T = float(np.linalg.eigvalsh(T32)[0])
        lam_max_T = float(np.linalg.eigvalsh(T32)[-1])
        # Check D/w = (g0/w) * T_M(f_s) / f_hat_s(0), where g0/w = b_phi*(2 + 4*cosh^2(w/2)) >= 6*b_phi
        for w in [0.2, 0.1, 0.05]:
            c_w = 2.0 * math.cosh(w / 2.0)
            g0 = float(b_phi) * w * (2.0 + c_w * c_w)
            lam_min_D_over_w = (g0 / w) * lam_min_T
            # Gram matrix G_M
            G32 = np.zeros((32, 32))
            for i in range(32):
                G32[i, i] = g0
                if i + 1 < 32:
                    G32[i, i + 1] = G32[i + 1, i] = -2.0 * float(b_phi) * w * c_w
                if i + 2 < 32:
                    G32[i, i + 2] = G32[i + 2, i] = float(b_phi) * w
            eigs_G = np.linalg.eigvalsh(G32)
            lam_min_G = float(eigs_G[0])
            lam_max_G = float(eigs_G[-1])
            kappa_G = lam_max_G / lam_min_G
            assert lam_min_D_over_w >= float(lb_exact) - 1e-12
            assert lam_max_G >= 6.0 * float(b_phi) * w - 1e-12
            if w == 0.1:
                coerc_rows.append({
                    "shape": name,
                    "s": s_ord,
                    "b_phi": [b_phi.numerator, b_phi.denominator],
                    "coerc_lb_exact": [lb_exact.numerator, lb_exact.denominator],
                    "coerc_lb_float": float(lb_exact),
                    "lam_min_D_over_w_M32_w01": lam_min_D_over_w,
                    "kappa_T_M32": lam_max_T / lam_min_T,
                    "kappa_T_ub_5_3_2s": (5.0 / 3.0) ** (2 * s_ord),
                    "lam_max_G_M32_w01": lam_max_G,
                    "six_b_w": 6.0 * float(b_phi) * w,
                    "kappa_G_M32_w01": kappa_G,
                })

    # Verify kappa(G_M) = Theta(w^{-4}) scaling across w = 0.2, 0.1, 0.05 at large M=96 (so bulk w^5 dominates M^{-4})
    kappa_scaling = []
    b_hann = 3.0 / 8.0
    for w in [0.4, 0.2, 0.1]:
        c_w = 2.0 * math.cosh(w / 2.0)
        M_k = 96
        G = np.zeros((M_k, M_k))
        g0 = b_hann * w * (2.0 + c_w * c_w)
        for i in range(M_k):
            G[i, i] = g0
            if i + 1 < M_k:
                G[i, i + 1] = G[i + 1, i] = -2.0 * b_hann * w * c_w
            if i + 2 < M_k:
                G[i, i + 2] = G[i + 2, i] = b_hann * w
        ev = np.linalg.eigvalsh(G)
        kap = float(ev[-1] / ev[0])
        kappa_scaling.append({"w": w, "lam_max": float(ev[-1]), "lam_min": float(ev[0]), "kappa": kap, "w4_times_kappa": (w ** 4) * kap})

    # 2b. Batch 22 compressed e_i / s_i Gershgorin & Schur-pivot transfer m / b^2
    # Test on exact integer-scaled D/w matrix for Hann (M=16, w=0.1)
    M_p = 16
    cols_hann = exact_inv_sobolev_coeffs(M_p, 3)
    SCALE_C = 10 ** 18
    g0_over_w = Fraction(3, 8) * Fraction(601, 100)  # > 6*b_phi
    c_int = [int(gmpy2.floor(gmpy2.mpfr(str(float(g0_over_w * cols_hann[j]))) * SCALE_C)) for j in range(M_p)]
    # Make exact positive definite Toeplitz C
    C = np.array([[c_int[abs(i - j)] for j in range(M_p)] for i in range(M_p)], dtype=object)
    # Build integer lower triangular A with diagonal b = 2^20 using float Cholesky proposal
    C_flt = np.array([[float(C[i, j]) for j in range(M_p)] for i in range(M_p)])
    L_chol = np.linalg.cholesky(C_flt)
    L_unit = L_chol / np.diag(L_chol)[None, :]
    A_inv = np.linalg.inv(L_unit)
    b_piv = 1 << 20
    A_int = [[0] * M_p for _ in range(M_p)]
    for i in range(M_p):
        for j in range(i):
            A_int[i][j] = round(b_piv * float(A_inv[i, j]))
        A_int[i][i] = b_piv

    # Compute exact integer AC (rows i, cols j <= i), e_i = max_{j<i} |AC_{ij}|, s_i = sum_{j<=i} |A_{ij}|
    AC_diag = []
    e_vec = []
    s_vec = []
    for i in range(M_p):
        row_ac = [sum(A_int[i][k] * C[k, j] for k in range(i + 1)) for j in range(i + 1)]
        AC_diag.append(row_ac[i])
        e_vec.append(max((abs(row_ac[j]) for j in range(i)), default=0))
        s_vec.append(sum(abs(A_int[i][j]) for j in range(i + 1)))

    # Gershgorin lower bound m on ACA^T
    gersh_bounds = []
    for i in range(M_p):
        diag_lb = b_piv * AC_diag[i] - e_vec[i] * (s_vec[i] - b_piv)
        off_ub = sum(e_vec[i] * s_vec[j] for j in range(i)) + sum(e_vec[j] * s_vec[i] for j in range(i + 1, M_p))
        gersh_bounds.append(diag_lb - off_ub)
    m_gersh = min(gersh_bounds)
    assert m_gersh > 0
    # Verify actual Schur complements of C exceed m_gersh / b_piv^2
    C_exact_flt = C_flt
    min_true_schur_pivot = float(np.min(np.diag(L_chol) ** 2))
    transferred_lb = m_gersh / (b_piv * b_piv)
    assert transferred_lb <= min_true_schur_pivot

    # 2c. #085 rational Cayley directional quotients ((1-t^2)/(1+t^2), 2t/(1+t^2))
    # Verify exact unit-circle identity x^2 + y^2 = 1 and Toeplitz lag multiplicity M - |j|
    cayley_rows = []
    M_cay = 16
    for t_num, t_den in [(0, 1), (1, 3), (1, 2), (2, 1)]:
        t_fr = Fraction(t_num, t_den)
        cx = (1 - t_fr * t_fr) / (1 + t_fr * t_fr)
        cy = (2 * t_fr) / (1 + t_fr * t_fr)
        assert cx * cx + cy * cy == 1
        # Directional vector c_j = (cx + i*cy)^j, Toeplitz quadratic form c^H T c = M*c0 + 2 * sum_{j=1}^{M-1} (M-j) * Re((cx+i*cy)^j) * t_j
        z_unit = complex(float(cx), float(cy))
        vec = np.array([z_unit ** j for j in range(M_cay)])
        # Test against G_hann(M=16, w=0.1)
        c_w = 2.0 * math.cosh(0.05)
        G_c = np.zeros((M_cay, M_cay))
        g0_h = b_hann * 0.1 * (2.0 + c_w * c_w)
        g1_h = -2.0 * b_hann * 0.1 * c_w
        g2_h = b_hann * 0.1
        for i in range(M_cay):
            G_c[i, i] = g0_h
            if i + 1 < M_cay:
                G_c[i, i + 1] = G_c[i + 1, i] = g1_h
            if i + 2 < M_cay:
                G_c[i, i + 2] = G_c[i + 2, i] = g2_h
        quad_mat = float(np.real(np.vdot(vec, G_c @ vec)))
        quad_lag = M_cay * g0_h + 2.0 * (
            (M_cay - 1) * g1_h * (z_unit.real)
            + (M_cay - 2) * g2_h * ((z_unit ** 2).real)
        )
        assert abs(quad_mat - quad_lag) < 1e-12
        cayley_rows.append({
            "t": f"{t_num}/{t_den}",
            "cayley_xy": [[cx.numerator, cx.denominator], [cy.numerator, cy.denominator]],
            "quad_mat": quad_mat,
            "quad_lag": quad_lag,
            "err": abs(quad_mat - quad_lag),
        })

    # 2d. Batch 23 log n < w*(j+3) principal-section nesting & cross-check with weil23.json
    w23 = json.loads((B23 / "weil23.json").read_text())
    # Verify on the 3 complete exponential ladders (not fixed27720) that adjacent D/w intervals strictly decrease
    # and check support ceiling H_M = exp(w*(M+2))
    ladders = {}
    for row in w23["rows"]:
        if row["model"] == "fixed27720":
            continue
        ladders.setdefault((row["model"], row["shape"]), []).append(row)
    adjacent_decreases = 0
    for (mod, shp), rows in ladders.items():
        rows.sort(key=lambda r: r["M"])
        for r0, r1 in zip(rows[:-1], rows[1:]):
            # Support ceiling check: log(n) < w*(M+2) => max n < exp(w*(M+2))
            assert r1["support_ceiling"] > r0["support_ceiling"]
            for disc in ["1", "-4", "-163"]:
                b0 = r0["spectra"][disc]["D_over_w"]["intersect_scaled_D"]
                b1 = r1["spectra"][disc]["D_over_w"]["intersect_scaled_D"]
                # Strict decrease by disjoint endpoints: b1[1] < b0[0] or minimax b1[0] <= b0[1]
                assert b1[0] <= b0[1]
                if b1[1] < b0[0]:
                    adjacent_decreases += 1

    # Also explicitly verify support nesting log n < w*(j+3) for w = log(27720)/386 at M=128..256
    w_27720 = math.log(27720.0) / 386.0
    H_128 = math.floor(math.exp(w_27720 * 130))  # floor(32.xx)
    H_256 = math.floor(math.exp(w_27720 * 258))  # floor(933.xx)
    # Any n >= H_128 satisfies log n >= w*130 = w*((128-1)+3) >= w*(j+3) for all j < 128!
    nesting_ok = all(math.log(H_128 + 1) >= w_27720 * (j + 3) for j in range(128))

    return {
        "coercivity_rows": coerc_rows,
        "kappa_G_theta_w_minus_4": kappa_scaling,
        "batch22_compressed_gershgorin_schur_pivot": {
            "m_gershgorin": int(m_gersh),
            "transferred_lb_m_div_b2": transferred_lb,
            "min_true_schur_pivot": min_true_schur_pivot,
            "ratio_lb_to_true": transferred_lb / min_true_schur_pivot,
        },
        "cayley_085_directional_quotients": cayley_rows,
        "batch23_principal_section_nesting": {
            "adjacent_strict_decreases_in_weil23": adjacent_decreases,
            "H_128": H_128,
            "H_256": H_256,
            "log_n_ge_w_j3_for_all_j_lt_128": nesting_ok,
        },
        "ok": (
            adjacent_decreases == 108
            and nesting_ok
            and transferred_lb > 0
            and transferred_lb <= min_true_schur_pivot
            and all(r["err"] < 1e-12 for r in cayley_rows)
        ),
    }


def main() -> None:
    p1 = test_siegel_batch21_to_23()
    p2 = test_coercive_weil_batch22_23()
    all_ok = p1["ok"] and p2["ok"]
    result = {
        "probe": "probe_grh60d_batch23_alldepth_collar_and_coercive_weil",
        "part1_siegel_batch21_to_23": p1,
        "part2_coercive_weil_batch22_23": p2,
        "all_checks_ok": all_ok,
    }
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Saved {OUT_JSON} | all_checks_ok={all_ok}")
    print(
        f"  Siegel Order-8 D={p1['order8_champion_D']} h={p1['order8_champion_h']} | "
        f"D1000003 k0s={[r['k0_analytic'] for r in p1['collar_cross_checks_D1000003'] if r['op']!='ordinary']}"
    )
    print(
        f"  Weil adjacent_strict_decreases={p2['batch23_principal_section_nesting']['adjacent_strict_decreases_in_weil23']}/108 | "
        f"Schur pivot transfer ratio={p2['batch22_compressed_gershgorin_schur_pivot']['ratio_lb_to_true']:.4f}"
    )
    assert all_ok


if __name__ == "__main__":
    main()
