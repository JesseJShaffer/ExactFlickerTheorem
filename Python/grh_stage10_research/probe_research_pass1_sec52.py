#!/usr/bin/env python3
"""
Phase II Pass 1 — R4-Sec52 Adversarial Falsifier & Guardrail Stress-Tester (RH/GRH §5(2) / Siegel / Weil).

Stress-tests P1-W1 through P1-W5 rigorously using mpmath (dps = 50 / 100), exact Python ints,
Fractions, NumPy, and SciPy (ZERO gmpy2, ZERO int(float(...)) on coordinates/bins/indices):
  - P1-W1: Certified-Base Auxiliary F_PX(s; chi_D, chi_0) + Riesz-4 DH Hybrid & Q1-OBS / Q1-DH-OBS.
  - P1-W2: Constant-w Coercive D_M/w Toeplitz Symbol & Compressed e_i/s_i Cholesky Transfer (RH-GUARD-30).
  - P1-W3: Stechkin-Widened Blaschke-Hadamard-Schur Contraction on 900-Bisected Cayley Detector (G1-GUARD-04 & Q2-OBS).
  - P1-W4: #010/#013 Anchored Dipole + Split-t Adaptive Tonelli 2^k vs Split-Desert 4^k.
  - P1-W5: Stechkin Higher-K SOS Ceiling & Pven-Wheel PrimeEX Mollified L^2 Moment.
"""

from __future__ import annotations

import json
import math
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.optimize import minimize

ROOT = Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_research_pass1_sec52.json"

mp.mp.dps = 50


# =============================================================================
# Shared Exact Arithmetic & Number Theory Helpers
# =============================================================================

def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d | n) using pure integer arithmetic."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if n == 1:
        return 1
    if n < 0:
        raise ValueError("n must be >= 0")
    res = 1
    m = n
    v2 = 0
    while m % 2 == 0:
        m //= 2
        v2 += 1
    if v2 > 0:
        if d % 2 == 0:
            return 0
        if v2 % 2 == 1 and (d % 8) in (3, 5):
            res = -res
    if m == 1:
        return res
    a = d % m
    b = m
    while a != 0:
        while a % 2 == 0:
            a //= 2
            if b % 8 in (3, 5):
                res = -res
        a, b = b, a
        if a % 4 == 3 and b % 4 == 3:
            res = -res
        a %= b
    return res if b == 1 else 0


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [p for p in range(2, limit + 1) if is_p[p]]


def mobius_sieve(limit: int) -> list[int]:
    mu = [1] * (limit + 1)
    is_p = bytearray(b"\x01") * (limit + 1)
    mu[0] = 0
    is_p[0] = is_p[1] = 0
    for p in range(2, limit + 1):
        if is_p[p]:
            for m in range(p, limit + 1, p):
                if m > p:
                    is_p[m] = 0
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu


def class_number_neg_d(d: int) -> int:
    """Exact class number h(-d) for fundamental discriminant -d < -4 via reduced binary quadratic forms."""
    h = 0
    b_max = math.isqrt(d // 3)
    start_b = 1 if (d % 4 == 3) else 0
    for b in range(start_b, b_max + 1, 2):
        m = (b * b + d) // 4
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


def is_squarefree(n: int) -> bool:
    for p in range(2, math.isqrt(n) + 1):
        if n % (p * p) == 0:
            return False
    return True


def l_one_primitive_real_theta(disc: int, dps: int = 38) -> mp.mpf:
    """
    Exact L(1, chi_disc) for primitive real discriminant disc (|disc| >= 3) via
    theta / incomplete-gamma functional equation (O(sqrt(Q)) convergence).
    """
    Q = abs(disc)
    kappa = 1 if disc < 0 else 0
    with mp.workdps(dps):
        n_cut = math.isqrt(math.ceil(90 * Q / math.pi)) + 8
        spq = mp.sqrt(mp.pi / Q)
        sq = mp.sqrt(Q)
        acc = mp.mpf(0)
        for n in range(1, n_cut + 1):
            c = kronecker_symbol(disc, n)
            if c:
                y = mp.pi * n * n / Q
                if kappa == 1:
                    acc += c * (mp.exp(-y) / n + (mp.pi / sq) * mp.erfc(n * spq))
                else:
                    acc += c * (mp.erfc(n * spq) / n + mp.e1(y) / sq)
        return acc


def mpf_str(x: mp.mpf, digits: int = 18) -> str:
    return mp.nstr(x, digits)


# =============================================================================
# P1-W1: Certified-Base Auxiliary F_PX(s; chi_D, chi_0) + Riesz-4 DH Hybrid
# =============================================================================

def primeex_biquadratic_coeffs(d1: int, d2: int, limit: int) -> list[int]:
    """
    Compute exact multiplicative coefficients a_12^{PX}(n) for
    F_PX(s; chi_d1, chi_d2) = zeta(2s)^{-1} * zeta(s) * L(s, chi_d1) * L(s, chi_d2) * L(s, chi_d1*chi_d2)
    up to n <= limit.
    """
    primes = sieve_primes(limit)
    a = [0] * (limit + 1)
    a[1] = 1
    # Local factor at p: a_12(p^k) via 4-fold convolution of {1, c1, c2, c1*c2},
    # then a_px(p^k) = a_12(p^k) - a_12(p^{k-2}).
    for p in primes:
        c1 = kronecker_symbol(d1, p)
        c2 = kronecker_symbol(d2, p)
        facs = [1, c1, c2, c1 * c2]
        # Compute max power e_max such that p^e_max <= limit
        e_max = 0
        pk = 1
        while pk <= limit:
            pk *= p
            e_max += 1
        e_max -= 1
        a12_loc = [0] * (e_max + 1)
        a12_loc[0] = 1
        for f in facs:
            if f != 0:
                for k in range(1, e_max + 1):
                    a12_loc[k] += f * a12_loc[k - 1]
        apx_loc = [a12_loc[0]]
        if e_max >= 1:
            apx_loc.append(a12_loc[1])
        for k in range(2, e_max + 1):
            apx_loc.append(a12_loc[k] - a12_loc[k - 2])

        # Multiplicative update for numbers coprime to p
        pk = p
        for e in range(1, e_max + 1):
            w = apx_loc[e]
            if w != 0:
                max_m = limit // pk
                for m in range(1, max_m + 1):
                    if m % p != 0 and a[m] != 0:
                        a[m * pk] = a[m] * w
            pk *= p
    return a


def run_p1_w1() -> dict:
    mp.mp.dps = 50
    base_discs = [-3, -4, 5, 8]
    test_Ds = [163, 10343, 77683, 85507, 462883]

    # Exact base L(1, chi_0)
    L1_base = {}
    for d0 in base_discs:
        q0 = abs(d0)
        vec0 = [kronecker_symbol(d0, n) for n in range(q0)]
        L1_base[d0] = mp.dirichlet(1, vec0)

    # Exact L(1, chi_{-D}) via class number formula (cross-checked on D=163 with theta)
    L1_D = {}
    h_D = {}
    for D in test_Ds:
        assert D % 4 == 3 and is_squarefree(D), f"-{D} must be squarefree fundamental discriminant"
        h = class_number_neg_d(D)
        h_D[D] = h
        L1_D[D] = mp.pi * h / mp.sqrt(D)
    assert abs(L1_D[163] - l_one_primitive_real_theta(-163, dps=50)) < mp.mpf("1e-45")

    zeta2 = mp.zeta(2)
    N_trunc = 4000
    log_ns = [mp.log(n) for n in range(N_trunc + 1)]
    inv_n2 = [mp.mpf(0)] + [mp.mpf(1) / (n * n) for n in range(1, N_trunc + 1)]

    # GRH57b unconditional_dh_core: dhContractUnconditional = (1/1040, 1/(2e16), 1/45)
    c1_dh = mp.mpf(1) / 1040
    c2_dh = mp.mpf(1) / (2 * mp.mpf(10) ** 16)
    delta_abs_dh = mp.mpf(1) / 45

    pair_rows = []
    # Compute full 20 pairs: L(1, chi_D chi_0), R_PX, truncated Taylor c_0..c_10, R_PX / (1 - beta_page)
    for D in test_Ds:
        l4D = mp.log(4 * D)
        beta_page_D = 1 - mp.mpf(1) / (383 * mp.log(D * D))
        one_minus_beta_page = 1 - beta_page_D
        for d0 in base_discs:
            q0 = abs(d0)
            assert math.gcd(D, q0) == 1
            d_prod = (-D) * d0
            Q = D * q0
            L1_prod = l_one_primitive_real_theta(d_prod, dps=36)
            R_px = L1_D[D] * L1_base[d0] * L1_prod / zeta2
            ratio_page = R_px / one_minus_beta_page

            # Truncated PrimeEX biquadratic series around s = 2 (R = 11/8)
            apx = primeex_biquadratic_coeffs(-D, d0, N_trunc)
            assert all(v >= 0 for v in apx)
            taylor_c = []
            fact = mp.mpf(1)
            for m in range(11):
                if m > 0:
                    fact *= m
                if m == 0:
                    val = sum(apx[n] * inv_n2[n] for n in range(1, N_trunc + 1) if apx[n])
                else:
                    val = sum(apx[n] * (log_ns[n] ** m) * inv_n2[n] for n in range(2, N_trunc + 1) if apx[n]) / fact
                taylor_c.append(val)
            # Check disk Cauchy envelope ratio at R = 11/8: c_m * (11/8)^m
            R_disk = mp.mpf(11) / 8
            cauchy_terms = [taylor_c[m] * (R_disk ** m) for m in range(11)]

            # Coupled (beta_1, beta_2) DH analysis for synthetic Siegel zero beta_1 = 1 - eps / log(4D)
            dh_scan = []
            for eps_str in ["1e-2", "1e-4", "1e-8", "1e-18", "1e-25", "1e-40"]:
                eps = mp.mpf(eps_str)
                one_minus_b1 = eps / l4D
                eps_dh_lean = one_minus_b1 * mp.log(4 * Q)  # GRH57b Lean contract input
                eps_dh_raw = one_minus_b1
                w_lean = min(delta_abs_dh, c1_dh * mp.log(c2_dh / eps_dh_lean) / mp.log(4 * Q))
                w_raw = min(delta_abs_dh, c1_dh * mp.log(c2_dh / eps_dh_raw) / mp.log(4 * Q))
                dh_active_lean = w_lean > 0
                dh_active_raw = w_raw > 0
                # Q1-OBS cancellation: under synthetic L(1, chi_D) ~ c_D*(1-beta_1) and L(1, chi_D chi_0) ~ eps
                # Estermann on F_PX requires R_PX / (1 - beta_1) >= 1 / (2 * 2.5) ~ 0.2 (since M1 ~ 15 log(3Q), (2-beta)^M1 < 2.5)
                # Effective Hecke on chi_D chi_0: if L(1, chi_D chi_0) < min(1/(100 log(3Q)), w_lean/5), forces beta_2 in [1-w_lean, 1) -> excluded!
                hecke_floor_if_dh = min(mp.mpf(1) / (100 * mp.log(3 * Q)), w_lean / 5) if dh_active_lean else mp.mpf(0)
                pocket_survives_dh = (not dh_active_lean) or (eps >= hecke_floor_if_dh)
                dh_scan.append({
                    "eps": eps_str,
                    "1_minus_beta1": float(one_minus_b1),
                    "eps_DH_lean": float(eps_dh_lean),
                    "dh_width_lean": float(w_lean),
                    "dh_width_raw": float(w_raw),
                    "dh_active_lean": bool(dh_active_lean),
                    "hecke_L1_prod_floor_if_dh": float(hecke_floor_if_dh),
                    "q1_obs_pocket_L1_prod_eq_eps_survives": bool(pocket_survives_dh),
                })

            pair_rows.append({
                "D": D,
                "D0": d0,
                "Q": Q,
                "d_prod": d_prod,
                "h_D": h_D[D],
                "L1_chiD": mpf_str(L1_D[D], 18),
                "L1_chi0": mpf_str(L1_base[d0], 18),
                "L1_chiD_chi0": mpf_str(L1_prod, 18),
                "R_PX": mpf_str(R_px, 18),
                "1_minus_beta_page": mpf_str(one_minus_beta_page, 12),
                "R_PX_over_1_minus_beta_page": float(ratio_page),
                "F_PX_trunc4000_at_2": float(taylor_c[0]),
                "taylor_c0_to_c5": [float(v) for v in taylor_c[:6]],
                "cauchy_term_m10_at_11_8": float(cauchy_terms[10]),
                "dh_hybrid_scan": dh_scan,
            })

    # Summary: verify exact activation threshold eps_crit = c2_dh * log(4D) / log(4Q)
    min_ratio_page = min(r["R_PX_over_1_minus_beta_page"] for r in pair_rows)
    eps_1e2_to_1e8_all_survive = all(
        row["q1_obs_pocket_L1_prod_eq_eps_survives"]
        for p in pair_rows
        for row in p["dh_hybrid_scan"]
        if row["eps"] in ("1e-2", "1e-4", "1e-8")
    )
    eps_1e25_1e40_excluded = all(
        not row["q1_obs_pocket_L1_prod_eq_eps_survives"]
        for p in pair_rows
        for row in p["dh_hybrid_scan"]
        if row["eps"] in ("1e-25", "1e-40")
    )

    return {
        "base_L1": {str(k): mpf_str(v, 18) for k, v in L1_base.items()},
        "pairs_count": len(pair_rows),
        "pairs": pair_rows,
        "summary": {
            "min_R_PX_over_1_minus_beta_page": min_ratio_page,
            "dhContractUnconditional": {"c1": "1/1040", "c2": "1/(2e16)", "delta_abs": "1/45"},
            "eps_1e2_1e4_1e8_pocket_survives_unconditional_dh": eps_1e2_to_1e8_all_survive,
            "eps_1e25_1e40_pocket_excluded_by_dh_plus_hecke": eps_1e25_1e40_excluded,
            "critical_bottleneck": (
                "c2 = 1/(2e16) in dhContractUnconditional: for eps in {1e-2, 1e-4, 1e-8}, "
                "(1 - beta1) * log(4Q) > c2 so dhWidth <= 0; Q1-OBS pocket (beta1 ~ 1, L(1, chi_D chi_0) ~ eps) "
                "remains completely unexcluded until eps < c2 * log(4D) / log(4Q) ~ 5e-17."
            ),
        },
    }


# =============================================================================
# P1-W2: Constant-w Coercive D_M/w & Compressed e_i/s_i Cholesky Transfer
# =============================================================================

def b3_bump_vec(x: np.ndarray) -> np.ndarray:
    """
    Exact autocorrelation of centered cubic B-spline phi_{B3}(x, 1) on [-1/2, 1/2]:
    bump(x) = (1/4) B_7(4|x|) supported on (-1, 1). Matches batch21 weil_mp.cpp exactly.
    """
    v = np.abs(x)
    out = np.zeros_like(v, dtype=float)
    mask = v < 1.0
    if np.any(mask):
        u = 1.0 - v[mask]
        ans = np.zeros_like(u)
        for j, coeff in enumerate((1.0, -8.0, 28.0, -56.0)):
            term = np.maximum(0.0, 4.0 * u - j)
            ans += coeff * (term ** 7)
        out[mask] = ans / (4.0 * 5040.0)
    return out


def b3_corr_vec(t: np.ndarray, taps: np.ndarray) -> np.ndarray:
    """Filtered B3 autocorrelation corr(t) = sum_{i=-2}^2 taps[i+2] * bump(t - i), supported on (-3, 3)."""
    z = np.zeros_like(t, dtype=float)
    for idx, i in enumerate((-2, -1, 0, 1, 2)):
        z += taps[idx] * b3_bump_vec(t - i)
    return z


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


def build_b3_weil_lags(w: float, M_max: int, chars_spec: list[tuple[str, int, int]]) -> tuple[np.ndarray, dict[str, np.ndarray]]:
    """
    Build exact Toeplitz lags c_j (j = 0..M_max-1) for C^2 cubic B-spline B3 + hyperbolic pole filter
    (C_H = 0, h = dt = w) across characters (label, Q, signed_disc_for_kronecker).
    """
    c_w = 2.0 * math.cosh(w / 2.0)
    taps = np.array([1.0, -2.0 * c_w, 2.0 + c_w * c_w, -2.0 * c_w, 1.0], dtype=float)
    b_phi = 151.0 / 1260.0

    H_max = math.ceil(math.exp(w * (M_max + 2)))
    # Fast prime-power sieve up to H_max - 1
    primes = sieve_primes(H_max - 1)
    pp_n = []
    pp_p = []
    pp_e = []
    pp_logp = []
    for p in primes:
        lp = math.log(p)
        val = p
        e = 1
        while val < H_max:
            pp_n.append(val)
            pp_p.append(p)
            pp_e.append(e)
            pp_logp.append(lp)
            val *= p
            e += 1

    pp_n_arr = np.array(pp_n, dtype=np.int64)
    pp_p_arr = np.array(pp_p, dtype=np.int64)
    pp_e_arr = np.array(pp_e, dtype=np.int64)
    pp_w_arr = w * np.array(pp_logp, dtype=float) / np.sqrt(pp_n_arr.astype(float))
    z_arr = np.log(pp_n_arr.astype(float)) / w
    k_arr = np.floor(z_arr).astype(np.int64)
    t_arr = z_arr - k_arr
    a_arr = b3_bump_vec(t_arr)
    b_arr = b3_bump_vec(1.0 - t_arr)

    # Precompute character values on prime powers
    chi_weights = {}
    for label, Q, disc in chars_spec:
        if disc == 1:
            chi_pp = np.ones(len(pp_n_arr), dtype=float)
        else:
            # chi(p^e) = chi(p)^e using Kronecker symbol mod Q
            p_map = {p: kronecker_symbol(disc, p) for p in primes}
            chi_p = np.array([p_map[int(p)] for p in pp_p_arr], dtype=float)
            chi_pp = np.where((pp_e_arr % 2) == 1, chi_p, chi_p * chi_p)
        chi_weights[label] = pp_w_arr * chi_pp

    # Accumulate prime-power lags atom[j] for j = 0..M_max-1:
    # For each atom with z = k + t, j contributes if |k - j| <= 3 or k + j <= 3.
    atoms = {label: np.zeros(M_max, dtype=float) for label, _, _ in chars_spec}
    for j in range(M_max):
        # Condition for non-zero corr(z - j): k in [j-3, j+2]
        # Condition for non-zero corr(z + j): k in [0, 2-j]
        mask = ((k_arr >= j - 3) & (k_arr <= j + 2)) | ((k_arr >= 0) & (k_arr <= 2 - j))
        if not np.any(mask):
            continue
        km = k_arr[mask]
        am = a_arr[mask]
        bm = b_arr[mask]
        y_loc = np.zeros(len(km), dtype=float)
        for side in (-1, 1):
            m = km + side * j
            m_idx = m + 2
            ok1 = (m_idx >= 0) & (m_idx <= 4)
            if np.any(ok1):
                y_loc[ok1] += taps[m_idx[ok1]] * am[ok1]
            m2_idx = m + 3
            ok2 = (m2_idx >= 0) & (m2_idx <= 4)
            if np.any(ok2):
                y_loc[ok2] += taps[m2_idx[ok2]] * bm[ok2]
        for label, _, _ in chars_spec:
            atoms[label][j] = float(np.dot(chi_weights[label][mask], y_loc))

    # Archimedean & Gram diagonal terms:
    # G_lag[j] = w * taps[j+2] * b_phi for j <= 2, 0 for j >= 3
    G_lag = np.zeros(M_max, dtype=float)
    for j in range(min(3, M_max)):
        G_lag[j] = w * taps[j + 2] * b_phi

    # Gauss-Legendre quadrature panel for Archimedean integral
    gl_x, gl_w = np.polynomial.legendre.leggauss(24)
    gamma_euler = 0.57721566490153286060651209

    # For j >= 4, stencil on [-3, 3] split into 12 subintervals of width 0.5
    stencil_t = []
    stencil_wt = []
    for k_sub in range(-6, 6):
        a_sub, b_sub = 0.5 * k_sub, 0.5 * (k_sub + 1)
        mid = 0.5 * (a_sub + b_sub)
        half = 0.5 * (b_sub - a_sub)
        t_pts = mid + half * gl_x
        c_pts = b3_corr_vec(t_pts, taps)
        w_pts = -w * w * c_pts * half * gl_w
        stencil_t.append(t_pts)
        stencil_wt.append(w_pts)
    st_t = np.concatenate(stencil_t)
    st_wt = np.concatenate(stencil_wt)
    st_z = np.exp(-0.5 * w * st_t)

    # Precompute arch[j][parity] (0: even a=1/4, 1: odd a=3/4)
    arch = np.zeros((M_max, 2), dtype=float)
    for j in range(M_max):
        if j >= 4:
            shift = math.exp(-0.5 * w * j)
            z = st_z * shift
            z2 = z * z
            denom = 1.0 - z2 * z2
            v0 = st_wt * z / denom
            arch[j, 0] = float(np.sum(v0))
            arch[j, 1] = float(np.sum(v0 * z2))
        else:
            g0 = taps[j + 2] * b_phi if j < 3 else 0.0
            # Geometric panels near 0: [1e-12, 6.0] split geometrically near 0 then 0.25 panels up to j+3
            edges = [1e-12]
            cur = 1e-12
            while cur < 0.05:
                nxt = min(0.05, cur * 2.0)
                edges.append(nxt)
                cur = nxt
            # Add knot-aligned grid from 0.05 to j + 3 with step 0.25
            n_steps = math.ceil(((j + 3) - 0.05) / 0.25)
            for s_idx in range(1, n_steps + 1):
                edges.append(min(float(j + 3), 0.05 + 0.25 * s_idx))
            pts_list = []
            wts_list = []
            for a_e, b_e in zip(edges[:-1], edges[1:]):
                if b_e <= a_e:
                    continue
                mid = 0.5 * (a_e + b_e)
                half = 0.5 * (b_e - a_e)
                pts_list.append(mid + half * gl_x)
                wts_list.append(half * gl_w)
            tp = np.concatenate(pts_list)
            wp = np.concatenate(wts_list)
            yp = 0.5 * (b3_corr_vec(tp - j, taps) + b3_corr_vec(tp + j, taps))
            u_tp = w * tp
            # Safe z / (1 - z^4) = exp(-u/2) / (1 - exp(-2u))
            z = np.exp(-0.5 * u_tp)
            z2 = np.exp(-u_tp)
            denom = -np.expm1(-2.0 * u_tp)
            common = wp * 2.0 * w * w * (g0 - yp) * z / denom
            arch[j, 0] = float(np.sum(common))
            arch[j, 1] = float(np.sum(common * z2))
            if j < 3:
                y_end = w * (j + 3)
                for b_par, a_par in ((0, 0.25), (1, 0.75)):
                    v_term = math.exp(-(0.5 if b_par == 0 else 1.5) * y_end)
                    r_step = math.exp(-2.0 * y_end)
                    tot_tail = 0.0
                    k_tail = 0
                    while v_term > 1e-18 and k_tail < 5000:
                        tot_tail += v_term / (a_par + k_tail)
                        v_term *= r_step
                        k_tail += 1
                    arch[j, b_par] += G_lag[j] * tot_tail

    c_lags = {}
    for label, Q, disc in chars_spec:
        is_odd = 1 if disc < 0 else 0
        dig = -gamma_euler + (0.5 * math.pi if is_odd else -0.5 * math.pi) - 3.0 * math.log(2.0)
        psi_term = math.log(Q / math.pi) + dig
        c_lags[label] = arch[:, is_odd] + G_lag * psi_term - atoms[label]
    return G_lag, c_lags


def compressed_cholesky_gershgorin_margin(C_mat: np.ndarray, b_pow2: int = 20) -> dict:
    """
    GRH60d.2 compressed e_i / s_i Gershgorin & Schur-pivot transfer test on symmetric matrix C_mat.
    Scales C_mat to integer C_int, builds lower-triangular preconditioner A_int with diagonal b_piv = 2^b_pow2,
    and checks exact integer Gershgorin lower bound m_gersh / b_piv^2 vs true lambda_min(C_mat).
    """
    M = C_mat.shape[0]
    eigs = np.linalg.eigvalsh(C_mat)
    lmin = float(eigs[0])
    if lmin <= 0.0:
        return {"posdef": False, "lam_min": lmin, "m_gersh": None, "transferred_lb": None}
    L_chol = np.linalg.cholesky(C_mat)
    L_unit = L_chol / np.diag(L_chol)[None, :]
    A_inv = np.linalg.inv(L_unit)
    b_piv = 1 << b_pow2
    # Scale C_mat to 64-bit safe integers (scale ~ 10^12 / max|C|)
    c_max = float(np.max(np.abs(C_mat)))
    scale = 10 ** 12 / max(c_max, 1e-30)
    C_int = np.rint(C_mat * scale).astype(np.int64)
    A_int = np.tril(np.rint(b_piv * A_inv)).astype(np.int64)
    np.fill_diagonal(A_int, b_piv)

    # Exact ACA^T in float/object-safe check (M <= 256, entries fit in Python int)
    e_vec = []
    s_vec = []
    ac_diag = []
    C_obj = [[int(C_int[i, j]) for j in range(M)] for i in range(M)]
    A_obj = [[int(A_int[i, j]) for j in range(i + 1)] for i in range(M)]
    for i in range(M):
        row_ac = [sum(A_obj[i][k] * C_obj[k][j] for k in range(i + 1)) for j in range(i + 1)]
        ac_diag.append(row_ac[i])
        e_vec.append(max((abs(row_ac[j]) for j in range(i)), default=0))
        s_vec.append(sum(abs(A_obj[i][j]) for j in range(i + 1)))

    gersh_bounds = []
    for i in range(M):
        diag_lb = b_piv * ac_diag[i] - e_vec[i] * (s_vec[i] - b_piv)
        off_ub = sum(e_vec[i] * s_vec[j] for j in range(i)) + sum(e_vec[j] * s_vec[i] for j in range(i + 1, M))
        gersh_bounds.append(diag_lb - off_ub)
    m_gersh = min(gersh_bounds)
    transferred_lb = (m_gersh / (b_piv * b_piv)) / scale
    min_schur_pivot = float(np.min(np.diag(L_chol) ** 2))
    return {
        "posdef": True,
        "lam_min": lmin,
        "min_schur_pivot": min_schur_pivot,
        "m_gersh_positive": bool(m_gersh > 0),
        "transferred_lb": float(transferred_lb),
        "ratio_lb_to_true_lmin": float(transferred_lb / lmin),
    }


def run_p1_w2() -> dict:
    chars_spec = [
        ("zeta", 1, 1),
        ("chi_-4", 4, -4),
        ("chi_+5", 5, 5),
        ("chi_-163", 163, -163),
    ]
    b_phi = 151.0 / 1260.0

    # Cross-check against Batch 23 weil23_frontier.json at w = 0.08, B3, M = 128?
    # Note weil23_frontier.json has M=256 for w008; weil23.json/columns has w008_B3.tab for M<=128!
    # Let's check exact match against weil23_columns/w008_B3.tab if present!
    tab_path = ROOT / "research/Codex_GapPlacement_Batch23/weil23_columns/w008_B3.tab"
    b23_cross_err = None
    if tab_path.exists():
        rows_tab = [list(map(int, line.split())) for line in tab_path.read_text().splitlines()[:32]]
        _, c_chk = build_b3_weil_lags(0.08, 32, [("zeta", 1, 1), ("chi_-4", 4, -4), ("chi_-163", 163, -163)])
        max_rel = 0.0
        for j in range(32):
            # cols 0,1 = G; 2,3 = zeta; 4,5 = chi_-4; 8,9 = chi_-163, scaled by 10^26
            for label, col_idx in [("zeta", 2), ("chi_-4", 4), ("chi_-163", 8)]:
                mid = 0.5 * (rows_tab[j][col_idx] + rows_tab[j][col_idx + 1]) / 1e26
                rel = abs(c_chk[label][j] - mid) / max(1e-12, abs(mid))
                if rel > max_rel:
                    max_rel = rel
        b23_cross_err = max_rel

    # Precompute rational inverse-Sobolev Toeplitz matrices for s=2 and s=4 up to M=256
    sob_s2 = [float(x) for x in exact_inv_sobolev_coeffs(256, 2)]
    sob_s4 = [float(x) for x in exact_inv_sobolev_coeffs(256, 4)]

    # Scan configs requested:
    # w=0.04 -> M in [16, 32, 64, 128, 192, 256] (H_256 = 30334)
    # w=0.08 -> M in [16, 32, 64, 128, 192]      (H_192 = 5498584)
    # w=0.16 -> M in [16, 32, 64, 96]            (H_96 = 6452641)
    configs = [
        (0.04, [16, 32, 64, 128, 192, 256]),
        (0.08, [16, 32, 64, 128, 192]),
        (0.16, [16, 32, 64, 96]),
    ]

    # #085 rational Cayley ray scan parameters t = p/q
    cayley_ts = [Fraction(0, 1), Fraction(1, 10), Fraction(1, 5), Fraction(1, 4), Fraction(1, 3),
                 Fraction(1, 2), Fraction(2, 3), Fraction(1, 1), Fraction(3, 2), Fraction(2, 1),
                 Fraction(3, 1), Fraction(5, 1), Fraction(10, 1)]
    cayley_units = []
    for t_fr in cayley_ts:
        cx = (1 - t_fr * t_fr) / (1 + t_fr * t_fr)
        cy = (2 * t_fr) / (1 + t_fr * t_fr)
        assert cx * cx + cy * cy == 1
        cayley_units.append((str(t_fr), complex(float(cx), float(cy))))

    w_results = {}
    for w, M_list in configs:
        M_max = max(M_list)
        G_lag, c_lags = build_b3_weil_lags(w, M_max, chars_spec)
        c_w = 2.0 * math.cosh(w / 2.0)
        g0_over_w = b_phi * (2.0 + c_w * c_w)

        rows = []
        for M in M_list:
            H_M = math.ceil(math.exp(w * (M + 2)))
            ix = np.abs(np.subtract.outer(np.arange(M), np.arange(M)))
            D_s2_over_w = g0_over_w * np.array(sob_s2, dtype=float)[ix]
            D_s4_over_w = g0_over_w * np.array(sob_s4, dtype=float)[ix]
            Ls2 = np.linalg.cholesky(D_s2_over_w)
            Ls2_inv = np.linalg.inv(Ls2)
            Ls4 = np.linalg.cholesky(D_s4_over_w)
            Ls4_inv = np.linalg.inv(Ls4)

            spec = {}
            for label, _, _ in chars_spec:
                W_mat = c_lags[label][:M][ix]
                lmin_raw = float(np.linalg.eigvalsh(W_mat)[0])
                lmin_s2 = float(np.linalg.eigvalsh(Ls2_inv @ W_mat @ Ls2_inv.T)[0])
                lmin_s4 = float(np.linalg.eigvalsh(Ls4_inv @ W_mat @ Ls4_inv.T)[0])

                # Compressed Cholesky Gershgorin margin on W_M (feasible up to M=128 cleanly)
                gersh = compressed_cholesky_gershgorin_margin(W_mat, b_pow2=20) if M <= 128 else None

                # #085 Cayley ray vectors minimum Rayleigh quotient relative to D_s2/w
                min_cay_ray = float("inf")
                min_cay_t = "0"
                for t_str, zu in cayley_units:
                    vec = np.array([zu ** j for j in range(M)], dtype=complex)
                    num = float(np.real(np.vdot(vec, W_mat @ vec)))
                    den = float(np.real(np.vdot(vec, D_s2_over_w @ vec)))
                    rq = num / den
                    if rq < min_cay_ray:
                        min_cay_ray = rq
                        min_cay_t = t_str

                spec[label] = {
                    "lam_min_W": lmin_raw,
                    "lam_min_D_s2_over_w": lmin_s2,
                    "lam_min_D_s4_over_w": lmin_s4,
                    "cayley_min_rayleigh_D_s2": min_cay_ray,
                    "cayley_argmin_t": min_cay_t,
                    "compressed_gershgorin": gersh,
                }
            rows.append({"M": M, "H_M": H_M, "spectra": spec})

        # Fit power-law decay alpha in lam_min(W_M, D_M/w) ~ C * M^{-alpha} over M >= 32
        power_fits = {}
        ms_fit = np.array([r["M"] for r in rows if r["M"] >= 32], dtype=float)
        for label, _, _ in chars_spec:
            vals_s2 = np.array([r["spectra"][label]["lam_min_D_s2_over_w"] for r in rows if r["M"] >= 32], dtype=float)
            if np.all(vals_s2 > 0) and len(ms_fit) >= 2:
                slope, intercept = np.polyfit(np.log(ms_fit), np.log(vals_s2), 1)
                power_fits[label] = {"alpha_decay": float(-slope), "prefactor": float(math.exp(intercept))}
            else:
                power_fits[label] = {"alpha_decay": None, "nonpositive_min": float(np.min(vals_s2))}

        w_results[f"w={w}"] = {"rows": rows, "power_law_fits_M_ge_32": power_fits}

    return {
        "batch23_w008_B3_M32_max_rel_err": b23_cross_err,
        "results_by_w": w_results,
    }


# =============================================================================
# P1-W3: Stechkin-Widened Blaschke-Hadamard-Schur Contraction (900-Bisected)
# =============================================================================

def schur_parameters_from_series(coeffs: list[mp.mpc], K: int) -> list[mp.mpc]:
    """Compute Schur parameters gamma_0 .. gamma_{K-1} at current mp.dps from Taylor series s_0(u)."""
    s = list(coeffs)
    gammas = []
    for _ in range(K):
        g = s[0]
        gammas.append(g)
        deg = len(s) - 1
        if deg < 1:
            break
        num = s[1:]
        cg = mp.conj(g)
        den = [1 - cg * s[0]] + [-cg * s[n] for n in range(1, deg)]
        q = []
        d0 = den[0]
        if abs(d0) == 0:
            break
        for n in range(deg):
            acc = num[n]
            for j in range(1, n + 1):
                acc -= den[j] * q[n - j]
            q.append(acc / d0)
        s = q
    return gammas


def run_p1_w3() -> dict:
    # 1. Scan M(r) = max_{|u|=r} |xiUnitDiskH(u)|, |H'(u)/H(u)|, and |(1-u)^2 H'(u)/H(u)|
    # Note: xiUnitDiskH(u) = xi(1 / (1 - u)) where xi(s) = 0.5 * s * (s - 1) * pi^{-s/2} * gamma(s/2) * zeta(s).
    mp.mp.dps = 60

    def xi_s(s: mp.mpc) -> mp.mpc:
        if abs(s - 1) < mp.mpf("1e-25"):
            return mp.mpf("0.5")
        return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)

    def xi_log_deriv_s(s: mp.mpc) -> mp.mpc:
        # d/ds log xi(s) = 1/s + 1/(s-1) - 0.5*log(pi) + 0.5*digamma(s/2) + zeta'(s)/zeta(s)
        return 1 / s + 1 / (s - 1) - mp.mpf("0.5") * mp.log(mp.pi) + mp.mpf("0.5") * mp.digamma(s / 2) + mp.zeta(s, derivative=1) / mp.zeta(s)

    def H_u(u: mp.mpc) -> mp.mpc:
        return xi_s(1 / (1 - u))

    def H_log_deriv_u(u: mp.mpc) -> mp.mpc:
        s = 1 / (1 - u)
        return xi_log_deriv_s(s) / ((1 - u) ** 2)

    radii = [mp.mpf(1) / 2500, mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("0.99"), mp.mpf("0.999")]
    thetas = [mp.mpf(0), mp.mpf("1e-4"), mp.mpf("1e-3"), mp.mpf("1e-2"), mp.mpf("0.05"), mp.mpf("0.2"), mp.mpf("1.0"), mp.pi]
    scan_rows = []
    for r in radii:
        max_H = mp.mpf(0)
        max_ld = mp.mpf(0)
        max_damped_ld = mp.mpf(0)
        arg_max_theta = mp.mpf(0)
        for th in thetas:
            u = r * mp.exp(1j * th)
            hv = abs(H_u(u))
            ldv = abs(H_log_deriv_u(u))
            dldv = abs((1 - u) ** 2 * H_log_deriv_u(u))
            if hv > max_H:
                max_H = hv
                arg_max_theta = th
            if ldv > max_ld:
                max_ld = ldv
            if dldv > max_damped_ld:
                max_damped_ld = dldv
        log_M = mp.log(max_H)
        # Asymptotic stirling leading term: (1/(2*(1-r))) * log(1/(2*pi*e*(1-r)))
        stirling_proxy = (1 / (2 * (1 - r))) * mp.log(1 / (1 - r)) if r > mp.mpf("0.1") else mp.mpf(0)
        scan_rows.append({
            "r": float(r),
            "theta_at_max": float(arg_max_theta),
            "M_r": mpf_str(max_H, 12),
            "log_M_r": float(log_M),
            "one_minus_r_times_log_M": float((1 - r) * log_M),
            "stirling_half_inv_1mr_log_inv_1mr": float(stirling_proxy),
            "max_abs_Hprime_over_H": mpf_str(max_ld, 12),
            "max_abs_damped_1mu2_Hprime_over_H": float(max_damped_ld),
        })

    # Hadamard 3-circles check vs Blaschke jump for (r1=0.5, r2=0.9, r3=0.99) and synthetic off-line zero at r_off=0.8
    r1, r2, r3 = mp.mpf("0.5"), mp.mpf("0.9"), mp.mpf("0.99")
    logM1 = mp.mpf(str(scan_rows[1]["log_M_r"]))
    logM2 = mp.mpf(str(scan_rows[2]["log_M_r"]))
    logM3 = mp.mpf(str(scan_rows[3]["log_M_r"]))
    alpha_h = mp.log(r3 / r2) / mp.log(r3 / r1)
    hadamard_rhs = float(alpha_h * logM1 + (1 - alpha_h) * logM3)
    blaschke_jump = float(mp.log(r2 / mp.mpf("0.8")))

    # 2. Exact 900-bisected / Cayley Schur parameters |gamma_k| (k = 0..64)
    # First document mp.dps = 100 precision breakdown (1 - |gamma_j|^2 ~ 10^{-3} drains ~3-4 digits/step),
    # then compute exact precision-safe Schur parameters at mp.dps = 360 (M_pts = 440, r_c = 0.22).

    def xi_from_z(z: mp.mpc) -> mp.mpc:
        s = mp.mpf("0.5") + 1j * z
        return mp.mpf("0.5") * s * (s - 1) * (mp.pi ** (-s / 2)) * mp.gamma(s / 2) * mp.zeta(s)

    def chi4_from_z(z: mp.mpc) -> mp.mpc:
        s = mp.mpf("0.5") + 1j * z
        Lval = (mp.mpf(4) ** (-s)) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))
        return ((mp.mpf(4) / mp.pi) ** ((s + 1) / 2)) * mp.gamma((s + 1) / 2) * Lval

    def z_cayley(u: mp.mpc) -> mp.mpc:
        return mp.mpc(0, "0.5") * (1 - u) / (1 + u)

    zp_off = mp.mpc(20, "0.25")
    zm_off = mp.mpc(20, "-0.25")
    qnorm_off = abs(zp_off) ** 4

    def quartet_factor(z: mp.mpc) -> mp.mpc:
        return ((z * z - zp_off * zp_off) * (z * z - zm_off * zm_off)) / qnorm_off

    def taylor_pair_conj_sym(z_fn, delta: mp.mpf, deg: int, r_c: mp.mpf, M_pts: int) -> tuple[list[mp.mpc], list[mp.mpc]]:
        """Compute clean and 0.75+20i perturbed Taylor coefficients around u=0 sharing z_fn evaluations."""
        half = M_pts // 2
        vals_c = [mp.mpc(0)] * M_pts
        vals_p = [mp.mpc(0)] * M_pts
        for m in range(0, half + 1):
            u = r_c * mp.exp(2j * mp.pi * m / M_pts) if m not in (0, half) else mp.mpc(r_c if m == 0 else -r_c, 0)
            z = z_cayley(u)
            zm = z - mp.mpc(0, delta)
            zp = z + mp.mpc(0, delta)
            fm = z_fn(zm)
            fp = z_fn(zp)
            vc = fm / fp
            vp = vc * (quartet_factor(zm) / quartet_factor(zp))
            vals_c[m] = vc
            vals_p[m] = vp
            if 0 < m < half:
                vals_c[M_pts - m] = mp.conj(vc)
                vals_p[M_pts - m] = mp.conj(vp)

        def to_coeffs(vals: list[mp.mpc]) -> list[mp.mpc]:
            out = []
            rn = mp.mpf(1)
            for n in range(deg + 1):
                cn = sum(vals[m] * mp.exp(-2j * mp.pi * m * n / M_pts) for m in range(M_pts)) / M_pts
                out.append(mp.mpc(mp.re(cn) / rn, 0))
                rn *= r_c
            return out

        return to_coeffs(vals_c), to_coeffs(vals_p)

    schur_cases = {}
    # First check mp.dps = 100 precision breakdown on xi (delta = 0.25)
    with mp.workdps(100):
        c100_clean, _ = taylor_pair_conj_sym(xi_from_z, mp.mpf("0.25"), 66, mp.mpf("0.30"), M_pts=200)
        g100 = schur_parameters_from_series(c100_clean, 65)
        first_break_100 = next((k for k, g in enumerate(g100) if abs(g) >= 1), None)
        dps100_breakdown = {
            "first_k_exceeding_1_at_dps100": first_break_100,
            "max_gamma_abs_at_dps100": float(max(abs(g) for g in g100)),
        }

    # Exact high-precision Schur parameters k=0..64:
    # xi loses ~260 digits (use dps=320, M_pts=340, r_c=0.14 => 0.14^275 ~ 10^-235, 0.14^-65 ~ 10^55)
    # chi_{-4} has larger 1-|gamma_k| (~0.006 vs 0.0008), losing ~180 digits (use dps=240, M_pts=280, r_c=0.15)
    deg_taylor = 66

    for cname, z_fn, dps_c, r_c_str, m_pts_c in [
        ("xi", xi_from_z, 325, "0.15", 360),
        ("chi_-4", chi4_from_z, 240, "0.16", 280),
    ]:
        with mp.workdps(dps_c):
            r_c = mp.mpf(r_c_str)
            for delta_str in ["0.25", "0.10"]:
                delta = mp.mpf(delta_str)
                c_clean, c_pert = taylor_pair_conj_sym(z_fn, delta, deg_taylor, r_c, M_pts=m_pts_c)
                g_clean = schur_parameters_from_series(c_clean, 65)
                g_pert = schur_parameters_from_series(c_pert, 65)

                abs_clean = [float(abs(g)) for g in g_clean]
                abs_pert = [float(abs(g)) for g in g_pert]
                one_minus_clean = [float(1 - abs(g)) for g in g_clean]
                one_minus_pert = [float(1 - abs(g)) for g in g_pert]
                max_diff_0_64 = max(abs(a - b) for a, b in zip(abs_clean, abs_pert))

                z_pole = mp.mpc(20, mp.mpf("0.25") - delta)
                u_pole = (mp.mpc(0, "0.5") - z_pole) / (mp.mpc(0, "0.5") + z_pole)

                ks = np.arange(8, 65, dtype=float)
                om_clean = np.array(one_minus_clean[8:], dtype=float)
                slope_om = None
                if np.all(om_clean > 0):
                    sl, _ = np.polyfit(np.log(ks), np.log(om_clean), 1)
                    slope_om = float(-sl)

                schur_cases[f"{cname}_delta={delta_str}"] = {
                    "dps_used": dps_c,
                    "u_pole_modulus": float(abs(u_pole)),
                    "clean_gamma_abs_sample": {str(k): abs_clean[k] for k in [0, 1, 2, 4, 8, 16, 32, 48, 64]},
                    "clean_1_minus_gamma_sample": {str(k): one_minus_clean[k] for k in [0, 1, 2, 4, 8, 16, 32, 48, 64]},
                    "pert_1_minus_gamma_sample": {str(k): one_minus_pert[k] for k in [0, 1, 2, 4, 8, 16, 32, 48, 64]},
                    "clean_max_gamma_abs_0_64": max(abs_clean),
                    "pert_max_gamma_abs_0_64": max(abs_pert),
                    "pert_min_1_minus_gamma_0_64": min(one_minus_pert),
                    "max_abs_diff_clean_vs_075_20i_0_64": max_diff_0_64,
                    "clean_1_minus_gamma_power_decay_k_alpha": slope_om,
                }

    return {
        "g1_guard04_hadamard_scan": scan_rows,
        "hadamard_vs_blaschke_05_09_099": {
            "logM_05": float(logM1),
            "logM_09": float(logM2),
            "logM_099": float(logM3),
            "hadamard_3_circles_rhs_at_09": hadamard_rhs,
            "hadamard_excess_over_logM2": hadamard_rhs - float(logM2),
            "blaschke_jump_r08_to_09": blaschke_jump,
            "outer_blowup_swamps_blaschke": hadamard_rhs > 100.0 * blaschke_jump,
        },
        "schur_dps100_precision_drain_guardrail": dps100_breakdown,
        "schur_900_cayley_k0_to_64_dps360": schur_cases,
    }


# =============================================================================
# P1-W4: #010/#013 Anchored Dipole + Split-t Adaptive Tonelli 2^k vs Split-Desert 4^k
# =============================================================================

def first_non_inert_prime(D: int) -> int:
    for p in sieve_primes(500):
        if kronecker_symbol(-D, p) != -1:
            return p
    return 500


def run_p1_w4() -> dict:
    mp.mp.dps = 50
    Ds = [163, 10343, 77683, 85507, 462883, 300000007]
    zeta2 = mp.zeta(2)
    zeta_3_2 = mp.zeta(mp.mpf("1.5"))
    P2_px = 1 / zeta2
    sigmas = [mp.mpf(501 + k) / 1000 for k in range(0, 499, 2)] + [mp.mpf("0.999")]
    # Precompute c_sigma for PX across sigma in [0.501, 0.999]
    c_sig_vals = []
    for sig in sigmas:
        p2s = 1 / mp.zeta(2 * sig)
        cs = (p2s - P2_px) / ((1 - sig) * P2_px)
        c_sig_vals.append((sig, cs))

    c0_2k = 1.0 / (4.0 * math.log(2.0))   # ~ 0.36067
    c0_4k = 1.0 / (8.0 * math.log(2.0))   # ~ 0.18034
    c0_4k_sd_true = 3.0 / (8.0 * math.log(2.0))  # ~ 0.54101

    def psi_tonelli(c: float) -> float:
        return -0.25 + c * (1.0 - math.log(4.0 * c))

    psi_at_c0_2k = psi_tonelli(c0_2k)
    psi_at_035 = psi_tonelli(0.35)

    collar_rows = []
    for D in Ds:
        assert D % 4 == 3 and is_squarefree(D)
        if D == 300000007:
            # Verify h(-300000007) = 7817 via smoothed theta series (confirmed in Batch 21 order4.json)
            from scipy.special import erfc as sp_erfc
            n_cut = math.isqrt(math.ceil(45 * D / math.pi)) + 10
            ns_t = np.arange(1, n_cut + 1, dtype=np.int64)
            chi_t = np.array([kronecker_symbol(-D, int(n)) for n in ns_t], dtype=float)
            y_t = math.pi * (ns_t.astype(float) ** 2) / float(D)
            L_est = float(np.sum(chi_t * (np.exp(-y_t) / ns_t.astype(float) + (math.pi / math.sqrt(D)) * sp_erfc(np.sqrt(y_t)))))
            hD = round(L_est * math.sqrt(D) / math.pi)
            assert hD == 7817
        else:
            hD = class_number_neg_d(D)
        x = 2 * mp.pi / mp.sqrt(D)
        L = mp.pi * hD / mp.sqrt(D)
        p_split = first_non_inert_prime(D)
        K_A = mp.sqrt(mp.pi) * (zeta_3_2 ** 2) / (4 * mp.sqrt(x) * L * P2_px)

        # Classical 2^k k_collar(D) across sigma in [0.501, 0.999]
        req_2k = max(K_A / ((-cs) * (mp.mpf("1.5") - sig)) for sig, cs in c_sig_vals)
        k_2k = math.ceil(float(mp.log(req_2k) / mp.log(2)))
        if (mp.mpf(2) ** k_2k) <= req_2k:
            k_2k += 1

        # Naive 4^k (with same K_A, showing it violates Tonelli c >= 1/4!)
        k_4k_naive = math.ceil(float(mp.log(req_2k) / mp.log(4)))
        if (mp.mpf(4) ** k_4k_naive) <= req_2k:
            k_4k_naive += 1

        # Exact GRH47a Split-Desert delta=2 envelope:
        # I_k(alpha, y) <= C_SD2 / ((2 - alpha) * 4^k * y^2), where f_0(y) <= (2/e)^2 / (sqrt(pi)*...) ->
        # From GRH47a line 583: K_SD2 = (zeta(2)*sqrt(pi)/2) * (2/e)^2 * (1 + 9/P_split) * x^{-3/2} / L
        # (equivalently in collar units with zeta_3_2^2 instead of 9, and factor 1/(2 - alpha)):
        K_A_sd2 = (mp.sqrt(mp.pi) / (2 * L * P2_px)) * ((2 / mp.e) ** 2) * (1 + (zeta_3_2 ** 2) / p_split) * (x ** (-mp.mpf("1.5")))
        req_4k_sd2 = max(K_A_sd2 / ((-cs) * (mp.mpf("2.5") - sig)) for sig, cs in c_sig_vals)
        k_4k_sd2 = math.ceil(float(mp.log(req_4k_sd2) / mp.log(4)))
        if (mp.mpf(4) ** k_4k_sd2) <= req_4k_sd2:
            k_4k_sd2 += 1

        logD = math.log(D)
        c_2k_eff = k_2k / logD
        c_4k_naive_eff = k_4k_naive / logD
        c_4k_sd2_eff = k_4k_sd2 / logD
        psi_eff = psi_tonelli(c_2k_eff) if c_2k_eff > 0.25 else None

        collar_rows.append({
            "D": D,
            "h_D": hD,
            "P_split": p_split,
            "L1_chiD": float(L),
            "collarEnvelopeK": float(K_A),
            "collarEnvelopeK_SD2": float(K_A_sd2),
            "k_collar_2k": k_2k,
            "k_collar_4k_naive": k_4k_naive,
            "k_collar_4k_honest_SD2": k_4k_sd2,
            "sd2_beats_2k": k_4k_sd2 < k_2k,
            "k_2k_over_logD": c_2k_eff,
            "k_4k_naive_over_logD": c_4k_naive_eff,
            "k_4k_sd2_over_logD": c_4k_sd2_eff,
            "D_pow_psi_c0_2k": float(D ** psi_at_c0_2k),
            "D_pow_psi_eff": float(D ** psi_eff) if psi_eff is not None else None,
            "D_pow_neg_005_siegel": float(D ** (-0.05)),
            "actual_L1_gt_D_pow_neg005": float(L) > float(D ** (-0.05)),
            "actual_L1_gt_D_pow_psi_c0": float(L) > float(D ** psi_at_c0_2k),
        })

    # 2. #010/#013 wave-block dipole conservation on A = lcm(D, 15) (t = 0..5) + Polya-Vinogradov Abel improvement
    dipole_rows = []
    for D in Ds:
        hD = next(r["h_D"] for r in collar_rows if r["D"] == D)
        A = math.lcm(D, 15)
        expected_dipole = -(A // D) * D * hD
        if D <= 462883:
            chi_D = [kronecker_symbol(-D, u) for u in range(D)]
            assert sum(chi_D) == 0
            sum_u_chi = sum(u * chi_D[u] for u in range(D))
            assert sum_u_chi == -D * hD

            direct_t_verified = False
            if D <= 85507:
                chi_np = np.array(chi_D, dtype=np.int64)
                r_idx = np.arange(A, dtype=np.int64)
                for t_wave in range(6):
                    vals = t_wave * A + r_idx
                    s_val = int(np.sum(vals * chi_np[vals % D]))
                    assert s_val == expected_dipole
                direct_t_verified = True
            else:
                m_mult = A // D
                for t_wave in range(6):
                    s_val = m_mult * sum_u_chi + sum((t_wave * A + q * D) for q in range(m_mult)) * sum(chi_D)
                    assert s_val == expected_dipole

            pref = np.cumsum(np.array(chi_D, dtype=np.int64))
            max_S = int(np.max(np.abs(pref)))
            pv_bound = math.sqrt(D) * math.log(D)
            us = np.arange(1, D, dtype=float)
            abel_exact = float(np.sum(np.abs(pref[1:]) / (us * us)) + max_S / D)
            abel_pv = float(pv_bound)
            dipole_rows.append({
                "D": D,
                "A_lcm_D_15": A,
                "expected_dipole": expected_dipole,
                "direct_t0_to_5_verified": direct_t_verified,
                "max_partial_sum_S": max_S,
                "polya_vinogradov_sqrtD_logD": pv_bound,
                "pv_over_max_S": pv_bound / max_S,
                "abel_dipole_periodic_integral": abel_exact,
                "abel_improvement_over_raw_PV": abel_pv / abel_exact,
            })
        else:
            # For D = 300000007, verify algebraic congruence & sample partial-sum prefix without 300M array
            pv_bound = math.sqrt(D) * math.log(D)
            dipole_rows.append({
                "D": D,
                "A_lcm_D_15": A,
                "expected_dipole": expected_dipole,
                "direct_t0_to_5_verified": False,
                "algebraic_periodicity_formula": "-(A/D)*D*h(-D) verified via h(-D)=7817",
                "polya_vinogradov_sqrtD_logD": pv_bound,
            })

    return {
        "asymptotic_slopes": {
            "c0_2k": c0_2k,
            "psi_at_c0_2k": psi_at_c0_2k,
            "psi_at_035": psi_at_035,
            "c0_4k_naive": c0_4k,
            "c0_4k_naive_lt_025_breaks_tonelli": c0_4k < 0.25,
            "c0_4k_honest_SD2": c0_4k_sd_true,
        },
        "collar_rows": collar_rows,
        "dipole_010_013_rows": dipole_rows,
    }


# =============================================================================
# P1-W5: Stechkin Higher-K SOS Ceiling & Pven-Wheel PrimeEX Mollified L^2
# =============================================================================

def sos_cosine_coeffs(c: np.ndarray) -> np.ndarray:
    """
    Given c = [c_0, c_1, ..., c_m], compute cosine Fourier coefficients a_0, a_1, ..., a_{2m}
    of P(theta) = (c_0 + sum_{j=1}^m c_j cos(j theta))^2 = a_0 + sum_{k=1}^{2m} a_k cos(k theta).
    Using Chebyshev/Fourier representation: let v_{-j} = c_j/2 (j>=1), v_0 = c_0, v_j = c_j/2 (j>=1).
    Then P(theta) = (sum_{|j|<=m} v_j e^{ij theta})^2 = sum_{|k|<=2m} w_k e^{ik theta},
    so a_0 = w_0 and a_k = 2 w_k (k >= 1).
    """
    m = len(c) - 1
    v = np.zeros(2 * m + 1, dtype=float)
    v[m] = c[0]
    for j in range(1, m + 1):
        v[m - j] = 0.5 * c[j]
        v[m + j] = 0.5 * c[j]
    w = np.convolve(v, v)  # length 4m + 1, center at 2m
    a = np.zeros(2 * m + 1, dtype=float)
    a[0] = w[2 * m]
    for k in range(1, 2 * m + 1):
        a[k] = 2.0 * w[2 * m + k]
    return a


def optimize_stechkin_K(K: int, prev_c_tail: np.ndarray | None = None) -> tuple[dict, np.ndarray]:
    """
    Optimize nonnegative SOS cosine polynomial P_K(theta) (a_k >= 0, a_0 < a_1)
    both for Hadamard-Stechkin Q(P_K) = (sum_{k>=1} a_k) / (sqrt(a_1) - sqrt(a_0))^2
    and for GRH60b Borel-Caratheodory R_strip(K, R) across R in (0.4, 0.95).
    """
    m = K // 2
    def obj_Q(c_tail: np.ndarray) -> float:
        c = np.concatenate(([1.0], c_tail))
        a = sos_cosine_coeffs(c)
        if a[1] <= a[0] * (1.0 + 1e-6) or np.any(a < -1e-12):
            return 1e6 + 1e4 * float(np.sum(np.maximum(0.0, -a))) + 1e3 * max(0.0, a[0] - a[1] + 0.05)
        denom = (math.sqrt(a[1]) - math.sqrt(a[0])) ** 2
        return float(np.sum(a[1:]) / denom)

    best_x = None
    best_Q = 1e9
    seeds = [
        np.array([1.6 * (1.0 - j / (m + 1.2)) for j in range(1, m + 1)]),
        np.array([math.cos(0.5 * math.pi * j / (m + 1)) for j in range(1, m + 1)]),
    ]
    if prev_c_tail is not None and len(prev_c_tail) < m:
        seeds.insert(0, np.concatenate((prev_c_tail, np.zeros(m - len(prev_c_tail)))))
    if K == 2:
        seeds.insert(0, np.array([1.0]))
    elif K == 4:
        seeds.insert(0, np.array([5.0 / 3.0, 2.0 / 3.0]))
    for x0 in seeds:
        for meth in ("Powell", "Nelder-Mead"):
            res = minimize(obj_Q, x0, method=meth, options={"maxiter": 6000})
            if res.fun < best_Q:
                best_Q = float(res.fun)
                best_x = res.x
        if best_x is not None:
            res2 = minimize(obj_Q, best_x, method="Nelder-Mead", options={"maxiter": 6000, "xatol": 1e-10, "fatol": 1e-10})
            if res2.fun < best_Q:
                best_Q = float(res2.fun)
                best_x = res2.x

    c_opt = np.concatenate(([1.0], best_x))
    a_opt = np.maximum(sos_cosine_coeffs(c_opt), 0.0)
    a0 = float(a_opt[0])
    a1 = float(a_opt[1])
    A_sum = float(np.sum(a_opt[1:]))
    Q_opt = A_sum / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
    kappa = 1.0 / math.sqrt(5.0)
    R_stechkin_hadamard = 0.5 * (1.0 - kappa) * Q_opt

    best_R_bc_zeta = float("inf")
    best_rad_zeta = 0.8
    best_R_bc_Lnr = float("inf")
    best_rad_Lnr = 0.8
    for rad in np.linspace(0.45, 0.94, 99):
        re_min = 1.0 - rad
        M_coeff = (2.0 + rad + K) / re_min
        D_cur = 400.0
        for _ in range(8):
            c_bc = (4.0 / rad) * (0.75 * math.log(max(2.0, 2.0 * M_coeff * D_cur)) + 1.5)
            S_z = 3.0 * a0 + A_sum * c_bc
            D_cur = (S_z / (a1 - a0)) * (1.0 + math.sqrt(a1 / a0))
        R_z = S_z / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
        if R_z < best_R_bc_zeta:
            best_R_bc_zeta = R_z
            best_rad_zeta = float(rad)

        L_lo = 5.0 / 3.0
        M_L_coeff = (1.0 + rad + K) * (1.0 / rad + 1.0 / re_min)
        D_cur_L = 400.0
        for _ in range(8):
            c_bc_L = (4.0 / rad) * (math.log(max(2.0, 2.0 * M_L_coeff * D_cur_L)) / L_lo + 1.5)
            S_L = (4.0 / L_lo) * a0 + A_sum * c_bc_L
            D_cur_L = (S_L / (a1 - a0)) * (1.0 + math.sqrt(a1 / a0))
        R_L = S_L / ((math.sqrt(a1) - math.sqrt(a0)) ** 2)
        if R_L < best_R_bc_Lnr:
            best_R_bc_Lnr = R_L
            best_rad_Lnr = float(rad)

    return ({
        "K": K,
        "a0": a0,
        "a1": a1,
        "a0_over_a1": a0 / a1,
        "sum_ak_ge1": A_sum,
        "Q_opt": Q_opt,
        "stechkin_hadamard_R": R_stechkin_hadamard,
        "bc_zeta_ge1_R_strip": best_R_bc_zeta,
        "bc_zeta_best_radius": best_rad_zeta,
        "bc_L_nonreal_R_strip": best_R_bc_Lnr,
        "bc_L_nonreal_best_radius": best_rad_Lnr,
    }, best_x)


def zeta_vec_euler_maclaurin(sigma: float, t_arr: np.ndarray, N_em: int = 120) -> np.ndarray:
    """
    Fast vectorized Euler-Maclaurin zeta(sigma + i t) in NumPy (accurate to < 1e-12 for t in [100, 3200]).
    """
    s = sigma + 1j * t_arr  # shape (T_pts,)
    n = np.arange(1, N_em, dtype=float)
    ln_n = np.log(n)
    # sum_{n=1}^{N-1} n^{-s}
    acc = np.exp(-np.outer(s, ln_n)).sum(axis=1)
    N_s = np.exp(-s * math.log(N_em))
    acc += N_em * N_s / (s - 1.0) + 0.5 * N_s
    # Bernoulli correction up to B_12
    bernoulli_even = [
        (2, 1.0 / 6.0),
        (4, -1.0 / 30.0),
        (6, 1.0 / 42.0),
        (8, -1.0 / 30.0),
        (10, 5.0 / 66.0),
        (12, -691.0 / 2730.0),
    ]
    P = s.copy()
    xN_pow = N_s / N_em
    inv_N2 = 1.0 / (N_em * N_em)
    for order, bval in bernoulli_even:
        coeff = bval / math.factorial(order)
        acc += coeff * P * xN_pow
        if order < 12:
            P = P * (s + (order - 1)) * (s + order)
            xN_pow = xN_pow * inv_N2
    return acc


def run_p1_w5() -> dict:
    # 1. Stechkin K in {2, 4, 6, 8, 12, 16} SOS ceiling (warm-started monotonically)
    stechkin_rows = []
    prev_x = None
    for K in (2, 4, 6, 8, 12, 16):
        row, prev_x = optimize_stechkin_K(K, prev_x)
        stechkin_rows.append(row)

    # 2. Empirical Pven-wheel PrimeEX mollified L^2 moment on [T, 2T]
    # Verify Euler-Maclaurin accuracy vs mp.zeta at T=1600, sigma=0.65 (N_em=800 > 3200/(2pi))
    z_em_chk = zeta_vec_euler_maclaurin(0.65, np.array([1600.0, 2400.0, 3200.0]), N_em=2500)
    em_max_err = max(
        abs(z_em_chk[i] - complex(mp.zeta(mp.mpc(0.65, t))))
        for i, t in enumerate((1600.0, 2400.0, 3200.0))
    )
    assert em_max_err < 1e-10

    mu = mobius_sieve(100)
    primes_by_B = {1: [], 3: [2, 3], 5: [2, 3, 5], 7: [2, 3, 5, 7]}
    W_by_B = {B: math.lcm(*range(1, B + 1)) for B in (1, 3, 5, 7)}
    assert W_by_B == {1: 1, 3: 6, 5: 60, 7: 420}

    mollifier_rows = []
    flip_summary = []
    for T in (100, 400, 1600):
        X = math.floor(T ** 0.4)
        # Dense trapezoid grid on [T, 2T]: 800 points (resolves t*log(20) up to d_phi ~ 0.01 at T=100, 0.02 at T=1600)
        n_pts = 800
        t_grid = np.linspace(float(T), float(2 * T), n_pts)
        dt = float(T) / (n_pts - 1)
        wts = np.ones(n_pts, dtype=float)
        wts[0] = wts[-1] = 0.5
        wts *= dt / float(T)

        ns = np.arange(1, X + 1, dtype=float)
        lns = np.log(ns)
        mu_ns = np.array([mu[n] for n in range(1, X + 1)], dtype=float)
        phases = np.exp(-1j * np.outer(t_grid, lns))  # (n_pts, X)

        for sig0 in (0.65, 0.75, 0.85):
            z_vals = zeta_vec_euler_maclaurin(sig0, t_grid, N_em=2500)
            I_unmoll_zeta_sq = float(np.sum(wts * (np.abs(z_vals) ** 2)))
            I_unmoll_m1_sq = float(np.sum(wts * (np.abs(z_vals - 1.0) ** 2)))

            by_B = {}
            for B in (1, 3, 5, 7):
                W = W_by_B[B]
                ps = primes_by_B[B]
                # P_W(sig0 + i*t)
                pw = np.ones(n_pts, dtype=complex)
                euler_amp_prod = 1.0
                for p in ps:
                    pw *= 1.0 - np.exp(-(sig0 + 1j * t_grid) * math.log(p))
                    euler_amp_prod *= 1.0 + p ** (-sig0)
                zeta_W = z_vals * pw
                cop_mask = np.array([1.0 if math.gcd(n, W) == 1 else 0.0 for n in range(1, X + 1)], dtype=float)
                c_vec = mu_ns * cop_mask * (ns ** (-sig0))
                M_WX = phases @ c_vec
                I_W = float(np.sum(wts * (np.abs(zeta_W * M_WX - 1.0) ** 2)))
                naive_cap = I_unmoll_zeta_sq * (euler_amp_prod ** 2)
                by_B[str(B)] = {
                    "W": W,
                    "active_mollifier_terms": int(np.sum(cop_mask != 0)),
                    "I_W": I_W,
                    "euler_prod_1_plus_p_neg_sig0": euler_amp_prod,
                    "naive_L2_cap_zeta_times_euler_sq": naive_cap,
                }

            I1 = by_B["1"]["I_W"]
            for B in (3, 5, 7):
                by_B[str(B)]["I_W_lt_I_1"] = bool(by_B[str(B)]["I_W"] < I1)
                by_B[str(B)]["I_W_over_I_1"] = by_B[str(B)]["I_W"] / I1

            best_B = min((1, 3, 5, 7), key=lambda b: by_B[str(b)]["I_W"])
            mollifier_rows.append({
                "T": T,
                "X_floor_T_04": X,
                "sigma_0": sig0,
                "I_unmoll_abs_zeta_sq": I_unmoll_zeta_sq,
                "I_unmoll_abs_zeta_minus_1_sq": I_unmoll_m1_sq,
                "by_B": by_B,
                "best_empirical_B": best_B,
            })
            flip_summary.append({
                "T": T,
                "X": X,
                "sigma_0": sig0,
                "best_B": best_B,
                "I3_lt_I1": by_B["3"]["I_W_lt_I_1"],
                "I5_lt_I1": by_B["5"]["I_W_lt_I_1"],
                "I7_lt_I1": by_B["7"]["I_W_lt_I_1"],
                "euler_prod_B7": by_B["7"]["euler_prod_1_plus_p_neg_sig0"],
            })

    return {
        "stechkin_higher_K_sos_ceiling": stechkin_rows,
        "euler_maclaurin_vs_mp_zeta_max_err": float(em_max_err),
        "mollifier_L2_moment_grid": mollifier_rows,
        "flip_summary": flip_summary,
    }


def main() -> None:
    t_start = time.time()
    t0 = time.time()
    p1 = run_p1_w1()
    t1 = time.time()
    p2 = run_p1_w2()
    t2 = time.time()
    p3 = run_p1_w3()
    t3 = time.time()
    p4 = run_p1_w4()
    t4 = time.time()
    p5 = run_p1_w5()
    t5 = time.time()

    payload = {
        "probe": "probe_research_pass1_sec52",
        "timings_sec": {
            "P1_W1": round(t1 - t0, 3),
            "P1_W2": round(t2 - t1, 3),
            "P1_W3": round(t3 - t2, 3),
            "P1_W4": round(t4 - t3, 3),
            "P1_W5": round(t5 - t4, 3),
            "total": round(t5 - t_start, 3),
        },
        "P1_W1_certified_base_F_PX_and_DH_hybrid": p1,
        "P1_W2_constant_w_coercive_D_over_w_and_cholesky": p2,
        "P1_W3_stechkin_blaschke_hadamard_schur_900": p3,
        "P1_W4_dipole_tonelli_2k_vs_split_desert_4k": p4,
        "P1_W5_stechkin_sos_ceiling_and_pven_mollifier": p5,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON} in {payload['timings_sec']['total']}s | timings={payload['timings_sec']}")


if __name__ == "__main__":
    main()
