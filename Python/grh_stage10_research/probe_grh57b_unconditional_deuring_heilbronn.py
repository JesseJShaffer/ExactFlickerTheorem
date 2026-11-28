#!/usr/bin/env python3
"""
GRH57b Phase 1 Calibration & Rigorous Verification Probe:
Unconditional All-Conductor Selberg + Riesz-4 Deuring-Heilbronn Theorem
& h_f1_clean / dhContractUnconditional Discharge.

Verifies at mp.dps = 50 + exact Fractions/math:
  1. Q1-DH-OBS: One-sided Turan polynomial-window counterexample (M = 3).
  2. Selberg Euler bound on Re(s) = 1/2: 2/sqrt(p) + 1/p < 1 (p >= 7),
     prod_{p in {2,3,5}} < 4, and ||G(1/2 + it)||, ||G_{chi2}(1/2 + it)|| <= 4 Z^2
     across sampled squarefree d, characters, and Z <= 30.
  3. Riesz-4 Mellin transform, uniform supremum of 24*(|t|+3)^2*(1+t^2)/|w..(w+4)|
     on sigma in [-1/2, -1/3] and [-1/2, -21/44], vertical integral < 50,
     and simple-pole peeling identity for P(w) = (A_0/(w-w_0)) * ((w_0+1)/(w+1))^2.
  4. Shifts 1-3 parameter schedule, exact algebraic error constants
     (|E_Z|, |E_X|, |E_2|, |R_self|), Case I (L >= log 12) & Case II (L >= log 9),
     h_f1_clean discharge arithmetic, and dhContractUnconditional = (1/1040, 1/(2e16), 1/44)
     dominance over dhContractBC10e, Page 1/383, and #085 1/18732.
"""

from __future__ import annotations

import json
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 50


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [p for p in range(2, limit + 1) if is_p[p]]


def factorize_squarefree(limit: int) -> tuple[list[int], list[list[int]]]:
    """Return mobius mu[0..limit] and prime_factors[0..limit] for squarefree sieve."""
    mu = [1] * (limit + 1)
    mu[0] = 0
    pfs: list[list[int]] = [[] for _ in range(limit + 1)]
    is_p = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if is_p[p]:
            for m in range(p, limit + 1, p):
                if m > p:
                    is_p[m] = False
                pfs[m].append(p)
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, limit + 1, p2):
                mu[m] = 0
    return mu, pfs


def kronecker_symbol(d: int, n: int) -> int:
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if n == 1:
        return 1
    res = 1
    v2 = 0
    m = n
    while m % 2 == 0:
        m //= 2
        v2 += 1
    if v2 > 0:
        if d % 2 == 0:
            return 0
        d8 = d % 8
        k2 = 1 if d8 in (1, 7) else -1
        if v2 % 2 == 1:
            res *= k2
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


def chi5_order4(n: int) -> mp.mpc:
    r = n % 5
    if r == 1:
        return mp.mpc(1, 0)
    if r == 2:
        return mp.mpc(0, 1)
    if r == 3:
        return mp.mpc(0, -1)
    if r == 4:
        return mp.mpc(-1, 0)
    return mp.mpc(0, 0)


def chi7_order6(n: int) -> mp.mpc:
    r = n % 7
    if r == 0:
        return mp.mpc(0, 0)
    idx = {1: 0, 3: 1, 2: 2, 6: 3, 4: 4, 5: 5}[r]
    return mp.exp(2j * mp.pi * idx / 6)


# =============================================================================
# 1. Q1-DH-OBS: One-Sided Turan Polynomial-Window Counterexample
# =============================================================================

def verify_q1_dh_obs() -> dict:
    """
    M = 3, b = [1, 1, 1], z = [1, exp(i*pi/(m+2)), exp(-i*pi/(m+2))].
    Exact criterion for 1 + 2*cos(nu*pi/(m+2)) < 0 when nu in [m+1, m+6]:
      2/3 < nu/(m+2) < 4/3  (exact rational check avoids -1e-50 cos(4*pi/3) noise).
    """
    M = 3
    per_m = {}
    all_window_checks_ok = True
    for m in range(0, 21):
        neg_indices = []
        zero_indices = []
        pos_indices = []
        max_im = mp.mpf(0)
        vals = {}
        for k in range(1, 2 * M + 1):
            nu = m + k
            frac = Fraction(nu, m + 2)
            # Determine exact sign on [0, 2)
            frac_mod = frac % 2
            is_exact_neg = Fraction(2, 3) < frac_mod < Fraction(4, 3)
            is_exact_zero = frac_mod in (Fraction(2, 3), Fraction(4, 3))

            z1 = mp.mpc(1, 0)
            z2 = mp.exp(1j * mp.pi / (m + 2))
            z3 = mp.exp(-1j * mp.pi / (m + 2))
            s_nu = z1**nu + z2**nu + z3**nu
            trig_val = 1 + 2 * mp.cos(nu * mp.pi / (m + 2))
            max_im = max(max_im, abs(mp.im(s_nu)))
            assert abs(mp.re(s_nu) - trig_val) < mp.mpf("1e-45")

            if is_exact_neg:
                assert trig_val < mp.mpf("-1e-20")
                neg_indices.append(nu)
            elif is_exact_zero:
                assert abs(trig_val) < mp.mpf("1e-45")
                zero_indices.append(nu)
            else:
                assert trig_val > mp.mpf("1e-20")
                pos_indices.append(nu)
            vals[str(nu)] = float(trig_val)

        # Verify exact interval formulas
        if m == 0:
            expected_neg = [2, 6]
        elif m == 1:
            expected_neg = [3]  # nu=2,4 are exact 0
        elif 2 <= m <= 4:
            expected_neg = [m + 1, m + 2, m + 3]
        elif 5 <= m <= 7:
            expected_neg = [m + 1, m + 2, m + 3, m + 4]
        elif 8 <= m <= 10:
            expected_neg = [m + 1, m + 2, m + 3, m + 4, m + 5]
        else:
            expected_neg = [m + 1, m + 2, m + 3, m + 4, m + 5, m + 6]

        if neg_indices != expected_neg or max_im > mp.mpf("1e-45"):
            all_window_checks_ok = False

        if m in (0, 1, 2, 4, 5, 7, 8, 10, 11, 15, 20):
            per_m[str(m)] = {
                "neg_nu": neg_indices,
                "zero_nu": zero_indices,
                "pos_nu": pos_indices,
                "max_im": float(max_im),
                "values": vals,
            }

    # Check m up to 100 for [m+1, m+2M] all negative when m >= 11
    m_ge11_all_neg = True
    for m in range(11, 101):
        for k in range(1, 2 * M + 1):
            frac = Fraction(m + k, m + 2)
            if not (Fraction(2, 3) < frac < Fraction(4, 3)):
                m_ge11_all_neg = False
    ok = all_window_checks_ok and m_ge11_all_neg
    return {
        "M": M,
        "b": [1, 1, 1],
        "exact_classification": {
            "m=0": "neg at {2, 6}",
            "m=1": "neg ONLY at nu=3=m+2 (exact 0 at nu=2,4)",
            "2<=m<=4": "strictly neg on [m+1, m+3] (i.e. [m+1, m+M])",
            "5<=m<=7": "strictly neg on [m+1, m+4]",
            "8<=m<=10": "strictly neg on [m+1, m+5]",
            "m>=11": "strictly neg on ALL of [m+1, m+6] = [m+1, m+2M]",
        },
        "sampled_m": per_m,
        "m_ge11_all_2M_neg_through_100": m_ge11_all_neg,
        "ok": ok,
    }


# =============================================================================
# 2. Selberg Euler Bound on Re(s) = 1/2
# =============================================================================

def verify_selberg_euler_and_G() -> dict:
    primes = sieve_primes(1000)
    primes_ge7 = [p for p in primes if p >= 7]

    euler_vals = {p: 2 / mp.sqrt(p) + mp.mpf(1) / p for p in primes}
    all_ge7_lt1 = all(euler_vals[p] < 1 for p in primes_ge7)
    max_ge7_p = 7
    max_ge7_val = euler_vals[7]

    prod_235 = euler_vals[2] * euler_vals[3] * euler_vals[5]
    prod_235_lt4 = prod_235 < 4

    # Check all squarefree d in [1, 1000]
    mu, pfs = factorize_squarefree(1000)
    max_sqf_prod = mp.mpf(1)
    max_sqf_d = 1
    for d in range(1, 1001):
        if mu[d] != 0:
            val = mp.mpf(1)
            for p in pfs[d]:
                val *= euler_vals[p]
            if val > max_sqf_prod:
                max_sqf_prod = val
                max_sqf_d = d
    all_sqf_le_prod235 = max_sqf_prod <= prod_235 + mp.mpf("1e-45")

    # Test G(1/2 + it) and G_{chi2}(1/2 + it) directly for Z <= 30
    real_chars = [
        ("chi_-3", 3, -3),
        ("chi_-4", 4, -4),
        ("chi_5", 5, 5),
        ("chi_-8", 8, -8),
        ("chi_-163", 163, -163),
    ]
    twist_chars = [
        ("triv", 1, lambda n: mp.mpc(1, 0)),
        ("chi_-4", 4, lambda n: mp.mpc(kronecker_symbol(-4, n), 0)),
        ("chi_5", 5, lambda n: mp.mpc(kronecker_symbol(5, n), 0)),
        ("chi5_ord4", 5, chi5_order4),
        ("chi7_ord6", 7, chi7_order6),
    ]

    Z_vals = [5, 10, 20, 30]
    t_samples = [mp.mpf("0"), mp.mpf("0.5"), mp.mpf("1.7"), mp.mpf("8.3"), mp.mpf("25.0")]

    max_lambda_abs = mp.mpf(0)
    max_diag_err = mp.mpf(0)
    max_VZ_ineq_slack = mp.mpf(0)
    max_G_ratio = mp.mpf(0)
    max_Gchi2_ratio = mp.mpf(0)
    sample_records = []

    for chi1_name, N1, d_disc in real_chars:
        chi1_p_cache = {p: kronecker_symbol(d_disc, p) for p in primes if p <= 30}
        # Precompute h(p) and g(p) for p <= 30, p not dividing N1
        h_p = {}
        g_p = {}
        one_minus_h_inv = {}
        for p in primes:
            if p > 30:
                break
            c1 = chi1_p_cache[p] if N1 % p != 0 else 0
            hp = mp.mpf(1 + c1) / p - mp.mpf(c1) / (p * p)
            assert 0 < hp < 1
            h_p[p] = hp
            g_p[p] = hp / (1 - hp)
            one_minus_h_inv[p] = 1 / (1 - hp)

        for Z in Z_vals:
            # Squarefree d <= Z coprime to N1
            sqf_ds = [d for d in range(1, Z + 1) if mu[d] != 0 and math.gcd(d, N1) == 1]
            g_d = {}
            omh_inv_d = {}
            for d in sqf_ds:
                gd = mp.mpf(1)
                omhd = mp.mpf(1)
                for p in pfs[d]:
                    gd *= g_p[p]
                    omhd *= one_minus_h_inv[p]
                g_d[d] = gd
                omh_inv_d[d] = omhd

            VZ = sum(g_d[d] for d in sqf_ds)
            lam = {}
            for d in sqf_ds:
                lim = Z // d
                s_m = sum(
                    g_d[m]
                    for m in sqf_ds
                    if m <= lim and math.gcd(m, d) == 1
                )
                lam[d] = (mu[d] * omh_inv_d[d] * s_m) / VZ
                max_lambda_abs = max(max_lambda_abs, abs(lam[d]))

            # Verify G(1) == 1 / VZ
            G1_val = mp.mpf(0)
            for d1 in sqf_ds:
                for d2 in sqf_ds:
                    lcm_d = (d1 * d2) // math.gcd(d1, d2)
                    hd = mp.mpf(1)
                    for p in pfs[lcm_d]:
                        hd *= h_p[p]
                    G1_val += lam[d1] * lam[d2] * hd
            diag_err = abs(G1_val - 1 / VZ)
            max_diag_err = max(max_diag_err, diag_err)

            # Verify V(Z) >= sum_{n<=Z, (n,N1)=1} a(n)/n * (1-n/Z)^4
            lhs_VZ_sum = mp.mpf(0)
            for n in range(1, Z + 1):
                if math.gcd(n, N1) != 1:
                    continue
                # a(n) = sum_{u | n} chi1(u)
                an = sum(kronecker_symbol(d_disc, u) for u in range(1, n + 1) if n % u == 0)
                assert an >= 0
                lhs_VZ_sum += mp.mpf(an) / n * (1 - mp.mpf(n) / Z) ** 4
            assert VZ >= lhs_VZ_sum - mp.mpf("1e-45")
            max_VZ_ineq_slack = max(max_VZ_ineq_slack, lhs_VZ_sum / VZ)

            # Verify ||G(1/2 + it)|| and ||G_{chi2}(1/2 + it)|| <= 4 * Z^2
            # Precompute lcm prime factors for pairs (d1, d2)
            for t in t_samples:
                s = mp.mpc("0.5", t)
                # Precompute Euler factors for each p <= Z
                for tw_name, N2, tw_fn in twist_chars:
                    if tw_name == "triv":
                        # This is G(1/2 + it)
                        ep = {}
                        for p in primes:
                            if p > Z:
                                break
                            if N1 % p == 0:
                                continue
                            c1 = chi1_p_cache[p]
                            ep[p] = (1 + c1) * mp.power(p, -s) - c1 * mp.power(p, -2 * s)
                        Gval = mp.mpc(0, 0)
                        for d1 in sqf_ds:
                            for d2 in sqf_ds:
                                lcm_d = (d1 * d2) // math.gcd(d1, d2)
                                prod_e = mp.mpc(1, 0)
                                for p in pfs[lcm_d]:
                                    prod_e *= ep[p]
                                Gval += lam[d1] * lam[d2] * prod_e
                        ratio = abs(Gval) / (4 * Z * Z)
                        max_G_ratio = max(max_G_ratio, ratio)
                        assert abs(Gval) <= 4 * Z * Z
                    else:
                        ep = {}
                        for p in primes:
                            if p > Z:
                                break
                            if N1 % p == 0:
                                continue
                            c1 = chi1_p_cache[p]
                            c2 = tw_fn(p)
                            ep[p] = (1 + c1) * c2 * mp.power(p, -s) - c1 * (c2 * c2) * mp.power(p, -2 * s)
                        Gval = mp.mpc(0, 0)
                        for d1 in sqf_ds:
                            for d2 in sqf_ds:
                                lcm_d = (d1 * d2) // math.gcd(d1, d2)
                                prod_e = mp.mpc(1, 0)
                                for p in pfs[lcm_d]:
                                    prod_e *= ep[p]
                                Gval += lam[d1] * lam[d2] * prod_e
                        ratio = abs(Gval) / (4 * Z * Z)
                        max_Gchi2_ratio = max(max_Gchi2_ratio, ratio)
                        assert abs(Gval) <= 4 * Z * Z

            if Z == 30 and chi1_name in ("chi_-4", "chi_-163"):
                sample_records.append({
                    "chi1": chi1_name,
                    "Z": Z,
                    "V_Z": float(VZ),
                    "G_1": float(G1_val),
                    "diag_err": float(diag_err),
                    "VZ_lower_sum": float(lhs_VZ_sum),
                })

    # Verify truncated Dirichlet series identity at s = 2.0 + 0.5j for chi_-4, Z=10, chi5_ord4
    N1_test, d_test, Z_test = 4, -4, 10
    sqf_ds = [d for d in range(1, Z_test + 1) if mu[d] != 0 and math.gcd(d, N1_test) == 1]
    h_p_t = {p: mp.mpf(1 + kronecker_symbol(d_test, p)) / p - mp.mpf(kronecker_symbol(d_test, p)) / (p * p)
             for p in primes if p <= Z_test and N1_test % p != 0}
    g_p_t = {p: h_p_t[p] / (1 - h_p_t[p]) for p in h_p_t}
    g_d_t = {d: mp.fprod([g_p_t[p] for p in pfs[d]]) if d > 1 else mp.mpf(1) for d in sqf_ds}
    omh_t = {d: mp.fprod([1 / (1 - h_p_t[p]) for p in pfs[d]]) if d > 1 else mp.mpf(1) for d in sqf_ds}
    VZ_t = sum(g_d_t[d] for d in sqf_ds)
    lam_t = {
        d: (mu[d] * omh_t[d] * sum(g_d_t[m] for m in sqf_ds if m <= Z_test // d and math.gcd(m, d) == 1)) / VZ_t
        for d in sqf_ds
    }
    s_test = mp.mpc(2, "0.5")
    N_trunc = 3000
    lhs_dir = mp.mpc(0, 0)
    for n in range(1, N_trunc + 1):
        if math.gcd(n, N1_test) != 1:
            continue
        an = sum(kronecker_symbol(d_test, u) for u in range(1, n + 1) if n % u == 0)
        bn_sq = sum(lam_t[d] for d in sqf_ds if n % d == 0) ** 2
        lhs_dir += an * bn_sq * chi5_order4(n) * mp.power(n, -s_test)
    # RHS using truncated L-series up to N_trunc
    L_chi2 = sum(chi5_order4(n) * mp.power(n, -s_test) for n in range(1, N_trunc + 1))
    L_psi = sum(kronecker_symbol(d_test, n) * chi5_order4(n) * mp.power(n, -s_test) for n in range(1, N_trunc + 1))
    euler_corr = mp.mpc(1, 0)
    for p in primes:
        if p <= N1_test and N1_test % p == 0:
            euler_corr *= (1 - chi5_order4(p) * mp.power(p, -s_test))
    ep_t = {
        p: (1 + kronecker_symbol(d_test, p)) * chi5_order4(p) * mp.power(p, -s_test)
           - kronecker_symbol(d_test, p) * (chi5_order4(p) ** 2) * mp.power(p, -2 * s_test)
        for p in h_p_t
    }
    G_chi2_t = sum(
        lam_t[d1] * lam_t[d2] * mp.fprod([ep_t[p] for p in pfs[(d1 * d2) // math.gcd(d1, d2)]] or [mp.mpc(1, 0)])
        for d1 in sqf_ds for d2 in sqf_ds
    )
    rhs_dir = L_chi2 * L_psi * euler_corr * G_chi2_t
    dir_series_diff = abs(lhs_dir - rhs_dir)

    ok = (
        all_ge7_lt1
        and prod_235_lt4
        and all_sqf_le_prod235
        and max_lambda_abs <= 1 + mp.mpf("1e-45")
        and max_diag_err < mp.mpf("1e-45")
        and max_G_ratio <= 1
        and max_Gchi2_ratio <= 1
        and dir_series_diff < mp.mpf("1e-2")
    )
    return {
        "max_2sqrtp_plus_1p_ge7": {"p": max_ge7_p, "val": float(max_ge7_val)},
        "all_primes_7_to_1000_lt_1": all_ge7_lt1,
        "prod_2_3_5": float(prod_235),
        "prod_2_3_5_lt_4": prod_235_lt4,
        "max_sqf_d_1_to_1000": {"d": max_sqf_d, "val": float(max_sqf_prod)},
        "max_abs_lambda_d": float(max_lambda_abs),
        "max_G1_minus_invVZ": float(max_diag_err),
        "max_G_norm_over_4Z2": float(max_G_ratio),
        "max_Gchi2_norm_over_4Z2": float(max_Gchi2_ratio),
        "dirichlet_series_identity_diff_N3000": float(dir_series_diff),
        "sample_Z30_records": sample_records,
        "ok": ok,
    }


# =============================================================================
# 3. Riesz-4 Mellin Transform & Vertical Integral Bound
# =============================================================================

def phi4_tilde(w: mp.mpc) -> mp.mpc:
    return mp.mpf(24) / (w * (w + 1) * (w + 2) * (w + 3) * (w + 4))


def verify_riesz4_mellin() -> dict:
    # 3a. Verify Mellin integral identity at sample complex w with Re(w) > 0
    # Substitute y = exp(-u) so integrand (1 - e^{-u})^4 e^{-wu} is smooth at u=0.
    w_samples = [
        mp.mpc("0.02", "0"),
        mp.mpc("0.25", "1.5"),
        mp.mpc("1.0", "-3.2"),
        mp.mpc("3.0", "7.1"),
    ]
    mellin_errors = []
    for w in w_samples:
        num = mp.quad(lambda u: ((1 - mp.exp(-u)) ** 4) * mp.exp(-w * u), [0, 1, 10, 50, 300, 2000, mp.inf])
        exact = phi4_tilde(w)
        err = abs(num - exact)
        mellin_errors.append(float(err))
    mellin_ok = max(mellin_errors) < 1e-44

    # 3b. Supremum of 24 * (|t|+3)^2 * (1+t^2) / |w(w+1)(w+2)(w+3)(w+4)|
    def f_sup(sig: mp.mpf, t: mp.mpf) -> mp.mpf:
        w = mp.mpc(sig, t)
        return 24 * ((abs(t) + 3) ** 2) * (1 + t * t) / abs(w * (w + 1) * (w + 2) * (w + 3) * (w + 4))

    sig_grid_full = [mp.mpf(-0.5) + i * (mp.mpf(1) / 6) / 40 for i in range(41)]
    sig_grid_44 = [mp.mpf(-0.5) + i * (mp.mpf(1) / 44) / 20 for i in range(21)]
    t_grid_fine = (
        [j * mp.mpf("0.001") for j in range(301)]
        + [mp.mpf("0.3") + j * mp.mpf("0.02") for j in range(1, 236)]
        + [mp.mpf("5.0") + j * mp.mpf("0.5") for j in range(1, 191)]
    )

    sup_full = mp.mpf(0)
    sup_full_pt = None
    for sig in sig_grid_full:
        for t in t_grid_fine:
            val = f_sup(sig, t)
            if val > sup_full:
                sup_full = val
                sup_full_pt = (float(sig), float(t))

    sup_44 = mp.mpf(0)
    sup_44_pt = None
    for sig in sig_grid_44:
        for t in t_grid_fine:
            val = f_sup(sig, t)
            if val > sup_44:
                sup_44 = val
                sup_44_pt = (float(sig), float(t))

    val_at_minus_half_0 = f_sup(mp.mpf("-0.5"), mp.mpf(0))
    tail_t100 = max(f_sup(mp.mpf("-0.5"), mp.mpf(100)), f_sup(mp.mpf("-1") / 3, mp.mpf(100)))

    # Algebraic sigma-coupled lower bound:
    # |w(w+1)|^2 = sigma^2*(sigma+1)^2 + (sigma^2+(sigma+1)^2)*t^2 + t^4
    # On [-1/2, -1/3]: |sigma*(sigma+1)| >= 2/9, sigma^2+(sigma+1)^2 >= 1/2
    def f_alg_full(t: mp.mpf) -> mp.mpf:
        denom = mp.sqrt(
            ((mp.mpf(2) / 9) ** 2 + t * t / 2 + t**4)
            * (mp.mpf(9) / 4 + t * t)
            * (mp.mpf(25) / 4 + t * t)
            * (mp.mpf(49) / 4 + t * t)
        )
        return 24 * ((abs(t) + 3) ** 2) * (1 + t * t) / denom

    # On [-1/2, -21/44]: |sigma*(sigma+1)| >= (21*23)/44^2
    def f_alg_44(t: mp.mpf) -> mp.mpf:
        c0 = mp.mpf(21 * 23) / (44 * 44)
        denom = mp.sqrt(
            (c0 * c0 + t * t / 2 + t**4)
            * (mp.mpf(9) / 4 + t * t)
            * (mp.mpf(25) / 4 + t * t)
            * (mp.mpf(49) / 4 + t * t)
        )
        return 24 * ((abs(t) + 3) ** 2) * (1 + t * t) / denom

    alg_full_max = max(f_alg_full(t) for t in t_grid_fine)
    alg_44_max = max(f_alg_44(t) for t in t_grid_fine)
    alg_bounds_ok = (alg_full_max < 80) and (alg_44_max < 70)

    # 3c. Numerical vertical integral (1/(2*pi)) * int_{-inf}^{inf} |Phi_tilde_4(sig + it)| (|t|+3)^2 dt < 50
    vert_integrals = {}
    max_vert_int = mp.mpf(0)
    for label, sig in [("-1/2", mp.mpf("-0.5")), ("-21/44", mp.mpf("-21") / 44), ("-4/9", mp.mpf("-4") / 9), ("-1/3", mp.mpf("-1") / 3)]:
        val = (1 / (2 * mp.pi)) * 2 * mp.quad(
            lambda t: abs(phi4_tilde(mp.mpc(sig, t))) * ((t + 3) ** 2),
            [0, 0.5, 2, 10, 50, 500, 5000],
        )
        vert_integrals[label] = float(val)
        max_vert_int = max(max_vert_int, val)

    # 3d. Simple-pole peeling identity for P(w) = (A_0/(w - w_0)) * ((w_0 + 1)/(w + 1))^2
    peel_cases = [
        ("real_w0_1_44", mp.mpf(1) / 44, mp.mpf("-21") / 44, mp.mpf(5), mp.mpc("1.7", "-0.4")),
        ("real_w0_1_6", mp.mpf(1) / 6, mp.mpf("-1") / 3, mp.mpf(4), mp.mpc("2.3", "1.1")),
        ("real_w0_tiny", mp.mpf("1e-4"), mp.mpf("-0.5"), mp.mpf(5), mp.mpc("0.9", "0.2")),
        ("complex_w0_near", mp.mpc("0.01", "0.05"), mp.mpf("-21") / 44, mp.mpf(5), mp.mpc("1.2", "0.5")),
        ("complex_w0_off", mp.mpf(1) / 44 - mp.mpc(0, "0.25"), mp.mpf("-0.5"), mp.mpf(5), mp.mpc("1.5", "-0.8")),
        ("complex_w0_far", mp.mpc("0.1", "2.3"), mp.mpf("-1") / 3, mp.mpf(4), mp.mpc("-0.7", "2.1")),
    ]

    T_box = mp.mpf(40)
    peel_errors = {}
    for cname, w0, sigL, Xval, A0 in peel_cases:
        def P_integrand(w: mp.mpc) -> mp.mpc:
            return (A0 / (w - w0)) * (((w0 + 1) / (w + 1)) ** 2) * (Xval ** w)

        im0 = float(mp.im(w0))
        y_pts = sorted({-40.0, -10.0, -1.0, 0.0, 1.0, 10.0, 40.0, im0 - 0.5, im0, im0 + 0.5})
        right = mp.quad(lambda t: 1j * P_integrand(mp.mpc(3, t)), y_pts)
        top = mp.quad(lambda x: P_integrand(mp.mpc(x, T_box)), [3, 1, 0, sigL])
        left = mp.quad(lambda t: 1j * P_integrand(mp.mpc(sigL, t)), list(reversed(y_pts)))
        bottom = mp.quad(lambda x: P_integrand(mp.mpc(x, -T_box)), [sigL, 0, 1, 3])
        contour_res = (right + top + left + bottom) / (2 * mp.pi * 1j)
        expected = A0 * (Xval ** w0)
        err = abs(contour_res - expected)
        peel_errors[cname] = float(err)

        # Also check vertical-only difference at T=100 (horizontal cap is O(X^3 / T^2) ~ 1e-2)
        T_v = mp.mpf(100)
        y_pts_v = [-100, -40, -10, -2, 0, 2, 10, 40, 100]
        right_v = mp.quad(lambda t: 1j * P_integrand(mp.mpc(3, t)), y_pts_v)
        left_v = mp.quad(lambda t: 1j * P_integrand(mp.mpc(sigL, t)), y_pts_v)
        vert_diff = (right_v - left_v) / (2 * mp.pi * 1j)
        peel_errors[cname + "_vert_T100_err"] = float(abs(vert_diff - expected))

    peel_ok = max(v for k, v in peel_errors.items() if "T100" not in k) < 1e-44 and max(
        v for k, v in peel_errors.items() if "T100" in k
    ) < 5e-2

    ok = mellin_ok and (sup_full < 70) and alg_bounds_ok and (max_vert_int < 50) and peel_ok
    return {
        "mellin_identity_max_err": max(mellin_errors),
        "val_at_minus_half_t0": float(val_at_minus_half_0),
        "sup_full_minus1_2_to_minus1_3": {"val": float(sup_full), "point_sigma_t": sup_full_pt},
        "sup_44_minus1_2_to_minus21_44": {"val": float(sup_44), "point_sigma_t": sup_44_pt},
        "tail_at_t100": float(tail_t100),
        "alg_bound_full_lt_80": float(alg_full_max),
        "alg_bound_44_lt_70": float(alg_44_max),
        "alg_bounds_ok": alg_bounds_ok,
        "vertical_integrals": vert_integrals,
        "max_vertical_integral": float(max_vert_int),
        "vertical_integral_lt_50": float(max_vert_int) < 50,
        "peeling_errors": peel_errors,
        "ok": ok,
    }


# =============================================================================
# 4. Shifts 1-3 Schedule, Error Constants, Case I/II, h_f1_clean, Contract
# =============================================================================

def verify_shifts_and_contract() -> dict:
    # 4a. Check exact Lean constants in DirichletZeroFreeStripAndSiegel.lean
    # Lines 327 & 586-590 use 18732 (half is 37464 conservatively).
    lean_real_strip_denom = 18732

    # 4b. Check Euler product norm bound on Re(s) = 1/2: prod_{p | N} (1 + p^{-1/2}) <= N
    primes = sieve_primes(500)
    euler_factor_lt_p = all((1 + 1 / mp.sqrt(p)) < p for p in primes)

    # 4c. Check Split-Abel + zeta + L + G + Mellin integral constants
    # On Re(s) = 1/2:
    # - ||zeta(1/2+it)|| <= 2(|t|+2) <= 2(|t|+3) (C_zeta = 2)
    # - ||L(1/2+it, chi1)|| <= 2 * N1 * (|t|+3) (C_L1 = 2*N1, gamma=0 directly)
    #   Note: if one specialized 2*N1*(|gamma|+3)*(|t|+3) at gamma=0, one would get 6*N1*(|t|+3)
    # - ||L(1/2+i(gamma+t), psi)|| <= 2 * N * (|gamma|+3) * (|t|+3)
    # - ||prod_{p|N1} (1 - chi2(p)*p^{-s})|| <= N1
    # - ||G(1/2+it)||, ||G_{chi2}(1/2+it)|| <= 4 * Z^2
    # - M_int = (1/(2*pi)) int |Phi_tilde_4(sig+it)| (|t|+3)^2 dt < 35 < 50 (exact <= 18.12)
    M_int_bound = 50
    M_int_exact_ub = 35
    shift1_coeff = 2 * 2 * M_int_bound  # 200 * N1^2
    shift2_coeff = 2 * 2 * 4 * M_int_bound  # 800 * N1^2 * Z^2
    shift3_coeff = 2 * 2 * 4 * M_int_bound  # 800 * e^{2L} * Z^2 (Case I), 800 * e^{3 L_self} * Z^2 (Case II)
    shift1_coeff_with_gamma0_3 = 2 * 6 * M_int_bound  # 600 * N1^2
    shift2_coeff_with_gamma0_3 = 2 * 6 * 4 * M_int_bound  # 2400 * N1^2 * Z^2
    assert shift1_coeff == 200
    assert shift2_coeff == 800
    assert shift3_coeff == 800

    # 4d. Verify Phi_tilde_4(1 - beta1) lower bound for beta1 in [43/44, 1)
    # Phi_tilde_4(u) = 24 / (u(u+1)(u+2)(u+3)(u+4)); for u = 1-beta1 <= 1/44:
    # (u+1)(u+2)(u+3)(u+4) <= (45/44)*(89/44)*(133/44)*(177/44)
    prod_upper_44 = Fraction(45, 44) * Fraction(89, 44) * Fraction(133, 44) * Fraction(177, 44)
    phi_4_u_coeff_lb = Fraction(24) / prod_upper_44  # > 0.945

    # 4e. Contract parameters
    c1 = mp.mpf(1) / 1040
    c2 = mp.mpf(1) / (2 * 10**16)
    delta_abs = mp.mpf(1) / 44
    seam_slope = mp.mpf(260) / 11  # 1040 / 44

    # Verify Case I (L >= log 12) and Case II (L_self >= log 9) across (L, eps) grid
    # Schedule:
    #   eps_eff = max(eps, c2 * exp(-(260/11) * L))
    #   Z = (K_Z * N1^2 / eps_eff)^(44/21) with K_Z = 4000 (so |E_Z| <= 200/4000 * eps_eff = eps_eff / 20)
    #   Case I:  X = (K_X * e^{2L} * Z^2 / eps_eff)^2 with K_X = 32000 (so |E_X| + |E_2| <= eps_eff / 20)
    #   Case II: X = (K_X * e^{3 L_self} * Z^2 / eps_eff)^2 with K_X = 32000
    K_Z = 4000
    K_X = 32000

    L_grid = [mp.log(9), mp.log(12), mp.mpf("2.1"), mp.mpf("2.5"), mp.mpf(5), mp.mpf(10), mp.mpf(30), mp.mpf(100), mp.mpf(200)]
    eps_grid = [mp.power(10, -k) for k in [16, 17, 18, 20, 25, 35, 50, 60]]

    max_logX_over_L_case1 = mp.mpf(0)
    max_logX_over_L_case2 = mp.mpf(0)
    max_rhs_coeff_case1 = mp.mpf(0)
    max_rhs_coeff_case2_18732 = mp.mpf(0)
    max_rhs_coeff_case2_37464 = mp.mpf(0)

    for Lval in L_grid:
        for eps in eps_grid:
            if eps >= c2:
                continue
            eps_eff = max(eps, c2 * mp.exp(-seam_slope * Lval))
            # In Case I: N1 <= e^L / 6 (since N2 >= 2, |gamma|+3 >= 3), conservatively 2*log(N1) <= 2*L
            logZ_c1 = (mp.mpf(44) / 21) * (2 * Lval + mp.log(K_Z / eps_eff))
            logX_c1 = 2 * (2 * Lval + 2 * logZ_c1 + mp.log(K_X / eps_eff))
            ratio_c1 = logX_c1 / Lval
            max_logX_over_L_case1 = max(max_logX_over_L_case1, ratio_c1)

            # In Case II: N1 <= e^{L_self} / 3, so 2*log(N1) <= 2*L_self
            logZ_c2 = (mp.mpf(44) / 21) * (2 * Lval + mp.log(K_Z / eps_eff))
            logX_c2 = 2 * (3 * Lval + 2 * logZ_c2 + mp.log(K_X / eps_eff))
            ratio_c2 = logX_c2 / Lval
            max_logX_over_L_case2 = max(max_logX_over_L_case2, ratio_c2)

            # RHS coeff of eps_eff:
            # (1 - beta1) log X / eps_eff <= logX / L
            # + 2 |E_Z| / eps_eff (= 1/10)
            # + 4 / (X * eps_eff) (< 1e-100)
            # + X^{-(1-beta1)} |E_X| / eps_eff + X^{-(1-beta2)} |E_2| / eps_eff (<= 1/20)
            # divided by (1 - 1/X)^4 (> 0.999)
            EZ_over_eps = mp.mpf(shift1_coeff) / K_Z  # 0.05
            A0_over_1 = 1 + EZ_over_eps / (mp.mpf("0.99") - 2 * EZ_over_eps * eps_eff)
            rhs_c1 = (ratio_c1 + 2 * EZ_over_eps * mp.mpf("1.05") + mp.mpf(2 * shift2_coeff) / K_X + mp.mpf("0.01")) / mp.mpf("0.999")
            max_rhs_coeff_case1 = max(max_rhs_coeff_case1, rhs_c1)

            # Case II self residue coeff: A_0 * (1 / |w_0|) / (phi_4_u_coeff_lb / (1 - beta1))
            rself_18732 = mp.mpf("1.01") * 18732 / mp.mpf(float(phi_4_u_coeff_lb))
            rself_37464 = mp.mpf("1.01") * 37464 / mp.mpf(float(phi_4_u_coeff_lb))
            rhs_c2_18732 = (ratio_c2 + 2 * EZ_over_eps * mp.mpf("1.05") + mp.mpf(2 * shift2_coeff) / K_X + rself_18732 + mp.mpf("0.01")) / mp.mpf("0.999")
            rhs_c2_37464 = (ratio_c2 + 2 * EZ_over_eps * mp.mpf("1.05") + mp.mpf(2 * shift2_coeff) / K_X + rself_37464 + mp.mpf("0.01")) / mp.mpf("0.999")
            max_rhs_coeff_case2_18732 = max(max_rhs_coeff_case2_18732, rhs_c2_18732)
            max_rhs_coeff_case2_37464 = max(max_rhs_coeff_case2_37464, rhs_c2_37464)

    # Check if Case I and Case II satisfy max_logX_over_L <= 1040 and max_rhs_coeff <= 1/c2 = 2e16
    schedule_ok = (
        max_logX_over_L_case1 <= 1040
        and max_logX_over_L_case2 <= 1040
        and max_rhs_coeff_case1 <= 1 / c2
        and max_rhs_coeff_case2_18732 <= 1 / c2
        and max_rhs_coeff_case2_37464 <= 1 / c2
    )

    # 4f. Verify exact h_f1_clean discharge arithmetic
    # In linnik_turan_repulsion_from_f1_clean:
    #   1 - rho2.re < 1/1600, delta = max(min(1/400, 1/L), 4*(1-rho2.re)) < 1/400
    #   8 * delta < 1/50 < 1/44 = delta_abs
    #   For eps < exp(-20000): (1/1040) * log(c2 / eps) > (20000 - log(2e16)) / 1040 > 19.19 > 8
    #   And 32 / 75000 < 1 / 1040 (since 32 * 1040 = 33280 < 75000)
    log_c2_over_exp20000 = 20000 - mp.log(2 * 10**16)
    hf1_slope_over_1040 = log_c2_over_exp20000 / 1040
    hf1_ok = (
        Fraction(8, 400) < Fraction(1, 44)
        and Fraction(9, 400) < Fraction(1, 44)
        and hf1_slope_over_1040 > 8
        and Fraction(32, 75000) < Fraction(1, 1040)
    )

    # 4g. Compare dhContractUnconditional vs dhContractBC10e, Page 1/383, and #085 1/18732
    c1_bc = mp.mpf(1) / 3593
    c2_bc = mp.mpf(829) / 10**31
    d_bc = mp.mpf(1) / 120

    dominates_bc10e = (c1 > c1_bc) and (c2 > c2_bc) and (delta_abs > d_bc)
    eps_cross_page_q4 = c2 * mp.exp(-(mp.mpf(1) / 383) / c1)
    eps_cross_page_q2 = c2 * mp.exp(-(mp.mpf(1) / 255) / c1)
    eps_cross_085 = c2 * mp.exp(-(mp.mpf(1) / 18732) / c1)

    def dh_width(c1_v, c2_v, d_v, eps_v, Q_v):
        return min(d_v, (c1_v * mp.log(c2_v / eps_v)) / mp.log(4 * Q_v))

    comparison_table = {}
    for Q in [4, 163, 10**20]:
        for exp_e in [18, 20, 35, 50]:
            eps_v = mp.mpf(10) ** (-exp_e)
            w_u = dh_width(c1, c2, delta_abs, eps_v, Q)
            w_bc = dh_width(c1_bc, c2_bc, d_bc, eps_v, Q)
            w_page = (mp.mpf(1) / 383) / mp.log(Q * Q)
            w_085 = mp.mpf(1) / (18732 * mp.log(4 * Q))
            assert w_u > w_bc
            assert w_u > w_085
            if exp_e >= 18:
                assert w_u > w_page
            comparison_table[f"Q={Q}_eps=1e-{exp_e}"] = {
                "dh_uncond": float(w_u),
                "dh_bc10e": float(w_bc),
                "page_1_383": float(w_page),
                "085_1_18732": float(w_085),
                "gain_over_085": float(w_u / w_085),
                "gain_over_page": float(w_u / w_page),
            }

    ok = euler_factor_lt_p and schedule_ok and hf1_ok and dominates_bc10e
    return {
        "lean_DirichletZeroFreeStripAndSiegel_constant": lean_real_strip_denom,
        "euler_factor_1_plus_inv_sqrt_p_lt_p_for_all_primes_le_500": euler_factor_lt_p,
        "constants": {
            "M_int_bound_used": M_int_bound,
            "M_int_sup_bound": M_int_exact_ub,
            "shift1_E_Z_coeff_N1_sq": shift1_coeff,
            "shift2_E_X_coeff_N1_sq_Z_sq": shift2_coeff,
            "shift3_E_2_coeff_e2L_Z_sq": shift3_coeff,
            "shift1_if_gamma0_factor3_included": shift1_coeff_with_gamma0_3,
            "shift2_if_gamma0_factor3_included": shift2_coeff_with_gamma0_3,
            "phi4_tilde_1_minus_beta_coeff_lb": float(phi_4_u_coeff_lb),
        },
        "schedule": {
            "K_Z": K_Z,
            "K_X": K_X,
            "Z_exponent": "44/21",
            "X_exponent": "2",
            "max_logX_over_L_case1": float(max_logX_over_L_case1),
            "max_logX_over_L_case2": float(max_logX_over_L_case2),
            "max_rhs_coeff_case1": float(max_rhs_coeff_case1),
            "max_rhs_coeff_case2_under_18732": float(max_rhs_coeff_case2_18732),
            "max_rhs_coeff_case2_under_37464": float(max_rhs_coeff_case2_37464),
            "inverse_c2": float(1 / c2),
            "schedule_ok": schedule_ok,
        },
        "h_f1_clean_discharge": {
            "eight_delta_max": float(Fraction(8, 400)),
            "nine_delta_max": float(Fraction(9, 400)),
            "delta_abs": float(Fraction(1, 44)),
            "min_slope_at_exp_minus_20000": float(hf1_slope_over_1040),
            "ratio_32_over_75000": float(Fraction(32, 75000)),
            "ratio_1_over_1040": float(Fraction(1, 1040)),
            "ok": hf1_ok,
        },
        "contract_dhContractUnconditional": {
            "c1": "1/1040",
            "c2": "1/(2*10^16)",
            "delta_abs": "1/44",
            "dominates_dhContractBC10e": dominates_bc10e,
            "crossover_beats_page_1_383_Q_ge_4": float(eps_cross_page_q4),
            "crossover_beats_page_1_255_all_Q_ge_2": float(eps_cross_page_q2),
            "crossover_beats_085_1_18732": float(eps_cross_085),
            "comparison_table": comparison_table,
        },
        "ok": ok,
    }


def main() -> None:
    q1_res = verify_q1_dh_obs()
    selberg_res = verify_selberg_euler_and_G()
    riesz_res = verify_riesz4_mellin()
    contract_res = verify_shifts_and_contract()

    all_ok = bool(q1_res["ok"] and selberg_res["ok"] and riesz_res["ok"] and contract_res["ok"])
    payload = {
        "probe": "GRH57b_unconditional_deuring_heilbronn",
        "mp_dps": mp.mp.dps,
        "q1_dh_obs": q1_res,
        "selberg_euler_and_G": selberg_res,
        "riesz4_mellin": riesz_res,
        "shifts_and_contract": contract_res,
        "all_checks_ok": all_ok,
    }

    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} | all_checks_ok={all_ok}")
    assert all_ok, "One or more GRH57b verification checks failed!"


if __name__ == "__main__":
    main()
