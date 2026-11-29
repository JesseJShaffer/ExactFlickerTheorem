#!/usr/bin/env python3
"""
GRH57a Explicit Constant & Analytic Envelope Verification Probe:
  1. Rational log bounds & elementary exponential inequalities used in Lean.
  2. Split-Abel bounds at X = q (q >= 3) and numerical verification on real primitive
     characters d in {-3, -4, -7, -8, -11, -19, -43, -67, -163}.
  3. Estermann entire-Taylor envelopes on sphere 2 (3/2) & Effective Hecke (1918) thresholds.
  4. Global Tatuzawa (1951) 4-step pairwise contradiction (eps in (0, 1/12), c_Tat = 1/2000, q_0 = 2).
  5. PrimeEX (#023/#024) biquadratic dehydration F_12^{PX}(s) = zeta(2s)^{-1} F_12(s) & disk R = 11/8.
  6. Real primitive pairs (-3,-4), (-3,-7), (-4,-8), (-7,-163) & Q1-OBS singleton model F_beta(s).
"""

import json
import math
import pathlib
import sys
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 50

ROOT = pathlib.Path("/home/nothideokuze/NewMagik/ExactFlickerTheorem")
OUT_JSON = ROOT / "Python/grh_stage10_research/probe_grh57a_estermann_tatuzawa_siegel.json"


def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d | n) for fundamental discriminant d and integer n >= 0."""
    if n == 0:
        return 1 if abs(d) == 1 else 0
    if d == 0:
        return 1 if abs(n) == 1 else 0
    res = 1
    m = n
    # Factor out powers of 2 from m
    if m % 2 == 0:
        if d % 2 == 0:
            return 0
        v2 = 0
        while m % 2 == 0:
            m //= 2
            v2 += 1
        if v2 % 2 == 1:
            d_mod8 = d % 8
            if d_mod8 in (3, 5):
                res = -res
    # Now m is odd >= 1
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


def real_char_vec(d: int) -> list[int]:
    """Return [chi_d(0), chi_d(1), ..., chi_d(q-1)] for fundamental discriminant d < 0, q = |d|."""
    q = abs(d)
    vec = [kronecker_symbol(d, n) for n in range(q)]
    assert sum(vec) == 0, f"Non-zero character sum for d={d}"
    return vec


def dirichlet_L1(chi: list[int]) -> mp.mpf:
    """Exact L(1, chi) = -(1/q) * sum_{a=1}^{q-1} chi(a) * digamma(a/q) when sum(chi) == 0."""
    q = len(chi)
    return -sum(chi[a] * mp.digamma(mp.mpf(a) / q) for a in range(1, q) if chi[a]) / q


def dirichlet_Lp1(chi: list[int]) -> mp.mpf:
    """High-precision L'(1, chi) via symmetric central difference around s = 1."""
    h = mp.mpf("1e-8")
    with mp.workdps(30):
        return mp.re((mp.dirichlet(1 + h, chi) - mp.dirichlet(1 - h, chi)) / (2 * h))


def mpf_str(x: mp.mpf, digits: int = 20) -> str:
    return mp.nstr(x, digits)


def check_section1_elementary_bounds() -> dict:
    log3 = mp.log(3)
    exp3_2 = mp.exp(mp.mpf(3) / 2)
    exp3_4 = mp.exp(mp.mpf(3) / 4)
    log4_3 = mp.log(mp.mpf(4) / 3)
    exp_m1 = mp.exp(-1)

    c_log3_lo = mp.mpf(1) < log3
    c_log3_hi = log3 < mp.mpf(11) / 10
    c_log3q_gt2 = True
    min_log3q_margin = mp.inf
    for q in [3, 4, 5, 7, 8, 11, 163, 10000]:
        margin = mp.log(3 * q) - 2
        if margin <= 0:
            c_log3q_gt2 = False
        if margin < min_log3q_margin:
            min_log3q_margin = margin

    c_exp3_2 = exp3_2 < mp.mpf(9) / 2
    c_log4_3 = mp.mpf(2) / 7 < log4_3
    c_exp3_4 = exp3_4 < mp.mpf(5) / 2
    c_expm1 = exp_m1 < mp.mpf(1) / 2

    # Verify x * exp(-x) <= exp(-1) < 1/2 across fine grid x in (0, 200]
    grid_xs = [mp.mpf(k) / 20 for k in range(1, 401)] + [mp.mpf(k) for k in range(21, 201)]
    max_x_expx = max(x * mp.exp(-x) for x in grid_xs)
    c_xexpx_grid = max_x_expx <= exp_m1 + mp.mpf("1e-45") and max_x_expx < mp.mpf(1) / 2

    all_ok = all([
        c_log3_lo, c_log3_hi, c_log3q_gt2,
        c_exp3_2, c_log4_3, c_exp3_4, c_expm1, c_xexpx_grid
    ])
    return {
        "all_ok": all_ok,
        "log3": mpf_str(log3),
        "1_lt_log3_lt_11_10": c_log3_lo and c_log3_hi,
        "margin_log3_gt_1": mpf_str(log3 - 1, 12),
        "margin_log3_lt_11_10": mpf_str(mp.mpf(11) / 10 - log3, 12),
        "min_margin_log3q_gt_2_at_q3": mpf_str(min_log3q_margin, 12),
        "exp_3_2": mpf_str(exp3_2),
        "exp_3_2_lt_9_2_margin": mpf_str(mp.mpf(9) / 2 - exp3_2, 12),
        "log_4_3": mpf_str(log4_3),
        "2_7_lt_log_4_3_margin": mpf_str(log4_3 - mp.mpf(2) / 7, 12),
        "exp_3_4": mpf_str(exp3_4),
        "exp_3_4_lt_5_2_margin": mpf_str(mp.mpf(5) / 2 - exp3_4, 12),
        "exp_minus_1": mpf_str(exp_m1),
        "exp_minus_1_lt_1_2_margin": mpf_str(mp.mpf(1) / 2 - exp_m1, 12),
        "max_x_exp_neg_x_grid": mpf_str(max_x_expx),
    }


def check_section2_split_abel() -> dict:
    # Symbolic / algebraic check across q >= 3 for Split-Abel at X = q:
    # 1) |L(1, chi)| <= log q + 1 < log(3q) since 1 < log 3.
    # 2) On sigma in [1 - 1/log(3q), 1], |L(sigma, chi)| <= q^{1-sigma}*(log q + 1) < e * log(3q) < 3 log(3q).
    # 3) On sphere sigma r with r = 1/(2 log(3q)):
    #    ||z|| < 5/4, Re(z) >= 1/4, q^{1-Re(z)} < e^{3/2} < 9/2,
    #    log q + 4 < log(3q) + 3 < (5/2) log(3q),
    #    so ||L(z, chi)|| <= (5/4)*(9/2)*(5/2) log(3q) = (225/16) log(3q).
    #    Cauchy: ||L'(sigma, chi)|| <= ((225/16) log(3q)) / (1/(2 log(3q))) = (225/8) log^2(3q) < 29 log^2(3q).
    # 4) On Re(z) >= 1/2: ||L(z, chi)|| <= ||z|| * (2*sqrt(q) + 2*sqrt(q)) = 4 ||z|| sqrt(q).
    #    On sphere 2 (3/2): ||z|| <= 7/2 => ||L(z, chi)|| <= 14 sqrt(q).
    # 5) On sphere 2 (3/2): ||zeta(z)|| <= 1/(3/2 - 1) + 1 + (7/2)/(1/2) = 2 + 1 + 7 = 10.
    symbolic_ok = True
    for q in [3, 4, 7, 8, 11, 19, 43, 67, 163, 1000, 10**6]:
        l3q = mp.log(3 * q)
        # 1 + log q < log(3q)
        if not (1 + mp.log(q) < l3q):
            symbolic_ok = False
        # e * (1 + log q) < 3 * log(3q)
        if not (mp.e * (1 + mp.log(q)) < 3 * l3q):
            symbolic_ok = False
        # (5/4)*(9/2)*(log(q) + 4) < (225/16) * log(3q)
        if not (mp.mpf(45) / 8 * (mp.log(q) + 4) < mp.mpf(225) / 16 * l3q):
            symbolic_ok = False

    assert Fraction(225, 8) < 29

    # Numerical check on sphere 2 (3/2) for zeta(z)
    n_angles = 48
    max_zeta_sphere = mp.mpf(0)
    for k in range(n_angles):
        ang = 2 * mp.pi * k / n_angles
        z = 2 + mp.mpf(3) / 2 * mp.exp(1j * ang)
        val = abs(mp.zeta(z))
        if val > max_zeta_sphere:
            max_zeta_sphere = val
    zeta_sphere_ok = max_zeta_sphere <= 10

    # Numerical check on fundamental discriminants d
    disc_list = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
    char_results = {}
    all_chars_ok = True

    for d in disc_list:
        q = abs(d)
        chi = real_char_vec(d)
        l3q = mp.log(3 * q)
        sigma_lo = 1 - 1 / l3q
        r_cauchy = 1 / (2 * l3q)

        L1 = dirichlet_L1(chi)
        ok_L1 = (L1 > 0) and (L1 < l3q)

        # Check sigma in [1 - 1/log(3q), 1] (workdps(15) + conj symmetry for multi-point sweeps)
        # Choose interior point 1 - 2/(3*log(3q)) != 1 - r_cauchy so sphere points never hit z = 1
        sigmas = [sigma_lo, 1 - mp.mpf(2) / (3 * l3q), mp.mpf(1)]
        max_L_seg = mp.mpf(0)
        max_Lp_seg = mp.mpf(0)
        max_L_disk = mp.mpf(0)
        with mp.workdps(15):
            for s in sigmas:
                if s == 1:
                    Ls = abs(L1)
                    Lps = abs(dirichlet_Lp1(chi))
                else:
                    Ls = abs(mp.dirichlet(s, chi))
                    Lps = abs(mp.dirichlet(s, chi, derivative=1))
                if Ls > max_L_seg:
                    max_L_seg = Ls
                if Lps > max_Lp_seg:
                    max_Lp_seg = Lps
                # Upper semicircle angles (avoiding z = 1)
                for k in [0, 2, 3, 4, 6]:
                    z = s + r_cauchy * mp.exp(2j * mp.pi * k / 12)
                    Lz = abs(L1) if abs(z - 1) < mp.mpf("1e-9") else abs(mp.dirichlet(z, chi))
                    if Lz > max_L_disk:
                        max_L_disk = Lz

        ok_seg = max_L_seg <= 3 * l3q
        ok_disk = max_L_disk <= (mp.mpf(225) / 16) * l3q
        ok_deriv = max_Lp_seg <= (mp.mpf(225) / 8) * (l3q ** 2) and max_Lp_seg < 29 * (l3q ** 2)

        # Check sphere 2 (3/2) against 4 ||z|| sqrt(q) and 14 sqrt(q)
        max_ratio_re_half = mp.mpf(0)
        max_L_sphere2 = mp.mpf(0)
        with mp.workdps(15):
            for k in range(7):
                z = 2 + mp.mpf(3) / 2 * mp.exp(1j * mp.pi * k / 6)
                Lz = abs(mp.dirichlet(z, chi))
                ratio = Lz / (4 * abs(z) * mp.sqrt(q))
                if ratio > max_ratio_re_half:
                    max_ratio_re_half = ratio
                if Lz > max_L_sphere2:
                    max_L_sphere2 = Lz
            # Also test Re(z) = 1/2 points directly: 1/2 + i*t for t in [0, 2, 5]
            for t in [0, 2, 5]:
                z = mp.mpf("0.5") + 1j * t
                Lz = abs(mp.dirichlet(z, chi))
                ratio = Lz / (4 * abs(z) * mp.sqrt(q))
                if ratio > max_ratio_re_half:
                    max_ratio_re_half = ratio

        ok_re_half = max_ratio_re_half <= 1
        ok_sphere2 = max_L_sphere2 <= 14 * mp.sqrt(q)

        char_ok = all([ok_L1, ok_seg, ok_disk, ok_deriv, ok_re_half, ok_sphere2])
        if not char_ok:
            all_chars_ok = False

        char_results[str(d)] = {
            "q": q,
            "ok": char_ok,
            "L1": mpf_str(L1, 15),
            "log_3q": mpf_str(l3q, 15),
            "max_L_seg": mpf_str(max_L_seg, 12),
            "bound_3_log3q": mpf_str(3 * l3q, 12),
            "max_L_cauchy_sphere": mpf_str(max_L_disk, 12),
            "bound_225_16_log3q": mpf_str(mp.mpf(225) / 16 * l3q, 12),
            "max_L_prime_seg": mpf_str(max_Lp_seg, 12),
            "bound_29_log3q_sq": mpf_str(29 * l3q ** 2, 12),
            "max_ratio_L_over_4normz_sqrtq": mpf_str(max_ratio_re_half, 12),
            "max_L_sphere_2_3_2": mpf_str(max_L_sphere2, 12),
            "bound_14_sqrtq": mpf_str(14 * mp.sqrt(q), 12),
        }

    return {
        "all_ok": symbolic_ok and zeta_sphere_ok and all_chars_ok,
        "symbolic_split_abel_ok": symbolic_ok,
        "max_zeta_sphere_2_3_2": mpf_str(max_zeta_sphere, 15),
        "zeta_bound_10_margin": mpf_str(10 - max_zeta_sphere, 15),
        "C4_value": 29,
        "exact_225_8": str(Fraction(225, 8)),
        "characters": char_results,
    }


def check_section3_estermann_hecke() -> dict:
    # Check B_1(q_1) = 150 sqrt(q_1) envelope for G_1(z) = zeta(z)*L(z, chi_1) - L(1, chi_1)/(z - 1) on sphere 2 (3/2):
    # ||zeta(z) L(z, chi_1) - L(1, chi_1)/(z - 1)|| <= 10 * 14 sqrt(q_1) + 2 log(3 q_1) < 150 sqrt(q_1)
    # Check M_1 = ceil(log(8 B_1)/log(4/3)) < 15 log(3 q_1) and (2 - s)^{M_1} < 5/2 on [1 - 1/(20 log(3 q_1)), 1].
    test_qs = [3, 4, 7, 8, 11, 19, 43, 67, 163, 10**3, 10**6, 10**12]
    all_sym_ok = True
    rows = []
    min_M1_margin = mp.inf
    max_2ms_M1 = mp.mpf(0)

    for q1 in test_qs:
        l3q = mp.log(3 * q1)
        B1 = 150 * mp.sqrt(q1)
        env_bound = 140 * mp.sqrt(q1) + 2 * l3q
        ok_B1 = env_bound < B1

        M1_real = mp.log(8 * B1) / mp.log(mp.mpf(4) / 3)
        M1 = int(mp.ceil(M1_real))
        M1_margin = 15 * l3q - M1
        ok_M1 = M1 < 15 * l3q
        if M1_margin < min_M1_margin:
            min_M1_margin = M1_margin

        s_lo = 1 - 1 / (20 * l3q)
        pow_val = (2 - s_lo) ** M1
        ok_pow = pow_val < mp.mpf(5) / 2
        if pow_val > max_2ms_M1:
            max_2ms_M1 = pow_val

        # Also check tail bound: 4 * B1 * (3/4)^{M1} <= 1/2
        tail_bound = 4 * B1 * (mp.mpf(3) / 4) ** M1
        ok_tail = tail_bound <= mp.mpf(1) / 2

        if not (ok_B1 and ok_M1 and ok_pow and ok_tail):
            all_sym_ok = False
        rows.append({
            "q1": q1,
            "B1": mpf_str(B1, 12),
            "envelope_140sqrtq_plus_2log3q": mpf_str(env_bound, 12),
            "M1": M1,
            "15_log3q": mpf_str(15 * l3q, 12),
            "two_minus_slo_pow_M1": mpf_str(pow_val, 12),
            "tail_4_B1_3_4_M1": mpf_str(tail_bound, 12),
        })

    # Numerical check of G_1(z) = zeta(z)*L(z, chi_1) - L(1, chi_1)/(z - 1) on sphere 2 (3/2)
    # and Effective Hecke non-saturation check for real primitive characters
    disc_list = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
    char_est = {}
    chars_ok = True
    for d in disc_list:
        q1 = abs(d)
        chi = real_char_vec(d)
        L1 = dirichlet_L1(chi)
        l3q = mp.log(3 * q1)
        B1 = 150 * mp.sqrt(q1)
        max_G1 = mp.mpf(0)
        with mp.workdps(15):
            for k in range(7):
                z = 2 + mp.mpf(3) / 2 * mp.exp(1j * mp.pi * k / 6)
                G1 = mp.zeta(z) * mp.dirichlet(z, chi) - L1 / (z - 1)
                if abs(G1) > max_G1:
                    max_G1 = abs(G1)
        ok_G1 = max_G1 < B1

        # Verify Effective Hecke implication numerically on synthetic near-zero / actual L(1, chi)
        thresh = 1 / (100 * l3q)
        above_thresh = L1 >= thresh
        # Also verify the Estermann inequality at s_0 = 1 - 1/(20*log(3q)):
        # zeta(s_0)*L(s_0, chi) - L1/(s_0 - 1) >= 1/2 - L1 * ((2 - s_0)^{M_1} - 1)/(1 - s_0)
        M1 = int(mp.ceil(mp.log(8 * B1) / mp.log(mp.mpf(4) / 3)))
        s0 = 1 - 1 / (20 * l3q)
        with mp.workdps(15):
            lhs_est = mp.re(mp.zeta(s0) * mp.dirichlet(s0, chi) - L1 / (s0 - 1))
        rhs_est = mp.mpf(1) / 2 - L1 * (((2 - s0) ** M1 - 1) / (1 - s0))
        ok_est_ineq = lhs_est >= rhs_est

        if not (ok_G1 and above_thresh and ok_est_ineq):
            chars_ok = False
        char_est[str(d)] = {
            "q1": q1,
            "max_G1_sphere": mpf_str(max_G1, 12),
            "B1": mpf_str(B1, 12),
            "L1": mpf_str(L1, 12),
            "hecke_thresh_1_over_100log3q": mpf_str(thresh, 12),
            "above_hecke_thresh": above_thresh,
            "estermann_s0_ineq_holds": ok_est_ineq,
            "estermann_s0_lhs": mpf_str(lhs_est, 12),
            "estermann_s0_rhs": mpf_str(rhs_est, 12),
        }

    # Check the algebraic implication of Effective Hecke threshold:
    # If L(1, chi_1) < 1/(100 log(3 q_1)), then at s0 = 1 - 1/(20 log(3 q_1)),
    # F_1(s0) > 1/2 - (5/2)*L(1, chi_1)/(1 - s0) > 0, and since zeta(s0) < 0, L(s0, chi_1) < 0,
    # yielding beta_1 in (s0, 1) with L(1, chi_1)/(29 log^2(3 q_1)) <= 1 - beta_1 < 5 L(1, chi_1).
    hecke_ratio_ok = (mp.mpf(5) / 2) * (mp.mpf(20) / 100) == mp.mpf(1) / 2

    return {
        "all_ok": all_sym_ok and chars_ok and hecke_ratio_ok,
        "min_margin_15log3q_minus_M1": mpf_str(min_M1_margin, 12),
        "max_2_minus_slo_pow_M1": mpf_str(max_2ms_M1, 12),
        "hecke_threshold_algebra_ok": hecke_ratio_ok,
        "symbolic_samples": rows,
        "characters": char_est,
    }


def check_section4_global_tatuzawa() -> dict:
    # B_12(q_1, q_2) = 28000 * q_1 * q_2 on sphere 2 (3/2)
    # 10 * 14^3 = 27440; 28000 - 27440 = 560.
    # Need 2 * log(3 q_1) * log(3 q_2) * log(3 q_1 q_2) <= 560 * q_1 * q_2 for all q_1, q_2 >= 3.
    b12_slack_ok = True
    max_res_ratio_b12 = mp.mpf(0)
    for q1 in [3, 4, 7, 10, 100]:
        for q2 in [3, 4, 7, 10, 100]:
            res_term = 2 * mp.log(3 * q1) * mp.log(3 * q2) * mp.log(3 * q1 * q2)
            ratio = res_term / (q1 * q2)
            if ratio > max_res_ratio_b12:
                max_res_ratio_b12 = ratio
            if 27440 * q1 * q2 + res_term >= 28000 * q1 * q2:
                b12_slack_ok = False

    # Edge-case eps values + standard grid
    eps_values = [
        mp.mpf(1) / 13,
        mp.mpf(1) / 20,
        mp.mpf(1) / 100,
        mp.mpf(1) / 1000,
        mp.mpf(1) / 12 - mp.mpf("1e-12"),
    ]
    q_values = [3, 4, 10, 100, 10**4, 10**12, 10**50]

    # Step 1: (1/20) * (eps * log 3 * q^{-eps} + (eps * log q) * exp(-eps * log q)) <= 71/2400 < 1
    bound_71_2400 = mp.mpf(71) / 2400
    max_step1 = mp.mpf(0)
    step1_ok = True
    for eps in eps_values:
        for q in q_values:
            val = (mp.mpf(1) / 20) * (
                eps * mp.log(3) * (mp.mpf(q) ** (-eps))
                + (eps * mp.log(q)) * mp.exp(-eps * mp.log(q))
            )
            if val > max_step1:
                max_step1 = val
            if not (val <= bound_71_2400 and val < 1):
                step1_ok = False

    # Step 2: 383 * 2 * (1/400) * exp(-1) < 1
    step2_val = mp.mpf(383) * 2 * (mp.mpf(1) / 400) * mp.exp(-1)
    step2_ok = step2_val < 1

    # Step 4:
    #   theta < 7/9600, 224000^theta < 2,
    #   sup_{U > 0} (1149 / 4000000) * U * (U + 11/120) * exp(-99 U / 100) < 1/2
    #   Lean-friendly bound: U * exp(-9 U / 20) <= (20/9)*exp(-1) < 10/9
    #   => (1149 / 4000000) * (10/9) * (10/9 + 11/120) = 165839 / 432000000 < 0.00039 < 1/2.
    theta_cap = mp.mpf(7) / 9600
    pow_224000_theta = mp.mpf(224000) ** theta_cap
    ok_224000 = pow_224000_theta < 2

    # Check (7/2)*(1/4800) = 7/9600 and (3/2) * 2 = 3, 3 * 383 = 1149, 7/800 < 1/100
    assert Fraction(7, 2) * Fraction(1, 4800) == Fraction(7, 9600)
    assert Fraction(7, 800) < Fraction(1, 100)
    assert 3 * 383 == 1149

    # Check U * exp(-9U/20) <= (20/9)*exp(-1) < 10/9 over U in (0, 200]
    u_grid = [mp.mpf(k) / 100 for k in range(1, 20001)]
    max_u_exp920 = mp.mpf(0)
    max_step4_expr = mp.mpf(0)
    u_at_max = mp.mpf(0)
    coeff = mp.mpf(1149) / 4000000
    c_11_120 = mp.mpf(11) / 120

    for u in u_grid:
        v1 = u * mp.exp(-mp.mpf(9) * u / 20)
        if v1 > max_u_exp920:
            max_u_exp920 = v1
        v2 = coeff * u * (u + c_11_120) * mp.exp(-mp.mpf(99) * u / 100)
        if v2 > max_step4_expr:
            max_step4_expr = v2
            u_at_max = u

    # Analytical critical point of U*(U + 11/120)*exp(-99U/100):
    # 99/100 * U^2 - (2 - 99*11/12000) U - 11/120 = 0
    a_q = mp.mpf(99) / 100
    b_q = -(2 - mp.mpf(99) * mp.mpf(11) / 12000)
    c_q = -mp.mpf(11) / 120
    u_exact_peak = (-b_q + mp.sqrt(b_q ** 2 - 4 * a_q * c_q)) / (2 * a_q)
    exact_sup_step4 = coeff * u_exact_peak * (u_exact_peak + c_11_120) * mp.exp(-mp.mpf(99) * u_exact_peak / 100)

    lean_u_cap = (mp.mpf(20) / 9) * mp.exp(-1)
    lean_u_cap_lt_10_9 = lean_u_cap < mp.mpf(10) / 9
    lean_step4_frac = Fraction(1149, 4000000) * Fraction(10, 9) * (Fraction(10, 9) + Fraction(11, 120))
    assert lean_step4_frac == Fraction(165839, 432000000)
    lean_step4_mp = mp.mpf(lean_step4_frac.numerator) / lean_step4_frac.denominator

    ok_step4_bounds = (
        max_u_exp920 <= lean_u_cap + mp.mpf("1e-45")
        and lean_u_cap_lt_10_9
        and exact_sup_step4 < mp.mpf("0.00039")
        and lean_step4_mp < mp.mpf("0.00039")
        and lean_step4_mp < mp.mpf(1) / 2
    )

    # Also verify for each eps in {1/13, 1/20, 1/100, 1/1000} that q_0(eps) = 2 needs no conductor growth
    eps_edge_details = {}
    for eps_frac in [Fraction(1, 13), Fraction(1, 20), Fraction(1, 100), Fraction(1, 1000)]:
        eps = mp.mpf(eps_frac.numerator) / eps_frac.denominator
        s1_q3 = (mp.mpf(1) / 20) * (eps * mp.log(3) * (3 ** (-eps)) + eps * mp.log(3) * (3 ** (-eps)))
        s1_peak = (mp.mpf(1) / 20) * (eps * mp.log(3) + mp.exp(-1))
        eps_edge_details[str(eps_frac)] = {
            "step1_at_q3": mpf_str(s1_q3, 12),
            "step1_all_q_sup": mpf_str(s1_peak, 12),
            "step1_lt_71_2400": s1_peak <= bound_71_2400,
        }

    return {
        "all_ok": all([b12_slack_ok, step1_ok, step2_ok, ok_224000, ok_step4_bounds]),
        "c_Tat": "1/2000",
        "eps_domain": "(0, 1/12)",
        "q0_eps": 2,
        "B12_coeff": 28000,
        "max_residue_term_over_q1q2": mpf_str(max_res_ratio_b12, 12),
        "B12_slack_per_q1q2": 560,
        "step1_max_observed": mpf_str(max_step1, 12),
        "step1_rational_cap": "71/2400",
        "step1_rational_cap_decimal": mpf_str(bound_71_2400, 12),
        "step2_value": mpf_str(step2_val, 12),
        "step2_margin_below_1": mpf_str(1 - step2_val, 12),
        "step4_theta_cap": "7/9600",
        "step4_224000_pow_theta_cap": mpf_str(pow_224000_theta, 12),
        "step4_exact_sup_U": mpf_str(u_exact_peak, 12),
        "step4_exact_sup_value": mpf_str(exact_sup_step4, 12),
        "step4_grid_max_U_in_0_200": mpf_str(max_step4_expr, 12),
        "step4_lean_U_exp_cap_exact": mpf_str(lean_u_cap, 12),
        "step4_lean_U_exp_cap_rational": "10/9",
        "step4_lean_rational_bound_fraction": f"{lean_step4_frac.numerator}/{lean_step4_frac.denominator}",
        "step4_lean_rational_bound_decimal": mpf_str(lean_step4_mp, 12),
        "step4_under_0_00039": float(lean_step4_mp) < 0.00039,
        "eps_edge_cases": eps_edge_details,
    }


def check_section5_primeex_biquadratic() -> dict:
    # Compute a_12(p^k) and a_12^{PX}(p^k) = a_12(p^k) - a_12(p^{k-2}) for k = 0..10
    # across all 9 pairs (c1, c2) in {0, 1, -1}^2 (covering the 6 symmetry profiles).
    all_pairs = [
        (1, 1, "split_split"),
        (1, -1, "split_inert"),
        (-1, 1, "inert_split"),
        (-1, -1, "inert_inert"),
        (1, 0, "split_ram"),
        (0, 1, "ram_split"),
        (-1, 0, "inert_ram"),
        (0, -1, "ram_inert"),
        (0, 0, "ram_ram"),
    ]
    profiles = {}
    profiles_ok = True
    for c1, c2, label in all_pairs:
        a12 = [0] * 11
        a12[0] = 1
        for fac in [1, c1, c2, c1 * c2]:
            if fac != 0:
                for k in range(1, 11):
                    a12[k] += fac * a12[k - 1]
        apx = [a12[0], a12[1]] + [a12[k] - a12[k - 2] for k in range(2, 11)]
        for k in range(11):
            if not (0 <= apx[k] <= a12[k]):
                profiles_ok = False
        if (c1, c2) in [(-1, 0), (0, -1)]:
            if not all(apx[k] == 0 for k in range(1, 11)):
                profiles_ok = False
        profiles[f"{label}_({c1},{c2})"] = {
            "a12_0_to_10": a12,
            "a12_PX_0_to_10": apx,
            "nonneg_and_dominated": all(0 <= apx[k] <= a12[k] for k in range(11)),
        }

    # Residue ratio 1 / zeta(2) = 6 / pi^2
    res_ratio = 1 / mp.zeta(2)
    six_over_pi2 = 6 / (mp.pi ** 2)
    res_ratio_err = abs(res_ratio - six_over_pi2)
    res_ok = res_ratio_err < mp.mpf("1e-45")

    # Cauchy disk R = 11/8 around s = 2:
    R = Fraction(11, 8)
    re_z_min = 2 - R  # 5/8
    re_2z_min = 2 * re_z_min  # 5/4 > 1
    assert re_2z_min == Fraction(5, 4) and re_2z_min > 1

    # ||zeta(2z)^{-1}|| <= sum n^{-5/4} <= 1 + int_1^infty t^{-5/4} dt = 1 + 4 = 5
    inv_zeta_2z_bound = 1 + Fraction(1, re_2z_min - 1)  # 5
    assert inv_zeta_2z_bound == 5

    # ||zeta(z)|| <= 1/(11/8 - 1) + 1 + (2 + 11/8)/(5/8) = 8/3 + 1 + 27/5 = 136/15
    zeta_bound_11_8 = 1 / (R - 1) + 1 + (2 + R) / re_z_min
    assert zeta_bound_11_8 == Fraction(136, 15)

    # ||L(z, chi)|| <= (27/8) * (8/3 + 8/5) q^{3/8} = (72/5) q^{3/8}
    L_coeff_11_8 = (2 + R) * (1 / (1 - re_z_min) + 1 / re_z_min)
    assert L_coeff_11_8 == Fraction(72, 5)

    # Main factor product on sphere 2 (11/8): 5 * (136/15) * (72/5)^3 = 16920576 / 125 = 135364.608
    px_main_coeff = inv_zeta_2z_bound * zeta_bound_11_8 * (L_coeff_11_8 ** 3)
    assert px_main_coeff == Fraction(16920576, 125)

    # Pole residue term: (6/pi^2) * R12 / ||z - 1|| <= 1 * (8/3) * log(3 q_1) log(3 q_2) log(3 q_1 q_2)
    max_px_res_ratio = mp.mpf(0)
    for q1 in [3, 4, 7, 10, 100]:
        for q2 in [3, 4, 7, 10, 100]:
            val = (mp.mpf(8) / 3) * mp.log(3 * q1) * mp.log(3 * q2) * mp.log(3 * q1 * q2) / ((q1 * q2) ** (mp.mpf(3) / 4))
            if val > max_px_res_ratio:
                max_px_res_ratio = val
    true_px_env_coeff = mp.mpf(px_main_coeff.numerator) / px_main_coeff.denominator + max_px_res_ratio
    ok_B12_PX = true_px_env_coeff < 135600

    # Crossover check: 135600 (q_1 q_2)^{3/4} < 28000 q_1 q_2
    exact_crossover_135600 = (mp.mpf(135600) / 28000) ** 4  # (339/70)^4 = 550.0556535...
    holds_at_550_with_135600 = 135600 * (mp.mpf(550) ** (mp.mpf(3) / 4)) < 28000 * 550
    holds_at_551_with_135600 = 135600 * (mp.mpf(551) ** (mp.mpf(3) / 4)) < 28000 * 551
    # Notice tightening 135600 -> 135596 (still > 135373 true envelope!) makes q_1 q_2 >= 550 hold strictly:
    tightened_coeff_550 = 135596
    holds_at_550_with_tightened = (
        true_px_env_coeff < tightened_coeff_550
        and tightened_coeff_550 * (mp.mpf(550) ** (mp.mpf(3) / 4)) < 28000 * 550
    )

    # Geometric ratio on s in [7/8, 1): (2 - s)/(11/8) <= (9/8)/(11/8) = 9/11
    geom_ratio = (2 - Fraction(7, 8)) / R
    assert geom_ratio == Fraction(9, 11)

    # Numerical check on sphere 2 (11/8) for zeta(2z)^{-1}, zeta(z), and L(z, chi) for d=-3, -7, -163
    max_inv_zeta2z = mp.mpf(0)
    max_zeta_11_8 = mp.mpf(0)
    max_L_ratios_11_8 = {}
    for k in range(24):
        z = 2 + mp.mpf(11) / 8 * mp.exp(2j * mp.pi * k / 24)
        v_iz = abs(1 / mp.zeta(2 * z))
        v_z = abs(mp.zeta(z))
        if v_iz > max_inv_zeta2z:
            max_inv_zeta2z = v_iz
        if v_z > max_zeta_11_8:
            max_zeta_11_8 = v_z
    with mp.workdps(15):
        for d in [-3, -7, -163]:
            q = abs(d)
            chi = real_char_vec(d)
            mx = mp.mpf(0)
            for k in range(7):
                z = 2 + mp.mpf(11) / 8 * mp.exp(1j * mp.pi * k / 6)
                val = abs(mp.dirichlet(z, chi)) / ((mp.mpf(72) / 5) * (q ** (mp.mpf(3) / 8)))
                if val > mx:
                    mx = val
            max_L_ratios_11_8[str(d)] = mpf_str(mx, 12)
            if mx > 1:
                profiles_ok = False

    disk_num_ok = (
        max_inv_zeta2z <= 5
        and max_zeta_11_8 <= mp.mpf(136) / 15
        and ok_B12_PX
        and holds_at_551_with_135600
        and holds_at_550_with_tightened
    )

    return {
        "all_ok": profiles_ok and res_ok and disk_num_ok,
        "profiles_0_to_10": profiles,
        "residue_ratio_1_over_zeta2": mpf_str(res_ratio, 20),
        "residue_ratio_abs_err_from_6_pi2": mpf_str(res_ratio_err, 6),
        "disk_R": "11/8",
        "min_Re_z": "5/8",
        "min_Re_2z": "5/4",
        "max_norm_inv_zeta_2z_sphere": mpf_str(max_inv_zeta2z, 12),
        "bound_inv_zeta_2z": 5,
        "max_norm_zeta_sphere_11_8": mpf_str(max_zeta_11_8, 12),
        "bound_zeta_11_8": "136/15",
        "max_L_ratios_over_72_5_q_3_8": max_L_ratios_11_8,
        "px_main_coeff_exact": f"{px_main_coeff.numerator}/{px_main_coeff.denominator}",
        "px_main_coeff_decimal": mpf_str(mp.mpf(px_main_coeff.numerator) / px_main_coeff.denominator, 12),
        "max_px_res_term_over_q1q2_3_4": mpf_str(max_px_res_ratio, 12),
        "true_px_envelope_coeff": mpf_str(true_px_env_coeff, 12),
        "B12_PX_coeff_nominal": 135600,
        "exact_crossover_for_135600": mpf_str(exact_crossover_135600, 15),
        "135600_lt_28000_at_q1q2_550": holds_at_550_with_135600,
        "135600_lt_28000_at_q1q2_551": holds_at_551_with_135600,
        "tightened_B12_PX_coeff_for_550": tightened_coeff_550,
        "tightened_135596_lt_28000_at_q1q2_550": holds_at_550_with_tightened,
        "geom_ratio_on_7_8_to_1": "9/11",
    }


def check_section6_pairs_and_q1obs() -> dict:
    # Real primitive pairs: (-3,-4), (-3,-7), (-4,-8), (-7,-163)
    pairs = [(-3, -4), (-3, -7), (-4, -8), (-7, -163)]
    pair_results = {}
    pairs_ok = True
    eps_ref = mp.mpf(1) / 13

    for d1, d2 in pairs:
        q1, q2 = abs(d1), abs(d2)
        chi1 = real_char_vec(d1)
        chi2 = real_char_vec(d2)
        q12 = math.lcm(q1, q2)
        chi12 = [chi1[n % q1] * chi2[n % q2] for n in range(q12)]
        assert sum(chi12) == 0, f"Product sum non-zero for {(d1, d2)}"

        L1_1 = dirichlet_L1(chi1)
        L1_2 = dirichlet_L1(chi2)
        L1_12 = dirichlet_L1(chi12)
        R12 = L1_1 * L1_2 * L1_12
        R12_PX = R12 / mp.zeta(2)

        # Evaluate F_12 and F_12^{PX} envelope on sphere 2 (3/2) and sphere 2 (11/8)
        max_G12_3_2 = mp.mpf(0)
        max_G12_PX_11_8 = mp.mpf(0)
        with mp.workdps(15):
            for k in range(5):
                z = 2 + mp.mpf(3) / 2 * mp.exp(1j * mp.pi * k / 4)
                F12z = mp.zeta(z) * mp.dirichlet(z, chi1) * mp.dirichlet(z, chi2) * mp.dirichlet(z, chi12)
                G12z = F12z - R12 / (z - 1)
                if abs(G12z) > max_G12_3_2:
                    max_G12_3_2 = abs(G12z)

            for k in range(5):
                z = 2 + mp.mpf(11) / 8 * mp.exp(1j * mp.pi * k / 4)
                F12px = (
                    (1 / mp.zeta(2 * z))
                    * mp.zeta(z)
                    * mp.dirichlet(z, chi1)
                    * mp.dirichlet(z, chi2)
                    * mp.dirichlet(z, chi12)
                )
                G12px = F12px - R12_PX / (z - 1)
                if abs(G12px) > max_G12_PX_11_8:
                    max_G12_PX_11_8 = abs(G12px)

        B12 = 28000 * q1 * q2
        B12_PX = 135600 * ((q1 * q2) ** (mp.mpf(3) / 4))
        tat_floor_1 = (eps_ref / 2000) * (mp.mpf(q1) ** (-eps_ref))
        tat_floor_2 = (eps_ref / 2000) * (mp.mpf(q2) ** (-eps_ref))

        ok_pair = (
            max_G12_3_2 < B12
            and max_G12_PX_11_8 < B12_PX
            and L1_1 > tat_floor_1
            and L1_2 > tat_floor_2
        )
        if not ok_pair:
            pairs_ok = False

        pair_results[f"({d1},{d2})"] = {
            "ok": ok_pair,
            "q1": q1,
            "q2": q2,
            "q12_lcm": q12,
            "L1_chi1": mpf_str(L1_1, 15),
            "L1_chi2": mpf_str(L1_2, 15),
            "L1_chi12": mpf_str(L1_12, 15),
            "R12": mpf_str(R12, 15),
            "R12_PX": mpf_str(R12_PX, 15),
            "max_G12_sphere_3_2": mpf_str(max_G12_3_2, 12),
            "B12_bound": B12,
            "max_G12_PX_sphere_11_8": mpf_str(max_G12_PX_11_8, 12),
            "B12_PX_bound": mpf_str(B12_PX, 12),
            "above_tatuzawa_floor_eps_1_13": (L1_1 > tat_floor_1) and (L1_2 > tat_floor_2),
        }

    # Q1-OBS singleton model: F_beta(s) = (s - beta)/(s - 1) = 1 + (1 - beta)/(s - 1)
    # Entire part G_beta(s) = F_beta(s) - (1 - beta)/(s - 1) === 1 identically!
    # For ANY beta in (0, 1), F_beta(beta) = 0, F_beta(2) = 2 - beta > 1, residue R = 1 - beta,
    # Taylor coefficients at s = 2: a_0 = 2 - beta, a_m = 1 - beta > 0 (m >= 1),
    # and R / (1 - beta) === 1 (exact saturation of singleton Estermann lower bound, no contradiction!).
    q1_obs_cases = []
    q1_obs_ok = True
    for exp_k in [3, 6, 12, 24]:
        beta = 1 - mp.mpf(10) ** (-exp_k)
        F_at_beta = (beta - beta) / (beta - 1)
        F_at_2 = (2 - beta) / (2 - 1)
        R_beta = 1 - beta
        sat_ratio = R_beta / (1 - beta)
        # Check Taylor truncation identity at s = beta and s_test = 1 - 10^{-(exp_k+1)}
        G_sphere_max = max(
            abs(((2 + mp.mpf(3) / 2 * mp.exp(2j * mp.pi * k / 16)) - beta)
                / ((2 + mp.mpf(3) / 2 * mp.exp(2j * mp.pi * k / 16)) - 1)
                - R_beta / ((2 + mp.mpf(3) / 2 * mp.exp(2j * mp.pi * k / 16)) - 1))
            for k in range(16)
        )
        ok_case = (
            F_at_beta == 0
            and F_at_2 > 1
            and sat_ratio == 1
            and abs(G_sphere_max - 1) < mp.mpf("1e-45")
        )
        if not ok_case:
            q1_obs_ok = False
        q1_obs_cases.append({
            "1_minus_beta": f"1e-{exp_k}",
            "F_beta_at_2": mpf_str(F_at_2, 15),
            "R_beta": mpf_str(R_beta, 10),
            "R_over_1_minus_beta": mpf_str(sat_ratio, 10),
            "max_entire_part_G_on_sphere": mpf_str(G_sphere_max, 15),
            "ok": ok_case,
        })

    return {
        "all_ok": pairs_ok and q1_obs_ok,
        "pairs": pair_results,
        "Q1_OBS_singleton_model": {
            "formula": "F_beta(s) = (s - beta)/(s - 1) = 1 + (1 - beta)/(s - 1)",
            "ok": q1_obs_ok,
            "cases": q1_obs_cases,
        },
    }


def main() -> None:
    s1 = check_section1_elementary_bounds()
    s2 = check_section2_split_abel()
    s3 = check_section3_estermann_hecke()
    s4 = check_section4_global_tatuzawa()
    s5 = check_section5_primeex_biquadratic()
    s6 = check_section6_pairs_and_q1obs()

    all_checks_ok = all([
        s1["all_ok"],
        s2["all_ok"],
        s3["all_ok"],
        s4["all_ok"],
        s5["all_ok"],
        s6["all_ok"],
    ])

    report = {
        "probe": "GRH57a_Estermann_Tatuzawa_Siegel_PrimeEX",
        "mp_dps": mp.mp.dps,
        "section1_elementary_bounds": s1,
        "section2_split_abel": s2,
        "section3_estermann_hecke": s3,
        "section4_global_tatuzawa": s4,
        "section5_primeex_biquadratic": s5,
        "section6_pairs_and_q1_obs": s6,
        "all_checks_ok": all_checks_ok,
    }

    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")

    print(f"Wrote {OUT_JSON}")
    print(f"all_checks_ok = {all_checks_ok}")
    print(f"S1 margins: log3-1={s1['margin_log3_gt_1']}, 11/10-log3={s1['margin_log3_lt_11_10']}, "
          f"9/2-exp(3/2)={s1['exp_3_2_lt_9_2_margin']}, log(4/3)-2/7={s1['2_7_lt_log_4_3_margin']}, "
          f"5/2-exp(3/4)={s1['exp_3_4_lt_5_2_margin']}, 1/2-exp(-1)={s1['exp_minus_1_lt_1_2_margin']}")
    print(f"S2 zeta sphere(2,3/2) max={s2['max_zeta_sphere_2_3_2']} (<=10, margin={s2['zeta_bound_10_margin']}); "
          f"max d=-163 |L'(s)|={s2['characters']['-163']['max_L_prime_seg']} vs {s2['characters']['-163']['bound_29_log3q_sq']}")
    print(f"S3 min(15*log(3q)-M1)={s3['min_margin_15log3q_minus_M1']}, max((2-s_lo)^M1)={s3['max_2_minus_slo_pow_M1']} (<2.5)")
    print(f"S4 Tatuzawa: step1_max={s4['step1_max_observed']} <= {s4['step1_rational_cap_decimal']}, "
          f"step2={s4['step2_value']} (<1), 224000^(7/9600)={s4['step4_224000_pow_theta_cap']} (<2), "
          f"step4_exact_sup={s4['step4_exact_sup_value']}, step4_lean={s4['step4_lean_rational_bound_decimal']} "
          f"({s4['step4_lean_rational_bound_fraction']} < 0.00039 < 0.5)")
    print(f"S5 PrimeEX: 1/zeta(2)={s5['residue_ratio_1_over_zeta2']}, true_PX_coeff={s5['true_px_envelope_coeff']}, "
          f"crossover_135600={s5['exact_crossover_for_135600']} (q1*q2>=551 for 135600; "
          f"tighten 135600->135596 for q1*q2>=550)")
    print(f"S6 pairs OK={s6['all_ok']}, (-7,-163) max|G12|={s6['pairs']['(-7,-163)']['max_G12_sphere_3_2']} < {s6['pairs']['(-7,-163)']['B12_bound']}, "
          f"max|G12_PX|={s6['pairs']['(-7,-163)']['max_G12_PX_sphere_11_8']} < {s6['pairs']['(-7,-163)']['B12_PX_bound']}")

    if not all_checks_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
