#!/usr/bin/env python3
"""
Lane R4 (GRH31) Phase 1 Calibration & Falsification Probe:
Universal Page-Landau Two-Conductor Siegel-Zero Uniqueness & #085 Hemisphere Transfer.

Verifies & calibrates:
  1. Exact 4-term auxiliary product F(s) = zeta(s) * L(s, chi1) * L(s, chi2) * L(s, psi)
     for distinct real primitive characters (N1, chi1), (N2, chi2) with psi = mul chi1 chi2
     at level lcm(N1, N2) <= N1 * N2 (and comparison with primitive_mul):
       - Termwise positivity 1 + chi1(n) + chi2(n) + psi(n) >= 0 across all n,
       - Analytic positivity Re(-F'/F(sigma)) >= 0 for sigma > 1,
       - Failure of positivity (double pole 2/(sigma-1)) when primitivity/distinctness fails.
  2. Exact constructive Borel-Caratheodory zero-peel calibration from AbelSummationGrowthEngine
     + LandauBorelCaratheodoryEngine to extract explicit c_Page such that:
       min(1 - beta1, 1 - beta2) >= c_Page / log(N1 * N2),
     yielding at most ONE real primitive Siegel exception beta >= 1 - c_Page / log(Q^2)
     across all conductors 2 <= N <= Q.
  3. #085 Southern-Hemisphere South-Pole disk radius r_Page(Q) for ALL except at most ONE
     real primitive conductor <= Q, plus verified 6-term real-x-arbitrary repulsion (handling
     chi2^2 = 1 and chi1 * chi2^2 = 1 poles honestly!) & guardrails (RH-GUARD-22a..22d).
"""

import cmath
import json
import math
from fractions import Fraction
from pathlib import Path


# =============================================================================
# 1. Exact Characters & Euler-Maclaurin L / L'/L Evaluation
# =============================================================================

def kronecker_symbol(d: int, n: int) -> int:
    """Exact Kronecker symbol (d | n) for fundamental discriminant d and n >= 0."""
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


def make_fund_char(d: int):
    N = abs(d)
    def fn(n: int) -> int:
        return kronecker_symbol(d, n % N) if N > 1 else 1
    return N, fn


def chi5_order4(n: int) -> complex:
    r = n % 5
    if r == 1:
        return 1.0 + 0.0j
    if r == 2:
        return 1.0j
    if r == 3:
        return -1.0j
    if r == 4:
        return -1.0 + 0.0j
    return 0.0j


def make_mul_char(N1: int, fn1, N2: int, fn2):
    L = math.lcm(N1, N2)
    def fn(n: int) -> int:
        if math.gcd(n, L) != 1:
            return 0
        return fn1(n) * fn2(n)
    return L, fn


def conductor_of_real_char(M: int, fn) -> int:
    divs = [d for d in range(1, M + 1) if M % d == 0]
    for d in divs:
        ok = True
        for a in range(1, M):
            if math.gcd(a, M) != 1:
                continue
            if a % d == 1 % d and fn(a) != 1:
                ok = False
                break
        if ok:
            return d
    return M


def primitive_of_real_char(M: int, fn):
    d = conductor_of_real_char(M, fn)
    def pfn(n: int) -> int:
        if math.gcd(n, d) != 1:
            return 0
        if d == 1:
            return 1
        x = n % d
        while math.gcd(x, M) != 1:
            x += d
        return fn(x)
    return d, pfn


BERNOULLI_EVEN = [
    (2, 1.0 / 6.0),
    (4, -1.0 / 30.0),
    (6, 1.0 / 42.0),
    (8, -1.0 / 30.0),
    (10, 5.0 / 66.0),
    (12, -691.0 / 2730.0),
]
FACTORIALS = [math.factorial(k) for k in range(15)]


def hurwitz_and_deriv(s: complex, alpha: float, M: int) -> tuple[complex, complex]:
    acc = 0.0 + 0.0j
    dacc = 0.0 + 0.0j
    for k in range(M):
        x = k + alpha
        lx = math.log(x)
        term = cmath.exp(-s * lx)
        acc += term
        dacc -= lx * term

    xM = M + alpha
    lxM = math.log(xM)
    xM_neg_s = cmath.exp(-s * lxM)
    xM_one_minus_s = xM * xM_neg_s
    sm1 = s - 1.0

    acc += xM_one_minus_s / sm1 + 0.5 * xM_neg_s
    dacc += xM_one_minus_s * (-lxM / sm1 - 1.0 / (sm1 * sm1)) - 0.5 * lxM * xM_neg_s

    P = s
    S_recip = 1.0 / s
    xM_pow = xM_neg_s / xM
    inv_xM2 = 1.0 / (xM * xM)

    for order, bval in BERNOULLI_EVEN:
        coeff = bval / FACTORIALS[order]
        acc += coeff * P * xM_pow
        dacc += coeff * P * xM_pow * (S_recip - lxM)
        if order < 12:
            j1, j2 = order - 1, order
            P *= (s + j1) * (s + j2)
            S_recip += 1.0 / (s + j1) + 1.0 / (s + j2)
            xM_pow *= inv_xM2

    return acc, dacc


def zeta_and_neg_logderiv(s: complex, M: int = 300) -> tuple[complex, complex]:
    z, dz = hurwitz_and_deriv(s, 1.0, M)
    return z, -dz / z


def dirichlet_L_and_neg_logderiv(s: complex, q: int, chi_fn, M: int = 120) -> tuple[complex, complex]:
    if q == 1:
        return zeta_and_neg_logderiv(s, M=max(M, 300))
    lq = math.log(q)
    q_neg_s = cmath.exp(-s * lq)
    sum_h = 0.0 + 0.0j
    sum_dh = 0.0 + 0.0j
    for a in range(1, q + 1):
        c = chi_fn(a)
        if c == 0:
            continue
        ha, dha = hurwitz_and_deriv(s, a / q, M)
        sum_h += c * ha
        sum_dh += c * dha
    Lval = q_neg_s * sum_h
    dLval = q_neg_s * (sum_dh - lq * sum_h)
    return Lval, -dLval / Lval


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(range(i * i, limit + 1, i)))
    return [p for p in range(2, limit + 1) if is_p[p]]


# =============================================================================
# 2. Part 1: 4-Term Auxiliary Product F(s) Positivity & Counterexample Checks
# =============================================================================

def run_part1_auxiliary_product():
    primes = sieve_primes(10000)
    prime_powers = []
    for p in primes:
        pk = p
        while pk <= 10000:
            prime_powers.append(pk)
            pk *= p

    pairs = [
        (-3, -4),
        (-3, 12),     # imprimitive mul: lcm=12, cond=4 (3 | lcm drops!)
        (-4, -8),     # shared prime 2: lcm=8, cond=8
        (5, -7),      # coprime: lcm=35, cond=35
        (-8, 12),     # shared prime 2: lcm=24, cond=24
        (-8, 8),      # same conductor 8, distinct chars: lcm=8, cond=4 (chi_-4)
        (-4, -163),   # imbalanced small vs Heegner #9
        (53, -163),   # both inert champions
    ]
    sigmas = [1.0001, 1.001, 1.01, 1.05, 1.1, 1.25, 1.5]
    pair_results = []

    for d1, d2 in pairs:
        N1, fn1 = make_fund_char(d1)
        N2, fn2 = make_fund_char(d2)
        M_lcm, fn_lcm = make_mul_char(N1, fn1, N2, fn2)
        M_prim, fn_prim = primitive_of_real_char(M_lcm, fn_lcm)
        assert M_prim > 1, f"Unexpected trivial product for ({d1}, {d2})"

        min_coeff_lcm = 999
        min_coeff_prim = 999
        coeff_values_lcm = set()
        for n in prime_powers:
            c_lcm = 1 + fn1(n) + fn2(n) + fn_lcm(n)
            c_prim = 1 + fn1(n) + fn2(n) + fn_prim(n)
            coeff_values_lcm.add(c_lcm)
            if c_lcm < min_coeff_lcm:
                min_coeff_lcm = c_lcm
            if c_prim < min_coeff_prim:
                min_coeff_prim = c_prim
        assert min_coeff_lcm >= 0 and min_coeff_prim >= 0

        sigma_records = []
        min_re_lcm = float("inf")
        min_re_prim = float("inf")
        for sig in sigmas:
            s = complex(sig, 0.0)
            _, ld_z = zeta_and_neg_logderiv(s, M=350)
            _, ld_1 = dirichlet_L_and_neg_logderiv(s, N1, fn1, M=max(120, 400 // N1 + 40))
            _, ld_2 = dirichlet_L_and_neg_logderiv(s, N2, fn2, M=max(80, 400 // N2 + 40))
            _, ld_lcm = dirichlet_L_and_neg_logderiv(s, M_lcm, fn_lcm, M=max(40, 400 // M_lcm + 30))
            if M_prim == M_lcm:
                ld_prim = ld_lcm
            else:
                _, ld_prim = dirichlet_L_and_neg_logderiv(s, M_prim, fn_prim, M=max(80, 400 // M_prim + 30))

            tot_lcm = ld_z + ld_1 + ld_2 + ld_lcm
            tot_prim = ld_z + ld_1 + ld_2 + ld_prim
            assert tot_lcm.real >= -1e-12 and tot_prim.real >= -1e-12
            if tot_lcm.real < min_re_lcm:
                min_re_lcm = tot_lcm.real
            if tot_prim.real < min_re_prim:
                min_re_prim = tot_prim.real
            if sig in (1.0001, 1.01, 1.1, 1.5):
                sigma_records.append({
                    "sigma": sig,
                    "re_neg_logDeriv_F_lcm": round(tot_lcm.real, 8),
                    "re_neg_logDeriv_F_prim": round(tot_prim.real, 8),
                    "im_abs_lcm": abs(tot_lcm.imag),
                    "euler_drop_diff": round(tot_prim.real - tot_lcm.real, 8),
                })

        pair_results.append({
            "d1": d1,
            "d2": d2,
            "N1": N1,
            "N2": N2,
            "M_lcm": M_lcm,
            "M_prim": M_prim,
            "N1_mul_N2": N1 * N2,
            "lcm_is_imprimitive": M_prim < M_lcm,
            "min_prime_power_coeff_lcm": min_coeff_lcm,
            "min_prime_power_coeff_prim": min_coeff_prim,
            "observed_coeffs_lcm": sorted(coeff_values_lcm),
            "min_Re_F_lcm": round(min_re_lcm, 8),
            "min_Re_F_prim": round(min_re_prim, 8),
            "samples": sigma_records,
        })

    # Non-primitive / non-distinct failure check: chi1 = chi_{-3} (mod 3), chi2 = lift(chi_{-3}) (mod 6)
    _, fn1 = make_fund_char(-3)
    def fn2_imprim(n: int) -> int:
        return 0 if math.gcd(n, 6) != 1 else fn1(n)
    pole_leak_samples = []
    for sig in [1.01, 1.001, 1.0001]:
        s = complex(sig, 0.0)
        _, ld_z = zeta_and_neg_logderiv(s, M=350)
        _, ld_1 = dirichlet_L_and_neg_logderiv(s, 3, fn1, M=160)
        _, ld_2 = dirichlet_L_and_neg_logderiv(s, 6, fn2_imprim, M=120)
        _, ld_bad = dirichlet_L_and_neg_logderiv(s, 6, lambda n: 1 if math.gcd(n, 6) == 1 else 0, M=120)
        tot_bad = ld_z + ld_1 + ld_2 + ld_bad
        pole_leak_samples.append({
            "sigma": sig,
            "delta": round(sig - 1.0, 6),
            "delta_times_F_bad": round((sig - 1.0) * tot_bad.real, 8),
            "expected_pole_residue": 2.0,
        })

    # 6-term real (chi1 = chi_{+5}) x complex (chi2 = chi5Order4) check, where chi1 * chi2^2 = 1_5!
    N_c1, fn_c1 = make_fund_char(5)
    six_term_samples = []
    for sig in [1.001, 1.05]:
        for t in [0.001, 1.0, 6.183578]:
            _, ld_z = zeta_and_neg_logderiv(complex(sig, 0.0), M=300)
            _, ld_c1 = dirichlet_L_and_neg_logderiv(complex(sig, 0.0), 5, fn_c1, M=120)
            _, ld_c2_t = dirichlet_L_and_neg_logderiv(complex(sig, t), 5, chi5_order4, M=120)
            _, ld_c1c2_t = dirichlet_L_and_neg_logderiv(complex(sig, t), 5, lambda n: fn_c1(n) * chi5_order4(n), M=120)
            _, ld_c2sq_2t = dirichlet_L_and_neg_logderiv(complex(sig, 2.0 * t), 5, lambda n: chi5_order4(n) ** 2, M=120)
            _, ld_prod_2t = dirichlet_L_and_neg_logderiv(complex(sig, 2.0 * t), 5, lambda n: fn_c1(n) * (chi5_order4(n) ** 2), M=120)
            s6 = (3.0 * (ld_z.real + ld_c1.real)
                  + 4.0 * (ld_c2_t.real + ld_c1c2_t.real)
                  + (ld_c2sq_2t.real + ld_prod_2t.real))
            assert s6 >= -1e-12
            six_term_samples.append({
                "sigma": sig,
                "t": t,
                "S6_chi5_plus5_x_order4": round(s6, 6),
                "note_chi1_mul_chi2sq_is_1_5": True,
            })

    return {
        "distinct_real_primitive_pairs": pair_results,
        "non_distinct_imprimitive_pole_leak": pole_leak_samples,
        "six_term_chi5_order4_samples": six_term_samples,
    }


# =============================================================================
# 3. Part 2: Exact Rational Borel-Caratheodory Page Constant c_Page Calibration
# =============================================================================

def verify_exact_rational_page_bound(R_frac: Fraction, A: int, u0: int, L_min_frac: Fraction, c_inv: int) -> dict:
    """
    Exact Fraction-arithmetic check matching every Lean step:
      delta_max = 1 / (A * L_min)
      C_M = (1 + delta_max + R) / (1 - R)
      K = 2 * C_M * (1 + delta_max)
      m_ka = smallest m with K * A <= 2^m
      log(KA) <= m_ka * (7/10),  log(u0) <= m_u0 * (7/10)
      C_RHS = A + 8/R + (12/R)*(1/u0) + (4 + (12/R)*(0.7*m_ka + 0.7*m_u0 - 1)) / L_min
      LHS_coeff = 2 / (1/A + 1/c_inv)
      Requires LHS_coeff > C_RHS (strictly!), delta_max <= 1/30, and (1/A + 1/c_inv) / L_min <= R/2.
    """
    delta_max = Fraction(1, A) / L_min_frac
    assert delta_max <= Fraction(1, 30)
    C_M = (1 + delta_max + R_frac) / (1 - R_frac)
    K = 2 * C_M * (1 + delta_max)
    KA = K * A
    m_ka = 0
    while Fraction(2 ** m_ka) < KA:
        m_ka += 1
    m_u0 = int(round(math.log2(u0)))
    assert 2 ** m_u0 == u0
    c_const = 4 + (Fraction(12) / R_frac) * (Fraction(7, 10) * (m_ka + m_u0) - 1)
    C_RHS = Fraction(A) + Fraction(8) / R_frac + Fraction(12) / (R_frac * u0) + c_const / L_min_frac
    c_frac = Fraction(1, c_inv)
    LHS_coeff = Fraction(2) / (Fraction(1, A) + c_frac)
    half_ball_ok = (Fraction(1, A) + c_frac) / L_min_frac <= R_frac / 2
    strict_ok = (LHS_coeff > C_RHS) and half_ball_ok
    return {
        "R": str(R_frac),
        "A": A,
        "u0": u0,
        "L_min": str(L_min_frac),
        "c_Page_inv": c_inv,
        "m_ka": m_ka,
        "KA_float": round(float(KA), 4),
        "two_pow_m_ka": 2 ** m_ka,
        "C_RHS_exact_frac": str(C_RHS),
        "C_RHS_float": round(float(C_RHS), 6),
        "LHS_coeff_exact_frac": str(LHS_coeff),
        "LHS_coeff_float": round(float(LHS_coeff), 6),
        "strict_margin_LHS_minus_RHS": round(float(LHS_coeff - C_RHS), 6),
        "strict_verified": strict_ok,
    }


def calibrate_page_constants():
    configs = [
        {"label": "N1_N2_ge_4_exact_log4", "Nprod_min": 4, "L_min_frac": Fraction(4, 3)},
        {"label": "N1_N2_ge_12_prim_floor", "Nprod_min": 12, "L_min_frac": Fraction(12, 5)},
    ]

    R_candidates = [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]
    u0_candidates = [4, 8]

    results = {}
    for cfg in configs:
        L_min_frac = cfg["L_min_frac"]
        L_min = float(L_min_frac)
        best_exact = None
        best_dyadic = None
        by_R = []

        for R_num, R_den in R_candidates:
            R_frac = Fraction(R_num, R_den)
            R = R_num / R_den
            best_for_R = None
            for u0 in u0_candidates:
                m_u0 = int(round(math.log2(u0)))
                log_u0_ub = 0.7 * m_u0
                for A in range(30, 601, 2):
                    delta_max = 1.0 / (A * L_min)
                    if delta_max > 1.0 / 30.0:
                        continue
                    C_M = (1.0 + delta_max + R) / (1.0 - R)
                    K = 2.0 * C_M * (1.0 + delta_max)
                    KA = K * A

                    c_const_exact = 4.0 + (12.0 / R) * (math.log(KA) + math.log(u0) - 1.0)
                    C_RHS_exact = A + (8.0 / R) + (12.0 / (R * u0)) + c_const_exact / L_min
                    if 2.0 * A > C_RHS_exact:
                        c_exact = 2.0 / C_RHS_exact - 1.0 / A
                        if (1.0 / A + c_exact) / L_min <= R / 2.0:
                            if best_for_R is None or c_exact > best_for_R["c_exact"]:
                                best_for_R = {
                                    "R": f"{R_num}/{R_den}",
                                    "u0": u0,
                                    "A": A,
                                    "delta_max": round(delta_max, 6),
                                    "K": round(K, 4),
                                    "C_RHS_exact": round(C_RHS_exact, 4),
                                    "c_exact": c_exact,
                                    "c_exact_inv_strict": int(math.floor(1.0 / c_exact)) + 1,
                                }
                            if best_exact is None or c_exact > best_exact["c_exact"]:
                                best_exact = dict(best_for_R)

                    m_ka = math.ceil(math.log2(KA))
                    log_ka_ub = 0.7 * m_ka
                    c_const_dy = 4.0 + (12.0 / R) * (log_ka_ub + log_u0_ub - 1.0)
                    C_RHS_dy = A + (8.0 / R) + (12.0 / (R * u0)) + c_const_dy / L_min
                    if 2.0 * A > C_RHS_dy:
                        c_dy = 2.0 / C_RHS_dy - 1.0 / A
                        # Find smallest integer c_inv with strict inequality 1/c_inv < c_dy
                        c_inv_strict = int(math.floor(1.0 / c_dy)) + 1
                        if (Fraction(1, A) + Fraction(1, c_inv_strict)) / L_min_frac <= R_frac / 2:
                            chk = verify_exact_rational_page_bound(R_frac, A, u0, L_min_frac, c_inv_strict)
                            if chk["strict_verified"]:
                                if best_dyadic is None or c_inv_strict < best_dyadic["c_dyadic_inv_strict"]:
                                    best_dyadic = {
                                        "R": f"{R_num}/{R_den}",
                                        "u0": u0,
                                        "A": A,
                                        "m_ka": m_ka,
                                        "delta_max": round(delta_max, 6),
                                        "K": round(K, 4),
                                        "C_RHS_dyadic": round(C_RHS_dy, 4),
                                        "c_dyadic": c_dy,
                                        "c_dyadic_inv_strict": c_inv_strict,
                                        "exact_fraction_receipt": chk,
                                    }
            if best_for_R is not None:
                by_R.append(best_for_R)

        L_3 = 1.1
        C_naive = 1250.0 + (4.0 + 3.0 * (208.0 / 5.0) * L_3) / L_min + 2.0 * (208.0 / 5.0)
        c_naive = 2.0 / C_naive - 1.0 / 1250.0
        results[cfg["label"]] = {
            "Nprod_min": cfg["Nprod_min"],
            "L_min_used": L_min,
            "best_exact_log": best_exact,
            "best_dyadic_lean_log": best_dyadic,
            "sweep_by_R": by_R,
            "naive_fixed_A1250_c_inv_if_valid": int(math.floor(1.0 / c_naive)) + 1,
        }

    # Exact Fraction checks for clean round Lean constants (e.g. 660 for N1*N2>=4, 385 for N1*N2>=12):
    clean_receipt_ge4_660 = verify_exact_rational_page_bound(Fraction(8, 9), 238, 4, Fraction(4, 3), 660)
    clean_receipt_ge12_385 = verify_exact_rational_page_bound(Fraction(7, 8), 134, 4, Fraction(12, 5), 385)
    assert clean_receipt_ge4_660["strict_verified"] and clean_receipt_ge12_385["strict_verified"]

    # Asymmetric beta1 -> 1^- limit (R = 5/6, L_min = 4/3):
    R = 5.0 / 6.0
    u0 = 8
    L_min = 4.0 / 3.0
    best_asym = None
    for A in range(30, 400):
        delta_max = 1.0 / (A * L_min)
        if delta_max > 1.0 / 30.0:
            continue
        C_M = (1.0 + delta_max + R) / (1.0 - R)
        K = 2.0 * C_M * (1.0 + delta_max)
        m_ka = math.ceil(math.log2(K * A))
        c_const_dy = 4.0 + (12.0 / R) * (0.7 * m_ka + 2.1 - 1.0)
        C_RHS_dy = A + (8.0 / R) + (12.0 / (R * u0)) + c_const_dy / L_min
        rem_coeff = C_RHS_dy - A
        c_beta2 = 1.0 / rem_coeff - 1.0 / A
        if c_beta2 > 0 and (best_asym is None or c_beta2 > best_asym["c_beta2"]):
            best_asym = {
                "R": "5/6",
                "A": A,
                "rem_coeff": round(rem_coeff, 4),
                "c_beta2": c_beta2,
                "c_beta2_inv": int(math.floor(1.0 / c_beta2)) + 1,
            }

    # 6-term real (chi1) x arbitrary (chi2) off-real repulsion (for |t| >= 1/2, avoiding any t=0 pole at 2t):
    # Wait: if |t| >= 1/2 and |2t| >= 1, even if chi1*chi2^2 = 1_{lcm} or chi2^2 = 1_{N2},
    # at s0' = sigma + 2it we have |2t| >= 1, so |z - 1| >= 1 - R6 inside closedBall(s0', R6)!
    # Let's compute the rigorous bound for |t| >= 1/2 across ALL chi2 (including chi2^2 = 1 and chi1*chi2^2 = 1)!
    best_dh6_ge_half = None
    for R_num, R_den in [(3, 4), (4, 5), (5, 6)]:
        R6 = R_num / R_den
        L6_min = 2.63  # log(2 * 2 * (0.5 + 3)) = log(14) > 2.63
        for A in range(200, 4000, 10):
            delta_max = 1.0 / (A * L6_min)
            if delta_max > 1.0 / 30.0:
                continue
            C_M = (1.0 + delta_max + R6) / (1.0 - R6)
            # For L(z, psi) on closedBall(sigma + iy, R6), |y| <= 2|t|: |z| <= 2*(|t|+3), so M <= 2*C_M * N * (|t|+3)
            # For zeta(z) when trivial char appears at 2t (|2t| >= 1): |zeta(z)| <= 1/(1-R6) + 1 + 2*(|t|+3)/(1-R6),
            # plus + log(lcm(N1,N2)) from trivChar_neg_logDeriv_sub_zeta_norm_le!
            # Using M_zeta <= (2/(1-R6) + 2)*(|t|+3) and 13 total BC/zeta terms (conservative K6):
            K6 = 4.0 * C_M * (1.0 + delta_max)
            m_k6 = math.ceil(math.log2(K6 * A))
            rhs_6 = (3.0 * A
                     + (4.0 / R6) * (8.0 + 13.0 / 8.0)
                     + 2.0  # up to 2 * log(N1*N2) from trivChar_neg_logDeriv_sub_zeta_norm_le at 2t
                     + (12.0 + (4.0 / R6) * 13.0 * (0.7 * m_k6 + 1.1)) / L6_min)
            if 7.0 * A > rhs_6:
                c6 = 7.0 / rhs_6 - 1.0 / A
                if c6 > 0 and (best_dh6_ge_half is None or c6 > best_dh6_ge_half["c_dh6"]):
                    best_dh6_ge_half = {
                        "R": f"{R_num}/{R_den}",
                        "A": A,
                        "rhs_coeff": round(rhs_6, 4),
                        "c_dh6": c6,
                        "c_dh6_inv": int(math.floor(1.0 / c6)) + 1,
                    }

    return {
        "page_4term_calibration": results,
        "clean_exact_rational_lean_receipts": {
            "N1_N2_ge_4_c_Page_inv_660": clean_receipt_ge4_660,
            "N1_N2_ge_12_c_Page_inv_385": clean_receipt_ge12_385,
        },
        "asymmetric_beta1_to_1_limit": best_asym,
        "six_term_real_vs_arbitrary_t_ge_half": best_dh6_ge_half,
    }


# =============================================================================
# 4. Part 3: #085 Southern Hemisphere Radius r_Page(Q) & Countercase Checks
# =============================================================================

def run_part3_hemisphere_and_countercases(cal):
    # Use the strict rational-verified N1*N2>=4 bound (1/659, clean 1/660) and N1*N2>=12 (1/372, clean 1/385):
    c_ge4_inv = cal["page_4term_calibration"]["N1_N2_ge_4_exact_log4"]["best_dyadic_lean_log"]["c_dyadic_inv_strict"]
    c_ge12_inv = cal["page_4term_calibration"]["N1_N2_ge_12_prim_floor"]["best_dyadic_lean_log"]["c_dyadic_inv_strict"]
    c_page = 1.0 / c_ge4_inv
    c_real_off_inv = 18732
    c_nonreal_inv = 3614

    Q_grid = [2, 3, 4, 5, 12, 50, 100, 163, 1000, 10**6, 10**20, 10**100]
    radii_table = []
    dominates_everywhere = True
    for Q in Q_grid:
        log_Q2 = 2.0 * math.log(float(Q))
        log_4Q = math.log(4.0) + math.log(float(Q))
        r_page_real_axis = c_page / log_Q2
        r_real_off_axis = 1.0 / (c_real_off_inv * log_4Q)
        r_nonreal = 1.0 / (c_nonreal_inv * log_4Q)
        r_unified = min(r_page_real_axis, r_real_off_axis)
        if r_page_real_axis <= r_real_off_axis:
            dominates_everywhere = False
        r_neg = -0.999999 * r_unified
        beta_mapped = 1.0 / (1.0 - r_neg)
        one_minus_beta = 1.0 - beta_mapped
        assert one_minus_beta < r_page_real_axis
        radii_table.append({
            "Q": str(Q),
            "c_Page_div_logQ2": r_page_real_axis,
            "r_real_off_axis_18732_log4Q": r_real_off_axis,
            "r_nonreal_3614_log4Q": r_nonreal,
            "r_Page_unified": r_unified,
            "r_Page_equals_r_real_off_axis": r_unified == r_real_off_axis,
            "ratio_page_over_offaxis": round(r_page_real_axis / r_real_off_axis, 4),
            "mobius_neg_ray_1_minus_beta_margin": one_minus_beta / r_page_real_axis,
        })

    best = cal["page_4term_calibration"]["N1_N2_ge_4_exact_log4"]["best_dyadic_lean_log"]
    A = best["A"]
    R_num, R_den = map(int, best["R"].split("/"))
    R = R_num / R_den
    C_RHS = best["C_RHS_dyadic"]

    countercases = []
    for (N1, N2) in [(3, 4), (4, 8), (5, 163), (53, 163), (10**6, 10**12), (3, 10**100)]:
        L = math.log(float(N1)) + math.log(float(N2))
        delta = 1.0 / (A * L)
        one_m_b1 = 0.9 * c_page / L
        one_m_b2 = 0.9 * c_page / L
        lhs_over_L = (1.0 / (delta + one_m_b1) + 1.0 / (delta + one_m_b2)) / L
        C_M = (1.0 + delta + R) / (1.0 - R)
        K = 2.0 * C_M * (1.0 + delta)
        exact_bc_rhs = (1.0 / delta + 4.0) + (4.0 / R) * (
            math.log(K * N1 / delta) + math.log(K * N2 / delta) + math.log(K * N1 * N2 / delta)
        )
        exact_lhs = 1.0 / (delta + one_m_b1) + 1.0 / (delta + one_m_b2)
        countercases.append({
            "N1": str(N1),
            "N2": str(N2),
            "log_N1_N2": round(L, 4),
            "hypothetical_1_minus_beta": one_m_b1,
            "lhs_div_L": round(lhs_over_L, 4),
            "dyadic_rhs_div_L": round(C_RHS, 4),
            "exact_lhs": round(exact_lhs, 4),
            "exact_bc_rhs": round(exact_bc_rhs, 4),
            "contradiction_verified": (lhs_over_L > C_RHS) and (exact_lhs > exact_bc_rhs),
        })

    heegner = [-3, -4, -7, -8, -11, -19, -43, -67, -163]
    heegner_check = []
    for d in heegner:
        N, fn = make_fund_char(d)
        L1, _ = dirichlet_L_and_neg_logderiv(complex(1.0 - c_page / math.log(N * N), 0.0), N, fn, M=120)
        heegner_check.append({
            "d": d,
            "N": N,
            "L_at_page_boundary_re": round(L1.real, 6),
        })

    return {
        "c_Page_ge4_inv_strict": c_ge4_inv,
        "c_Page_ge12_inv_strict": c_ge12_inv,
        "c_Page_clean_ge4_inv": 660,
        "c_Page_clean_ge12_inv": 385,
        "c_Page": c_page,
        "c_Page_dominates_18732_log4Q_for_all_Q_ge_2": dominates_everywhere,
        "hemisphere_radii_table": radii_table,
        "synthetic_two_zero_countercases": countercases,
        "heegner_real_values_at_page_boundary": heegner_check,
    }


def main():
    part1 = run_part1_auxiliary_product()
    part2 = calibrate_page_constants()
    part3 = run_part3_hemisphere_and_countercases(part2)

    rh_guard_22 = {
        "RH-GUARD-22a_imbalanced_conductor_reuse_trap": {
            "summary": (
                "Reusing DirichletZeroFreeStripAndSiegel's dirichletL_re_neg_logDeriv_le_of_inv_delta_le "
                "directly at delta = 1 / (A * log(N1 * N2)) is INVALID when N2 >> N1 (e.g., N1 = 3, N2 = 10^100), "
                "because that lemma requires 1/delta <= 1250 * log(3 * N1) while log(N1 * N2) >> log(3 * N1). "
                "Phase 2 must invoke borel_caratheodory_re_neg_logDeriv_le directly with joint L = log(N1 * N2)."
            ),
        },
        "RH-GUARD-22b_imprimitive_mul_and_primitivity_necessity": {
            "summary": (
                "DirichletCharacter.mul chi1 chi2 lives at modulus lcm(N1, N2) <= N1 * N2 and can be imprimitive "
                "(e.g., (-3, +12) gives lcm=12, cond=4; (-4, -8) gives lcm=8, N1*N2=32). Nonetheless, "
                "1 + chi1(n) + chi2(n) + (mul chi1 chi2)(n) >= 0 holds at ALL primes, mul chi1 chi2 != 1 holds "
                "via factorsThrough_gcd for distinct real primitive pairs, and AbelSummationGrowthEngine needs only psi != 1. "
                "Dropping primitivity fails completely: (-3) mod 3 vs lifted (-3) mod 6 makes mul = 1_6 with pole residue 2.0."
            ),
        },
        "RH-GUARD-22c_floor_sensitivity_and_hemisphere_radius_dominance": {
            "summary": (
                f"With naive N1*N2 >= 4 (log 4 > 4/3), strict dyadic BC calibration gives c_Page = 1/{part3['c_Page_ge4_inv_strict']} "
                f"(clean 1/660 with slack); using the true real-primitive floor N1*N2 >= 12 (no nontrivial char mod 2, unique mod 3) "
                f"improves c_Page to 1/{part3['c_Page_ge12_inv_strict']} (clean 1/385; exact-log optimization reaches "
                f"1/{part2['page_4term_calibration']['N1_N2_ge_12_prim_floor']['best_exact_log']['c_exact_inv_strict']}). "
                f"Because c_Page = 1/{part3['c_Page_ge4_inv_strict']} > 1/9366, c_Page / log(Q^2) strictly exceeds 1 / (18732 * log(4 * Q)) "
                "for ALL Q >= 2, so the #085 South-Pole disk radius for all non-exceptional conductors <= Q is "
                "r_Page(Q) = 1 / (18732 * log(4 * Q)) with zero off-axis loss! "
                "Also note: for the 6-term real x arbitrary repulsion, if chi2 has order 4 with chi2^2 = chi1 (e.g., chi5Order4), "
                "chi1 * chi2^2 = 1_N has a pole at s = 1, requiring |t| >= 1/2 (or riemannZeta_1 split for small |t|)."
            ),
        },
        "RH-GUARD-22d_bare_bc_ceiling_vs_deuring_heilbronn_boost": {
            "summary": (
                "Borel-Caratheodory zero-peeling using only |L(sigma, chi)| >= (sigma-1)/sigma pays (12/R)*log(1/delta) "
                "when delta -> 0, capping two-zero repulsion at min(1-beta1, 1-beta2) >= c_Page / log(N1*N2) "
                f"(improving only to ~1/{part2['asymmetric_beta1_to_1_limit']['c_beta2_inv']} as beta1 -> 1^-). "
                "Classical logarithmic Deuring-Heilbronn boost c/log(Q) * log(e / ((1-beta1)*log Q)) cannot come from "
                "pointwise BC on sigma > 1 alone; it requires smoothed Perron/explicit-formula residue cancellation."
            ),
        },
    }

    out = {
        "lane": "R4_GRH31",
        "part1_auxiliary_product": part1,
        "part2_page_constant_calibration": part2,
        "part3_hemisphere_and_countercases": part3,
        "RH_GUARD_22": rh_guard_22,
    }

    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2))
    size_kb = out_path.stat().st_size / 1024.0

    print(f"Wrote {out_path} ({size_kb:.2f} KB)")
    b4_ex = part2["page_4term_calibration"]["N1_N2_ge_4_exact_log4"]["best_exact_log"]
    b4_dy = part2["page_4term_calibration"]["N1_N2_ge_4_exact_log4"]["best_dyadic_lean_log"]
    b12_ex = part2["page_4term_calibration"]["N1_N2_ge_12_prim_floor"]["best_exact_log"]
    b12_dy = part2["page_4term_calibration"]["N1_N2_ge_12_prim_floor"]["best_dyadic_lean_log"]
    print(f"N1*N2 >= 4  (log>4/3)  : exact >= 1/{b4_ex['c_exact_inv_strict']}, strict dyadic >= 1/{b4_dy['c_dyadic_inv_strict']} (R={b4_dy['R']}, A={b4_dy['A']}, u0={b4_dy['u0']}), clean=1/660")
    print(f"N1*N2 >= 12 (log>12/5) : exact >= 1/{b12_ex['c_exact_inv_strict']}, strict dyadic >= 1/{b12_dy['c_dyadic_inv_strict']} (R={b12_dy['R']}, A={b12_dy['A']}, u0={b12_dy['u0']}), clean=1/385")
    print(f"Asymmetric beta1->1^-  : c_beta2 >= 1/{part2['asymmetric_beta1_to_1_limit']['c_beta2_inv']}")
    print(f"6-term |t|>=1/2 all chi: c_dh6 >= 1/{part2['six_term_real_vs_arbitrary_t_ge_half']['c_dh6_inv']} (R={part2['six_term_real_vs_arbitrary_t_ge_half']['R']}, A={part2['six_term_real_vs_arbitrary_t_ge_half']['A']})")
    print(f"Hemisphere dominance   : c_Page / log(Q^2) > 1 / (18732 * log(4*Q)) for all Q>=2? {part3['c_Page_dominates_18732_log4Q_for_all_Q_ge_2']}")
    print(f"Countercases refuted   : {all(c['contradiction_verified'] for c in part3['synthetic_two_zero_countercases'])}")


if __name__ == "__main__":
    main()
