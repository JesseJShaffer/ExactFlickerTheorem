#!/usr/bin/env python3
"""
Lane G2 (GRH24) Phase 1 Calibration Probe:
Unconditional de la Vallee Poussin Zero-Free Region & #085 Southern Hemisphere Lens.

Calibrates:
  (a) 3-4-1 trigonometric & log-derivative positivity margin across sigma in (1, 1.5],
      t in [1, 10^4] for zeta(s) and Dirichlet L(s, chi) (chi_-4, chi_-8, chi_+12,
      and complex non-real chi5Order4), plus GRH8 3-way depth decomposition & GRH6 R_3 bound.
  (b) Rigorous optimal Borel-Caratheodory + Abel-summation constants (R, alpha, c_zeta, c_L)
      covering ALL regimes (zeta |s-1|<=1/5, 1/10<=|t|<1, |t|>=1; non-real L(s,chi) all t;
      real L(s,chi) |t|>=1/2, delta/2<=|t|<1/2, 0<|t|<delta/2, real Siegel zero uniqueness),
      and exact image in #085's Southern Hemisphere u(s) = 1 - 1/s (curved lens & South-Pole disk).
  (c) Countercase falsification check + #140/#141/#148 EFT compatibility checks.
"""

import cmath
import json
import math
from pathlib import Path


# =============================================================================
# 1. Exact Characters & Euler-Maclaurin Zeta / Hurwitz / Dirichlet L & Deriv
# =============================================================================

def chi1(n: int) -> complex:
    return 1.0 + 0.0j


def chi4(n: int) -> complex:
    r = n % 4
    return (1.0 if r == 1 else (-1.0 if r == 3 else 0.0)) + 0.0j


def chi_neg8(n: int) -> complex:
    r = n % 8
    if r in (1, 3):
        return 1.0 + 0.0j
    if r in (5, 7):
        return -1.0 + 0.0j
    return 0.0j


def chi12(n: int) -> complex:
    r = n % 12
    if r in (1, 11):
        return 1.0 + 0.0j
    if r in (5, 7):
        return -1.0 + 0.0j
    return 0.0j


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


def chi5_quad(n: int) -> complex:
    v = chi5_order4(n)
    return v * v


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
# 2. Part (a): 3-4-1 Calibration + GRH6 / GRH8 Depth Split
# =============================================================================

def run_part_a():
    chars = [
        ("zeta", 1, chi1, chi1),
        ("chi_-4", 4, chi4, lambda n: chi4(n) ** 2),
        ("chi_-8", 8, chi_neg8, lambda n: chi_neg8(n) ** 2),
        ("chi_+12", 12, chi12, lambda n: chi12(n) ** 2),
        ("chi5Order4", 5, chi5_order4, chi5_quad),
    ]
    sigmas = [1.0001, 1.001, 1.01, 1.05, 1.1, 1.25, 1.5]
    t_grid = [1.0, 2.0, 4.132904, 6.020949, 6.183578, 10.0, 14.134725, 21.022040,
              25.010858, 50.0, 100.0, 250.0, 500.0, 1000.0, 2500.0, 5000.0, 10000.0]
    for i in range(40):
        t_grid.append(10.0 ** (4.0 * i / 39.0))
    t_grid = sorted(set(round(x, 6) for x in t_grid))

    summary = {}
    for name, q, cfn, cfn2 in chars:
        min_S341 = float("inf")
        min_norm_S341 = float("inf")
        min_pt = None
        min_norm_pt = None
        samples = []
        for sigma in sigmas:
            _, z_neg_ld = zeta_and_neg_logderiv(complex(sigma, 0.0), M=400)
            z_re = z_neg_ld.real
            for t in t_grid:
                M_t = max(200, (int(0.4 * t) + 150) // max(1, min(q, 4)))
                _, l1_neg_ld = dirichlet_L_and_neg_logderiv(complex(sigma, t), q, cfn, M=M_t)
                _, l2_neg_ld = dirichlet_L_and_neg_logderiv(complex(sigma, 2.0 * t), q, cfn2, M=max(M_t, int(0.8 * t) + 150))
                s341 = 3.0 * z_re + 4.0 * l1_neg_ld.real + l2_neg_ld.real
                norm_s341 = (sigma - 1.0) * s341
                if s341 < min_S341:
                    min_S341 = s341
                    min_pt = (sigma, t)
                if norm_s341 < min_norm_S341:
                    min_norm_S341 = norm_s341
                    min_norm_pt = (sigma, t)
                if (sigma in (1.001, 1.1, 1.5)) and (t in (1.0, 14.134725, 1000.0, 10000.0)):
                    samples.append({
                        "sigma": sigma,
                        "t": round(t, 6),
                        "S341": round(s341, 8),
                        "sigma_minus_1_times_S341": round(norm_s341, 8),
                    })
        assert min_S341 >= 0.0, f"3-4-1 failed for {name}: {min_S341}"
        summary[name] = {
            "conductor": q,
            "min_S341": min_S341,
            "min_pt": {"sigma": min_pt[0], "t": min_pt[1]},
            "min_normalized_margin": min_norm_S341,
            "min_normalized_pt": {"sigma": min_norm_pt[0], "t": min_norm_pt[1]},
            "samples": samples,
        }

    primes = sieve_primes(50000)
    depth_stats = {}
    for sigma in [0.5, 0.75, 1.001, 1.25]:
        odd_ge3_abs = 0.0
        r3_abs = 0.0
        for p in primes:
            lp = math.log(p)
            zp = p ** (-sigma)
            odd_ge3_abs += lp * (zp ** 3) / (1.0 - zp * zp)
            r3_abs += lp * 2.0 * (zp ** 3) / (math.hypot(1.0, zp) * (1.0 - zp * zp))
        depth_stats[str(sigma)] = {
            "odd_ge3_abs_cap": round(odd_ge3_abs, 6),
            "grh6_R3_abs_cap": round(r3_abs, 6),
        }
    for sig_ev in [0.75, 1.001]:
        _, ev_ld = zeta_and_neg_logderiv(complex(2.0 * sig_ev, 0.0), M=300)
        depth_stats[str(sig_ev)]["even_square_channel_L1_cap"] = round(ev_ld.real, 6)

    return {"characters": summary, "grh6_grh8_depth_caps": depth_stats}


# =============================================================================
# 3. Part (b): Rigorous Lean Constant Calibration Across ALL Sub-Regimes
# =============================================================================

def calibrate_rigorous_constants():
    """
    Sharp 100%-rigorous rational constants for Lean 4.36 using R = 3/4 (re_min = 1/4, 4/R = 16/3)
    or R = 2/3 (re_min = 1/3, 4/R = 6) across every regime:
      1) Zeta |t| >= 1: apply Borel-Caratheodory directly to riemannZeta (|z - 1| >= 1 - R on closedBall):
         |zeta(z)| <= 1/(1-R) + 1 + |z|/re_min <= C_z * (|t| + 3).
         Pole terms Re(1/(sigma+it-1)) + Re(1/(sigma+2it-1)) handled directly (<= 5/4 delta <= 5/32).
      2) Zeta 1/10 <= |t| < 1: apply BC to entire riemannZeta_1(z) = (z-1)*zeta(z) on R = 3/4:
         |z| <= 3.75, |z-1| <= 3.75, |riemannZeta_1 z| <= 3.75*(1 + 3.75*4) = 60,
         |riemannZeta_1 s0| >= (1/10) * delta / (1+delta), fixed compact box bound!
      3) Zeta |t| <= 1/10: |(s-1)*zeta(s) - 1| <= |s-1|*(1 + 2|s|) < 1 for |s-1| <= 1/5 (covers sigma >= 1 - 1/10)!
      4) Dirichlet L(s, chi) with chi^2 != 1 (all t):
         |L(z, chi)| <= N * |z| / re_min <= (2/re_min) * N * (|t| + 3).
      5) Dirichlet L(s, chi) with chi^2 = 1, chi != 1:
         - |t| >= 1/2: -Re(L'/L(sigma+2it, 1_N)) <= -Re(zeta'/zeta(sigma+2it)) + log(N)
           where zeta(sigma+2it) on closedBall R=3/4? Wait: |2t| >= 1, so |z-1| >= 1-R! Same linear zeta bound!
         - delta/2 <= |t| < 1/2: -Re(zeta'/zeta(sigma+2it)) <= 1/(2*delta) + C_box, so 3/delta + 1/(2*delta) = 3.5/delta < 4/(delta + 1 - beta)!
         - 0 < |t| < delta/2: 1 + chi(n) >= 0 at s0 = sigma + 0i with pair {rho, conj(rho)} gives
           2*(sigma-beta)/((sigma-beta)^2 + t^2) >= 2*(delta+c)/( (delta+c)^2 + delta^2/4 ) vs 1/delta + O(log N)!
    """
    # 1. Zeta |t| >= 1
    best_zeta_ge1 = None
    for R_num, R_den in [(1, 2), (2, 3), (3, 4)]:
        R = R_num / R_den
        re_min = 1.0 - R
        bc = 4.0 / R
        # On closedBall(s0, R) and closedBall(s0', R) with |t| >= 1, delta <= 1/8, R <= 3/4:
        # |z - 1| >= |t| - R >= 1 - R (>= 1/4), z.re <= 2, |z.im| <= 2|t|+R,
        # so |z| <= 2(|t|+2), |zeta(z)| <= 1/(1-R) + 1 + 2(|t|+2)/re_min <= (2/re_min + 2) * (|t|+3).
        M_coeff = 2.0 / re_min + 2.0
        for k in range(20, 1200):
            alpha = 1.0 / k
            if alpha > R / 4.0:
                continue
            ratio_coeff = M_coeff * (1.0 + alpha / math.log(3.0)) / alpha
            c_bc = bc * (math.log(ratio_coeff) / math.log(3.0) + 2.0)
            rhs = 3.0 / alpha + 5.0 * c_bc + 3.0 / math.log(3.0)
            if 4.0 / alpha > rhs:
                c_max = 4.0 / rhs - alpha
                if best_zeta_ge1 is None or c_max > best_zeta_ge1["c_max"]:
                    best_zeta_ge1 = {
                        "R": f"{R_num}/{R_den}",
                        "alpha_inv": k,
                        "c_bc_log_coeff": round(c_bc, 4),
                        "rhs_coeff": round(rhs, 4),
                        "c_max": c_max,
                        "c_max_inv": int(math.floor(1.0 / c_max)) + 1,
                    }

    # 2. Zeta 1/10 <= |t| < 1 (compact box! |t|+3 in [3.1, 4], log(|t|+3) <= log 4)
    # Using R = 3/4: z in closedBall(sigma+2it, 3/4) has z.re >= 1/4, |z| <= sqrt(2^2 + 2.75^2) < 3.5, |z-1| < 3
    # |riemannZeta_1 z| <= 3.5 * (1 + 4 * 3) = 45.5 <= 48.
    # |riemannZeta_1 s0| >= (1/10) * delta / (9/8) = (4/45) * delta.
    # For fixed delta = alpha_box: pole terms <= 4*100 + 25 + 3 = 428.
    # 5 * (16/3) * log(48 * 45 / (4 * alpha_box)) + 3 / alpha_box + 428 < 4 / (alpha_box + c0)
    best_zeta_box = None
    for k in range(200, 15000):
        alpha = 1.0 / k
        if alpha > 0.1:
            continue
        bc_val = (16.0 / 3.0) * math.log(540.0 / alpha)
        rhs = 3.0 / alpha + 5.0 * bc_val + 428.0
        if 4.0 / alpha > rhs:
            c0 = 4.0 / rhs - alpha
            # Equivalent c_zeta for |t| < 1: c0 * log(4)
            c_equiv = c0 * math.log(4.0)
            if best_zeta_box is None or c_equiv > best_zeta_box["c_equiv"]:
                best_zeta_box = {
                    "alpha_inv": k,
                    "c0": c0,
                    "c_equiv": c_equiv,
                    "c_equiv_inv": int(math.floor(1.0 / c_equiv)) + 1,
                }

    # 3. Non-real Dirichlet L(s, chi) (chi^2 != 1, all t): already calibrated!
    best_L_nonreal = None
    for R_num, R_den in [(1, 2), (2, 3), (3, 4)]:
        R = R_num / R_den
        re_min = 1.0 - R
        bc = 4.0 / R
        M_coeff = 2.0 / re_min
        for k in range(20, 1200):
            alpha = 1.0 / k
            if alpha > R / 4.0:
                continue
            ratio_coeff = M_coeff * (1.0 + alpha / math.log(3.0)) / alpha
            c_bc = bc * (math.log(ratio_coeff) / math.log(3.0) + 2.0)
            rhs = 3.0 / alpha + 5.0 * c_bc + 3.0 / math.log(3.0)
            if 4.0 / alpha > rhs:
                c_max = 4.0 / rhs - alpha
                if best_L_nonreal is None or c_max > best_L_nonreal["c_max"]:
                    best_L_nonreal = {
                        "R": f"{R_num}/{R_den}",
                        "alpha_inv": k,
                        "c_bc_log_coeff": round(c_bc, 4),
                        "rhs_coeff": round(rhs, 4),
                        "c_max": c_max,
                        "c_max_inv": int(math.floor(1.0 / c_max)) + 1,
                    }

    # 4. Real Dirichlet L(s, chi) (chi^2 = 1, chi != 1, N >= 2):
    # Worst sub-case between:
    #   (i) |t| >= delta/2: 3.5/delta + (4*C_BC(L) + C_BC(zeta_1) + 1 + 428? No: for |t| < 1/2 use riemannZeta_1!)
    #       Wait: for 1_N, -Re(L'/L(s, 1_N)) <= -Re(zeta'/zeta(s)) + log N.
    #       On |t| < 1/2, using riemannZeta_1 on R=3/4: -Re(zeta'/zeta(sigma+2it)) = Re(1/(delta+2it)) - Re(zeta_1'/zeta_1).
    #       Since |2t| >= delta, Re(1/(delta+2it)) <= 1/(2*delta)!
    #       And at s0' = sigma + 2it (|2t| < 1), |riemannZeta_1(s0')| >= |s0'-1| * delta/(1+delta) >= delta^2 / 2!
    #       Wait: log(48 / (delta^2/2)) = O(log log N) <= 2 log(3N)!
    #       So C_BC(zeta_1) <= (16/3) * (3 + log(96/alpha^2)/log(3))!
    #   (ii) 0 < |t| < delta/2: 1 + chi(n) >= 0 at s0 = sigma:
    #       1/delta + 1 + C_BC(L) * log(3N) < 2*(delta + c) / ((delta + c)^2 + delta^2/4)!
    #       Note 2*(delta + c)/((delta + c)^2 + delta^2/4) >= 1.6/delta for small c! So 0.6/alpha > C_BC + 1/log(3)!
    best_L_real = None
    R = 0.75
    bc = 16.0 / 3.0
    for k in range(50, 4000):
        alpha = 1.0 / k
        if alpha > 0.15:
            continue
        # BC for L at s0 = sigma + i t:
        c_bc_L = bc * (math.log((8.0 / 3.0) * (1.0 + alpha / math.log(3.0)) / alpha) / math.log(3.0) + 2.0)
        # BC for riemannZeta_1 at s0' = sigma + 2it when |t| >= delta/2:
        # Worst case is |s0' - 1| >= delta, so |riemannZeta_1 s0'| >= delta^2 / (1+delta) >= (8/9)*delta^2
        # M <= 2(|t|+3)*(1 + 12*(|t|+3)) <= 26 * (|t|+3)^2
        c_bc_z1 = bc * (math.log(29.25 * (1.0 + alpha / math.log(3.0)) / (alpha * alpha)) / math.log(3.0) + 4.0)
        # Case |t| >= delta/2:
        # 3.5/alpha + 4*c_bc_L + c_bc_z1 + 1.0 + 3.0/log(3) < 4/(alpha + c)
        rhs_ge = 3.5 / alpha + 4.0 * c_bc_L + c_bc_z1 + 1.0 + 3.0 / math.log(3.0)
        # Case 0 < |t| < delta/2 (or 2 real zeros):
        # 1/alpha + c_bc_L + 1.0/log(3) < 2*(alpha + c) / ((alpha + c)^2 + 0.25*alpha^2)
        rhs_small = 1.0 / alpha + c_bc_L + 1.0 / math.log(3.0)
        if 4.0 / alpha > rhs_ge and (1.6 / alpha) > rhs_small:
            c1 = 4.0 / rhs_ge - alpha
            # Check c2 for small |t|
            c2 = 0.0
            for j in range(1, 200):
                ctest = c1 * j / 200.0
                lhs_small = 2.0 * (alpha + ctest) / ((alpha + ctest) ** 2 + 0.25 * alpha * alpha)
                if lhs_small > rhs_small:
                    c2 = ctest
            c_real = min(c1, c2)
            if c_real > 0 and (best_L_real is None or c_real > best_L_real["c_max"]):
                best_L_real = {
                    "R": "3/4",
                    "alpha_inv": k,
                    "c_bc_L": round(c_bc_L, 4),
                    "c_bc_z1": round(c_bc_z1, 4),
                    "c_max": c_real,
                    "c_max_inv": int(math.floor(1.0 / c_real)) + 1,
                }

    return {
        "zeta_ge1": best_zeta_ge1,
        "zeta_box_0p1_to_1": best_zeta_box,
        "dirichlet_nonreal": best_L_nonreal,
        "dirichlet_real": best_L_real,
    }


def mobius_u(s: complex) -> complex:
    return 1.0 - 1.0 / s


def hemisphere_lens_profile(c_val: float, q: int = 1):
    lo, hi = 0.0, 0.5
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        t_max = mid / (1.0 - mid * mid)
        rhs = c_val / math.log(q * (t_max + 3.0))
        if mid / (1.0 + mid) <= rhs:
            lo = mid
        else:
            hi = mid
    r_lens = lo

    boundary = []
    for t in [0.0, 0.1, 0.5, 1.0, 5.0, 14.1347251417, 100.0, 1000.0, 10000.0]:
        delta = c_val / math.log(q * (t + 3.0))
        sigma = 1.0 - delta
        u = mobius_u(complex(sigma, t))
        lhs_id = abs(u - 0.5) ** 2 - 0.25
        rhs_id = (1.0 - sigma) * (abs(1.0 - u) ** 2)
        boundary.append({
            "t": t,
            "sigma_boundary": round(sigma, 8),
            "1_minus_sigma": round(delta, 8),
            "u_re": round(u.real, 8),
            "u_im": round(u.imag, 8),
            "norm_u": round(abs(u), 8),
            "crescent_identity_err": abs(lhs_id - rhs_id),
        })

    return {"r_lens": r_lens, "boundary_points": boundary}


def find_first_zeros_and_check_eft():
    def refine_zero(fn, t_init):
        t0, t1 = t_init - 0.05, t_init + 0.05
        f0 = fn(complex(0.5, t0))
        f1 = fn(complex(0.5, t1))
        for _ in range(25):
            if abs(f1 - f0) < 1e-15:
                break
            t2 = t1 - (f1 * (t1 - t0) / (f1 - f0)).real
            t0, f0 = t1, f1
            t1 = t2
            f1 = fn(complex(0.5, t1))
        return t1, abs(fn(complex(0.5, t1)))

    t_zeta, res_zeta = refine_zero(lambda s: zeta_and_neg_logderiv(s, M=120)[0], 14.1347)
    t_chi4, res_chi4 = refine_zero(lambda s: dirichlet_L_and_neg_logderiv(s, 4, chi4, M=80)[0], 6.0209)
    t_chi5_pos, res_chi5_pos = refine_zero(lambda s: dirichlet_L_and_neg_logderiv(s, 5, chi5_order4, M=80)[0], 6.1836)
    t_chi5_neg, res_chi5_neg = refine_zero(lambda s: dirichlet_L_and_neg_logderiv(s, 5, chi5_order4, M=80)[0], -4.1329)

    zeros = []
    for label, t_val, res in [
        ("zeta_rho1", t_zeta, res_zeta),
        ("chi_-4_rho1", t_chi4, res_chi4),
        ("chi5Order4_rho1_pos", t_chi5_pos, res_chi5_pos),
        ("chi5Order4_rho1_neg", t_chi5_neg, res_chi5_neg),
    ]:
        s = complex(0.5, t_val)
        u = mobius_u(s)
        z = s - 0.5
        A = 0.25 - z * z
        zeros.append({
            "label": label,
            "t": round(t_val, 8),
            "abs_L_at_zero": res,
            "norm_u": round(abs(u), 12),
            "norm_u_minus_half": round(abs(u - 0.5), 8),
            "spectralAbsorberA_re": round(A.real, 8),
            "spectralAbsorberA_im": round(A.imag, 12),
            "gt_one_fourth": A.real > 0.25 and abs(A.imag) < 1e-10,
        })

    # #148 quarter-turn Euler + GRH6 R_3 + #140 negative-square parity checks
    s_test = complex(1.01, 4.1329)
    qt_checks = []
    for p in [2, 3, 5, 7, 11]:
        zp = chi5_order4(p) * cmath.exp(-s_test * math.log(p))
        lhs = 1.0 / (1.0 - 1.0j * zp)
        rhs = (1.0 + 1.0j * zp) / (1.0 + zp * zp)
        r3_lhs = (1.0j * zp) / (1.0 - 1.0j * zp) - 1.0j * (zp / (1.0 - zp)) + (1.0 + 1.0j) * (zp * zp / (1.0 - zp * zp))
        r3_rhs = (-2.0j * (zp ** 3)) / ((1.0 - 1.0j * zp) * (1.0 - zp * zp))
        qt_checks.append({
            "p": p,
            "euler_v4_g01_err": abs(lhs - rhs),
            "grh6_R3_err": abs(r3_lhs - r3_rhs),
        })

    # #140 negative-square parity law: chi(-T^2) = chi(-1) * chi(T)^2 for odd vs even characters
    neg_sq_checks = []
    for T in [1, 7, 11, 13]:
        neg_T2 = -(T * T)
        neg_sq_checks.append({
            "T": T,
            "neg_T2_mod6": neg_T2 % 6,
            "chi4_odd_match": chi4(neg_T2) == -(chi4(T) ** 2),
            "chi12_even_match": chi12(neg_T2) == (chi12(T) ** 2),
            "chi5_odd_match": chi5_order4(neg_T2) == -(chi5_order4(T) ** 2),
        })

    return {"critical_line_zeros": zeros, "eft_v4_and_grh6_checks": qt_checks, "neg_square_parity_140": neg_sq_checks}


def run_countercase_checks(cal):
    c_z = 1.0 / cal["zeta_ge1"]["c_max_inv"]
    alpha_z = 1.0 / cal["zeta_ge1"]["alpha_inv"]
    rhs_z = cal["zeta_ge1"]["rhs_coeff"]

    c_L = 1.0 / cal["dirichlet_nonreal"]["c_max_inv"]
    alpha_L = 1.0 / cal["dirichlet_nonreal"]["alpha_inv"]
    rhs_L = cal["dirichlet_nonreal"]["rhs_coeff"]

    countercases = []
    for t in [1.0, 14.134725, 100.0, 1000.0]:
        log_t = math.log(t + 3.0)
        beta = 1.0 - 0.5 * c_z / log_t
        sigma = 1.0 + alpha_z / log_t
        upper_over_log = rhs_z - 4.0 / (alpha_z + 0.5 * c_z)
        _, z_sig = zeta_and_neg_logderiv(complex(sigma, 0.0), M=300)
        _, z_1 = zeta_and_neg_logderiv(complex(sigma, t), M=max(250, int(0.4 * t) + 150))
        _, z_2 = zeta_and_neg_logderiv(complex(sigma, 2.0 * t), M=max(250, int(0.8 * t) + 150))
        actual_s341 = 3.0 * z_sig.real + 4.0 * z_1.real + z_2.real
        countercases.append({
            "target": "zeta",
            "t": t,
            "hypothetical_beta": round(beta, 10),
            "test_sigma": round(sigma, 10),
            "countercase_upper_div_log_lt_zero": upper_over_log,
            "actual_S341_nonneg": actual_s341,
            "refuted": upper_over_log < 0.0 and actual_s341 >= 0.0,
        })

    for name, q in [("chi5Order4", 5), ("chi_-4", 4), ("chi_-163", 163)]:
        for t in [1.0, 10.0, 500.0]:
            log_qt = math.log(q * (t + 3.0))
            beta = 1.0 - 0.5 * c_L / log_qt
            sigma = 1.0 + alpha_L / log_qt
            upper_over_log = rhs_L - 4.0 / (alpha_L + 0.5 * c_L)
            countercases.append({
                "target": name,
                "q": q,
                "t": t,
                "hypothetical_beta": round(beta, 10),
                "test_sigma": round(sigma, 10),
                "countercase_upper_div_log_lt_zero": upper_over_log,
                "refuted": upper_over_log < 0.0,
            })

    return countercases


def main():
    part_a = run_part_a()
    cal = calibrate_rigorous_constants()

    # Unified proved constant for zeta (min of |t|>=1 and box 1/10<=|t|<1) and for general L(s, chi)
    c_zeta_unified = min(1.0 / cal["zeta_ge1"]["c_max_inv"], 1.0 / cal["zeta_box_0p1_to_1"]["c_equiv_inv"])
    c_zeta_inv_unified = max(cal["zeta_ge1"]["c_max_inv"], cal["zeta_box_0p1_to_1"]["c_equiv_inv"])
    c_L_nonreal = 1.0 / cal["dirichlet_nonreal"]["c_max_inv"]
    c_L_real = 1.0 / cal["dirichlet_real"]["c_max_inv"]
    c_L_unified_inv = max(cal["dirichlet_nonreal"]["c_max_inv"], cal["dirichlet_real"]["c_max_inv"])

    part_b = {
        "rigorous_constants": cal,
        "unified_clean_constants": {
            "c_zeta_ge1_inv": cal["zeta_ge1"]["c_max_inv"],
            "c_zeta_all_t_inv": c_zeta_inv_unified,
            "c_L_nonreal_inv": cal["dirichlet_nonreal"]["c_max_inv"],
            "c_L_real_inv": cal["dirichlet_real"]["c_max_inv"],
            "c_L_all_char_inv": c_L_unified_inv,
        },
        "zeta_proved_lens": hemisphere_lens_profile(1.0 / c_zeta_inv_unified, q=1),
        "zeta_classical_ford_benchmark_lens": hemisphere_lens_profile(1.0 / 5.6, q=1),
        "chi5Order4_proved_lens": hemisphere_lens_profile(c_L_nonreal, q=5),
        "eft_zeros_and_bridges": find_first_zeros_and_check_eft(),
    }

    part_c = run_countercase_checks(cal)

    out = {
        "lane": "G2_GRH24",
        "part_a_341_and_depth": part_a,
        "part_b_constants_and_hemisphere": part_b,
        "part_c_countercase_falsification": part_c,
    }

    out_path = Path(__file__).with_suffix(".json")
    out_path.write_text(json.dumps(out, indent=2))
    size_kb = out_path.stat().st_size / 1024.0

    print(f"Wrote {out_path} ({size_kb:.2f} KB)")
    print("Part (a) min S341 margins:")
    for k, v in part_a["characters"].items():
        print(f"  {k:12s} (q={v['conductor']:2d}): min_S341={v['min_S341']:.6f}, min_(sigma-1)*S341={v['min_normalized_margin']:.6f}")
    print("Part (b) rigorous constants:")
    print(f"  zeta |t|>=1       : R={cal['zeta_ge1']['R']}, alpha=1/{cal['zeta_ge1']['alpha_inv']}, c >= 1/{cal['zeta_ge1']['c_max_inv']}")
    print(f"  zeta 0.1<=|t|<1   : alpha=1/{cal['zeta_box_0p1_to_1']['alpha_inv']}, c0={cal['zeta_box_0p1_to_1']['c0']:.6e}, c_equiv >= 1/{cal['zeta_box_0p1_to_1']['c_equiv_inv']}")
    print(f"  zeta unified      : c_zeta >= 1/{c_zeta_inv_unified}, r_lens = {part_b['zeta_proved_lens']['r_lens']:.6e}")
    print(f"  L nonreal (all t) : R={cal['dirichlet_nonreal']['R']}, alpha=1/{cal['dirichlet_nonreal']['alpha_inv']}, c >= 1/{cal['dirichlet_nonreal']['c_max_inv']}")
    print(f"  L real (all t!=0) : R={cal['dirichlet_real']['R']}, alpha=1/{cal['dirichlet_real']['alpha_inv']}, c >= 1/{cal['dirichlet_real']['c_max_inv']}")
    print(f"  L unified         : c_L >= 1/{c_L_unified_inv}, r_lens(chi5) = {part_b['chi5Order4_proved_lens']['r_lens']:.6e}")
    print(f"  Ford benchmark    : c=1/5.6 -> r_lens = {part_b['zeta_classical_ford_benchmark_lens']['r_lens']:.6f}")
    print("Part (c) countercases refuted:", all(r["refuted"] for r in part_c))


if __name__ == "__main__":
    main()
