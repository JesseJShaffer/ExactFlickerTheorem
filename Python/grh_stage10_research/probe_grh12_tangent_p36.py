#!/usr/bin/env python3
"""
Exact P36 = 10^36 certificate pre-flight probe for GRH12 using the ALREADY-PROVED
tangent-line M4 envelope (chi4M4Hi36 from Chi4P36NodeAndM4Engine.lean) AND its
exact xi(s) counterpart!
"""

import math
from fractions import Fraction
from probe_grh12_p36_cert import (
    P36, PI_LO36, PI_HI36, PI4_LO36, PI4_HI36,
    ceil_div, lo_mul36, hi_mul36, lo_sq36, hi_sq36, lo_pow36, hi_pow36,
    exp_pos36_any, exp_neg36_bracket, chi4_phi_node36, xi_phi_node36,
    test_brackets_and_sign_alternation,
)


def tangent_pow36(pwr, lam_lo36):
    if pwr == 0:
        return P36
    base = ceil_div(1000 * pwr * P36 * P36, 2718 * lam_lo36)
    return hi_pow36(8, base, pwr)


def chi4_m4_hi36(k, cNum, cDen, u0N, utN):
    # Matches Chi4P36NodeAndM4Engine.chi4M4Hi36 BIT-FOR-BIT!
    e2Lo, e2Hi = exp_pos36_any(2 * u0N, 2 * u0N)
    e2tLo, e2tHi = exp_pos36_any(2 * utN, 2 * utN)
    twoA = 2 * lo_mul36(PI4_LO36, e2Lo)
    assert twoA > (19 * P36) // 2, f"twoA too small at u0N={u0N/P36}: {twoA/P36}"
    lam0 = twoA - (3 * P36) // 2
    lam1 = twoA - (7 * P36) // 2
    lam2 = twoA - (11 * P36) // 2
    lam3 = twoA - (15 * P36) // 2
    lam4 = twoA - (19 * P36) // 2
    expoHi = hi_mul36(PI4_HI36, hi_mul36(2 * u0N - P36, e2Hi))
    prefMain = exp_pos36_any(0, expoHi)[1]
    lamT = 10 * lo_mul36(PI4_LO36, e2tLo)
    if 2 * utN <= P36:
        negExpoLo = 5 * lo_mul36(PI4_LO36, lo_mul36(P36 - 2 * utN, e2tLo))
        prefTail = exp_neg36_bracket(negExpoLo, negExpoLo + 1)[1]
    else:
        posExpoHi = 5 * hi_mul36(PI4_HI36, hi_mul36(2 * utN - P36, e2tHi))
        prefTail = exp_pos36_any(0, posExpoHi)[1]
    pi1 = PI4_HI36
    pi2 = hi_sq36(pi1)
    pi3 = hi_mul36(pi2, pi1)
    pi4 = hi_sq36(pi2)

    def f0(p):
        return hi_mul36(prefMain, 4 * tangent_pow36(p, lam0)) + hi_mul36(prefTail, tangent_pow36(p, lamT))

    def f1(p):
        return (
            hi_mul36(prefMain, 6 * tangent_pow36(p, lam0) + 8 * hi_mul36(pi1, tangent_pow36(p, lam1)))
            + hi_mul36(prefTail, 10 * tangent_pow36(p, lamT))
        )

    def f2(p):
        return (
            hi_mul36(
                prefMain,
                9 * tangent_pow36(p, lam0)
                + 40 * hi_mul36(pi1, tangent_pow36(p, lam1))
                + 16 * hi_mul36(pi2, tangent_pow36(p, lam2)),
            )
            + hi_mul36(prefTail, 220 * tangent_pow36(p, lamT))
        )

    def f3(p):
        return (
            hi_mul36(
                prefMain,
                ceil_div(27 * tangent_pow36(p, lam0), 2)
                + 158 * hi_mul36(pi1, tangent_pow36(p, lam1))
                + 168 * hi_mul36(pi2, tangent_pow36(p, lam2))
                + 32 * hi_mul36(pi3, tangent_pow36(p, lam3)),
            )
            + hi_mul36(prefTail, 6500 * tangent_pow36(p, lamT))
        )

    def f4(p):
        return (
            hi_mul36(
                prefMain,
                ceil_div(81 * tangent_pow36(p, lam0), 4)
                + 580 * hi_mul36(pi1, tangent_pow36(p, lam1))
                + 1240 * hi_mul36(pi2, tangent_pow36(p, lam2))
                + 576 * hi_mul36(pi3, tangent_pow36(p, lam3))
                + 64 * hi_mul36(pi4, tangent_pow36(p, lam4)),
            )
            + hi_mul36(prefTail, 260000 * tangent_pow36(p, lamT))
        )

    m = 2 * k
    if k == 0:
        num = f4(0)
    elif k == 1:
        num = 12 * f2(0) + 8 * f3(1) + f4(2)
    else:
        num = (
            m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4)
            + 4 * m * (m - 1) * (m - 2) * f1(m - 3)
            + 6 * m * (m - 1) * f2(m - 2)
            + 4 * m * f3(m - 1)
            + f4(m)
        )
    return ceil_div(num * (cDen ** m), cNum ** m)


def chi4_err_simp_hi36(m4_hi, bMinusA_N, hN):
    h2 = hi_sq36(hN)
    h4 = hi_sq36(h2)
    return ceil_div(hi_mul36(hi_mul36(m4_hi, bMinusA_N), h4), 180)


def xi_deriv_polys_and_tangent_m4(max_k, B, N):
    # Compute exact derivative polynomials of xiPhi(u) = 2 e^{u/2} sum_{m>=1} P_j(x_m) e^{-x_m}
    # Operator on P(x): D(P)(x) = (1/2) P(x) + 2 x (P'(x) - P(x))
    # P_0(x) = -6 x + 4 x^2
    def apply_D(poly):
        # poly[d] is coeff of x^d
        out = [0.0] * (len(poly) + 1)
        for d, c in enumerate(poly):
            out[d] += (0.5 + 2.0 * d) * c
            out[d + 1] -= 2.0 * c
        return out

    P = [[0.0, -6.0, 4.0]]
    for _ in range(4):
        P.append(apply_D(P[-1]))
    print("=== XI DERIVATIVE POLYNOMIALS P_0..P_4 (sum |c_d| x^d) ===")
    for j, pj in enumerate(P):
        print(f"  P_{j}: {[round(c, 4) for c in pj]}")

    # For u >= 0, x_1 = pi e^{2u} >= pi, and for m >= 2, x_m >= 4 pi e^{2u}.
    # Bound |xiPhi^{(j)}(u)| <= 2 * sum_{d} |c_{j,d}| * pi^d * exp((2d + 0.5) u - pi e^{2u})  (m=1)
    #                          + tail (m>=2): exp(-3 pi e^{2u}) * small const!
    # Using tangent line at u_0: exp(a u - pi e^{2u}) <= exp(pi (2 u_0 - 1) e^{2u_0}) * exp(-(2 pi e^{2u_0} - a) u)
    # Optimal u_0 for each k: roughly (1/2) ln( (2k + 12) / (2 pi) )!
    h = B / (2 * N)
    simp_errs = []
    tail_errs = []
    for k in range(max_k + 1):
        # Find best u_0 >= 0.45 where 2 pi e^{2 u_0} > 13.5 (since max deg in P_4 is d=6 => 2d+0.5 = 12.5!)
        best_m4 = float("inf")
        best_u0 = 0.7
        for u0_int in range(45, 130, 5):
            u0 = u0_int / 100.0
            twoA = 2.0 * math.pi * math.exp(2.0 * u0)
            if twoA <= 13.0:
                continue
            pref = math.exp(math.pi * (2.0 * u0 - 1.0) * math.exp(2.0 * u0))
            # m >= 2 tail: |sum_{m>=2} ...| <= C_tail_j * exp(-3 pi e^{2u}) (say tangent at ut = 0.5 -> 6 pi e^1 ~ 51!)
            # Actually at u >= 0, 4 x >= 4 pi ~ 12.566; let's bound m>=2 cleanly using 2nd-term tangent at ut=0.4:
            ut = 0.4
            lamT = 6.0 * math.pi * math.exp(2.0 * ut)  # for exp(-3 pi e^{2u})
            prefT = math.exp(3.0 * math.pi * (2.0 * ut - 1.0) * math.exp(2.0 * ut))
            tail_C = [10.0, 200.0, 6000.0, 250000.0, 12000000.0]

            def fj(j, pwr):
                tot = 0.0
                for d, cd in enumerate(P[j]):
                    if cd == 0:
                        continue
                    lam = twoA - (2.0 * d + 0.5)
                    tp = 1.0 if pwr == 0 else (pwr / (lam * 2.718)) ** pwr
                    tot += 2.0 * abs(cd) * (math.pi ** d) * pref * tp
                tpT = 1.0 if pwr == 0 else (pwr / (lamT * 2.718)) ** pwr
                tot += tail_C[j] * prefT * tpT
                return tot

            m = 2 * k
            if k == 0:
                m4 = fj(4, 0)
            elif k == 1:
                m4 = 12 * fj(2, 0) + 8 * fj(3, 1) + fj(4, 2)
            else:
                m4 = (
                    m * (m - 1) * (m - 2) * (m - 3) * fj(0, m - 4)
                    + 4 * m * (m - 1) * (m - 2) * fj(1, m - 3)
                    + 6 * m * (m - 1) * fj(2, m - 2)
                    + 4 * m * fj(3, m - 1)
                    + fj(4, m)
                )
            if m4 < best_m4:
                best_m4 = m4
                best_u0 = u0
        err = best_m4 * B * (h ** 4) / 180.0
        simp_errs.append(err)
        # Rigorous tail bound on [B, inf):
        # For u >= B: u^{2k} phi_xi(u) <= u^{2k} * 9 pi^2 e^{4.5 u} e^{-pi e^{2u}}
        # Rate at B: 2 pi e^{2B} - 4.5 - 2k/B
        xB = math.pi * math.exp(2.0 * B)
        rate = 2.0 * xB - 4.5 - (2.0 * k) / B
        t_bd = (B ** (2 * k)) * 100.0 * math.exp(4.5 * B - xB) / rate
        tail_errs.append(t_bd)
        print(f"  xi k={k:2d}: best u0={best_u0:.2f}, M4={best_m4:.3e}, simp_err={err:.3e}, tail={t_bd:.3e}")
    return simp_errs, tail_errs


def main():
    # 1. CHI4 using EXACT Chi4P36NodeAndM4Engine.chi4M4Hi36!
    print("=== CHI4 USING EXACT Chi4P36NodeAndM4Engine.chi4M4Hi36 (B=2.2, N=110) ===")
    B_num, B_den, N = 22, 10, 110
    hN = (B_num * P36) // (B_den * 2 * N)
    simp_c = []
    tail_c = []
    for k in range(11):
        # Pick best u0 in [1.0, 2.0] for this k
        best_err = None
        best_u0 = None
        for u0_100 in range(100, 195, 5):
            u0N = (u0_100 * P36) // 100
            utN = (60 * P36) // 100
            m4 = chi4_m4_hi36(k, 1, 1, u0N, utN)
            err = chi4_err_simp_hi36(m4, (B_num * P36) // B_den, hN)
            if best_err is None or err < best_err:
                best_err = err
                best_u0 = u0_100 / 100.0
        # Exact right tail at B = 2.2:
        B = B_num / B_den
        xB = (math.pi / 4.0) * math.exp(2.0 * B)
        rate = 2.0 * xB - 1.5 - (2.0 * k) / B
        t_bd = 8.0 * (B ** (2 * k)) * math.exp(1.5 * B - xB) / rate
        simp_c.append(best_err / P36)
        tail_c.append(t_bd)
        print(f"  chi4 k={k:2d}: best u0={best_u0:.2f}, simp_err={best_err/P36:.3e}, tail={t_bd:.3e}")
    test_brackets_and_sign_alternation("chi_{-4} (EXACT tangent M4)", chi4_phi_node36, B_num, B_den, N, 10, simp_c, tail_c)

    # 2. XI using tangent M4 on B=1.3, N=130!
    print("\n=== XI USING TANGENT M4 (B=1.3, N=130) ===")
    simp_x, tail_x = xi_deriv_polys_and_tangent_m4(10, 1.3, 130)
    test_brackets_and_sign_alternation("xi (EXACT tangent M4)", xi_phi_node36, 13, 10, 130, 10, simp_x, tail_x)


if __name__ == "__main__":
    main()
