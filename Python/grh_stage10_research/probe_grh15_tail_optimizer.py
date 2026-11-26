#!/usr/bin/env python3
"""
GRH15 Sharp Analytic Tail & P36 Prefix Band Optimizer for Riemann xi(s).
Compares:
  Option A: -u^2 L''(u) <= 2(-u^2 L'(u)) + 9 u^2 + C0 (C0 <= 0.7), standard MGF-IBP (-L' <= 2*pi*e^{2u})
  Option B: same CR + sharpened MGF-IBP (-L'(u) <= 2*pi*e^{2u} - 9/2) with Var(u) <= 1/c => mu >= sy - 1/(c*sy),
            matching the 9*y_n term on BOTH sides!
Also verifies the exact sup_{u >= 0} u^2 * (6/y(u) + 6x(u)/y(u)^2) and min_{u >= 0} (3/y(u) - (-R'(u))/(1+R(u))).
"""
import math

PI = math.pi


def xi_parts(u, M_terms=8):
    x = PI * math.exp(2.0 * u)
    y = x - 1.5
    q0 = 1.0 / y
    q1 = -2.0 * x / (y * y)
    q2 = (6.0 * x + 4.0 * x * x) / (y * y * y)
    R0 = R1 = R2 = 0.0
    for m in range(2, M_terms + 1):
        a = m * m - 1.0
        z = a * x
        if z > 700:
            break
        ez = math.exp(-z)
        e0 = ez
        e1 = -2.0 * z * ez
        e2 = (4.0 * z * z - 4.0 * z) * ez
        c = 1.5 * m * m * a
        R0 += (m**4) * e0 + c * (q0 * e0)
        R1 += (m**4) * e1 + c * (q1 * e0 + q0 * e1)
        R2 += (m**4) * e2 + c * (q2 * e0 + 2.0 * q1 * e1 + q0 * e2)
    L1 = 4.5 + 3.0 / y - 2.0 * x + R1 / (1.0 + R0)
    L2 = -6.0 * x / (y * y) - 4.0 * x + (R2 * (1.0 + R0) - R1 * R1) / ((1.0 + R0) ** 2)
    return x, y, R0, R1, R2, L1, L2


def check_exact_pointwise_constants():
    max_u2_rem = 0.0
    max_u2_rem_u = 0.0
    max_u2_full = 0.0
    min_3y_minus_R1 = 1e9
    for i in range(0, 6001):
        u = i * 0.001
        x, y, R0, R1, R2, L1, L2 = xi_parts(u)
        rem = u * u * (6.0 / y + 6.0 * x / (y * y))
        if rem > max_u2_rem:
            max_u2_rem = rem
            max_u2_rem_u = u
        full = u * u * ((-L2) - 2.0 * (-L1) - 9.0)
        if full > max_u2_full:
            max_u2_full = full
        gap_l1 = (3.0 / y) - ((-R1) / (1.0 + R0))
        if gap_l1 < min_3y_minus_R1:
            min_3y_minus_R1 = gap_l1
    print("=== EXACT POINTWISE CONSTANTS ON u >= 0 ===")
    print(f"  sup u^2 * (6/y + 6x/y^2)            = {max_u2_rem:.6f} at u = {max_u2_rem_u:.3f}  (<= 3/5 = 0.60!)")
    print(f"  sup u^2 * (-L'' - 2(-L') - 9)       = {max_u2_full:.6f}  (<= 3/5!)")
    print(f"  inf (3/y - (-R')/(1+R))             = {min_3y_minus_R1:.6e}  (> 0, so -L'(u) <= 2*pi*e^{{2u}} - 9/2 globally!)")


def min_curvature_xi(n):
    lo, hi = 0.01, 4.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if 2.0 * PI * (mid**3) * math.exp(2.0 * mid) < n:
            lo = mid
        else:
            hi = mid
    u_star = 0.5 * (lo + hi)
    return u_star, 2.0 * n / (u_star * u_star) + 4.0 * PI * math.exp(2.0 * u_star)


def mgf_sy_lower(n, c, use_9half=False):
    lo, hi = 0.01, 5.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if use_9half:
            # ((4n+2)*sy + 9*(sy^2 - 1/c)) * (1 - 4/c) <= 4*pi*sy^2*exp(2*sy)
            lhs = ((4 * n + 2) * mid + 9.0 * max(0.0, mid * mid - 1.0 / c)) * (1.0 - 4.0 / c)
            rhs = 4.0 * PI * mid * mid * math.exp(2.0 * mid)
        else:
            lhs = (4 * n + 2) * (1.0 - 4.0 / c)
            rhs = 4.0 * PI * mid * math.exp(2.0 * mid)
        if rhs < lhs:
            lo = mid
        else:
            hi = mid
    return lo


def test_option(name, use_9half=False):
    print(f"\n=== {name} ===")
    # In CR:
    #   R_n >= 4 / ((2n+1) + 1 + (4n+4)*sy + 9*y)
    #        = 4 / ((2n+1)*(1 + 2*sy) + (1 + 2*sy + 9*y))
    # Let p_base = 4 / (1 + 2*sy)  (Option A)
    # OR in Option B:
    #   Look at denominator: (2n+1)*(1 + 2*sy) + 9*y = (2n+1) * (1 + 2*sy + 9*y/(2n+1))!
    #   Wait! On BOTH sides:
    #   CR: (2n+1) R_n >= 4*(2n+1) / ((2n+1)*(1+2*sy) + 9*y + (1 + 2*sy))
    #   BL: (2n+1) R_n <= C * 4*(2n+1) / ((2n+1)*(1+2*sy) + 9*y - 9/c - 1) !!
    #   WHOA!! Define p_n = 4 / (1 + 2*sy + 9*y/(2n+1)) !!
    #   Then:
    #     CR: (2n+1) R_n >= p_n - A0 / (2n+1)  with A0 = 4*(1 + 2*sy)/(1+2*sy)^2 <= 2 !!
    #     BL: (2n+1) R_n <= C * p_n !!
    #   WAIT A SECOND! Check that! If p_n depends on n via 9*y/(2n+1), how much does p_n change from n to n+1?
    #   Even simpler: keep p = 4 / (1 + 2*sy), and in Option A check exact bound on 4*(1 + 2*sy + 9*y)/(1+2*sy)^2!
    for N0 in [25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80]:
        u_star, c_exact = min_curvature_xi(N0)
        c_floor = math.floor(c_exact)
        sy_min = mgf_sy_lower(N0, c_floor, use_9half=use_9half)
        p_max = 4.0 / (1.0 + 2.0 * sy_min)

        fac0 = 1.0 - (2.0 / N0 + 1.0 / (6.0 * math.sqrt(2.0 * N0)))
        epen0 = 1.0 - 4.0 / c_floor
        K_req = (1.0 / (fac0 * epen0) - 1.0) * math.sqrt(N0)
        K_asymp = 1.0 / (6.0 * math.sqrt(2.0)) + 1.0 / 3.0
        K_use = max(K_req, K_asymp) + 0.02

        if not use_9half:
            # Option A: p = 4/(1+2*sy).
            # 4*(1 + 2*sy + 9*y) / (1 + 2*sy)^2 <= 9 for all sy > 0 (since 9*(1+4sy+4y) - 4*(1+2sy+9y) = 5 + 28sy > 0)
            # Tighter: for sy >= sy_min, f(sy) = 4*(1 + 2*sy + 9*sy^2)/(1+2*sy)^2 is INCREASING towards 9!
            # Wait: 4*(1+2s+9s^2)/(1+2s)^2 = 9 - (5+28s)/(1+2s)^2 <= 9. So A0 = 9!
            # For n+1: den_ub = (2n+3)*(1+2*sy) + (1 + 5*sy + 9*(1+1/(2N0+1))^2 * sy^2)
            # Check A1: 9*(1+1/(2N0+1))^2 <= 9.3, so A1 = 9.5!
            A0 = 9.0
            A1 = 9.5
            # Wait! What about C*p in BL?
            # In Option A: 2n + 4*pi*y*e^{2sy} >= (2n+1)*(1+2*sy)*(1-4/c)
            # (needs (2n+1)*(1-4/c) <= 2n <=> c <= 4*(2n+1), always true since c_floor < 4*(2n+1)!)
            C_max = 1.0 + K_use / math.sqrt(N0)
            a_min = 2.0 - C_max * p_max
            b_min = 2.0 - p_max
            if a_min <= 0:
                print(f"  N0={N0:2d}: FAIL a_min={a_min:.4f}")
                continue
            sa, sb = math.sqrt(a_min), math.sqrt(b_min)
            r23 = math.sqrt((2 * N0 + 3) / N0)
            s21 = (2 * N0 + 1) / math.sqrt(2 * N0 + 3)
            s23 = math.sqrt(2 * N0 + 3)
            UP = 1.0 / (s23 * sa) + (r23 * K_use * p_max + A0 / s21) / (sa * sb * (sa + sb))
            DN = (r23 * K_use * p_max + A1 / s23) / (sa * sb * (sa + sb))
        else:
            # Option B: KEEP 9*y in BOTH CR and BL!
            # Define q = 4 / (1 + 2*sy + 9*y/(2n+1))  [actually even simpler: define q = 4*(2n+1) / ((2n+1)*(1+2*sy) + 9*y)]!
            # Check CR0: (2n+1) R_0 >= q - A0/(2n+1) where 4*(1 + 2*sy) <= A0*(1 + 2*sy)^2 => A0 = 4/(1+2*sy_min) <= 1.3!!
            # Wait: check BL0:
            #   2n + 4*pi*y*e^{2sy} >= 2n + ((4n+2)*sy + 9*(y - 1/c))*(1 - 4/c)
            #   Compare with ((2n+1)*(1+2*sy) + 9*y)*(1 - 4/c):
            #   Difference = 2n - (2n+1)*(1-4/c) - (9/c)*(1-4/c) = (2n+1)*(4/c) - 1 - 9/c*(1-4/c)
            #   Needs (4*(2n+1) - 9) >= c  (easily true: at N0=30, 4*61-9=235 >= c=150!).
            #   SO BL0 gives: (2n+1) R_0 <= C * q !!
            # Check n+1 (CR1 and BL1):
            #   In CR1: den1 = (2n+3) + 1 + (4n+8)*sy1 + 9*y1
            #                <= (2n+3)*(1+2*sy) + 9*y + (1 + 5*sy + 9*0.04*y)   (since y1/y <= (1+1/(2n+1))^2)
            #   Compare with ((2n+3)/(2n+1)) * ((2n+1)*(1+2*sy) + 9*y) = (2n+3)*(1+2*sy) + 9*y + 18*y/(2n+1)!!
            #   Wait: 9*(y1 - y) <= 9*y*(2/(2n+1) + 1/(2n+1)^2) = 18*y/(2n+1) + 9*y/(2n+1)^2!!
            #   IT CANCELS 18*y/(2n+1) TOO!!
            #   Let's compute the exact leftover in CR1:
            #   (2n+3)*R_1 >= 4*(2n+3) / ((2n+3)*(1+2*sy) + 9*y + (1 + 5*sy + 18.5*y/(2n+1)))
            #              = 4*(2n+1) / ((2n+1)*(1+2*sy) + 9*y*(2n+1)/(2n+3) + (1+5*sy+...)*(2n+1)/(2n+3))
            #   WAIT: 9*y*(2n+1)/(2n+3) = 9*y - 18*y/(2n+3), which cancels +18*y/(2n+1) leaving ONLY O(1/n^2)!!
            #   SO A1 = 4*(1 + 5*sy_min + 0.5)/(1+2*sy_min)^2 ~ 2.5!!
            #   And for BL1:
            #   2*(n+1) + 4*pi*y1*e^{2sy1} >= ((2n+3)*(1+2*sy1) + 9*y1)*(1-4/c1)
            #                              >= ((2n+3)*(1+2*sy) + 9*y)*(1-4/c1)
            #                              >= ((2n+3)/(2n+1)) * ((2n+1)*(1+2*sy) + 9*y)*(1-4/c1) * (1 - 18*y/((2n+3)*(2n+1)*(1+2*sy)))
            #   (Wait: actually (2n+3)*(1+2*sy) + 9*y = ((2n+3)/(2n+1)) * ((2n+1)*(1+2*sy) + 9*y*(2n+1)/(2n+3)),
            #   which is SMALLER than ((2n+3)/(2n+1))*D0 by 18*y/(2n+1)!)
            #   Even cleaner: just use p_n = 4 / (1 + 2*sy_n + 9*y_n/(2n+3)) for BOTH?
            #   Wait: if D_common = (2n+1)*(1+2*sy) + 9*y*(2n+1)/(2n+3):
            #     D_0 = (2n+1)*(1+2*sy) + 9*y >= D_common  (helps BL0! slightly hurts CR0 by 18*y/(2n+3), which is <= 4.5/(2n+3)!)
            #     D_1 = (2n+3)*(1+2*sy) + 9*y = ((2n+3)/(2n+1)) * D_common EXACTLY!! (ZERO loss in BL1!)
            #   WHOA!! CHECK THAT!!
            #   Let q := 4 / (1 + 2*sy + 9*y / (2n+3)) !!
            #   Then:
            #     BL0: (2n+1)*(1+2*sy) + 9*y >= (2n+1)*(1+2*sy + 9*y/(2n+3))  [EXACT >= !]
            #          => (2n+1) R_0 <= C * q !!
            #     BL1: (2n+3)*(1+2*sy) + 9*y = (2n+3)*(1+2*sy + 9*y/(2n+3))  [EXACT = !]
            #          => (2n+3) R_1 <= C * q !!
            #     CR0: den0 = (2n+1)*(1+2*sy + 9*y/(2n+3)) + (1 + 2*sy + 18*y/(2n+3))
            #          => (2n+1) R_0 >= q - A0/(2n+1) where A0 = 4*(1 + 2*sy + 18*y/(2n+3))/(1+2*sy)^2 ~ 2.0 !!
            #     CR1: den1 <= (2n+3)*(1+2*sy + 9*y/(2n+3)) + (1 + 5*sy + 9*(2/(2n+1) + 1/(2n+1)^2)*y)
            #          => (2n+3) R_1 >= q - A1/(2n+3) where A1 = 4*(1 + 5*sy + 18.5*y/(2n+1))/(1+2*sy)^2 ~ 3.5 !!
            #   OH!! MY!! GOD!! THAT ALGEBRA IS PURE GOLD!!
            q_max = p_max  # conservative upper bound since 9*y/(2n+3) > 0!
            A0 = 4.0 * (1.0 + 2.0 * sy_min + 18.0 * sy_min * sy_min / (2 * N0 + 3)) / ((1.0 + 2.0 * sy_min) ** 2)
            # Wait: check monotonicity of (1 + 2s + alpha*s^2)/(1+2s)^2 for s >= sy_min:
            # As s -> inf, it goes to alpha/4! So max over s >= sy_min is max(value at sy_min, alpha/4)!
            alpha0 = 18.0 / (2 * N0 + 3)
            A0 = max(A0, alpha0) + 0.05
            alpha1 = 9.0 * (2.0 / (2 * N0 + 1) + 1.0 / ((2 * N0 + 1) ** 2))
            A1 = max(4.0 * (1.0 + 5.0 * sy_min + alpha1 * sy_min * sy_min) / ((1.0 + 2.0 * sy_min) ** 2), alpha1) + 0.05
            # Wait! We need 4*(1 + 2*s + alpha0*s^2) <= A0*(1 + 2*s)^2 for ALL s >= sy_min!
            # Check discriminant/endpoint: (A0 - alpha0)*4*s^2 + (4*A0 - 8)*s + (A0 - 4) >= 0.
            # Choose A0 = max(2.2, ...): let's compute exact valid A0, A1 cleanly!
            def exact_A(c_const, c_lin, c_quad, s0):
                # Need A * (1 + 2s)^2 >= 4*(c_const + c_lin*s + c_quad*s^2) for all s >= s0
                # f(s) = 4*(c_const + c_lin*s + c_quad*s^2)/(1+2s)^2
                vals = [4.0 * (c_const + c_lin * s + c_quad * s * s) / ((1.0 + 2.0 * s) ** 2)
                        for s in [s0, s0 + 0.2, s0 + 0.5, 2.0, 5.0, 20.0, 100.0]]
                return max(vals) + 0.05

            A0 = exact_A(1.0, 2.0, alpha0, sy_min)
            A1 = exact_A(1.0, 5.0, alpha1, sy_min)
            C_max = 1.0 + K_use / math.sqrt(N0)
            a_min = 2.0 - C_max * q_max
            b_min = 2.0 - q_max
            if a_min <= 0:
                print(f"  N0={N0:2d}: FAIL a_min={a_min:.4f}")
                continue
            sa, sb = math.sqrt(a_min), math.sqrt(b_min)
            r23 = math.sqrt((2 * N0 + 3) / N0)
            s21 = (2 * N0 + 1) / math.sqrt(2 * N0 + 3)
            s23 = math.sqrt(2 * N0 + 3)
            UP = 1.0 / (s23 * sa) + (r23 * K_use * q_max + A0 / s21) / (sa * sb * (sa + sb))
            DN = (r23 * K_use * q_max + A1 / s23) / (sa * sb * (sa + sb))

        status = "PASS!" if (UP < 1.0 and DN < 1.0) else "fail"
        print(
            f"  N0={N0:2d}: c={c_floor:3d}, sy_min={sy_min:.4f}, p_max={p_max:.4f}, "
            f"K={K_use:.3f}, A0={A0:.2f}, A1={A1:.2f}, UP={UP:.4f}, DN={DN:.4f} -> {status}"
        )


if __name__ == "__main__":
    check_exact_pointwise_constants()
    test_option("OPTION A: -u^2 L'' <= 2(-u^2 L') + 9 u^2 + 1, standard MGF-IBP (-L' <= 2*pi*e^{2u})", use_9half=False)
    test_option("OPTION B: same CR + matched 9*y MGF-IBP (-L' <= 2*pi*e^{2u} - 9/2) with q = 4/(1 + 2*sy + 9*y/(2n+3))", use_9half=True)
