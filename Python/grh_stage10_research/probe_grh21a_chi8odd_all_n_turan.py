#!/usr/bin/env python3
"""
Pure-stdlib (decimal) pre-flight probe for GRH21-A:
Unconditional ALL-n (forall n : Nat) Degree-2 Turan-Jensen Hyperbolicity
for Dirichlet L(s, chi_{-8}) (conductor D = 8, odd, RH-GUARD-13!).
"""
import math
from decimal import Decimal, getcontext

getcontext().prec = 50


def dec_pi():
    # Machin formula to 50 digits
    def atan(inv_x):
        inv_x = Decimal(inv_x)
        term = Decimal(1) / inv_x
        total = term
        inv_x2 = inv_x * inv_x
        k = 1
        while True:
            term = -term / inv_x2
            delta = term / (2 * k + 1)
            if delta == 0:
                break
            total += delta
            k += 1
        return total
    return 4 * (4 * atan(5) - atan(239))


PI = dec_pi()
PI_F = math.pi


def chi8_odd(n):
    r = n % 8
    if r == 1 or r == 3:
        return 1
    if r == 5 or r == 7:
        return -1
    return 0


def phi_and_derivs_float(u, K=12):
    """Return Phi(u), Phi'(u), Phi''(u), L'(u), L''(u) for charPolyaKernel 8 chi8OddZ .odd1.
    Formula: sum_{k>=1} chi(k) * k * exp(3/2 * u - (pi/8) * k^2 * exp(2u)) (up to positive constant 2).
    """
    e2u = math.exp(2.0 * u)
    e15u = math.exp(1.5 * u)
    x = (PI_F / 8.0) * e2u
    s0 = s1 = s2 = 0.0
    for k in range(1, K + 1):
        c = chi8_odd(k)
        if c == 0:
            continue
        xk2 = x * k * k
        if xk2 > 700.0:
            break
        w = c * k * e15u * math.exp(-xk2)
        d1 = 1.5 - 2.0 * xk2
        d2 = d1 * d1 - 4.0 * xk2
        s0 += w
        s1 += w * d1
        s2 += w * d2
    L1 = s1 / s0
    L2 = (s2 * s0 - s1 * s1) / (s0 * s0)
    return s0, s1, s2, L1, L2


def phi_dec(u, K=15):
    e2u = (Decimal(2) * u).exp()
    e15u = (Decimal("1.5") * u).exp()
    x = (PI / Decimal(8)) * e2u
    total = Decimal(0)
    for k in range(1, K + 1):
        c = chi8_odd(k)
        if c == 0:
            continue
        xk2 = x * Decimal(k * k)
        if xk2 > Decimal(140):
            break
        total += Decimal(c * k) * e15u * (-xk2).exp()
    return total


def simpson_moments(n_max, B=3.6, N=600, u_start=0.0):
    """High-precision Decimal composite Simpson for M_n = int_{u_start}^B u^{2n} Phi(u) du."""
    a = Decimal(str(u_start))
    b = Decimal(str(B))
    h = (b - a) / Decimal(2 * N)
    moms = [Decimal(0)] * (n_max + 1)
    for i in range(2 * N + 1):
        u = a + h * Decimal(i)
        w = Decimal(1) if (i == 0 or i == 2 * N) else (Decimal(4) if i % 2 == 1 else Decimal(2))
        ph = phi_dec(u)
        u2 = u * u
        pw = Decimal(1)
        for k in range(n_max + 1):
            moms[k] += w * pw * ph
            pw *= u2
    scale = h / Decimal(3)
    return [m * scale for m in moms]


def main():
    print("=== GRH21-A PROBE: d = -8 (chi8Odd, RH-GUARD-13) ===")
    print("1. Kernel profile Phi(u), L'(u), L''(u), -L''(u)/exp(2u):")
    u_star = None
    min_phi_01 = 1e9
    for idx in range(0, 260, 5):
        u = idx / 100.0
        p0, p1, p2, L1, L2 = phi_and_derivs_float(u)
        if u <= 1.0:
            min_phi_01 = min(min_phi_01, p0)
        if u_star is None and L2 < 0:
            u_star = u
        if idx % 20 == 0 or (40 <= idx <= 90 and idx % 5 == 0):
            ratio_seam = (-L1) / (-L2) if L2 < 0 else float("nan")
            print(f"  u={u:4.2f}: Phi={p0:11.4e}  L'={L1:10.4f}  L''={L2:10.4f}  -L''/e^(2u)={-L2/math.exp(2*u):8.5f}  (-L')/(-L'')={ratio_seam:7.4f}")
    print(f"  => First L''(u) < 0 at u_* ~ {u_star:.2f}; min Phi on [0,1] = {min_phi_01:.6f}")

    # Fine search for exact L''(u) = 0 root
    lo, hi = 0.0, 1.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if phi_and_derivs_float(mid)[4] > 0:
            lo = mid
        else:
            hi = mid
    print(f"  => Exact inflection root L''(u_*) = 0 at u_* = {0.5*(lo+hi):.10f}")

    # Check min of -L''(u)/exp(2u) for u >= u0 across candidate u0 values
    print("\n2. Candidate cutoffs u0 for tail log-concavity -L''(u) >= c_lo * exp(2u):")
    for u0 in [0.40, 0.45, 0.50, 0.55, 0.60, 0.70, 0.80, 0.90, 1.00]:
        us = [u0 + j * 0.01 for j in range(200) if u0 + j * 0.01 <= 2.30]
        c_lo = min(-phi_and_derivs_float(u)[4] / math.exp(2 * u) for u in us)
        c_hi = max(-phi_and_derivs_float(u)[4] / math.exp(2 * u) for u in us)
        L1_0 = phi_and_derivs_float(u0)[3]
        L2_0 = phi_and_derivs_float(u0)[4]
        seam = (-L1_0) / (-L2_0)
        print(f"  u0={u0:4.2f}: c_lo={c_lo:.5f}, c_hi={c_hi:.5f}, L'(u0)={L1_0:.4f}, L''(u0)={L2_0:.4f}, (-L')/(-L'')={seam:.4f}")

    # Compute exact moments M_0..M_45 and check Turan ratio & tail-split!
    print("\n3. Exact Turan ratios R_n = gamma_n gamma_{n+2} / gamma_{n+1}^2 = ((2n+1)/(2n+3)) * (M_n M_{n+2} / M_{n+1}^2):")
    n_max = 46
    M_full = simpson_moments(n_max, B=3.6, N=400, u_start=0.0)
    u0_test = 0.70
    M_tail = simpson_moments(n_max, B=3.6, N=400, u_start=u0_test)

    for n in list(range(0, 22)) + [25, 30, 35, 40, 44]:
        rat_M = float(M_full[n] * M_full[n + 2] / (M_full[n + 1] ** 2))
        R_n = ((2 * n + 1) / (2 * n + 3)) * rat_M
        margin = 1.0 - R_n
        rat_tail = float(M_tail[n] * M_tail[n + 2] / (M_tail[n + 1] ** 2))
        R_tail = ((2 * n + 1) / (2 * n + 3)) * rat_tail
        eps_pre = float((M_full[n] - M_tail[n]) / M_tail[n])
        print(f"  n={n:2d}: M_rat={rat_M:.8f}  R_n={R_n:.8f}  margin={margin:9.3e}  | u0=0.70: R_tail={R_tail:.8f}  pre/tail={eps_pre:9.3e}")

    # Check direct Brascamp-Lieb + prefix bound for candidate u0!
    print("\n4. Analytic Tail Cutoff N0 Estimate via Tail-Split + Brascamp-Lieb on [u0, infty):")
    # On [u0, infty), let t = u - u0 >= 0; wait: M_tail(n) = int_{u0}^infty u^{2n} Phi(u) du.
    # For log-concave density exp(2n log u + L(u)) on (u0, infty):
    #   -(2n log u + L(u))'' = 2n / u^2 + (-L''(u)) >= 2n / u^2 + c_lo * exp(2u)
    # By Brascamp-Lieb on (u0, infty) for g(u) = log u (g'(u) = 1/u):
    #   Var(log u) <= E[ (1/u)^2 / (2n/u^2 + c_lo e^{2u}) ] <= 1 / (2n + c_lo u0^2 e^{2u0}) !!
    # WAIT A SECOND!! CHECK THAT FORMULA!!
    # Let f(u) = (2n) log u + L(u) on (u0, infty).
    # Then -f''(u) = 2n/u^2 + (-L''(u)) >= 2n/u^2 + c_lo e^{2u} > 2n/u^2.
    # Wait: by Brascamp-Lieb MGF (BrascampLiebMGFEngine) for X = log u on (u0, infty),
    #   log(M_tail(n+2)/M_tail(n+1)) - log(M_tail(n+1)/M_tail(n)) = int_0^2 int_0^2 Var_{n + (s+t)/2}(log u) ds dt
    #   Wait: g(u) = 2 log u has g'(u) = 2/u, so g'(u)^2 / (-f''(u)) = (4/u^2) / (2n/u^2 + (-L''(u))) = 4 / (2n + u^2 (-L''(u))) !!
    # OH!! MY!! GOD!!
    # LOOK AT THAT DENOMINATOR:
    #   4 / (2n + u^2 * c_lo * exp(2u)) <= 4 / (2n + c_lo * u0^2 * exp(2 u0))  UNIFORMLY FOR ALL u >= u0 !!
    # WAIT A SECOND!! IS THAT TRUE?!
    # Check:
    #   log(M_tail(n) M_tail(n+2) / M_tail(n+1)^2)
    #     = int_0^1 int_0^1 Var_{t = 2n + 2s + 2r}(2 log u) ds dr   (Wait: d/dt log M(t) = E_t[log u], d^2/dt^2 = Var_t(log u)!)
    #   Let F(t) = log( int_{u0}^infty u^t Phi(u) du ).
    #   Then F''(t) = Var_t(log u) <= E_t[ (1/u)^2 / (t/u^2 + c_lo e^{2u}) ] = E_t[ 1 / (t + c_lo u^2 e^{2u}) ]
    #                               <= 1 / (t + c_lo * u0^2 * exp(2 u0))  FOR EVERY u >= u0 !!
    #   Now integrate twice from 2n to 2n+4:
    #     log(M_tail(n) M_tail(n+2) / M_tail(n+1)^2) = F(2n+4) - 2 F(2n+2) + F(2n)
    #       = int_0^2 int_0^2 F''(2n + r + s) dr ds
    #       <= 4 / (2n + c_lo * u0^2 * exp(2 u0)) !!
    #   Compare with log((2n+3)/(2n+1)) >= 2 / (2n+2) = 1 / (n+1) !!
    #   WAIT: 4/(2n + K) vs 2/(2n+2):
    #     4 / (2n + K) < 2 / (2n+2)  IFF  2n + 4 < K  (NO! 4/(2n+K) ~ 2/n while 2/(2n+2) ~ 1/n!!)
    #   AHA! Good thing we checked the factor of 2!
    #   For u >= u0, u^2 e^{2u} grows with u! The mode u_n satisfies 2n/u_n ~ -L'(u_n) ~ (pi/4) e^{2 u_n},
    #   so u_n^2 e^{2 u_n} ~ (8/pi) n u_n ~ (4/pi) n log n >> 2n !!
    #   Wait: even SIMPLER! We only need:
    #     E_t[ 1 / (t + c_lo u^2 e^{2u}) ] <= 1 / (2.5 * t)  (i.e. c_lo u^2 e^{2u} >= 1.5 t on the main mass!)
    #   Let's check the EXACT value of 4 * E[1/(2n + c_lo u^2 e^{2u})] and how small u_cut makes c_lo u^2 e^{2u} >= 3 * 2n!
    for u0 in [0.45, 0.50, 0.60, 0.70, 0.80]:
        us = [u0 + j * 0.01 for j in range(200) if u0 + j * 0.01 <= 2.30]
        c_lo = min(-phi_and_derivs_float(u)[4] / math.exp(2 * u) for u in us)
        print(f"  u0={u0:.2f}, c_lo={c_lo:.5f}, c_lo*u0^2*e^(2u0)={c_lo*u0*u0*math.exp(2*u0):.4f}")
        for n in [4, 6, 8, 10, 12, 15, 20, 25, 30]:
            num = den = 0.0
            for j in range(1, 1000):
                u = u0 + j * 0.002
                if u > 2.45:
                    break
                w = (u ** (2 * n)) * phi_and_derivs_float(u)[0]
                den += w
                num += w / (2 * n + c_lo * u * u * math.exp(2 * u))
            bl_4 = 4.0 * (num / den)
            turan_log = math.log((2 * n + 3) / (2 * n + 1))
            print(f"    n={n:2d}: 4*E_BL = {bl_4:.6f}  vs  log((2n+3)/(2n+1)) = {turan_log:.6f}  ratio={bl_4/turan_log:.4f}")


if __name__ == "__main__":
    main()
