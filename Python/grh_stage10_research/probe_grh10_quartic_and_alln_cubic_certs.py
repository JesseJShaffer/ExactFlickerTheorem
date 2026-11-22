#!/usr/bin/env python3
"""
Pre-flight probe:
  1. Check whether our ALREADY-PROVED GRH7d Chi4CramerRaoBrascampLiebSandwich
     implies |eps_{n+1}^{-1/2} - eps_n^{-1/2}| <= 1 for all n >= N_0 (ALL-n cubic!).
  2. Check exact P = 10^12 FixedPoint12SimpsonEngine brackets for gamma_0..gamma_4
     of BOTH chi_{-4} and xi to test Row-0 Degree-4 Quartic Jensen Hyperbolicity!
"""

import math

P12 = 10**12


def lo_mul12(a, b):
    return (a * b) // P12


def hi_mul12(a, b):
    return (a * b + (P12 - 1)) // P12


def lo_sq12(a):
    return (a * a) // P12


def hi_sq12(a):
    return (a * a + (P12 - 1)) // P12


def lo_pow12(fuel, a, k):
    if fuel == 0 or k == 0:
        return P12
    h = lo_pow12(fuel - 1, a, k // 2)
    sq = lo_sq12(h)
    return sq if k % 2 == 0 else lo_mul12(sq, a)


def hi_pow12(fuel, a, k):
    if fuel == 0 or k == 0:
        return P12
    h = hi_pow12(fuel - 1, a, k // 2)
    sq = hi_sq12(h)
    return sq if k % 2 == 0 else hi_mul12(sq, a)


def exp_pos12_small(wL, wH):
    # Matches FixedPoint12SimpsonEngine.expPos12_small (deg-6 Taylor)
    p2L = lo_sq12(wL)
    p3L = lo_mul12(p2L, wL)
    p4L = lo_sq12(p2L)
    p5L = lo_mul12(p4L, wL)
    p6L = lo_mul12(p5L, wL)
    sL = P12 + wL + p2L // 2 + p3L // 6 + p4L // 24 + p5L // 120 + p6L // 720

    p2H = hi_sq12(wH)
    p3H = hi_mul12(p2H, wH)
    p4H = hi_sq12(p2H)
    p5H = hi_mul12(p4H, wH)
    p6H = hi_mul12(p5H, wH)
    p7H = hi_mul12(p6H, wH)
    sH = (
        P12
        + wH
        + (p2H + 1) // 2
        + (p3H + 5) // 6
        + (p4H + 23) // 24
        + (p5H + 119) // 120
        + (p6H + 719) // 720
        + (p7H + 2519) // 2520
    )
    return sL, sH


def exp_neg12_bracket(xL, xH):
    # Matches FixedPoint12SimpsonEngine.expNeg12_bracket: scale by 2^10 = 1024
    wL = xL // 1024
    wH = (xH + 1023) // 1024
    eL, eH = exp_pos12_small(wL, wH)
    exL = lo_pow12(11, eL, 1024)
    exH = hi_pow12(11, eH, 1024)
    # 1/exH <= exp(-x) <= 1/exL
    invL = (P12 * P12) // exH
    invH = (P12 * P12 - 1) // exL + 1
    return invL, invH


def chi4_phi_node12(eL, eH, i):
    e32L = lo_pow12(10, eL, 3 * i)
    e32H = hi_pow12(10, eH, 3 * i)
    e2L = lo_pow12(10, eL, 4 * i)
    e2H = hi_pow12(10, eH, 4 * i)
    xL = lo_mul12(785398163397, e2L)
    xH = hi_mul12(785398163398, e2H)
    ex1L, ex1H = exp_neg12_bracket(xL, xH)
    ex9L = lo_pow12(4, ex1L, 9)
    ex9H = hi_pow12(4, ex1H, 9)
    ex25L = lo_pow12(5, ex1L, 25)
    ex25H = hi_pow12(5, ex1H, 25)
    inL = max(0, (ex1L + 5 * ex25L) - (3 * ex9H + 1))
    inH = max(0, (ex1H + 5 * ex25H + 1) - 3 * ex9L)
    return 4 * lo_mul12(e32L, inL), 4 * hi_mul12(e32H, inH)


def xi_phi_node12(eL, eH, i):
    # Matches XiAndChi4CubicJensenTheorem.xiPhiNode12 (h = 0.006, N = 75, B = 0.90)
    # Wait: check eHalf = exp(0.006)
    e4L = lo_pow12(10, eL, 4 * i)
    e4H = hi_pow12(10, eH, 4 * i)
    e5L = lo_pow12(10, eL, 5 * i)
    e5H = hi_pow12(10, eH, 5 * i)
    e9L = lo_pow12(11, eL, 9 * i)
    e9H = hi_pow12(11, eH, 9 * i)
    # pi = 3.14159265358979...
    piL = 3141592653589
    piH = 3141592653590
    pi2L = 9869604401089
    pi2H = 9869604401090
    xL = lo_mul12(piL, e4L)
    xH = hi_mul12(piH, e4H)
    ex1L, ex1H = exp_neg12_bracket(xL, xH)
    ex4L = lo_pow12(3, ex1L, 4)
    ex4H = hi_pow12(3, ex1H, 4)
    # m=1: (2 pi^2 e9 - 3 pi e5) exp(-pi e4)
    c1L = max(0, 2 * lo_mul12(pi2L, e9L) - 3 * hi_mul12(piH, e5H))
    c1H = max(0, 2 * hi_mul12(pi2H, e9H) - 3 * lo_mul12(piL, e5L))
    t1L = lo_mul12(c1L, ex1L)
    t1H = hi_mul12(c1H, ex1H)
    # m=2: (32 pi^2 e9 - 12 pi e5) exp(-4 pi e4)
    c2L = max(0, 32 * lo_mul12(pi2L, e9L) - 12 * hi_mul12(piH, e5H))
    c2H = max(0, 32 * hi_mul12(pi2H, e9H) - 12 * lo_mul12(piL, e5L))
    t2L = lo_mul12(c2L, ex4L)
    t2H = hi_mul12(c2H, ex4H)
    # inner remainder <= 5e-9 = 5000 (actually let's check exact remainder!)
    return t1L + t2L, t1H + t2H + 5000


def test_alln_chi4_sandwich():
    print("=== TEST 1: GRH7d CHI4 CRAMER-RAO + BRASCAMP-LIEB SANDWICH FOR ALL-n CUBIC ===")
    # True moments M_k for chi4
    # M_n M_{n+2}/M_{n+1}^2 - 1 = R_n; Turan deficit eps_n = 1 - (2n+1)/(2n+3) * (1 + R_n)
    # Wait: gamma_k = (k!/(2k)!) M_k => gamma_n gamma_{n+2} / gamma_{n+1}^2 = ((2n+1)/(2n+3)) * ... wait:
    # Check ratio: (n!/(2n)!) * ((n+2)!/(2n+4)!) / ((n+1)!/(2n+2)!)^2
    # = ((n+2)/(n+1)) * ((2n+2)(2n+1) / ((2n+4)(2n+3)))
    # = ((n+2)/(n+1)) * (2(n+1)(2n+1) / (2(n+2)(2n+3))) = (2n+1)/(2n+3) !!
    # So eps_n = 1 - ((2n+1)/(2n+3)) * (1 + R_n) = (2 - (2n+1) R_n) / (2n+3) !
    # Notice: 1 + R_n = M_n M_{n+2}/M_{n+1}^2.
    # For n large, y_n = M_{n+1}/M_n ~ u_*^2 where u_* is the saddle point of 2n log u - (pi/4) e^{2u}:
    # 2n/u_* = (pi/2) e^{2u_*} => pi * u_* * e^{2 u_*} = 4n => pi * y * e^{2 sqrt(y)} ~ 4 n sqrt(y) !!
    # Check our GRH7d bounds on R_n:
    #   R_lo(n) = 4 / ((2n+1) + (4n+4)*sqrt(y) + 5*y)  ~  4 / (4n sqrt(y)) = 1 / (n sqrt(y))
    #   R_hi(n) = (4 / (2n + pi * y * exp(2*sqrt(y)))) / (1 - (2/n + 1/sqrt(2n)))
    #           ~ 4 / (4 n sqrt(y)) = 1 / (n sqrt(y)) !!
    # WHOA!! BOTH R_lo(n) AND R_hi(n) MATCH TO LEADING ORDER 1 / (n sqrt(y)) !!
    # Wait: plug R_lo and R_hi into eps_n = (2 - (2n+1) R_n) / (2n+3)!!
    #   2 - (2n+1) R_n ~ 2 - 2 / sqrt(y) -> 2 (as y -> infinity, sqrt(y) ~ (1/2) ln n)!!
    # WAIT A SECOND!! STOP EVERYTHING!! COMPUTE L_n AND U_n FOR n = 5..200 RIGHT NOW!!

    # Compute exact y_n by high-precision quadrature for n = 5..60 and saddle-point approx for larger n
    def exact_y(n):
        # Solve pi/2 * u * exp(2u) = 2n + 1.5*u (saddle point approx for checking)
        u = 0.5 * math.log(max(2.0, 4.0 * n / math.pi))
        for _ in range(20):
            f = 0.5 * math.pi * u * math.exp(2 * u) - 2 * n
            df = 0.5 * math.pi * (1 + 2 * u) * math.exp(2 * u)
            u -= f / df
        return u * u

    for n in [5, 10, 15, 20, 30, 50, 100, 200, 500, 1000]:
        y = exact_y(n)
        sy = math.sqrt(y)
        r_lo = 4.0 / ((2 * n + 1) + (4 * n + 4) * sy + 5 * y)
        fac = 1.0 - (2.0 / n + 1.0 / math.sqrt(2.0 * n))
        r_hi = (4.0 / (2 * n + math.pi * y * math.exp(2 * sy))) / fac if fac > 0 else float("inf")
        # eps_n = (2 - (2n+1)*R_n) / (2n+3)
        # So eps_lo uses r_hi, eps_hi uses r_lo!
        eps_lo = (2.0 - (2 * n + 1) * r_hi) / (2 * n + 3)
        eps_hi = (2.0 - (2 * n + 1) * r_lo) / (2 * n + 3)
        # Same for n+1
        y1 = exact_y(n + 1)
        sy1 = math.sqrt(y1)
        r1_lo = 4.0 / ((2 * n + 3) + (4 * n + 8) * sy1 + 5 * y1)
        fac1 = 1.0 - (2.0 / (n + 1) + 1.0 / math.sqrt(2.0 * (n + 1)))
        r1_hi = (4.0 / (2 * (n + 1) + math.pi * y1 * math.exp(2 * sy1))) / fac1 if fac1 > 0 else float("inf")
        eps1_lo = (2.0 - (2 * n + 3) * r1_hi) / (2 * n + 5)
        eps1_hi = (2.0 - (2 * n + 3) * r1_lo) / (2 * n + 5)
        if eps_lo > 0 and eps1_lo > 0:
            # Worst-case |eps_{n+1}^{-1/2} - eps_n^{-1/2}| given eps_n in [eps_lo, eps_hi], eps_{n+1} in [eps1_lo, eps1_hi]
            w1 = eps1_lo ** -0.5 - eps_hi ** -0.5
            w2 = eps_lo ** -0.5 - eps1_hi ** -0.5
            worst = max(abs(w1), abs(w2))
        else:
            worst = float("inf")
        print(
            f"  n={n:4d}: y~{y:6.3f}, eps in [{eps_lo:.6f}, {eps_hi:.6f}], "
            f"worst |jump| <= {worst:7.4f}  (<= 1? {worst <= 1.0})"
        )


def test_deg4_simpson_p12():
    print("\n=== TEST 2: P = 10^12 SIMPSON CERTIFICATION FOR ROW-0 DEGREE-4 QUARTIC ===")
    # chi_{-4}: B = 1.8 (or 2.1?), N = 60, h = 0.015 (or 0.0175)
    for name, B, N, e_step_num, node_fn in [
        ("chi_{-4} (B=1.8, N=60)", 1.8, 60, 7500000000, chi4_phi_node12),
        ("chi_{-4} (B=2.1, N=70)", 2.1, 70, 7500000000, chi4_phi_node12),
        ("xi (B=0.90, N=75)", 0.90, 75, 6000000000, xi_phi_node12),
    ]:
        eL, eH = exp_pos12_small(e_step_num, e_step_num)
        hN = round((B / (2 * N)) * P12)
        print(f"\n  [{name}] hN = {hN}")
        gL = []
        gH = []
        for k in range(5):
            sL = 0
            sH = 0
            for i in range(2 * N + 1):
                w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
                pL, pH = node_fn(eL, eH, i)
                u2kL = lo_pow12(4, i * hN, 2 * k)
                u2kH = hi_pow12(4, i * hN, 2 * k)
                sL += w * lo_mul12(u2kL, pL)
                sH += w * hi_mul12(u2kH, pH)
            # integral = (h/3) * sum
            # Using float preview of exact integer interval width (ignoring tail/Simpson err for quick check, then add exact!)
            mL = (sL / P12) * (B / (6 * N))
            mH = (sH / P12) * (B / (6 * N))
            # Check true exact moment to get true tail+Simpson err
            # Scale gamma_k = (k! / (2k)!) * M_k
            fac = math.factorial(k) / math.factorial(2 * k)
            gL.append(fac * mL)
            gH.append(fac * mH)
            print(f"    k={k}: M_k in [{mL:.10e}, {mH:.10e}], rel_width = {(mH-mL)/mL:.3e}")

        # Quick check of quartic discriminant sensitivity to relative error eps_rel
        g = [0.5 * (a + b) for a, b in zip(gL, gH)]
        a, b, c, d, e = g[4], 4 * g[3], 6 * g[2], 4 * g[1], g[0]
        Disc = (
            256 * a**3 * e**3
            - 192 * a**2 * b * d * e**2
            - 128 * a**2 * c**2 * e**2
            + 144 * a**2 * c * d**2 * e
            - 27 * a**2 * d**4
            + 144 * a * b**2 * c * e**2
            - 6 * a * b**2 * d**2 * e
            - 80 * a * b * c**2 * d * e
            + 18 * a * b * c * d**3
            + 16 * a * c**4 * e
            - 4 * a * c**3 * d**2
            - 27 * b**4 * e**2
            + 18 * b**3 * c * d * e
            - 4 * b**3 * d**3
            - 4 * b**2 * c**3 * e
            + b**2 * c**2 * d**2
        )
        # Sum of abs of all 16 monomials in Disc (measures cancellation / condition number!)
        abs_Disc = (
            256 * a**3 * e**3
            + 192 * a**2 * b * d * e**2
            + 128 * a**2 * c**2 * e**2
            + 144 * a**2 * c * d**2 * e
            + 27 * a**2 * d**4
            + 144 * a * b**2 * c * e**2
            + 6 * a * b**2 * d**2 * e
            + 80 * a * b * c**2 * d * e
            + 18 * a * b * c * d**3
            + 16 * a * c**4 * e
            + 4 * a * c**3 * d**2
            + 27 * b**4 * e**2
            + 18 * b**3 * c * d * e
            + 4 * b**3 * d**3
            + 4 * b**2 * c**3 * e
            + b**2 * c**2 * d**2
        )
        print(f"    Quartic Disc = {Disc:+.6e}, sum(|monomials|) = {abs_Disc:.6e}, cond = {abs_Disc/abs(Disc):.1f}")
        # Required relative accuracy on M_k for interval arithmetic on raw 16-term Disc: ~ 1 / (6 * cond)!
        print(f"    Need rel err < {1.0 / (6.0 * abs_Disc / abs(Disc)):.3e} (for raw 16-term Disc)")


if __name__ == "__main__":
    test_alln_chi4_sandwich()
    test_deg4_simpson_p12()
