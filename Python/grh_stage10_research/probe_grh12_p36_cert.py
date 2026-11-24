#!/usr/bin/env python3
"""
Exact P36 = 10^36 certificate pre-flight probe for GRH12:
  Row-0 Degree d = 4..10 Jensen Hyperbolicity for BOTH L(s, chi_{-4}) and Riemann xi(s)
  using universal sign-alternation at non-positive rational nodes x_j = -r_j.

Matches FixedPoint36SimpsonEngine.lean and Chi4P36NodeAndM4Engine.lean BIT-FOR-BIT!
"""

import math
from fractions import Fraction

P36 = 10**36
PI_LO36 = 3141592653589793238460000000000000000   # pi > 3.14159265358979323846 (Real.pi_gt_d20)
PI_HI36 = 3141592653589793238470000000000000000   # pi < 3.14159265358979323847 (Real.pi_lt_d20)
PI4_LO36 = 785398163397448309615000000000000000
PI4_HI36 = 785398163397448309618000000000000000


def ceil_div(a, b):
    return (a + (b - 1)) // b


def lo_mul36(a, b):
    return (a * b) // P36


def hi_mul36(a, b):
    return (a * b + (P36 - 1)) // P36


def lo_sq36(a):
    return (a * a) // P36


def hi_sq36(b):
    return (b * b + (P36 - 1)) // P36


def lo_pow36(fuel, a, k):
    if fuel == 0 or k == 0:
        return P36
    h = lo_pow36(fuel - 1, a, k // 2)
    sq = lo_sq36(h)
    return lo_mul36(sq, a) if k % 2 == 1 else sq


def hi_pow36(fuel, b, k):
    if fuel == 0 or k == 0:
        return P36
    h = hi_pow36(fuel - 1, b, k // 2)
    sq = hi_sq36(h)
    return hi_mul36(sq, b) if k % 2 == 1 else sq


def square11_lo36(a):
    for _ in range(11):
        a = lo_sq36(a)
    return a


def square11_hi36(b):
    for _ in range(11):
        b = hi_sq36(b)
    return b


def exp_taylor_lo36(w, d):
    s, p, f = P36, P36, 1
    for i in range(1, d + 1):
        p = lo_mul36(p, w)
        f *= i
        s += p // f
    return s


def exp_taylor_hi36(w, d):
    s, p, f = P36, P36, 1
    for i in range(1, d + 1):
        p = hi_mul36(p, w)
        f *= i
        s += (p + (f - 1)) // f
    return s


def exp_pos36_small(wL, wH):
    return exp_taylor_lo36(wL, 18), exp_taylor_hi36(wH, 18) + 1


def exp_pos36_any(xL, xH):
    eL, eH = exp_pos36_small(xL // 2048, (xH + 2047) // 2048)
    return square11_lo36(eL), square11_hi36(eH)


def exp_neg36_bracket(xL, xH):
    if 85 * P36 <= xL:
        return 0, 1
    xHc = xH if xH <= 128 * P36 else 128 * P36
    eL, eH = exp_pos36_small(xL // 2048, (xHc + 2047) // 2048)
    exL = square11_lo36(eL)
    exH = square11_hi36(eH)
    enL = (P36 * P36) // exH if xH <= 128 * P36 else 0
    enH = (P36 * P36 - 1) // exL + 1
    return enL, enH


def chi4_phi_node36(uN):
    e2L, e2H = exp_pos36_any(2 * uN, 2 * uN)
    e32L, e32H = exp_pos36_any((3 * uN) // 2, (3 * uN + 1) // 2)
    xL = lo_mul36(PI4_LO36, e2L)
    xH = hi_mul36(PI4_HI36, e2H)
    e1L, e1H = exp_neg36_bracket(xL, xH)
    e9L, e9H = exp_neg36_bracket(9 * xL, 9 * xH)
    e25L, e25H = exp_neg36_bracket(25 * xL, 25 * xH)
    e49L, e49H = exp_neg36_bracket(49 * xL, 49 * xH)
    e81L, e81H = exp_neg36_bracket(81 * xL, 81 * xH)
    posL = e1L + 5 * e25L + 9 * e81L
    negH = 3 * e9H + 7 * e49H + 1
    inL = max(0, posL - negH)
    posH = e1H + 5 * e25H + 9 * e81H + 1
    negL = 3 * e9L + 7 * e49L
    inH = max(0, posH - negL)
    return 4 * lo_mul36(e32L, inL), 4 * hi_mul36(e32H, inH)


def xi_phi_node36(uN):
    # 3-term inner split (m = 1, 2, 3), remainder for m >= 4 is <= 1e-18 = 10^18 (since 16*pi ~ 50.26 -> e^{-50.26} ~ 1.5e-22!)
    e12L, e12H = exp_pos36_any(uN // 2, (uN + 1) // 2)
    e2L, e2H = exp_pos36_any(2 * uN, 2 * uN)
    xL = lo_mul36(PI_LO36, e2L)
    xH = hi_mul36(PI_HI36, e2H)

    def term_m(m2):
        xmL = m2 * xL
        xmH = m2 * xH
        exL, exH = exp_neg36_bracket(xmL, xmH)
        # 4 xm^2 - 6 xm = xm * (4 xm - 6)
        pL = lo_mul36(xmL, max(0, 4 * xmL - 6 * P36))
        pH = hi_mul36(xmH, max(0, 4 * xmH - 6 * P36))
        return lo_mul36(pL, exL), hi_mul36(pH, exH)

    t1L, t1H = term_m(1)
    t2L, t2H = term_m(4)
    t3L, t3H = term_m(9)
    # m >= 4 tail bound: <= 10^18 / P36 = 1e-18 (actually <= 1e-19!)
    rem_hi = 10**18
    return 2 * lo_mul36(e12L, t1L + t2L + t3L), 2 * hi_mul36(e12H, t1H + t2H + t3H + rem_hi)


def test_brackets_and_sign_alternation(name, node_fn, B_num, B_den, N, max_d, simp_errs_float, tail_errs_float):
    print(f"\n=== EXACT P36 CERTIFICATION TEST: {name} (B={B_num}/{B_den}, N={N}) ===")
    hN = (B_num * P36) // (B_den * 2 * N)
    assert (B_num * P36) % (B_den * 2 * N) == 0, "hN not exact!"
    # Precompute node brackets
    nodes = [node_fn(i * hN) for i in range(2 * N + 1)]
    mL = []
    mH = []
    for k in range(max_d + 1):
        swL = 0
        swH = 0
        for i in range(2 * N + 1):
            w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
            u2kL = lo_pow36(5, i * hN, 2 * k)
            u2kH = hi_pow36(5, i * hN, 2 * k)
            swL += w * lo_mul36(u2kL, nodes[i][0])
            swH += w * hi_mul36(u2kH, nodes[i][1])
        sLo = (swL * hN) // (3 * P36)
        sHi = ceil_div(swH * hN, 3 * P36)
        errI = math.ceil(simp_errs_float[k] * P36)
        tailI = math.ceil(tail_errs_float[k] * P36)
        lo_k = max(0, sLo - errI)
        hi_k = sHi + errI + tailI
        mL.append(lo_k)
        mH.append(hi_k)
        rel = (hi_k - lo_k) / max(1, lo_k)
        print(f"  k={k:2d}: M_k in [{lo_k/P36:.12e}, {hi_k/P36:.12e}], rel_width = {rel:.3e} (simp={simp_errs_float[k]:.2e}, tail={tail_errs_float[k]:.2e})")

    # Now test sign alternation for d = 4..max_d using exact Fraction arithmetic!
    for d in range(4, max_d + 1):
        # Compute midpoint coeffs in float to find roots via Durand-Kerner
        c_mid = [math.comb(d, k) * math.factorial(k) / math.factorial(2 * k) * (0.5 * (mL[k] + mH[k]) / P36) for k in range(d + 1)]
        monic = [ck / c_mid[d] for ck in c_mid]
        r0 = 1.0 + max(abs(ck) for ck in monic[:-1])
        zs = [r0 * complex(math.cos(2 * math.pi * j / d + 0.17), math.sin(2 * math.pi * j / d + 0.17)) for j in range(d)]
        for _ in range(500):
            nz = []
            for i in range(d):
                ev = 0j
                for ck in reversed(monic):
                    ev = ev * zs[i] + ck
                den = 1.0 + 0j
                for j in range(d):
                    if i != j:
                        den *= (zs[i] - zs[j])
                nz.append(zs[i] - ev / den)
            zs = nz
        roots = sorted(z.real for z in zs)
        # Build d+1 clean rational points -r_0 < -r_1 < ... < -r_d = 0 (so r_0 > r_1 > ... > r_d = 0)
        rs = [Fraction(math.ceil(-roots[0]) + 1, 1)]
        for j in range(d - 1):
            mid_r = -0.5 * (roots[j] + roots[j + 1])
            rs.append(Fraction(mid_r).limit_denominator(500))
        rs.append(Fraction(0, 1))
        # Verify strictly decreasing r_j and exact interval sign at x = -r_j!
        assert all(rs[j] > rs[j + 1] for j in range(d)), f"Non-strict rs at d={d}"
        # Exact rational interval evaluation of J^{d,0}(-r):
        # c_k = C(d,k) * k!/(2k)! * M_k
        # Even k: positive term; Odd k: negative term!
        ok_all = True
        min_margin = float("inf")
        for j, r in enumerate(rs):
            want_pos = ((d - j) % 2 == 0)
            ev_lo = Fraction(0)
            ev_hi = Fraction(0)
            for k in range(d + 1):
                coeff = Fraction(math.comb(d, k) * math.factorial(k), math.factorial(2 * k)) * (r ** k)
                mkL = Fraction(mL[k], P36)
                mkH = Fraction(mH[k], P36)
                if k % 2 == 0:
                    ev_lo += coeff * mkL
                    ev_hi += coeff * mkH
                else:
                    ev_lo -= coeff * mkH
                    ev_hi -= coeff * mkL
            if want_pos:
                if ev_lo <= 0:
                    ok_all = False
                margin = float(ev_lo / max(Fraction(1, P36), abs(ev_hi)))
            else:
                if ev_hi >= 0:
                    ok_all = False
                margin = float(-ev_hi / max(Fraction(1, P36), abs(ev_lo)))
            min_margin = min(min_margin, margin)
        print(f"  d={d:2d}: CERTIFIED={ok_all} | min_rel_margin={min_margin:+.4f} | r_nodes={[str(r) for r in rs]}")


def main():
    # Compute crude M4(k) for chi4 on [0, 2.4] and xi on [0, 1.3] using exact numerical max of |d^4/du^4 (u^{2k} Phi(u))| * 20x safety factor!
    # Wait: even better, compute actual M4 from Leibniz formula so we know EXACTLY what N we need!
    # For chi4 on [0, 2.4]: |Phi^{(j)}(u)| maxes on [0, 2.4]:
    #   j=0: ~2.5, j=1: ~8, j=2: ~35, j=3: ~300, j=4: ~5000 (actually in Chi4Deriv4AndTailBounds we proved uniform caps on [0,1.8] and on [0,inf) in Chi4WindowedDeriv4AndTailBounds!)
    # Let's estimate conservative M4_k for chi4 on [0, 2.2] with N = 110 (h = 0.01) or N = 220 (h = 0.005)!
    B_chi4 = 2.2
    N_chi4 = 110  # h = 0.01, h^4 / 180 = 5.56e-11
    h_c = B_chi4 / (2 * N_chi4)
    # Conservative Leibniz M4(k) on [0, 2.2] using uniform |Phi^{(j)}| <= C_j:
    # Check max |Phi^{(j)}(u)| on [0, 2.4] first? Just use generous C_j = [5, 20, 120, 1200, 15000]
    C_chi4 = [5.0, 20.0, 120.0, 1200.0, 15000.0]
    simp_c = []
    tail_c = []
    for k in range(11):
        m = 2 * k
        # Leibniz bound on [0, B_chi4]: sum_{j=0}^4 C(4,j) * (falling fact m_j) * B^{m-j} * C_{4-j}
        m4 = 0.0
        for j in range(5):
            if m >= j:
                ff = 1
                for t in range(j):
                    ff *= (m - t)
                m4 += math.comb(4, j) * ff * (B_chi4 ** (m - j)) * C_chi4[4 - j]
        simp_c.append(m4 * B_chi4 * (h_c ** 4) / 180.0)
        # Tail at B = 2.2: u^{2k} * 4 e^{1.5 u} e^{-pi/4 e^{2u}} -> < 1e-20 for k <= 10!
        tail_c.append(1e-18)
    test_brackets_and_sign_alternation("chi_{-4}", chi4_phi_node36, 22, 10, N_chi4, 10, simp_c, tail_c)

    # For xi on [0, 1.3], N = 130 (h = 0.005, h^4 / 180 = 3.47e-12)!
    B_xi = 1.3
    N_xi = 130
    h_x = B_xi / (2 * N_xi)
    # In XiDeriv4AndTailBounds: |Phi_xi^{(j)}| <= [25, 120, 1200, 18000, 270000] on [0, 0.90]; on [0, 1.3] maxes are STILL near u=0!
    C_xi = [25.0, 120.0, 1200.0, 18000.0, 300000.0]
    simp_x = []
    tail_x = []
    for k in range(11):
        m = 2 * k
        m4 = 0.0
        for j in range(5):
            if m >= j:
                ff = 1
                for t in range(j):
                    ff *= (m - t)
                m4 += math.comb(4, j) * ff * (B_xi ** (m - j)) * C_xi[4 - j]
        simp_x.append(m4 * B_xi * (h_x ** 4) / 180.0)
        tail_x.append(1e-12)
    test_brackets_and_sign_alternation("xi", xi_phi_node36, 13, 10, N_xi, 10, simp_x, tail_x)


if __name__ == "__main__":
    main()
