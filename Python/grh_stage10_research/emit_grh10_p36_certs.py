#!/usr/bin/env python3
"""
Exact P36 = 10^36 certificate simulator & Lean constant generator for GRH10:
Unconditional degree-3 cubic Jensen hyperbolicity of Dirichlet L(s, chi_{-4})
on all prefix rows n = 1..74 (matching FixedPoint36SimpsonEngine.lean and
Chi4WindowedDeriv4AndTailBounds.lean bit-for-bit).
"""
from fractions import Fraction
import math
import json

P36 = 10 ** 36
PI4_LO36 = 785398163397448309615 * 10**15
PI4_HI36 = 785398163397448309618 * 10**15

def loMul36(a: int, b: int) -> int:
    return (a * b) // P36

def hiMul36(a: int, b: int) -> int:
    return (a * b + (P36 - 1)) // P36

def loSq36(a: int) -> int:
    return (a * a) // P36

def hiSq36(b: int) -> int:
    return (b * b + (P36 - 1)) // P36

def loPow36(fuel: int, a: int, k: int) -> int:
    if fuel == 0 or k == 0:
        return P36
    h = loPow36(fuel - 1, a, k // 2)
    sq = loSq36(h)
    return loMul36(sq, a) if (k % 2 == 1) else sq

def hiPow36(fuel: int, b: int, k: int) -> int:
    if fuel == 0 or k == 0:
        return P36
    h = hiPow36(fuel - 1, b, k // 2)
    sq = hiSq36(h)
    return hiMul36(sq, b) if (k % 2 == 1) else sq

def square11Lo36(a: int) -> int:
    for _ in range(11):
        a = loSq36(a)
    return a

def square11Hi36(b: int) -> int:
    for _ in range(11):
        b = hiSq36(b)
    return b

def expTaylorLo36(w: int, d: int):
    s, p, f = P36, P36, 1
    for i in range(1, d + 1):
        p = loMul36(p, w)
        f = f * i
        s = s + p // f
    return s, p, f

def expTaylorHi36(w: int, d: int):
    s, p, f = P36, P36, 1
    for i in range(1, d + 1):
        p = hiMul36(p, w)
        f = f * i
        s = s + (p + f - 1) // f
    return s, p, f

def expPos36_small(wLo: int, wHi: int):
    return expTaylorLo36(wLo, 18)[0], expTaylorHi36(wHi, 18)[0] + 1

def expPos36_any(xLo: int, xHi: int):
    ep = expPos36_small(xLo // 2048, (xHi + 2047) // 2048)
    return square11Lo36(ep[0]), square11Hi36(ep[1])

def expNeg36_bracket(xLo: int, xHi: int):
    if 85 * P36 <= xLo:
        return 0, 1
    xHi_c = xHi if xHi <= 128 * P36 else 128 * P36
    ep = expPos36_small(xLo // 2048, (xHi_c + 2047) // 2048)
    exLo = square11Lo36(ep[0])
    exHi = square11Hi36(ep[1])
    enLo = (P36 * P36) // exHi if xHi <= 128 * P36 else 0
    enHi = (P36 * P36 - 1) // exLo + 1
    return enLo, enHi

def chi4PhiNode36(uN: int):
    e2Lo, e2Hi = expPos36_any(2 * uN, 2 * uN)
    e32Lo, e32Hi = expPos36_any((3 * uN) // 2, (3 * uN + 1) // 2)
    xLo = loMul36(PI4_LO36, e2Lo)
    xHi = hiMul36(PI4_HI36, e2Hi)
    e1 = expNeg36_bracket(xLo, xHi)
    e9 = expNeg36_bracket(9 * xLo, 9 * xHi)
    e25 = expNeg36_bracket(25 * xLo, 25 * xHi)
    e49 = expNeg36_bracket(49 * xLo, 49 * xHi)
    e81 = expNeg36_bracket(81 * xLo, 81 * xHi)
    posLo = e1[0] + 5 * e25[0] + 9 * e81[0]
    negHi = 3 * e9[1] + 7 * e49[1] + 1
    inLo = posLo - negHi if posLo >= negHi else 0
    posHi = e1[1] + 5 * e25[1] + 9 * e81[1] + 1
    negLo = 3 * e9[0] + 7 * e49[0]
    inHi = posHi - negLo if posHi >= negLo else 0
    return 4 * loMul36(e32Lo, inLo), 4 * hiMul36(e32Hi, inHi)

def simpWeight(N: int, i: int) -> int:
    if i == 0 or i == 2 * N:
        return 1
    return 4 if (i % 2 == 1) else 2

# Derivative envelope coefficients matching chi4_deriv4_exp_envelope EXACTLY:
# j -> list of (coeff, d_power_of_pi4, b_linear_in_u) + tail T_j
ENV = {
    0: ([(Fraction(4), 0, Fraction(3, 2))], Fraction(1)),
    1: ([(Fraction(6), 0, Fraction(3, 2)), (Fraction(8), 1, Fraction(7, 2))], Fraction(10)),
    2: ([(Fraction(9), 0, Fraction(3, 2)), (Fraction(40), 1, Fraction(7, 2)),
         (Fraction(16), 2, Fraction(11, 2))], Fraction(220)),
    3: ([(Fraction(27, 2), 0, Fraction(3, 2)), (Fraction(158), 1, Fraction(7, 2)),
         (Fraction(168), 2, Fraction(11, 2)), (Fraction(32), 3, Fraction(15, 2))], Fraction(6500)),
    4: ([(Fraction(81, 4), 0, Fraction(3, 2)), (Fraction(580), 1, Fraction(7, 2)),
         (Fraction(1240), 2, Fraction(11, 2)), (Fraction(576), 3, Fraction(15, 2)),
         (Fraction(64), 4, Fraction(19, 2))], Fraction(260000)),
}

PI4_LO_Q = Fraction(785398163397448309615, 10**21)
PI4_HI_Q = Fraction(785398163397448309618, 10**21)
E_LO_Q = Fraction(2718, 1000)

def compute_M4_for_k(k: int, c: Fraction, A: Fraction, B: Fraction):
    """Find optimal rational u0 (for main e^{-x} terms) and u0_t (for tail e^{-5x} terms)
    using pow_mul_exp_double_exp_tangent_bound + exact expPos36_any_sound / expNeg36_bracket_sound."""
    m = 2 * k
    if k == 1:
        leib = [(Fraction(12), 0, 2), (Fraction(8), 1, 3), (Fraction(1), 2, 4)]
    else:
        leib = [
            (Fraction(m * (m - 1) * (m - 2) * (m - 3)), m - 4, 0),
            (Fraction(4 * m * (m - 1) * (m - 2)), m - 3, 1),
            (Fraction(6 * m * (m - 1)), m - 2, 2),
            (Fraction(4 * m), m - 1, 3),
            (Fraction(1), m, 4),
        ]

    # Optimize u0 for main terms (alpha = pi/4):
    best_main = None
    best_u0_info = None
    for step in range(50, 225, 2):
        u0 = Fraction(step, 100)
        u0N = int(u0 * P36)
        e2LoN, e2HiN = expPos36_any(2 * u0N, 2 * u0N)
        e2Lo = Fraction(e2LoN, P36)
        e2Hi = Fraction(e2HiN, P36)
        min_lam = 2 * PI4_LO_Q * e2Lo - Fraction(19, 2)
        if min_lam <= Fraction(1, 10):
            continue
        expo_q = PI4_HI_Q * (2 * u0 - 1) * e2Hi
        if expo_q > 127:
            continue
        expo_hi_N = (expo_q.numerator * P36 + expo_q.denominator - 1) // expo_q.denominator
        _, prefN = expPos36_any(0, expo_hi_N)
        pref = Fraction(prefN, P36)
        total_main = Fraction(0)
        for lcoef, pwr, j in leib:
            terms, _ = ENV[j]
            sub = Fraction(0)
            for tcoef, d_pi, b_val in terms:
                lam = 2 * PI4_LO_Q * e2Lo - b_val
                pk = pref if pwr == 0 else pref * (Fraction(pwr) / (lam * E_LO_Q)) ** pwr
                sub += tcoef * (PI4_HI_Q ** d_pi) * pk
            total_main += lcoef * sub
        if best_main is None or total_main < best_main:
            best_main = total_main
            best_u0_info = (u0, e2LoN, e2HiN, prefN)

    # Optimize u0_t for tail terms (alpha = 5*pi/4, b = 0):
    best_tail = None
    best_ut_info = None
    for step in range(0, 175, 2):
        ut = Fraction(step, 100)
        utN = int(ut * P36)
        e2LoN, e2HiN = expPos36_any(2 * utN, 2 * utN)
        e2Lo = Fraction(e2LoN, P36)
        e2Hi = Fraction(e2HiN, P36)
        lam_t = 10 * PI4_LO_Q * e2Lo
        if ut <= Fraction(1, 2):
            # 1 - 2 ut >= 0, so -(5*pi/4 * e^{2 ut} * (1 - 2 ut)) <= -(5*pi/4 * e2Lo * (1 - 2 ut)) <= 0
            neg_expo = 5 * PI4_LO_Q * (1 - 2 * ut) * e2Lo
            neg_expo_lo_N = (neg_expo.numerator * P36) // neg_expo.denominator
            _, prefTN = expNeg36_bracket(neg_expo_lo_N, neg_expo_lo_N + 1)
        else:
            pos_expo = 5 * PI4_HI_Q * (2 * ut - 1) * e2Hi
            if pos_expo > 127:
                continue
            pos_expo_hi_N = (pos_expo.numerator * P36 + pos_expo.denominator - 1) // pos_expo.denominator
            _, prefTN = expPos36_any(0, pos_expo_hi_N)
        prefT = Fraction(prefTN, P36)
        total_tail = Fraction(0)
        for lcoef, pwr, j in leib:
            _, Tj = ENV[j]
            pk = prefT if pwr == 0 else prefT * (Fraction(pwr) / (lam_t * E_LO_Q)) ** pwr
            total_tail += lcoef * Tj * pk
        if best_tail is None or total_tail < best_tail:
            best_tail = total_tail
            best_ut_info = (ut, e2LoN, e2HiN, prefTN)

    M4 = (best_main + best_tail) / (c ** m)
    return (best_u0_info, best_ut_info, M4)

def run_band(name, kStart, kEnd, c, A, B, N):
    m = kEnd - kStart + 1
    aN = int(A * P36)
    bN = int(B * P36)
    hQ = (B - A) / (2 * N)
    assert (hQ * P36).denominator == 1, f"h not exact P36: {hQ}"
    hN = int(hQ * P36)
    cNum, cDen = c.numerator, c.denominator
    sumLo = [0] * m
    sumHi = [0] * m
    for i in range(2 * N + 1):
        uN = aN + i * hN
        phiLo, phiHi = chi4PhiNode36(uN)
        wLo = (cDen * uN) // cNum
        wHi = (cDen * uN + (cNum - 1)) // cNum
        w2Lo = loSq36(wLo)
        w2Hi = hiSq36(wHi)
        pLo = loPow36(8, wLo, 2 * kStart)
        pHi = hiPow36(8, wHi, 2 * kStart)
        wt = simpWeight(N, i)
        for r in range(m):
            sumLo[r] += wt * loMul36(pLo, phiLo)
            sumHi[r] += wt * hiMul36(pHi, phiHi)
            pLo = loMul36(pLo, w2Lo)
            pHi = hiMul36(pHi, w2Hi)

    # Right tail constants for band (B):
    e2BLoN, _ = expPos36_any(2 * bN, 2 * bN)
    xBLoN = loMul36(PI4_LO36, e2BLoN)
    xB = Fraction(xBLoN, P36)
    _, e15BHiN = expPos36_any((3 * bN) // 2, (3 * bN + 1) // 2)
    e15B = Fraction(e15BHiN, P36)
    _, eNegxBN = expNeg36_bracket(xBLoN, xBLoN + 1)
    eNegxB = Fraction(eNegxBN, P36)

    brackets = {}
    max_rel = 0.0
    for r in range(m):
        k = kStart + r
        sLo = Fraction((sumLo[r] * hN) // (3 * P36), P36)
        sHi = Fraction((sumHi[r] * hN + (3 * P36 - 1)) // (3 * P36), P36)
        u0_info, ut_info, M4 = compute_M4_for_k(k, c, A, B)
        err_simp = M4 * (B - A) * (hQ ** 4) / 180
        err_L = Fraction(21, 10) * c * ((A / c) ** (2 * k + 1)) / (2 * k + 1)
        rate = 2 * xB - Fraction(3, 2) - Fraction(2 * k) / B
        assert rate > 0, f"rate <= 0 at k={k}"
        err_R = 8 * ((B / c) ** (2 * k)) * e15B * eNegxB / rate
        mL = sLo - err_simp
        mH = sHi + err_simp + err_L + err_R
        rel = float((mH - mL) / mL) if mL > 0 else 1e9
        max_rel = max(max_rel, rel)
        brackets[k] = (mL, mH, u0_info, ut_info, M4, err_simp, err_L, err_R)

    worst_j = 0.0
    worst_n = -1
    for n in range(kStart, kEnd - 2):
        m0L, m0H = brackets[n][0], brackets[n][1]
        m1L, m1H = brackets[n + 1][0], brackets[n + 1][1]
        m2L, m2H = brackets[n + 2][0], brackets[n + 2][1]
        m3L, m3H = brackets[n + 3][0], brackets[n + 3][1]
        c0 = Fraction(2 * n + 1, 2 * n + 3)
        c1 = Fraction(2 * n + 3, 2 * n + 5)
        L0 = 1 - c0 * (m0H * m2H) / (m1L * m1L)
        U0 = 1 - c0 * (m0L * m2L) / (m1H * m1H)
        L1 = 1 - c1 * (m1H * m3H) / (m2L * m2L)
        U1 = 1 - c1 * (m1L * m3L) / (m2H * m2H)
        assert L0 > 0 and L1 > 0, f"Non-positive L at n={n}: L0={float(L0)}, L1={float(L1)}"
        j1 = 1.0 / math.sqrt(float(L1)) - 1.0 / math.sqrt(float(U0))
        j2 = 1.0 / math.sqrt(float(L0)) - 1.0 / math.sqrt(float(U1))
        jm = max(j1, j2)
        if jm > worst_j:
            worst_j = jm
            worst_n = n
    print(f"[{name}] n={kStart}..{kEnd-3} (k={kStart}..{kEnd}), c={c}, [{float(A)},{float(B)}], N={N} | "
          f"max_rel_width={max_rel:.3e} | worst_jump={worst_j:.5f} at n={worst_n} | PASS={worst_j < 1.0}")
    return brackets

if __name__ == "__main__":
    run_band("B1", 1, 17, Fraction(1), Fraction(0), Fraction(22, 10), 220)
    run_band("B2", 15, 37, Fraction(5, 4), Fraction(7, 10), Fraction(23, 10), 320)
    run_band("B3", 35, 57, Fraction(8, 5), Fraction(104, 100), Fraction(232, 100), 320)
    run_band("B4", 55, 77, Fraction(2), Fraction(12, 10), Fraction(235, 100), 460)
