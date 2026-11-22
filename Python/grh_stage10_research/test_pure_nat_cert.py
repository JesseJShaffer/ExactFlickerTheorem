#!/usr/bin/env python3
"""
Bit-exact pure-Nat P36 certificate engine mirroring Chi4P36BandCertEngine.lean!
Verifies ALL 74 prefix rows (n = 1..74) using ONLY integer (+, *, //) operations
identical to Lean 4 Nat functions.
"""
import math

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

def ceilDiv(a: int, b: int) -> int:
    return (a + b - 1) // b

# Pure Nat M4 upper bound at scale P36:
# Requires u0N >= P36/2 (so 2*u0 - 1 >= 0) and 2 * (pi/4) * e2Lo > 19/2.
def tangentPow36(pwr: int, lamLo36: int) -> int:
    """Upper bound at scale P36 on (pwr / (lam * 2718/1000))^pwr = (1000 * pwr / (2718 * lam))^pwr."""
    if pwr == 0:
        return P36
    # base <= ceil(1000 * pwr * P36^2 / (2718 * lamLo36)) / P36
    baseHi = ceilDiv(1000 * pwr * P36 * P36, 2718 * lamLo36)
    return hiPow36(8, baseHi, pwr)

def chi4M4Hi36(k: int, cNum: int, cDen: int, u0N: int, utN: int) -> int:
    """Computes M4Hi36 : Nat such that M4 <= M4Hi36 / P36, matching Lean bit-for-bit!
    Constraint: P36 // 2 <= u0N <= 3 * P36, utN <= 3 * P36."""
    # Main terms (alpha = pi/4, u0 >= 1/2):
    e2Lo, e2Hi = expPos36_any(2 * u0N, 2 * u0N)
    # 2 * (pi/4) * e2Lo at scale P36:
    twoAlphaE2Lo = 2 * loMul36(PI4_LO36, e2Lo)
    # lam_d = 2 * alpha * e2Lo - (3/2 + 2d) = twoAlphaE2Lo - (3 + 4d) * P36 / 2
    lam0 = twoAlphaE2Lo - (3 * P36) // 2
    lam1 = twoAlphaE2Lo - (7 * P36) // 2
    lam2 = twoAlphaE2Lo - (11 * P36) // 2
    lam3 = twoAlphaE2Lo - (15 * P36) // 2
    lam4 = twoAlphaE2Lo - (19 * P36) // 2
    assert lam4 > 0, f"lam4 <= 0 at k={k}, u0={u0N/P36}"
    # expo = (pi/4) * (2*u0 - 1) * e2Hi
    expoHi = hiMul36(PI4_HI36, hiMul36(2 * u0N - P36, e2Hi))
    assert expoHi <= 128 * P36, f"expoHi > 128 at k={k}"
    prefMain = expPos36_any(0, expoHi)[1]

    # Tail terms (alpha = 5*pi/4, b = 0):
    e2tLo, e2tHi = expPos36_any(2 * utN, 2 * utN)
    lamT = 10 * loMul36(PI4_LO36, e2tLo)
    assert lamT > 0
    if 2 * utN <= P36:
        # 1 - 2*ut >= 0 -> exp(-(5*pi/4 * e2t * (1 - 2*ut))) <= exp(-(5*pi/4 * e2tLo * (1 - 2*ut)))
        negExpoLo = 5 * loMul36(PI4_LO36, loMul36(P36 - 2 * utN, e2tLo))
        prefTail = expNeg36_bracket(negExpoLo, negExpoLo + 1)[1]
    else:
        posExpoHi = 5 * hiMul36(PI4_HI36, hiMul36(2 * utN - P36, e2tHi))
        assert posExpoHi <= 128 * P36, f"posExpoHi > 128 at k={k}"
        prefTail = expPos36_any(0, posExpoHi)[1]

    pi1 = PI4_HI36
    pi2 = hiSq36(pi1)
    pi3 = hiMul36(pi2, pi1)
    pi4 = hiSq36(pi2)

    def fBound(j: int, pwr: int) -> int:
        if j == 0:
            s = 4 * tangentPow36(pwr, lam0)
            t = 1 * tangentPow36(pwr, lamT)
        elif j == 1:
            s = (6 * tangentPow36(pwr, lam0)
                 + 8 * hiMul36(pi1, tangentPow36(pwr, lam1)))
            t = 10 * tangentPow36(pwr, lamT)
        elif j == 2:
            s = (9 * tangentPow36(pwr, lam0)
                 + 40 * hiMul36(pi1, tangentPow36(pwr, lam1))
                 + 16 * hiMul36(pi2, tangentPow36(pwr, lam2)))
            t = 220 * tangentPow36(pwr, lamT)
        elif j == 3:
            # 27/2 <= 14 (or exact ceilDiv(27 * ..., 2))
            s = (ceilDiv(27 * tangentPow36(pwr, lam0), 2)
                 + 158 * hiMul36(pi1, tangentPow36(pwr, lam1))
                 + 168 * hiMul36(pi2, tangentPow36(pwr, lam2))
                 + 32 * hiMul36(pi3, tangentPow36(pwr, lam3)))
            t = 6500 * tangentPow36(pwr, lamT)
        else:
            s = (ceilDiv(81 * tangentPow36(pwr, lam0), 4)
                 + 580 * hiMul36(pi1, tangentPow36(pwr, lam1))
                 + 1240 * hiMul36(pi2, tangentPow36(pwr, lam2))
                 + 576 * hiMul36(pi3, tangentPow36(pwr, lam3))
                 + 64 * hiMul36(pi4, tangentPow36(pwr, lam4)))
            t = 260000 * tangentPow36(pwr, lamT)
        return hiMul36(prefMain, s) + hiMul36(prefTail, t)

    m = 2 * k
    if k == 1:
        num = 12 * fBound(2, 0) + 8 * fBound(3, 1) + fBound(4, 2)
    else:
        num = (m * (m - 1) * (m - 2) * (m - 3) * fBound(0, m - 4)
               + 4 * m * (m - 1) * (m - 2) * fBound(1, m - 3)
               + 6 * m * (m - 1) * fBound(2, m - 2)
               + 4 * m * fBound(3, m - 1)
               + fBound(4, m))
    # Divide by c^m = (cNum / cDen)^m:
    return ceilDiv(num * (cDen ** m), cNum ** m)

def chi4ErrSimpHi36(M4Hi36: int, bMinusA_N: int, hN: int) -> int:
    # M4 * (B - A) * h^4 / 180
    h2 = hiSq36(hN)
    h4 = hiSq36(h2)
    prod = hiMul36(hiMul36(M4Hi36, bMinusA_N), h4)
    return ceilDiv(prod, 180)

def chi4ErrLeftHi36(k: int, aN: int, cNum: int, cDen: int) -> int:
    # (21/10) * c * (A/c)^(2k+1) / (2k+1)
    if aN == 0:
        return 0
    acHi = ceilDiv(cDen * aN, cNum)
    acPow = hiPow36(8, acHi, 2 * k + 1)
    # 21 * cNum * acPow / (10 * cDen * (2k+1))
    return ceilDiv(21 * cNum * acPow, 10 * cDen * (2 * k + 1))

def chi4ErrRightHi36(k: int, bN: int, cNum: int, cDen: int, xBLoN: int, e15BHiN: int, eNegxBHiN: int) -> int:
    # 8 * (B/c)^(2k) * e15B * eNegxB / rate, where rate = 2*xB - 3/2 - 2k/B
    twoKDivBHi = ceilDiv(2 * k * P36 * P36, bN)
    sub = (3 * P36) // 2 + twoKDivBHi
    assert 2 * xBLoN > sub, f"rate <= 0 at k={k}"
    rateLoN = 2 * xBLoN - sub
    bcHi = ceilDiv(cDen * bN, cNum)
    bcPow = hiPow36(8, bcHi, 2 * k)
    num = 8 * hiMul36(hiMul36(bcPow, e15BHiN), eNegxBHiN)
    return ceilDiv(num * P36, rateLoN)

def checkRowNat36(n: int, m0L: int, m0H: int, m1L: int, m1H: int, m2L: int, m2H: int, m3L: int, m3H: int):
    # Pure Nat check corresponding directly to rowN_deg3_hyperbolic_of_scaled_moment_brackets!
    assert m0L > 0 and m1L > 0 and m2L > 0 and m3L > 0
    # Compute L0, U0, L1, U1 at scale P36:
    # L0 <= 1 - ((2n+1)/(2n+3)) * (m0H * m2H) / m1L^2
    # = P36 - ceil(P36 * (2n+1) * m0H * m2H / ((2n+3) * m1L^2))
    r0Hi = ceilDiv(P36 * (2 * n + 1) * m0H * m2H, (2 * n + 3) * m1L * m1L)
    r0Lo = (P36 * (2 * n + 1) * m0L * m2L) // ((2 * n + 3) * m1H * m1H)
    r1Hi = ceilDiv(P36 * (2 * n + 3) * m1H * m3H, (2 * n + 5) * m2L * m2L)
    r1Lo = (P36 * (2 * n + 3) * m1L * m3L) // ((2 * n + 5) * m2H * m2H)
    assert r0Hi < P36 and r1Hi < P36
    L0 = P36 - r0Hi
    U0 = P36 - r0Lo
    L1 = P36 - r1Hi
    U1 = P36 - r1Lo
    # Integer floor/ceil sqrt at scale P36: sL0^2 <= L0 * P36, U0 * P36 <= sU0^2
    sL0 = math.isqrt(L0 * P36)
    sU0 = math.isqrt(U0 * P36) + 1
    sL1 = math.isqrt(L1 * P36)
    sU1 = math.isqrt(U1 * P36) + 1
    assert sL0 * sL0 <= L0 * P36 and U0 * P36 <= sU0 * sU0
    assert sL1 * sL1 <= L1 * P36 and U1 * P36 <= sU1 * sU1
    # Check 1/sL1 - 1/sU0 <= 1  <=>  P36 * sU0 <= P36 * sL1 + sL1 * sU0
    ok1 = (P36 * sU0 <= P36 * sL1 + sL1 * sU0)
    ok2 = (P36 * sU1 <= P36 * sL0 + sL0 * sU1)
    assert ok1 and ok2, f"Row n={n} failed!"
    j1 = P36 / sL1 - P36 / sU0
    j2 = P36 / sL0 - P36 / sU1
    return max(j1, j2)

def find_best_u0_ut(k: int, cNum: int, cDen: int):
    # First pick best utN using fixed valid u0N = 1.40:
    best_ut = None
    u0_tmp = 140 * (P36 // 100)
    for st in range(0, 170, 5):
        utN = st * (P36 // 100)
        e2tLo, e2tHi = expPos36_any(2 * utN, 2 * utN)
        if 2 * utN > P36 and 5 * hiMul36(PI4_HI36, hiMul36(2 * utN - P36, e2tHi)) > 127 * P36:
            continue
        val = chi4M4Hi36(k, cNum, cDen, u0_tmp, utN)
        if best_ut is None or val < best_ut[0]:
            best_ut = (val, utN)
    bestUt = best_ut[1]
    # Now pick best u0N using bestUt:
    best_u0 = None
    for s in range(92, 225, 2):
        u0N = s * (P36 // 100)
        e2Lo, e2Hi = expPos36_any(2 * u0N, 2 * u0N)
        if 2 * loMul36(PI4_LO36, e2Lo) <= (19 * P36) // 2 + P36 // 10:
            continue
        expoHi = hiMul36(PI4_HI36, hiMul36(2 * u0N - P36, e2Hi))
        if expoHi > 127 * P36:
            continue
        val = chi4M4Hi36(k, cNum, cDen, u0N, bestUt)
        if best_u0 is None or val < best_u0[0]:
            best_u0 = (val, u0N)
    return best_u0[1], bestUt, best_u0[0]

def test_band(name, kStart, kEnd, cNum, cDen, aNum, bNum, N):
    # A = aNum / 100, B = bNum / 100
    m = kEnd - kStart + 1
    aN = aNum * (P36 // 100)
    bN = bNum * (P36 // 100)
    hN = (bN - aN) // (2 * N)
    assert hN * 2 * N == bN - aN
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

    e2BLo, _ = expPos36_any(2 * bN, 2 * bN)
    xBLoN = loMul36(PI4_LO36, e2BLo)
    e15BHiN = expPos36_any((3 * bN) // 2, (3 * bN + 1) // 2)[1]
    eNegxBHiN = expNeg36_bracket(xBLoN, xBLoN + 1)[1]

    mLo, mHi = {}, {}
    u0_list, ut_list = [], []
    for r in range(m):
        k = kStart + r
        sLo = (sumLo[r] * hN) // (3 * P36)
        sHi = (sumHi[r] * hN + (3 * P36 - 1)) // (3 * P36)
        u0N, utN, M4Hi = find_best_u0_ut(k, cNum, cDen)
        u0_list.append(u0N // (P36 // 100))
        ut_list.append(utN // (P36 // 100))
        errS = chi4ErrSimpHi36(M4Hi, bN - aN, hN)
        errL = chi4ErrLeftHi36(k, aN, cNum, cDen)
        errR = chi4ErrRightHi36(k, bN, cNum, cDen, xBLoN, e15BHiN, eNegxBHiN)
        assert sLo > errS, f"sLo <= errS at k={k}"
        mLo[k] = sLo - errS
        mHi[k] = sHi + errS + errL + errR

    worst = 0.0
    for n in range(kStart, kEnd - 2):
        j = checkRowNat36(n, mLo[n], mHi[n], mLo[n+1], mHi[n+1], mLo[n+2], mHi[n+2], mLo[n+3], mHi[n+3])
        worst = max(worst, j)
    print(f"[PURE-NAT {name}] n={kStart}..{kEnd-3} PASS! worst_jump={worst:.5f} | u0s={u0_list} | uts={ut_list}")

if __name__ == "__main__":
    test_band("B1", 1, 17, 1, 1, 0, 220, 220)
    test_band("B2", 15, 37, 5, 4, 70, 230, 320)
    test_band("B3", 35, 57, 8, 5, 104, 232, 320)
    test_band("B4", 55, 77, 2, 1, 120, 235, 460)
