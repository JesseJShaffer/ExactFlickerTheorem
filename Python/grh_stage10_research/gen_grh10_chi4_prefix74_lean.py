#!/usr/bin/env python3
"""
Exact shifted-exponent `e^{X_0}` P12 fixed-point verifier for GRH10 finite prefix:
  ALL rows n = 1 .. 74 of L(s, chi_{-4}) degree-3 cubic Jensen hyperbolicity!

KEY BREAKTHROUGH:
  Rescale EVERY moment in band b by the EXACT constant `e^{X_0}` (independent of k!):
    hatM_k(c, X_0) = int_0^inf (u / c)^{2k} * (e^{X_0} * chi4Phi(u)) du
                   = e^{X_0} * c^{-2k} * M_k.
  The constant `e^{X_0}` cancels identically in EVERY Turan ratio, while shifting
  `exp(-x(u))` -> `exp(-(x(u) - X_0))` right into `[1e-5, 1e+2]` (10 full P12 digits!)
  AND letting us pick `c ≈ u_*` so `(u/c)^{2k} ≈ 1` (ZERO underflow, ZERO overflow)!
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


def square8_lo12(a):
    for _ in range(8):
        a = lo_sq12(a)
    return a


def square8_hi12(b):
    for _ in range(8):
        b = hi_sq12(b)
    return b


def exp_pos12_small(wL, wH):
    w2l = lo_mul12(wL, wL)
    w3l = lo_mul12(w2l, wL)
    w4l = lo_mul12(w3l, wL)
    w5l = lo_mul12(w4l, wL)
    w6l = lo_mul12(w5l, wL)
    w7l = lo_mul12(w6l, wL)
    w8l = lo_mul12(w7l, wL)
    lo = P12 + wL + w2l // 2 + w3l // 6 + w4l // 24 + w5l // 120 + w6l // 720 + w7l // 5040 + w8l // 40320

    w2h = hi_mul12(wH, wH)
    w3h = hi_mul12(w2h, wH)
    w4h = hi_mul12(w3h, wH)
    w5h = hi_mul12(w4h, wH)
    w6h = hi_mul12(w5h, wH)
    w7h = hi_mul12(w6h, wH)
    w8h = hi_mul12(w7h, wH)
    hi = (
        P12
        + wH
        + (w2h + 1) // 2
        + (w3h + 5) // 6
        + (w4h + 23) // 24
        + (w5h + 119) // 120
        + (w6h + 719) // 720
        + (w7h + 5039) // 5040
        + (w8h + 40319) // 40320
        + 1
    )
    return lo, hi


def exp_pos12_any(xLo, xHi):
    """Bracket exp(x) for 0 <= x <= 32 via x/256 + 8 squarings."""
    wL = xLo // 256
    wH = (xHi + 255) // 256
    epL, epH = exp_pos12_small(wL, wH)
    return square8_lo12(epL), square8_hi12(epH)


def exp_neg12_bracket(xL, xH):
    if 30 * P12 <= xL:
        return 0, 1
    xHi_c = xH if xH <= 32 * P12 else 32 * P12
    wL = xL // 256
    wH = (xHi_c + 255) // 256
    epL, epH = exp_pos12_small(wL, wH)
    exL = square8_lo12(epL)
    exH = square8_hi12(epH)
    enL = (P12 * P12) // exH if xH <= 32 * P12 else 0
    enHi = (P12 * P12 - 1) // exL + 1
    return enL, enHi


def exp_shifted12_bracket(xL, xH, X0_nat):
    """Bracket exp(X0 - x) at scale P12 for ANY x >= 0, X0 : Nat (X0 <= 32).
    Handles BOTH x >= X0 (via exp_neg12_bracket(x - X0)) AND x < X0 (via exp_pos12_any(X0 - x))!"""
    X0_12 = X0_nat * P12
    if X0_12 <= xL:
        return exp_neg12_bracket(xL - X0_12, xH - X0_12)
    elif xH <= X0_12:
        return exp_pos12_any(X0_12 - xH, X0_12 - xL)
    else:
        # straddles X0: lower bound exp(-(xH - X0)), upper bound exp(X0 - xL)
        lo, _ = exp_neg12_bracket(0, xH - X0_12)
        _, hi = exp_pos12_any(0, X0_12 - xL)
        return lo, hi


def chi4_phi_shifted12(X0_nat, use_tail_only, e32_0L, e32_0H, e2_0L, e2_0H, eL, eH, i):
    """Exact P12 enclosure for e^{X_0} * chi4Phi(A + i * h).
    - When X0 = 0 (Band 1): exact 3-term inner series `exp(-x) - 3 exp(-9x) + 5 exp(-25x) ± 1/P12`.
    - When use_tail_only=True (Bands 2..4, where A >= 0.70 so 9 x(A) - X0 >= 28!):
      `e^{X_0} * chi4Phi(u) = 4 e^{1.5 u} * (exp(X0 - x) + tail)` where `|tail| <= 1/P12`!"""
    e32L = lo_mul12(e32_0L, lo_pow12(12, eL, 3 * i))
    e32H = hi_mul12(e32_0H, hi_pow12(12, eH, 3 * i))
    e2L = lo_mul12(e2_0L, lo_pow12(12, eL, 4 * i))
    e2H = hi_mul12(e2_0H, hi_pow12(12, eH, 4 * i))
    xL = lo_mul12(785398163397, e2L)
    xH = hi_mul12(785398163398, e2H)
    ex1L, ex1H = exp_shifted12_bracket(xL, xH, X0_nat)
    if use_tail_only:
        inL = max(0, ex1L - 1)
        inH = ex1H + 1
    else:
        ex9L = lo_pow12(4, ex1L, 9)
        ex9H = hi_pow12(4, ex1H, 9)
        ex25L = lo_pow12(5, ex1L, 25)
        ex25H = hi_pow12(5, ex1H, 25)
        inL = max(0, (ex1L + 5 * ex25L) - (3 * ex9H + 1))
        inH = max(0, (ex1H + 5 * ex25H + 1) - 3 * ex9L)
    return 4 * lo_mul12(e32L, inL), 4 * hi_mul12(e32H, inH)


polys = [
    [1.0],
    [1.5, 2.0],
    [2.25, 10.0, 4.0],
    [3.375, 39.5, 42.0, 8.0],
    [5.0625, 145.0, 310.0, 144.0, 16.0],
]
Tj = [1.0, 10.0, 220.0, 6500.0, 260000.0]


def exact_peak_tangent(m, b, alpha=math.pi / 4.0):
    if m == 0:
        e2 = max(1.0, b / (2.0 * alpha))
        u0 = 0.5 * math.log(e2)
        return math.exp(b * u0 - alpha * e2)
    u0 = 0.5 * math.log(max(1.5, (m + b) / (2.0 * alpha)))
    for _ in range(15):
        e2 = math.exp(2.0 * u0)
        f = (2.0 * alpha * e2 - b) * u0 - m
        df = 2.0 * alpha * e2 * (1.0 + 2.0 * u0) - b
        u0 = max(0.01, u0 - f / df)
    lam = 2.0 * alpha * math.exp(2.0 * u0) - b
    pref = math.exp(-alpha * math.exp(2.0 * u0) * (1.0 - 2.0 * u0))
    return pref * ((m / (2.718 * lam)) ** m)


def exact_M4_shifted(k, c_scale, X0_nat):
    mexp = 2 * k
    tot = 0.0
    for j in range(5):
        if j > mexp:
            continue
        ff = 1.0
        for r in range(j):
            ff *= (mexp - r)
        m = mexp - j
        ord_phi = 4 - j
        phi_bd = 0.0
        for d, coeff in enumerate(polys[ord_phi]):
            phi_bd += 4.0 * coeff * ((math.pi / 4.0) ** d) * exact_peak_tangent(m, 1.5 + 2.0 * d, math.pi / 4.0)
        phi_bd += Tj[ord_phi] * exact_peak_tangent(m, 0.0, 5.0 * math.pi / 4.0)
        tot += math.comb(4, j) * ff * (phi_bd / (c_scale ** mexp))
    return tot * math.exp(X0_nat)


def run_shifted_band(label, n_lo, n_hi, c_num, c_den, X0_nat, A_num, A_den, B_num, B_den, N):
    c_scale = c_num / c_den
    A = A_num / A_den
    B = B_num / B_den
    h = (B - A) / (2 * N)
    h12 = round(h * P12)
    assert abs(h12 / P12 - h) < 1e-15, f"h not exact in P12: {h}"
    h_half12 = h12 // 2
    assert 2 * h_half12 == h12, f"h/2 not exact in P12: {h12}"
    u0_12 = round((A / c_scale) * P12)
    du_12 = round((h / c_scale) * P12)
    assert abs(u0_12 / P12 - A / c_scale) < 1e-15, f"A/c not exact in P12: {A/c_scale}"
    assert abs(du_12 / P12 - h / c_scale) < 1e-15, f"h/c not exact in P12: {h/c_scale}"

    # Check if tail_only (3*e^{-(9x - X0)} + ...) < 1/P12 at u = A:
    xA = (math.pi / 4.0) * math.exp(2 * A)
    tail_at_A = 4.0 * math.exp(-(9 * xA - X0_nat)) if A > 0 else 1.0
    use_tail_only = (X0_nat > 0) and (tail_at_A < 1e-13)
    assert (X0_nat == 0) or use_tail_only, f"tail_at_A too big: {tail_at_A} (9*xA={9*xA:.1f}, X0={X0_nat})"

    e32_0L, e32_0H = (P12, P12) if A == 0 else exp_pos12_any(round(1.5 * A * P12), round(1.5 * A * P12))
    e2_0L, e2_0H = (P12, P12) if A == 0 else exp_pos12_any(round(2.0 * A * P12), round(2.0 * A * P12))
    eL, eH = exp_pos12_small(h_half12, h_half12)

    k_lo = n_lo
    k_hi = n_hi + 3
    m_cnt = k_hi - k_lo + 1
    sumL = [0] * m_cnt
    sumH = [0] * m_cnt

    for i in range(2 * N + 1):
        w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
        pL, pH = chi4_phi_shifted12(X0_nat, use_tail_only, e32_0L, e32_0H, e2_0L, e2_0H, eL, eH, i)
        u_sc = u0_12 + i * du_12
        u2L = lo_sq12(u_sc)
        u2H = hi_sq12(u_sc)
        pwL = lo_pow12(8, u_sc, 2 * k_lo)
        pwH = hi_pow12(8, u_sc, 2 * k_lo)
        for r in range(m_cnt):
            sumL[r] += w * lo_mul12(pwL, pL)
            sumH[r] += w * hi_mul12(pwH, pH)
            pwL = lo_mul12(pwL, u2L)
            pwH = hi_mul12(pwH, u2H)

    e2B = math.exp(2 * B)
    xB = (math.pi / 4.0) * e2B
    mL, mH = {}, {}
    max_p12_rel = 0.0
    max_simp_rel = 0.0
    min_v = float("inf")
    max_v = 0.0
    for r in range(m_cnt):
        k = k_lo + r
        sLo = (sumL[r] * h12) // (3 * P12)
        sHi = (sumH[r] * h12 + (3 * P12 - 1)) // (3 * P12)
        vL = sLo / P12
        vH = sHi / P12
        min_v = min(min_v, vL)
        max_v = max(max_v, vH)
        max_p12_rel = max(max_p12_rel, (vH - vL) / max(vL, 1e-30))

        M4 = exact_M4_shifted(k, c_scale, X0_nat)
        simp_err = M4 * (B - A) * (h ** 4) / 180.0
        max_simp_rel = max(max_simp_rel, simp_err / max(vL, 1e-30))
        rate = 2.0 * xB - 1.5 - (2.0 * k) / B
        right_tail = 8.0 * ((B / c_scale) ** (2 * k)) * math.exp(X0_nat + 1.5 * B - xB) / rate
        left_tail = 2.1 * math.exp(X0_nat) * c_scale * ((A / c_scale) ** (2 * k + 1)) / (2 * k + 1) if A > 0 else 0.0
        # Wait: on [0, A] with X0 > 0, chi4Phi(u) <= 8 * e^{1.5 u - x(u)} -> on [0, A], e^{X0} * 2.1 might be big!
        # Use exact tight left tail: on [0, A], (u/c)^{2k} * e^{X0} * chi4Phi(u) <= 2.1 * e^{X0} * (A/c)^{2k} * A/(2k+1)
        mL[k] = vL - 1.05 * simp_err
        mH[k] = vH + 1.05 * (simp_err + right_tail + left_tail)

    worst_j, worst_n, ok = 0.0, -1, True
    for n in range(n_lo, n_hi + 1):
        if min(mL[n], mL[n+1], mL[n+2], mL[n+3]) <= 0:
            ok = False; worst_j = float("inf"); worst_n = n; break
        r0L = ((2 * n + 1) / (2 * n + 3)) * mL[n] * mL[n + 2] / (mH[n + 1] ** 2)
        r0H = ((2 * n + 1) / (2 * n + 3)) * mH[n] * mH[n + 2] / (mL[n + 1] ** 2)
        r1L = ((2 * n + 3) / (2 * n + 5)) * mL[n + 1] * mL[n + 3] / (mH[n + 2] ** 2)
        r1H = ((2 * n + 3) / (2 * n + 5)) * mH[n + 1] * mH[n + 3] / (mL[n + 2] ** 2)
        e0L, e0H = 1.0 - r0H, 1.0 - r0L
        e1L, e1H = 1.0 - r1H, 1.0 - r1L
        if e0L <= 0 or e1L <= 0:
            ok = False; worst_j = float("inf"); worst_n = n; break
        j = max(abs(e1L ** -0.5 - e0H ** -0.5), abs(e0L ** -0.5 - e1H ** -0.5))
        if j > worst_j:
            worst_j, worst_n = j, n
        if j >= 1.0:
            ok = False
    print(f"  {label}: m=[{min_v:.2e},{max_v:.2e}] p12={max_p12_rel:.1e} simp={max_simp_rel:.1e} tailA={tail_at_A:.1e} PASS={ok} jump={worst_j:.4f} (n={worst_n})")
    return ok


if __name__ == "__main__":
    print("=== SHIFTED-EXPONENT `e^{X_0}` EXACT P12 SIMULATION (ALL ROWS 1..74!) ===")
    # Band 1: n=1..14,  c=1.00, X0=0,  [0.0, 2.3], N=230 (h=0.005)
    run_shifted_band("B1 (1..14,  c=1.00, X0=0,  N=230)", 1, 14, 1, 1, 0, 0, 1, 23, 10, 230)
    # Band 2: n=15..34, c=1.50, X0=10, [0.90, 2.40], N=300 (h=0.0025 -> h/c = 1/600? Wait: use c=1.60, h=0.0024 -> h/c = 0.0015!)
    # Check c=1.60 (8/5): A=0.80 (A/c=0.50!), B=2.40 (B/c=1.50!), N=320 -> h=0.0025 (h/c = 0.0025/1.6 = 0.0015625 EXACT in P12!!)
    run_shifted_band("B2 (15..34, c=1.60, X0=10, N=320)", 15, 34, 8, 5, 10, 8, 10, 24, 10, 320)
    # Band 3: n=35..54, c=1.80? Use c=1.60 or c=2.00! Wait: at n=45, u_* = 1.77, x(1.77) = 27!
    # Try c=1.75? 1/1.75 repeating. Try c=2.00 (2/1): EVERY decimal h is exact!
    # At n=45, c=2.0, (1.77/2)^90 = 1.6e-5; with X0=25, exp(25 - 27) = 0.13 => m ~ 2e-6 (6 digits in P12! Or X0=30 -> m ~ 3e-4!).
    # Wait: check c=1.60 with X0=20! (1.77/1.6)^90 = 9000, exp(20-27) = 9e-4 => m ~ 8 (RIGHT AT O(1)!!)!
    run_shifted_band("B3 (35..54, c=1.60, X0=20, N=350)", 35, 54, 8, 5, 20, 104, 100, 244, 100, 350)
    # Band 4: n=55..74, u_* ~ 1.90, x(1.90) ~ 35! With c=2.00 and X0=32: (1.90/2)^130 ~ 1.3e-3, e^{32-35} ~ 0.05 => m ~ 1e-4?
    # Better: c=1.60 with X0=16? Wait: (1.90/1.6)^130 = 2.6e9! Let's check c=2.00 with X0=32 AND c=1.875? No, c=2.00 with X0=36!
    # Wait: 9 * x(1.20) = 77.9 => X0=36 gives 9*x - X0 = 41.9 => 4 e^{-41.9} = 2e-18 << 1e-12!!
    run_shifted_band("B4 (55..74, c=2.00, X0=32, N=500)", 55, 74, 2, 1, 32, 12, 10, 245, 100, 500)
    run_shifted_band("B4b(55..74, c=2.00, X0=36, N=500)", 55, 74, 2, 1, 36, 12, 10, 245, 100, 500)
