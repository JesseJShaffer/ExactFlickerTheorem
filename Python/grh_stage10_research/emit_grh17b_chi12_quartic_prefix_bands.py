#!/usr/bin/env python3
"""
Emit pure-Nat P36 binary-tree band certificates for L(s, chi_{+12}) degree-4 quartic Jensen
hyperbolicity on n = 0..119 across TWO compact Lean modules (< 600 lines each, LAW-5 < 900L):
  - Chi12QuarticPrefixBands0To59.lean   (Q1: 0..19, Q2: 20..39, Q3: 40..59 — standard M4)
  - Chi12QuarticPrefixBands60To119.lean (Q4: 60..79, Q5: 80..99, Q6: 100..119 — wide512 + S0 shift)
plus the unconditional all-n capstone theorem Chi12AllNQuarticJensenTheorem.lean.

Bit-exact mirror of Chi12P36QuarticBandCertEngine and Chi12P36WideM4Engine.
"""
import math
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

from probe_grh12_p36_cert import (
    P36, PI_LO36, PI_HI36, ceil_div, lo_mul36, hi_mul36, lo_sq36, hi_sq36,
    lo_pow36, hi_pow36, exp_pos36_small, exp_pos36_any, exp_neg36_bracket,
)
from probe_grh12_tangent_p36 import tangent_pow36
from emit_grh16_chi12_prefix_bands import (
    PI12_LO36, PI12_HI36,
    chi12_band_packed36_win, chi12_scaled_m4_check_and_hi36,
    chi12_err_simp_hi36, chi12_err_left_hi36, chi12_err_right_hi36,
    build_simpson_tree, collect_leaves, format_nat_list, format_pair_list,
    format_mom_list, build_tree_term,
)


def pow_mul_list_lo36(w2Lo, phiLo, m, pLo):
    out = []
    cur = pLo
    for _ in range(m):
        out.append(lo_mul36(cur, phiLo))
        cur = lo_mul36(cur, w2Lo)
    return out


def pow_mul_list_hi36(w2Hi, phiHi, m, pHi):
    out = []
    cur = pHi
    for _ in range(m):
        out.append(hi_mul36(cur, phiHi))
        cur = hi_mul36(cur, w2Hi)
    return out


def chi12_phi_node36_shift(S0, eA12L, eA12H, eA2L, eA2H, eL, eH, i):
    e12L = lo_mul36(eA12L, lo_pow36(13, eL, i))
    e12H = hi_mul36(eA12H, hi_pow36(13, eH, i))
    e2L = lo_mul36(eA2L, lo_pow36(13, eL, 4 * i))
    e2H = hi_mul36(eA2H, hi_pow36(13, eH, 4 * i))
    xL = lo_mul36(PI12_LO36, e2L)
    xH = hi_mul36(PI12_HI36, e2H)
    sN = S0 * P36
    assert xL >= sN, f"xL < S0*P36 at i={i}"
    ex1 = exp_neg36_bracket(xL - sN, xH - sN)
    ex25 = exp_neg36_bracket(25 * xL - sN, 25 * xH - sN)
    ex49 = exp_neg36_bracket(49 * xL - sN, 49 * xH - sN)
    ex121 = exp_neg36_bracket(121 * xL - sN, 121 * xH - sN)
    ex169 = exp_neg36_bracket(169 * xL - sN, 169 * xH - sN)
    ex289 = exp_neg36_bracket(289 * xL - sN, 289 * xH - sN)
    posL = ex1[0] + ex121[0] + ex169[0]
    posH = ex1[1] + ex121[1] + ex169[1] + 1
    negL = ex25[0] + ex49[0] + ex289[0]
    negH = ex25[1] + ex49[1] + ex289[1] + 1
    return (4 * lo_mul36(e12L, max(0, posL - negH)), 4 * hi_mul36(e12H, max(0, posH - negL)))


def chi12_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i):
    uN = aN + i * hN
    phi = chi12_phi_node36_shift(S0, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
    wLo = (cDen * uN) // cNum
    wHi = ceil_div(cDen * uN, cNum)
    w2Lo = lo_sq36(wLo)
    w2Hi = hi_sq36(wHi)
    p0Lo = lo_pow36(8, wLo, 2 * kStart)
    p0Hi = hi_pow36(8, wHi, 2 * kStart)
    return pow_mul_list_lo36(w2Lo, phi[0], m, p0Lo) + pow_mul_list_hi36(w2Hi, phi[1], m, p0Hi)


def chi12_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, utN, e2Lo, e2Hi, e2tLo, e2tHi):
    twoA = 2 * lo_mul36(PI12_LO36, e2Lo)
    expoHi = hi_mul36(PI12_HI36, hi_mul36(2 * u0N - P36, e2Hi)) + S0 * P36
    lamT = 2 * lo_mul36(PI_LO36, e2tLo)
    tailExpoHi = hi_mul36(PI_HI36, hi_mul36(2 * utN - P36, e2tHi)) + S0 * P36
    ok = (
        2 <= k and 0 < cNum and 0 < cDen and 2 * k < 256
        and P36 // 2 <= u0N <= 3 * P36 and P36 // 2 <= utN <= 3 * P36
        and (17 * P36) // 2 < twoA and expoHi <= 512 * P36
        and 0 < lamT and tailExpoHi <= 128 * P36
    )
    if not ok:
        return False, 0
    lam0 = twoA - P36 // 2
    lam1 = twoA - (5 * P36) // 2
    lam2 = twoA - (9 * P36) // 2
    lam3 = twoA - (13 * P36) // 2
    lam4 = twoA - (17 * P36) // 2
    prefMain = hi_sq36(hi_sq36(exp_pos36_any(0, ceil_div(expoHi, 4))[1]))
    prefTail = exp_pos36_any(0, tailExpoHi)[1]
    a1 = PI12_HI36
    a2 = hi_sq36(a1)
    a3 = hi_mul36(a2, a1)
    a4 = hi_sq36(a2)
    f0 = lambda p: hi_mul36(prefMain, 4 * tangent_pow36(p, lam0)) + hi_mul36(prefTail, 1 * tangent_pow36(p, lamT))
    f1 = lambda p: hi_mul36(prefMain, 2 * tangent_pow36(p, lam0) + 8 * hi_mul36(a1, tangent_pow36(p, lam1))) + hi_mul36(prefTail, 4 * tangent_pow36(p, lamT))
    f2 = lambda p: hi_mul36(prefMain, 1 * tangent_pow36(p, lam0) + 24 * hi_mul36(a1, tangent_pow36(p, lam1)) + 16 * hi_mul36(a2, tangent_pow36(p, lam2))) + hi_mul36(prefTail, 70 * tangent_pow36(p, lamT))
    f3 = lambda p: hi_mul36(prefMain, 1 * tangent_pow36(p, lam0) + 62 * hi_mul36(a1, tangent_pow36(p, lam1)) + 120 * hi_mul36(a2, tangent_pow36(p, lam2)) + 32 * hi_mul36(a3, tangent_pow36(p, lam3))) + hi_mul36(prefTail, 2000 * tangent_pow36(p, lamT))
    f4 = lambda p: hi_mul36(prefMain, 1 * tangent_pow36(p, lam0) + 156 * hi_mul36(a1, tangent_pow36(p, lam1)) + 664 * hi_mul36(a2, tangent_pow36(p, lam2)) + 448 * hi_mul36(a3, tangent_pow36(p, lam3)) + 64 * hi_mul36(a4, tangent_pow36(p, lam4))) + hi_mul36(prefTail, 80000 * tangent_pow36(p, lamT))
    m = 2 * k
    raw = (
        m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4)
        + 4 * m * (m - 1) * (m - 2) * f1(m - 3)
        + 6 * m * (m - 1) * f2(m - 2)
        + 4 * m * f3(m - 1)
        + f4(m)
    )
    return True, ceil_div(raw * (cDen ** m), cNum ** m)


def check_quartic_node36(n, p, q, want_pos, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H):
    a1, a3, a5, a7 = 2 * n + 1, 2 * n + 3, 2 * n + 5, 2 * n + 7
    p2 = p * p; p3 = p2 * p; p4 = p2 * p2
    q2 = q * q; q3 = q2 * q; q4 = q2 * q2
    w0 = 16 * a1 * a3 * a5 * a7 * q4
    w1 = 32 * a3 * a5 * a7 * p * q3
    w2 = 24 * a5 * a7 * p2 * q2
    w3 = 8 * a7 * p3 * q
    w4 = p4
    eL = w0 * m0L + w2 * m2L + w4 * m4L
    eH = w0 * m0H + w2 * m2H + w4 * m4H
    oL = w1 * m1L + w3 * m3L
    oH = w1 * m1H + w3 * m3H
    return (oH < eL) if want_pos else (eH < oL)


def check_quartic_row36(n, nd, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H):
    p1, p2, p3, q = nd
    if not (0 < m4L and 0 < q and p2 < p1 and p3 < p2):
        return False
    return (
        check_quartic_node36(n, p1, q, False, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H)
        and check_quartic_node36(n, p2, q, True, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H)
        and check_quartic_node36(n, p3, q, False, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H)
    )


def find_quartic_nodes(n, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H):
    m0 = 0.5 * (m0L + m0H) / P36
    m1 = 0.5 * (m1L + m1H) / P36
    m2 = 0.5 * (m2L + m2H) / P36
    m3 = 0.5 * (m3L + m3H) / P36
    m4 = 0.5 * (m4L + m4H) / P36
    a1, a3, a5, a7 = 2 * n + 1, 2 * n + 3, 2 * n + 5, 2 * n + 7
    c0 = 16.0 * a1 * a3 * a5 * a7 * m0
    c1 = 32.0 * a3 * a5 * a7 * m1
    c2 = 24.0 * a5 * a7 * m2
    c3 = 8.0 * a7 * m3
    c4 = m4

    def poly(t):
        return c0 - c1 * t + c2 * t**2 - c3 * t**3 + c4 * t**4

    def deriv(t):
        return -c1 + 2 * c2 * t - 3 * c3 * t**2 + 4 * c4 * t**3

    disc2 = (6 * c3) ** 2 - 4 * (12 * c4) * (2 * c2)
    assert disc2 > 0, f"n={n}: deriv2 disc <= 0"
    sq = math.sqrt(disc2)
    i1 = (6 * c3 - sq) / (24 * c4)
    i2 = (6 * c3 + sq) / (24 * c4)
    hi = i2 * 2.0 + 10.0
    while deriv(hi) <= 0:
        hi *= 2.0

    def bisect(fn, a, b):
        fa = fn(a)
        for _ in range(80):
            mid = 0.5 * (a + b)
            fm = fn(mid)
            if (fa <= 0 and fm <= 0) or (fa >= 0 and fm >= 0):
                a, fa = mid, fm
            else:
                b = mid
        return 0.5 * (a + b)

    t3 = bisect(deriv, 0.0, i1)
    t2 = bisect(deriv, i1, i2)
    t1 = bisect(deriv, i2, hi)
    assert poly(t3) < 0 and poly(t2) > 0 and poly(t1) < 0, f"n={n}: extrema signs wrong"

    for q in (1, 10, 100, 1000, 10000):
        p1 = max(3, int(round(t1 * q)))
        p2 = max(2, int(round(t2 * q)))
        p3 = max(1, int(round(t3 * q)))
        if p1 > p2 > p3 > 0 and check_quartic_row36(n, (p1, p2, p3, q), m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H, m4L, m4H):
            return (p1, p2, p3, q)
    raise AssertionError(f"n={n}: no passing (p1,p2,p3,q) found! t=({t1:.4f}, {t2:.4f}, {t3:.4f})")


def compute_chi12_quartic_band(name, kStart, nHi, cNum, cDen, aCent, bCent, N, fuel, leaf_fuel, wide=False, S0=0):
    kEnd = nHi + 4
    m = kEnd - kStart + 1
    assert 2 * kEnd + 1 < 256, f"{name}: 2*kEnd+1 >= 256"
    aN = aCent * (P36 // 100)
    bN = bCent * (P36 // 100)
    assert (bN - aN) % (2 * N) == 0, f"{name}: (bN-aN) not divisible by 2N"
    hN = (bN - aN) // (2 * N)
    assert hN % 2 == 0, f"{name}: hN odd"
    half_hN = hN // 2
    assert 2 * N + 1 <= (1 << fuel)
    assert 8 * N < (1 << 13)
    assert half_hN <= P36 // 16

    eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
    eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
    eL, eH = exp_pos36_small(half_hN, half_hN)
    if wide:
        assert eL >= P36 and S0 * P36 <= lo_mul36(PI12_LO36, eA2L)
        eS0Hi = exp_pos36_any(0, S0 * P36)[1]
        g_vals = [
            chi12_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
            for i in range(2 * N + 1)
        ]
    else:
        eS0Hi = P36
        g_vals = [
            chi12_band_packed36_win(kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
            for i in range(2 * N + 1)
        ]

    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]

    e2BLo = exp_pos36_any(2 * bN, 2 * bN)[0]
    xBLoN = lo_mul36(PI12_LO36, e2BLo)
    e05BHiN = exp_pos36_any(bN // 2, (bN + 1) // 2)[1]
    if wide:
        assert S0 * P36 <= xBLoN
        eNegxBHiN = exp_neg36_bracket(xBLoN - S0 * P36, xBLoN - S0 * P36 + 1)[1]
    else:
        eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    u0_range = range(140, 286, 2)
    ut_range = range(50, 140, 4)
    e2_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in u0_range}
    e2t_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in ut_range}

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    mLo, mHi = {}, {}
    worst_rel = 0.0
    for r in range(m):
        k = kStart + r
        sLo = (sumVec[r] * hN) // (3 * P36)
        sHi = (sumVec[m + r] * hN + (3 * P36 - 1)) // (3 * P36)
        best = None
        for u0 in u0_range:
            u0N = u0 * (P36 // 100)
            e2 = e2_cache[u0]
            for ut in ut_range:
                utN = ut * (P36 // 100)
                e2t = e2t_cache[ut]
                if wide:
                    ok, M4Hi = chi12_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
                else:
                    ok, M4Hi = chi12_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
                if not ok:
                    continue
                errS = chi12_err_simp_hi36(M4Hi, bN - aN, hN)
                if best is None or errS < best[0]:
                    best = (errS, u0, ut, e2, e2t)
        assert best is not None, f"{name}: no valid (u0, ut) at k={k}"
        errS, u0, ut, e2, e2t = best
        errL_raw = chi12_err_left_hi36(k, aN, cNum, cDen)
        errL = hi_mul36(eS0Hi, errL_raw) if wide else errL_raw
        errR = chi12_err_right_hi36(k, bN, cNum, cDen, xBLoN, e05BHiN, eNegxBHiN)
        assert errS < sLo, f"{name}: errS >= sLo at k={k} (errS={errS}, sLo={sLo})"
        mLo[k] = sLo - errS
        mHi[k] = sHi + errS + errL + errR
        worst_rel = max(worst_rel, (mHi[k] - mLo[k]) / mLo[k])
        u0s.append(u0)
        uts.append(ut)
        e2s.append(e2)
        e2ts.append(e2t)
        moms.append((True, mLo[k], mHi[k]))

    nodes = []
    for n in range(kStart, nHi + 1):
        nd = find_quartic_nodes(
            n, mLo[n], mHi[n], mLo[n + 1], mHi[n + 1], mLo[n + 2], mHi[n + 2],
            mLo[n + 3], mHi[n + 3], mLo[n + 4], mHi[n + 4],
        )
        nodes.append(nd)
    max_q = max(nd[3] for nd in nodes)
    print(
        f"[{name}] n={kStart}..{nHi} (k={kStart}..{kEnd}) PASS | wide={wide} S0={S0} N={N} fuel={fuel} "
        f"leaves={len(leaves)} max_leaf={max(lf['len'] for lf in leaves)} worst_rel={worst_rel:.2e} max_q={max_q}"
    )
    return {
        "name": name, "prefix": name.lower(), "wide": wide, "S0": S0, "eS0Hi": eS0Hi,
        "kStart": kStart, "nHi": nHi, "kEnd": kEnd, "m": m,
        "cNum": cNum, "cDen": cDen, "aN": aN, "bN": bN, "hN": hN, "half_hN": half_hN,
        "N": N, "fuel": fuel, "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H), "eH": (eL, eH),
        "xBLoN": xBLoN, "e05BHiN": e05BHiN, "eNegxBHiN": eNegxBHiN,
        "u0s": u0s, "uts": uts, "e2s": e2s, "e2ts": e2ts, "moms": moms, "nodes": nodes,
        "leaves": leaves, "tree": tree, "sumVec": sumVec,
    }


def format_node_list(xs):
    return "[" + ", ".join(f"({a}, {b}, {c}, {d})" for a, b, c, d in xs) + "]"


def render_quartic_band_section(band):
    p = band["prefix"]
    wide, S0, eS0Hi = band["wide"], band["S0"], band["eS0Hi"]
    kStart, nHi, m, N, fuel = band["kStart"], band["nHi"], band["m"], band["N"], band["fuel"]
    aN, bN, hN, half_hN = band["aN"], band["bN"], band["hN"], band["half_hN"]
    cNum, cDen = band["cNum"], band["cDen"]
    eA12L, eA12H = band["eA12"]
    eA2L, eA2H = band["eA2"]
    eL, eH = band["eH"]
    xBLoN, e05BHiN, eNegxBHiN = band["xBLoN"], band["e05BHiN"], band["eNegxBHiN"]

    lines = []
    lines.append(f"-- Band {band['name']}: n = {kStart}..{nHi} (N = {N}, m = {m}, c = {cNum}/{cDen}, wide = {wide}, S0 = {S0})")
    if wide:
        lines.append(
            f"private abbrev {p}G : ℕ → List ℕ := chi12BandPacked36Shift {S0} {kStart} {m} {aN} {hN} {cNum} {cDen} "
            f"{eA12L} {eA12H} {eA2L} {eA2H} {eL} {eH}"
        )
    else:
        lines.append(
            f"private abbrev {p}G : ℕ → List ℕ := chi12BandPacked36Win {kStart} {m} {aN} {hN} {cNum} {cDen} "
            f"{eA12L} {eA12H} {eA2L} {eA2H} {eL} {eH}"
        )
    for lf in band["leaves"]:
        idx = lf["leaf_idx"]
        lines.append(
            f"private theorem {p}_L{idx:03d} : "
            f"simpRangeVecSum {N} {p}G {lf['fuel']} {lf['start']} {lf['len']} = "
            f"{format_nat_list(lf['val'])} := rfl"
        )
    lines.append(f"private def {p}SumVec : List ℕ := {format_nat_list(band['sumVec'])}")
    lines.append(f"private def {p}U0s : List ℕ := {format_nat_list(band['u0s'])}")
    lines.append(f"private def {p}Uts : List ℕ := {format_nat_list(band['uts'])}")
    lines.append(f"private def {p}E2s : List (ℕ × ℕ) := {format_pair_list(band['e2s'])}")
    lines.append(f"private def {p}E2ts : List (ℕ × ℕ) := {format_pair_list(band['e2ts'])}")
    lines.append(f"private def {p}Moms : List (Bool × ℕ × ℕ) := {format_mom_list(band['moms'])}")
    lines.append(f"private def {p}Nodes : List (ℕ × ℕ × ℕ × ℕ) := {format_node_list(band['nodes'])}")
    if wide:
        lines.append(f"private theorem {p}_eS0 : (expPos36_any 0 ({S0} * P36)).2 = {eS0Hi} := rfl")
    lines.append(f"private theorem {p}_eA12 : expPos36_any ({aN} / 2) (({aN} + 1) / 2) = ({eA12L}, {eA12H}) := rfl")
    lines.append(f"private theorem {p}_eA2 : expPos36_any (2 * {aN}) (2 * {aN}) = ({eA2L}, {eA2H}) := rfl")
    lines.append(f"private theorem {p}_eH : expPos36_small {half_hN} {half_hN} = ({eL}, {eH}) := rfl")

    def build_tree_term3(prefix, node):
        if "leaf_idx" in node:
            return f"{prefix}_L{node['leaf_idx']:03d}"
        return f"(simpRangeVecSum_pair rfl rfl {build_tree_term3(prefix, node['left'])} {build_tree_term3(prefix, node['right'])})"

    lines.append(f"private theorem {p}_sum : simpRangeVecSum {N} {p}G {fuel} 0 {2 * N + 1} = {p}SumVec :=")
    lines.append(f"  ({build_tree_term3(p, band['tree'])}).trans rfl")
    lines.append(
        f"private theorem {p}_bVals : "
        f"(loMul36 PI12_LO36 (expPos36_any (2 * {bN}) (2 * {bN})).1, "
        f"(expPos36_any ({bN} / 2) (({bN} + 1) / 2)).2) = ({xBLoN}, {e05BHiN}) := rfl"
    )
    if wide:
        lines.append(
            f"private theorem {p}_eNeg : "
            f"(expNeg36_bracket ({xBLoN} - {S0} * P36) ({xBLoN} - {S0} * P36 + 1)).2 = {eNegxBHiN} := rfl"
        )
    else:
        lines.append(f"private theorem {p}_eNeg : (expNeg36_bracket {xBLoN} ({xBLoN} + 1)).2 = {eNegxBHiN} := rfl")
    lines.append(f"private theorem {p}_e2s : expPosList36 {p}U0s = {p}E2s := rfl")
    lines.append(f"private theorem {p}_e2ts : expPosList36 {p}Uts = {p}E2ts := rfl")
    if wide:
        lines.append(
            f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
            f"chi12BandMomentCert36Wide {S0} {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{eS0Hi} {xBLoN} {e05BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
        )
    else:
        lines.append(
            f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
            f"chi12BandMomentCert36 {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{xBLoN} {e05BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
        )
    chunk_sz = 6
    chunks, idx = [], 0
    while idx < m:
        sz = min(chunk_sz, m - idx)
        c_idx = len(chunks)
        chunks.append((c_idx, idx, sz, band["moms"][idx:idx + sz]))
        lines.append(
            f"private theorem {p}_M{c_idx} : "
            f"buildMomFrom {p}MCert {idx} {sz} = {format_mom_list(band['moms'][idx:idx + sz])} := rfl"
        )
        idx += sz
    lines.append(f"private theorem {p}_moms : buildMomFrom {p}MCert 0 {m} = {p}Moms := by")
    cur_len = chunks[0][2]
    lines.append(f"  have h0 : buildMomFrom {p}MCert 0 {cur_len} = {format_mom_list(chunks[0][3])} := {p}_M0")
    for c_idx, start_i, sz, _ in chunks[1:]:
        new_len = cur_len + sz
        lines.append(
            f"  have h{c_idx} : buildMomFrom {p}MCert 0 {new_len} = "
            f"buildMomFrom {p}MCert 0 {cur_len} ++ buildMomFrom {p}MCert {start_i} {sz} := "
            f"buildMomFrom_append {p}MCert 0 {cur_len} {sz}"
        )
        lines.append(f"  rw [h{c_idx - 1}, {p}_M{c_idx}] at h{c_idx}")
        cur_len = new_len
    lines.append(f"  exact h{len(chunks) - 1}.trans rfl")
    lines.append(
        f"private theorem {p}_cert : "
        f"chi12CheckQuarticBandCert36 {kStart} {m} {N} {aN} {bN} {half_hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms {p}Nodes = true := rfl"
    )
    lines.append(f"/-- Certified degree-4 quartic Jensen hyperbolicity for `L(s, χ_{{+12}})` on `{kStart} ≤ n ≤ {nHi}`. -/")
    lines.append(f"theorem chi12_{p}_deg4_jensen_hyperbolic (n : ℕ) (hlo : {kStart} ≤ n) (hhi : n ≤ {nHi}) :")
    lines.append("    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) :=")
    if wide:
        lines.append(
            f"  chi12_band_all_rows_deg4_hyperbolic_wide (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"(by norm_num : {S0} ≤ 128) (by unfold P36; norm_num : P36 ≤ {eL}) "
            f"(Nat.le_of_ble_eq_true (rfl : Nat.ble ({S0} * P36) (loMul36 PI12_LO36 {eA2L}) = true)) "
            f"(Nat.le_of_ble_eq_true (rfl : Nat.ble ({S0} * P36) {xBLoN} = true)) "
            f"{p}_eS0 {p}_eA12 {p}_eA2 {p}_eH {p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    else:
        lines.append(
            f"  chi12_band_all_rows_deg4_hyperbolic (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"{p}_eA12 {p}_eA2 {p}_eH {p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    lines.append("")
    return "\n".join(lines)


def emit_prefix_module(mod_name, thm_name, nLo, nHi, bands, use_wide=False):
    imp_line = (
        "public import RiemannHypothesis.Research.Chi12P36WideM4Engine"
        if use_wide else
        "public import RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine"
    )
    open_extra = (
        "\nopen ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36ShiftedNodeEngine"
        "\nopen ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WideM4Engine"
        if use_wide else ""
    )
    header = f"""module

{imp_line}

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36QuarticBandCertEngine{open_extra}

@[expose] public section

private theorem simpRangeVecSum_pair {{N fuel start len : ℕ}} {{g : ℕ → List ℕ}} {{vl vr : List ℕ}}
    (h0 : (len == 0) = false) (h1 : (len == 1) = false)
    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)
    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :
    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by
  unfold simpRangeVecSum
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [hl, hr]

"""
    body = "\n".join(render_quartic_band_section(b) for b in bands)
    b0, b1, b2 = bands
    s0, s1 = b0["nHi"], b1["nHi"]
    lo_arg = f"(hlo : {nLo} ≤ n) " if nLo > 0 else ""
    lo_pf = "hlo" if nLo > 0 else "(Nat.zero_le n)"
    comb = f"""/-- Certified degree-4 quartic Jensen hyperbolicity for `L(s, χ_{{+12}})` on `{nLo} ≤ n ≤ {nHi}`. -/
theorem {thm_name} (n : ℕ) {lo_arg}(hhi : n ≤ {nHi}) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  by_cases h0 : n ≤ {s0}
  · exact chi12_{b0['prefix']}_deg4_jensen_hyperbolic n {lo_pf} h0
  · by_cases h1 : n ≤ {s1}
    · exact chi12_{b1['prefix']}_deg4_jensen_hyperbolic n (by linarith) h1
    · exact chi12_{b2['prefix']}_deg4_jensen_hyperbolic n (by linarith) hhi

end

#print axioms {thm_name}

end ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}
"""
    return header + body + comb


def emit_capstone():
    return """module

public import RiemannHypothesis.Research.Chi12QuarticPrefixBands0To59
public import RiemannHypothesis.Research.Chi12QuarticPrefixBands60To119
public import RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticPrefixBands0To59
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticPrefixBands60To119
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem

@[expose] public section

/-- **`GRH17b` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR `L(s, χ_{+12})`):**
    For EVERY natural number `n : ℕ`, the degree-4 Dirichlet–Pólya Jensen polynomial
    `J^{4,n}_{χ_{+12}}(X)` of the primitive even composite-conductor character
    `χ_{+12} = χ_{-3} · χ_{-4}` (`d = +12`) is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `0 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (0..19)`, `Q2 (20..39)`, `Q3 (40..59)`;
    - `60 ≤ n ≤ 119`: THREE certified `wide512` `P36` 3-point bands `Q4 (60..79)`, `Q5 (80..99)`,
      and `e^{11}`-shifted `Q6 (100..119)`;
    - `120 ≤ n`: unconditional linear-in-`(V2, V3, V4)` 3-point quartic bridge + 4th-moment
      Brascamp–Lieb + exact `u_*`-root `h_n` infimum + global tangent-convexity `V_3` bound
      across 16 zero-gap analytic regimes covering ALL `n ≥ 120` to `∞`. -/
theorem chi12_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  by_cases h59 : n ≤ 59
  · exact chi12_prefix_0_to_59_deg4_jensen_hyperbolic n h59
  · by_cases h119 : n ≤ 119
    · exact chi12_prefix_60_to_119_deg4_jensen_hyperbolic n (by linarith) h119
    · exact chi12_all_n_ge_120_deg4_jensen_hyperbolic n (by linarith)

end

#print axioms chi12_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNQuarticJensenTheorem
"""


def main():
    # Six compact P36 bands covering n = 0..119 (max k = 123, 2*k+1 = 247 < 256)
    # leaf_fuel = 4 keeps max_leaf_len <= 16 nodes per rfl leaf while staying < 600 lines/file!
    q1 = compute_chi12_quartic_band("Q1",   0,  19, 17, 10,   0, 260,  325, 10, 4, wide=False, S0=0)
    q2 = compute_chi12_quartic_band("Q2",  20,  39, 20, 10, 100, 280,  450, 10, 4, wide=False, S0=0)
    q3 = compute_chi12_quartic_band("Q3",  40,  59, 23, 10, 148, 288,  700, 11, 4, wide=False, S0=0)
    q4 = compute_chi12_quartic_band("Q4",  60,  79, 23, 10, 164, 284,  750, 11, 4, wide=True,  S0=0)
    q5 = compute_chi12_quartic_band("Q5",  80,  99, 24, 10, 176, 286,  880, 11, 4, wide=True,  S0=0)
    q6 = compute_chi12_quartic_band("Q6", 100, 119, 25, 10, 194, 294, 1000, 11, 4, wide=True,  S0=11)

    out_dir = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research")
    p0 = os.path.join(out_dir, "Chi12QuarticPrefixBands0To59.lean")
    p1 = os.path.join(out_dir, "Chi12QuarticPrefixBands60To119.lean")
    pc = os.path.join(out_dir, "Chi12AllNQuarticJensenTheorem.lean")
    s0 = emit_prefix_module("Chi12QuarticPrefixBands0To59", "chi12_prefix_0_to_59_deg4_jensen_hyperbolic", 0, 59, [q1, q2, q3], use_wide=False)
    s1 = emit_prefix_module("Chi12QuarticPrefixBands60To119", "chi12_prefix_60_to_119_deg4_jensen_hyperbolic", 60, 119, [q4, q5, q6], use_wide=True)
    sc = emit_capstone()
    for path, src in [(p0, s0), (p1, s1), (pc, sc)]:
        with open(path, "w") as f:
            f.write(src)
        print(f"Wrote {path} ({len(src.splitlines())} lines)")


if __name__ == "__main__":
    main()
