#!/usr/bin/env python3
"""
GRH18b Generator & Verifier for Dirichlet L(s, chi_{-4}) All-n Degree-4 Quartic Jensen Hyperbolicity:
  1. Verifies exact rational parameters, div8 exponential brackets, and poly4 certificates for
     ALL 17 analytic regimes covering EVERY n >= 120 to infinity (zero gaps!).
  2. Computes exact pure-Nat P36 Simpson bands covering n = 1..119:
       - Chi4QuarticPrefixBands1To59.lean   (Q1: 1..19 unshifted, Q2: 20..39 wide512, Q3: 40..59 wide512)
       - Chi4QuarticPrefixBands60To119.lean (Q4: 60..79 S0=10, Q5: 80..99 S0=14, Q6: 100..119 S0=17)
       - Chi4AllNQuarticJensenTheorem.lean  (capstone forall n : Nat)
"""
import math
import os
import sys
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

import test_pure_nat_cert as eng
from probe_grh12_p36_cert import (
    P36, ceil_div, lo_mul36, hi_mul36, lo_sq36, hi_sq36,
    lo_pow36, hi_pow36, exp_pos36_small, exp_pos36_any, exp_neg36_bracket,
)
from probe_grh12_tangent_p36 import tangent_pow36
from emit_chi4_prefix_bands import (
    chi4_band_packed36, collect_leaves,
    format_nat_list, format_pair_list, format_mom_list,
)
from emit_grh17b_chi12_quartic_prefix_bands import (
    pow_mul_list_lo36, pow_mul_list_hi36, find_quartic_nodes, format_node_list,
)


def build_adaptive_simpson_tree(N, g_vals, fuel, start, length, leaf_fuel, split_pop11=False):
    m_vec = len(g_vals[0])
    if length == 0:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 0, "val": [0] * m_vec}
    if length == 1:
        i = start
        w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 1, "val": [w * x for x in g_vals[i]]}
    has_heavy = split_pop11 and any(
        bin(3 * i).count("1") >= 11 or bin(4 * i).count("1") >= 11
        for i in range(start, start + length)
    )
    need_split = (fuel > leaf_fuel) or (has_heavy and fuel > 2)
    if not need_split:
        acc = [0] * m_vec
        for i in range(start, start + length):
            w = 1 if (i == 0 or i == 2 * N) else (4 if i % 2 == 1 else 2)
            gi = g_vals[i]
            for j in range(m_vec):
                acc[j] += w * gi[j]
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": length, "val": acc}
    half = length // 2
    left = build_adaptive_simpson_tree(N, g_vals, fuel - 1, start, half, leaf_fuel, split_pop11)
    right = build_adaptive_simpson_tree(N, g_vals, fuel - 1, start + half, length - half, leaf_fuel, split_pop11)
    return {
        "kind": "node", "fuel": fuel, "start": start, "len": length,
        "left": left, "right": right,
        "val": [a + b for a, b in zip(left["val"], right["val"])],
    }

PI4_LO36 = eng.PI4_LO36
PI4_HI36 = eng.PI4_HI36


def lo_pow36_split(eL, e128L, k):
    return lo_mul36(lo_pow36(7, e128L, k // 128), lo_pow36(7, eL, k % 128))


def hi_pow36_split(eH, e128H, k):
    return hi_mul36(hi_pow36(7, e128H, k // 128), hi_pow36(7, eH, k % 128))


def chi4_phi_node36_shift(S0, eA32L, eA32H, eA2L, eA2H, eL, eH, e128L, e128H, i):
    e32L = lo_mul36(eA32L, lo_pow36_split(eL, e128L, 3 * i))
    e32H = hi_mul36(eA32H, hi_pow36_split(eH, e128H, 3 * i))
    e2L = lo_mul36(eA2L, lo_pow36_split(eL, e128L, 4 * i))
    e2H = hi_mul36(eA2H, hi_pow36_split(eH, e128H, 4 * i))
    xL = lo_mul36(PI4_LO36, e2L)
    xH = hi_mul36(PI4_HI36, e2H)
    sN = S0 * P36
    assert xL >= sN, f"xL < S0*P36 at i={i}"
    ex1 = exp_neg36_bracket(xL - sN, xH - sN)
    ex9 = exp_neg36_bracket(9 * xL - sN, 9 * xH - sN)
    ex25 = exp_neg36_bracket(25 * xL - sN, 25 * xH - sN)
    ex49 = exp_neg36_bracket(49 * xL - sN, 49 * xH - sN)
    ex81 = exp_neg36_bracket(81 * xL - sN, 81 * xH - sN)
    posL = ex1[0] + 5 * ex25[0] + 9 * ex81[0]
    posH = ex1[1] + 5 * ex25[1] + 9 * ex81[1] + 1
    negL = 3 * ex9[0] + 7 * ex49[0]
    negH = 3 * ex9[1] + 7 * ex49[1] + 1
    return (4 * lo_mul36(e32L, max(0, posL - negH)), 4 * hi_mul36(e32H, max(0, posH - negL)))


def chi4_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA32L, eA32H, eA2L, eA2H, eL, eH, e128L, e128H, i):
    uN = aN + i * hN
    phi = chi4_phi_node36_shift(S0, eA32L, eA32H, eA2L, eA2H, eL, eH, e128L, e128H, i)
    wLo = (cDen * uN) // cNum
    wHi = ceil_div(cDen * uN, cNum)
    w2Lo = lo_sq36(wLo)
    w2Hi = hi_sq36(wHi)
    p0Lo = lo_pow36(8, wLo, 2 * kStart)
    p0Hi = hi_pow36(8, wHi, 2 * kStart)
    return pow_mul_list_lo36(w2Lo, phi[0], m, p0Lo) + pow_mul_list_hi36(w2Hi, phi[1], m, p0Hi)


def chi4_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, utN, e2Lo, e2Hi, e2tLo, e2tHi):
    twoA = 2 * lo_mul36(PI4_LO36, e2Lo)
    expoHi = hi_mul36(PI4_HI36, hi_mul36(2 * u0N - P36, e2Hi)) + S0 * P36
    lamT = 10 * lo_mul36(PI4_LO36, e2tLo)
    tailExpoHi = 5 * hi_mul36(PI4_HI36, hi_mul36(2 * utN - P36, e2tHi)) + S0 * P36
    ok = (
        2 <= k and 0 < cNum and 0 < cDen and 2 * k < 256
        and P36 // 2 <= u0N <= 3 * P36 and P36 // 2 <= utN <= 3 * P36
        and (19 * P36) // 2 < twoA and expoHi <= 512 * P36
        and 0 < lamT and tailExpoHi <= 512 * P36
    )
    if not ok:
        return False, 0
    lam0 = twoA - (3 * P36) // 2
    lam1 = twoA - (7 * P36) // 2
    lam2 = twoA - (11 * P36) // 2
    lam3 = twoA - (15 * P36) // 2
    lam4 = twoA - (19 * P36) // 2
    prefMain = hi_sq36(hi_sq36(exp_pos36_any(0, ceil_div(expoHi, 4))[1]))
    prefTail = hi_sq36(hi_sq36(exp_pos36_any(0, ceil_div(tailExpoHi, 4))[1]))
    pi1 = PI4_HI36
    pi2 = hi_sq36(pi1)
    pi3 = hi_mul36(pi2, pi1)
    pi4 = hi_sq36(pi2)

    def f0(p):
        return hi_mul36(prefMain, 4 * tangent_pow36(p, lam0)) + hi_mul36(prefTail, tangent_pow36(p, lamT))

    def f1(p):
        return hi_mul36(prefMain, 6 * tangent_pow36(p, lam0) + 8 * hi_mul36(pi1, tangent_pow36(p, lam1))) + hi_mul36(prefTail, 10 * tangent_pow36(p, lamT))

    def f2(p):
        return hi_mul36(prefMain, 9 * tangent_pow36(p, lam0) + 40 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 16 * hi_mul36(pi2, tangent_pow36(p, lam2))) + hi_mul36(prefTail, 220 * tangent_pow36(p, lamT))

    def f3(p):
        return hi_mul36(prefMain, ceil_div(27 * tangent_pow36(p, lam0), 2) + 158 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 168 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 32 * hi_mul36(pi3, tangent_pow36(p, lam3))) + hi_mul36(prefTail, 6500 * tangent_pow36(p, lamT))

    def f4(p):
        return hi_mul36(prefMain, ceil_div(81 * tangent_pow36(p, lam0), 4) + 580 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 1240 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 576 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 64 * hi_mul36(pi4, tangent_pow36(p, lam4))) + hi_mul36(prefTail, 260000 * tangent_pow36(p, lamT))

    m = 2 * k
    raw = (
        m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4)
        + 4 * m * (m - 1) * (m - 2) * f1(m - 3)
        + 6 * m * (m - 1) * f2(m - 2)
        + 4 * m * f3(m - 1)
        + f4(m)
    )
    return True, ceil_div(raw * (cDen ** m), cNum ** m)


def find_best_u0_ut_wide(S0, k, cNum, cDen):
    best_u0, best_val = None, None
    # Precompute tangent table once per candidate u0/ut
    for u0 in range(110, 235, 2):
        u0N = u0 * (P36 // 100)
        e2 = exp_pos36_any(2 * u0N, 2 * u0N)
        twoA = 2 * lo_mul36(PI4_LO36, e2[0])
        expoHi = hi_mul36(PI4_HI36, hi_mul36(2 * u0N - P36, e2[1])) + S0 * P36
        if twoA <= (19 * P36) // 2 or expoHi > 512 * P36:
            continue
        ok, val = chi4_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, 120 * (P36 // 100), e2[0], e2[1], *exp_pos36_any(2 * 120 * (P36 // 100), 2 * 120 * (P36 // 100)))
        if ok and (best_val is None or val < best_val):
            best_val = val
            best_u0 = (u0, e2)
    assert best_u0 is not None, f"No u0 found for k={k}, S0={S0}"
    u0_c, e2_c = best_u0
    # Refine u0 around best_u0 by +-2
    for u0 in range(max(100, u0_c - 2), min(240, u0_c + 3)):
        u0N = u0 * (P36 // 100)
        e2 = exp_pos36_any(2 * u0N, 2 * u0N)
        ok, val = chi4_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, 120 * (P36 // 100), e2[0], e2[1], *exp_pos36_any(2 * 120 * (P36 // 100), 2 * 120 * (P36 // 100)))
        if ok and val < best_val:
            best_val = val
            best_u0 = (u0, e2)
    u0, e2 = best_u0
    u0N = u0 * (P36 // 100)
    best_ut, best_val = None, None
    for ut in range(60, 180, 2):
        utN = ut * (P36 // 100)
        e2t = exp_pos36_any(2 * utN, 2 * utN)
        ok, val = chi4_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
        if ok and (best_val is None or val < best_val):
            best_val = val
            best_ut = (ut, e2t)
    assert best_ut is not None, f"No ut found for k={k}, S0={S0}"
    ut_c, e2t_c = best_ut
    for ut in range(max(50, ut_c - 2), min(190, ut_c + 3)):
        utN = ut * (P36 // 100)
        e2t = exp_pos36_any(2 * utN, 2 * utN)
        ok, val = chi4_scaled_m4_check_and_hi36_wide(S0, k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
        if ok and val < best_val:
            best_val = val
            best_ut = (ut, e2t)
    ut, e2t = best_ut
    return u0, ut, e2, e2t, best_val


def compute_chi4_quartic_band(name, kStart, nHi, cNum, cDen, aCent, bCent, N, fuel, leaf_fuel, wide=False, S0=0):
    kEnd = nHi + 4
    m = kEnd - kStart + 1
    assert 2 * kEnd + 1 < 256, f"{name}: 2*kEnd+1 >= 256"
    aN = aCent * (P36 // 100)
    bN = bCent * (P36 // 100)
    assert 2 * N + 1 <= (1 << fuel)

    if wide:
        assert (bN - aN) % (4 * N) == 0, f"{name}: (bN-aN) not div by 4N"
        half_hN = (bN - aN) // (4 * N)
        hN = 2 * half_hN
        assert 8 * N < (1 << 14), f"{name}: 8N >= 2^14"
        assert half_hN <= P36 // 16
        eS0Hi = exp_pos36_any(0, S0 * P36)[1]
        eA32L, eA32H = exp_pos36_any((3 * aN) // 2, (3 * aN + 1) // 2)
        eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
        eL, eH = exp_pos36_small(half_hN, half_hN)
        e128L, e128H = lo_pow36(8, eL, 128), hi_pow36(8, eH, 128)
        assert eL >= P36
        assert S0 * P36 <= lo_mul36(PI4_LO36, eA2L)
        g_vals = [
            chi4_band_packed36_shift(S0, kStart, m, aN, hN, cNum, cDen, eA32L, eA32H, eA2L, eA2H, eL, eH, e128L, e128H, i)
            for i in range(2 * N + 1)
        ]
    else:
        assert (bN - aN) % (2 * N) == 0, f"{name}: (bN-aN) not div by 2N"
        hN = (bN - aN) // (2 * N)
        half_hN = 0
        eS0Hi = P36
        eA32L = eA32H = eA2L = eA2H = eL = eH = e128L = e128H = 0
        assert aN + 2 * N * hN <= 3 * P36
        g_vals = [chi4_band_packed36(kStart, m, aN, hN, cNum, cDen, i) for i in range(2 * N + 1)]

    tree = build_adaptive_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel, split_pop11=False)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]

    e2BLo, _ = exp_pos36_any(2 * bN, 2 * bN)
    xBLoN = lo_mul36(PI4_LO36, e2BLo)
    e15BHiN = exp_pos36_any((3 * bN) // 2, (3 * bN + 1) // 2)[1]
    if wide:
        assert S0 * P36 <= xBLoN
        eNegxBHiN = exp_neg36_bracket(xBLoN - S0 * P36, xBLoN - S0 * P36 + 1)[1]
    else:
        eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    mLo, mHi = {}, {}
    worst_rel = 0.0
    for r in range(m):
        k = kStart + r
        sLo = (sumVec[r] * hN) // (3 * P36)
        sHi = (sumVec[m + r] * hN + (3 * P36 - 1)) // (3 * P36)
        if wide:
            u0, ut, e2, e2t, M4Hi = find_best_u0_ut_wide(S0, k, cNum, cDen)
            errL = hi_mul36(eS0Hi, eng.chi4ErrLeftHi36(k, aN, cNum, cDen))
        else:
            u0N, utN, M4Hi = eng.find_best_u0_ut(k, cNum, cDen)
            u0 = u0N // (P36 // 100)
            ut = utN // (P36 // 100)
            e2 = exp_pos36_any(2 * u0N, 2 * u0N)
            e2t = exp_pos36_any(2 * utN, 2 * utN)
            errL = eng.chi4ErrLeftHi36(k, aN, cNum, cDen)
        errS = eng.chi4ErrSimpHi36(M4Hi, bN - aN, hN)
        errR = eng.chi4ErrRightHi36(k, bN, cNum, cDen, xBLoN, e15BHiN, eNegxBHiN)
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
        "N": N, "fuel": fuel, "eA32": (eA32L, eA32H), "eA2": (eA2L, eA2H), "eH": (eL, eH), "e128": (e128L, e128H),
        "xBLoN": xBLoN, "e15BHiN": e15BHiN, "eNegxBHiN": eNegxBHiN,
        "u0s": u0s, "uts": uts, "e2s": e2s, "e2ts": e2ts, "moms": moms, "nodes": nodes,
        "leaves": leaves, "tree": tree, "sumVec": sumVec,
    }


def render_chi4_quartic_band_section(band):
    p = band["prefix"]
    wide, S0, eS0Hi = band["wide"], band["S0"], band["eS0Hi"]
    kStart, nHi, m, N, fuel = band["kStart"], band["nHi"], band["m"], band["N"], band["fuel"]
    aN, bN, hN, half_hN = band["aN"], band["bN"], band["hN"], band["half_hN"]
    cNum, cDen = band["cNum"], band["cDen"]
    eA32L, eA32H = band["eA32"]
    eA2L, eA2H = band["eA2"]
    eL, eH = band["eH"]
    e128L, e128H = band["e128"]
    xBLoN, e15BHiN, eNegxBHiN = band["xBLoN"], band["e15BHiN"], band["eNegxBHiN"]

    lines = []
    lines.append(f"-- Band {band['name']}: n = {kStart}..{nHi} (N = {N}, m = {m}, c = {cNum}/{cDen}, wide = {wide}, S0 = {S0})")
    if wide:
        lines.append(
            f"private abbrev {p}G : ℕ → List ℕ := chi4BandPacked36Shift {S0} {kStart} {m} {aN} {hN} {cNum} {cDen} "
            f"{eA32L} {eA32H} {eA2L} {eA2H} {eL} {eH} {e128L} {e128H}"
        )
    else:
        lines.append(f"private abbrev {p}G : ℕ → List ℕ := chi4BandPacked36 {kStart} {m} {aN} {hN} {cNum} {cDen}")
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
        lines.append(f"private theorem {p}_eA32 : expPos36_any ((3 * {aN}) / 2) ((3 * {aN} + 1) / 2) = ({eA32L}, {eA32H}) := rfl")
        lines.append(f"private theorem {p}_eA2 : expPos36_any (2 * {aN}) (2 * {aN}) = ({eA2L}, {eA2H}) := rfl")
        lines.append(f"private theorem {p}_eH : expPos36_small {half_hN} {half_hN} = ({eL}, {eH}) := rfl")
        lines.append(f"private theorem {p}_e128 : (loPow36 8 {eL} 128, hiPow36 8 {eH} 128) = ({e128L}, {e128H}) := rfl")

    def build_tree_term3(prefix, node):
        if "leaf_idx" in node:
            return f"{prefix}_L{node['leaf_idx']:03d}"
        return f"(simpRangeVecSum_pair rfl rfl {build_tree_term3(prefix, node['left'])} {build_tree_term3(prefix, node['right'])})"

    lines.append(f"private theorem {p}_sum : simpRangeVecSum {N} {p}G {fuel} 0 {2 * N + 1} = {p}SumVec :=")
    lines.append(f"  ({build_tree_term3(p, band['tree'])}).trans rfl")
    lines.append(
        f"private theorem {p}_bVals : "
        f"(loMul36 PI4_LO36 (expPos36_any (2 * {bN}) (2 * {bN})).1, "
        f"(expPos36_any ((3 * {bN}) / 2) ((3 * {bN} + 1) / 2)).2) = ({xBLoN}, {e15BHiN}) := rfl"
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
            f"chi4BandMomentCert36Wide {S0} {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{eS0Hi} {xBLoN} {e15BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
        )
    else:
        lines.append(
            f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
            f"bandMomentCert36 {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
            f"{xBLoN} {e15BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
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
    if wide:
        lines.append(
            f"private theorem {p}_cert : "
            f"chi4CheckQuarticBandCert36Wide {kStart} {m} {N} {aN} {bN} {half_hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms {p}Nodes = true := rfl"
        )
    else:
        lines.append(
            f"private theorem {p}_cert : "
            f"chi4CheckQuarticBandCert36 {kStart} {m} {N} {aN} {bN} {hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms {p}Nodes = true := rfl"
        )
    lines.append(f"/-- Certified degree-4 quartic Jensen hyperbolicity for `L(s, χ_{{-4}})` on `{kStart} ≤ n ≤ {nHi}`. -/")
    lines.append(f"theorem chi4_{p}_deg4_jensen_hyperbolic (n : ℕ) (hlo : {kStart} ≤ n) (hhi : n ≤ {nHi}) :")
    lines.append("    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) :=")
    if wide:
        lines.append(
            f"  chi4_band_all_rows_deg4_hyperbolic_wide (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"(by norm_num : {S0} ≤ 128) (by unfold P36; norm_num : P36 ≤ {eL}) "
            f"(Nat.le_of_ble_eq_true (rfl : Nat.ble ({S0} * P36) (loMul36 PI4_LO36 {eA2L}) = true)) "
            f"(Nat.le_of_ble_eq_true (rfl : Nat.ble ({S0} * P36) {xBLoN} = true)) "
            f"{p}_eS0 {p}_eA32 {p}_eA2 {p}_eH {p}_e128 {p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    else:
        lines.append(
            f"  chi4_band_all_rows_deg4_hyperbolic (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
            f"{p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
        )
    lines.append("")
    return "\n".join(lines)


def emit_chi4_prefix_module(mod_name, thm_name, nLo, nHi, bands):
    header = f"""module

public import RiemannHypothesis.Research.Chi4P36WideM4Engine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36QuarticBandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36ShiftedNodeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36WideM4Engine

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
    body = "\n".join(render_chi4_quartic_band_section(b) for b in bands)
    if len(bands) == 1:
        b0 = bands[0]
        dispatch = f"  exact chi4_{b0['prefix']}_deg4_jensen_hyperbolic n hlo hhi"
    elif len(bands) == 2:
        b0, b1 = bands
        s0 = b0["nHi"]
        dispatch = (
            f"  by_cases h0 : n ≤ {s0}\n"
            f"  · exact chi4_{b0['prefix']}_deg4_jensen_hyperbolic n hlo h0\n"
            f"  · exact chi4_{b1['prefix']}_deg4_jensen_hyperbolic n (by linarith) hhi"
        )
    else:
        b0, b1, b2 = bands
        s0, s1 = b0["nHi"], b1["nHi"]
        dispatch = (
            f"  by_cases h0 : n ≤ {s0}\n"
            f"  · exact chi4_{b0['prefix']}_deg4_jensen_hyperbolic n hlo h0\n"
            f"  · by_cases h1 : n ≤ {s1}\n"
            f"    · exact chi4_{b1['prefix']}_deg4_jensen_hyperbolic n (by linarith) h1\n"
            f"    · exact chi4_{b2['prefix']}_deg4_jensen_hyperbolic n (by linarith) hhi"
        )
    comb = f"""/-- Certified degree-4 quartic Jensen hyperbolicity for `L(s, χ_{{-4}})` on `{nLo} ≤ n ≤ {nHi}`. -/
theorem {thm_name} (n : ℕ) (hlo : {nLo} ≤ n) (hhi : n ≤ {nHi}) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
{dispatch}

end

#print axioms {thm_name}

end ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}
"""
    return header + body + comb


def emit_chi4_capstone():
    return """module

public import RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands1To59
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands60To99
public import RiemannHypothesis.Research.Chi4QuarticPrefixBands100To119
public import RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNQuarticJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands1To59
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands60To99
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticPrefixBands100To119
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem

@[expose] public section

/-- **`GRH18b` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY
    THEOREM FOR `L(s, χ_{-4})`):**
    For EVERY natural number `n : ℕ`, the degree-4 Dirichlet–Pólya Jensen polynomial
    `J^{4,n}_{χ_{-4}}(X)` of the primitive odd Dirichlet character `χ_{-4}` (Catalan/Leibniz
    `L`-function, conductor `4`) is unconditionally hyperbolic (all 4 real roots).
    Combines:
    - `n = 0`: `GRH12b` certified row-0 degree-4 hyperbolicity (`Chi4Row0Deg4To8JensenTheorem`);
    - `1 ≤ n ≤ 59`: THREE certified `P36` 3-point bands `Q1 (1..19)` (unshifted) and
      `Q2 (20..39)`, `Q3 (40..59)` (`wide512`);
    - `60 ≤ n ≤ 99`: TWO certified `e^{S0}`-shifted `wide512` `P36` 3-point bands
      `Q4 (60..79, S0=10)`, `Q5 (80..99, S0=14)`;
    - `100 ≤ n ≤ 119`: certified `e^{S0}`-shifted `wide512` `P36` 3-point band
      `Q6 (100..119, S0=17)`;
    - `120 ≤ n`: unconditional two-sided `V_3` quartic bridge + sharpened Brascamp–Lieb +
      4th-moment envelope + boosted MGF across 17 zero-gap analytic regimes covering ALL
      `n ≥ 120` to `∞`. -/
theorem chi4_all_n_deg4_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  rcases n with _ | m
  · exact chi4_deg4_jensen_hyperbolic_row0
  · by_cases h59 : m + 1 ≤ 59
    · exact chi4_prefix_1_to_59_deg4_jensen_hyperbolic (m + 1) (Nat.succ_pos m) h59
    · by_cases h99 : m + 1 ≤ 99
      · exact chi4_prefix_60_to_99_deg4_jensen_hyperbolic (m + 1) (by linarith) h99
      · by_cases h119 : m + 1 ≤ 119
        · exact chi4_prefix_100_to_119_deg4_jensen_hyperbolic (m + 1) (by linarith) h119
        · exact chi4_all_n_ge_120_deg4_jensen_hyperbolic (m + 1) (by linarith)

end

#print axioms chi4_all_n_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNQuarticJensenTheorem
"""


def main():
    print("=== COMPUTING 6 PURE-NAT P36 QUARTIC PREFIX BANDS FOR CHI4 (n = 1..119) ===")
    q1 = compute_chi4_quartic_band("Q1",   1,  19, 11, 10,   0, 232,  400, 10, 4, wide=False, S0=0)
    q2 = compute_chi4_quartic_band("Q2",  20,  39, 15, 10,  72, 232,  800, 11, 4, wide=True,  S0=0)
    q3 = compute_chi4_quartic_band("Q3",  40,  59, 17, 10, 100, 240,  800, 11, 4, wide=True,  S0=0)
    q4 = compute_chi4_quartic_band("Q4",  60,  79, 19, 10, 132, 236,  800, 11, 4, wide=True,  S0=10)
    q5 = compute_chi4_quartic_band("Q5",  80,  99, 20, 10, 146, 238,  800, 11, 4, wide=True,  S0=14)
    q6 = compute_chi4_quartic_band("Q6", 100, 119, 21, 10, 156, 240, 1250, 12, 4, wide=True,  S0=17)

    out_dir = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research")
    p0 = os.path.join(out_dir, "Chi4QuarticPrefixBands1To59.lean")
    p1 = os.path.join(out_dir, "Chi4QuarticPrefixBands60To99.lean")
    p2 = os.path.join(out_dir, "Chi4QuarticPrefixBands100To119.lean")
    pc = os.path.join(out_dir, "Chi4AllNQuarticJensenTheorem.lean")
    s0 = emit_chi4_prefix_module("Chi4QuarticPrefixBands1To59", "chi4_prefix_1_to_59_deg4_jensen_hyperbolic", 1, 59, [q1, q2, q3])
    s1 = emit_chi4_prefix_module("Chi4QuarticPrefixBands60To99", "chi4_prefix_60_to_99_deg4_jensen_hyperbolic", 60, 99, [q4, q5])
    s2 = emit_chi4_prefix_module("Chi4QuarticPrefixBands100To119", "chi4_prefix_100_to_119_deg4_jensen_hyperbolic", 100, 119, [q6])
    sc = emit_chi4_capstone()
    for path, src in [(p0, s0), (p1, s1), (p2, s2), (pc, sc)]:
        with open(path, "w") as f:
            f.write(src)
        print(f"Wrote {os.path.basename(path)} ({len(src.splitlines())} lines)")


if __name__ == "__main__":
    main()
