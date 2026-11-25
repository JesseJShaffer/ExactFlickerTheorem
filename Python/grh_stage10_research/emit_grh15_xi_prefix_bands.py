#!/usr/bin/env python3
"""
Emit pure-Nat P36 binary-tree band certificates for Riemann xi(s) degree-3 cubic Jensen
hyperbolicity on n = 1..49 (2 bands in ONE compact file XiPrefixBands1To49.lean),
plus the unconditional all-n capstone theorem XiAllNCubicJensenTheorem.lean.

Bit-exact mirror of FixedPoint36SimpsonEngine + XiP36NodeAndM4Engine + XiP36BandCertEngine.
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


def simp_weight(N, i):
    if i == 0 or i == 2 * N:
        return 1
    return 4 if i % 2 == 1 else 2


def vec_add(xs, ys):
    if not xs:
        return ys
    if not ys:
        return xs
    return [x + y for x, y in zip(xs, ys)]


def vec_scale(w, xs):
    return [w * x for x in xs]


def xi_phi_node36_win(eA12L, eA12H, eA2L, eA2H, eL, eH, i):
    e12L = lo_mul36(eA12L, lo_pow36(13, eL, i))
    e12H = hi_mul36(eA12H, hi_pow36(13, eH, i))
    e2L = lo_mul36(eA2L, lo_pow36(13, eL, 4 * i))
    e2H = hi_mul36(eA2H, hi_pow36(13, eH, 4 * i))
    xL = lo_mul36(PI_LO36, e2L)
    xH = hi_mul36(PI_HI36, e2H)
    ex1L, ex1H = exp_neg36_bracket(xL, xH)
    ex4L = lo_sq36(lo_sq36(ex1L))
    ex4H = hi_sq36(hi_sq36(ex1H))
    ex9L = lo_mul36(lo_sq36(ex4L), ex1L)
    ex9H = hi_mul36(hi_sq36(ex4H), ex1H)
    t1L = lo_mul36(lo_mul36(xL, max(0, 4 * xL - 6 * P36)), ex1L)
    t1H = hi_mul36(hi_mul36(xH, max(0, 4 * xH - 6 * P36)), ex1H)
    t2L = lo_mul36(lo_mul36(4 * xL, max(0, 4 * (4 * xL) - 6 * P36)), ex4L)
    t2H = hi_mul36(hi_mul36(4 * xH, max(0, 4 * (4 * xH) - 6 * P36)), ex4H)
    t3L = lo_mul36(lo_mul36(9 * xL, max(0, 4 * (9 * xL) - 6 * P36)), ex9L)
    t3H = hi_mul36(hi_mul36(9 * xH, max(0, 4 * (9 * xH) - 6 * P36)), ex9H)
    ex13H = hi_mul36(ex9H, ex4H)
    return 2 * lo_mul36(e12L, t1L + t2L + t3L), 2 * hi_mul36(e12H, t1H + t2H + t3H + ex13H)


def xi_band_packed36_win(kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i):
    uN = aN + i * hN
    phiL, phiH = xi_phi_node36_win(eA12L, eA12H, eA2L, eA2H, eL, eH, i)
    wLo = (cDen * uN) // cNum
    wHi = ceil_div(cDen * uN, cNum)
    w2Lo = lo_sq36(wLo)
    w2Hi = hi_sq36(wHi)
    pLo = lo_pow36(8, wLo, 2 * kStart)
    pHi = hi_pow36(8, wHi, 2 * kStart)
    lo_list, hi_list = [], []
    for _ in range(m):
        lo_list.append(lo_mul36(pLo, phiL))
        hi_list.append(hi_mul36(pHi, phiH))
        pLo = lo_mul36(pLo, w2Lo)
        pHi = hi_mul36(pHi, w2Hi)
    return lo_list + hi_list


def xi_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2Lo, e2Hi, e2tLo, e2tHi):
    twoA = 2 * lo_mul36(PI_LO36, e2Lo)
    expoHi = hi_mul36(PI_HI36, hi_mul36(max(0, 2 * u0N - P36), e2Hi))
    lamT = (7 * lo_mul36(PI_LO36, e2tLo)) // 2
    tailExpoHi = ceil_div(7 * hi_mul36(PI_HI36, hi_mul36(max(0, 2 * utN - P36), e2tHi)), 4)
    ok = (
        k > 0 and cNum > 0 and cDen > 0 and 2 * k < 256
        and P36 // 2 <= u0N <= 3 * P36 and P36 // 2 <= utN <= 3 * P36
        and (25 * P36) // 2 < twoA and expoHi <= 128 * P36
        and lamT > 0 and tailExpoHi <= 128 * P36
    )
    if not ok:
        return False, 0
    lam1 = twoA - (5 * P36) // 2
    lam2 = twoA - (9 * P36) // 2
    lam3 = twoA - (13 * P36) // 2
    lam4 = twoA - (17 * P36) // 2
    lam5 = twoA - (21 * P36) // 2
    lam6 = twoA - (25 * P36) // 2
    prefMain = exp_pos36_any(0, expoHi)[1]
    prefTail = exp_pos36_any(0, tailExpoHi)[1]
    pi1 = PI_HI36
    pi2 = hi_sq36(pi1)
    pi3 = hi_mul36(pi2, pi1)
    pi4 = hi_sq36(pi2)
    pi5 = hi_mul36(pi4, pi1)
    pi6 = hi_sq36(pi3)
    f0 = lambda p: hi_mul36(prefMain, 12 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 8 * hi_mul36(pi2, tangent_pow36(p, lam2))) + hi_mul36(prefTail, 53 * tangent_pow36(p, lamT))
    f1 = lambda p: hi_mul36(prefMain, 30 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 60 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 16 * hi_mul36(pi3, tangent_pow36(p, lam3))) + hi_mul36(prefTail, 649 * tangent_pow36(p, lamT))
    f2 = lambda p: hi_mul36(prefMain, 75 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 330 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 224 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 32 * hi_mul36(pi4, tangent_pow36(p, lam4))) + hi_mul36(prefTail, 11163 * tangent_pow36(p, lamT))
    f3 = lambda p: hi_mul36(prefMain, 188 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 1635 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 2116 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 720 * hi_mul36(pi4, tangent_pow36(p, lam4)) + 64 * hi_mul36(pi5, tangent_pow36(p, lam5))) + hi_mul36(prefTail, 247249 * tangent_pow36(p, lamT))
    f4 = lambda p: hi_mul36(prefMain, 469 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 7733 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 17024 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 10352 * hi_mul36(pi4, tangent_pow36(p, lam4)) + 2112 * hi_mul36(pi5, tangent_pow36(p, lam5)) + 128 * hi_mul36(pi6, tangent_pow36(p, lam6))) + hi_mul36(prefTail, 6697879 * tangent_pow36(p, lamT))
    m = 2 * k
    if k == 1:
        raw = 12 * f2(0) + 8 * f3(1) + f4(2)
    else:
        raw = (
            m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4)
            + 4 * m * (m - 1) * (m - 2) * f1(m - 3)
            + 6 * m * (m - 1) * f2(m - 2)
            + 4 * m * f3(m - 1)
            + f4(m)
        )
    return True, ceil_div(raw * (cDen ** m), cNum ** m)


def xi_err_simp_hi36(M4Hi, bMinusA_N, hN):
    return ceil_div(hi_mul36(hi_mul36(M4Hi, bMinusA_N), hi_sq36(hi_sq36(hN))), 180)


def xi_err_left_hi36(k, aN, cNum, cDen):
    if aN == 0:
        return 0
    return ceil_div(6 * cNum * hi_pow36(8, ceil_div(cDen * aN, cNum), 2 * k + 1), cDen * (2 * k + 1))


def xi_err_right_hi36(k, bN, cNum, cDen, xBLoN, e45BHiN, eNegxBHiN):
    rateLoN = 2 * xBLoN - ((9 * P36) // 2 + ceil_div(2 * k * P36 * P36, bN))
    assert rateLoN > 0, f"rateLoN <= 0 at k={k}"
    bcPow = hi_pow36(8, ceil_div(cDen * bN, cNum), 2 * k)
    num = 125 * hi_mul36(hi_mul36(bcPow, e45BHiN), eNegxBHiN)
    return ceil_div(num * P36, rateLoN)


def check_jump_sq36(L, U):
    if U <= L:
        return True
    if P36 * (L + U) <= L * U:
        return True
    diff = P36 * (L + U) - L * U
    return diff * diff <= 4 * P36 * P36 * L * U


def check_row_nat36(n, m0L, m0H, m1L, m1H, m2L, m2H, m3L, m3H):
    r0Hi = ceil_div(P36 * (2 * n + 1) * m0H * m2H, (2 * n + 3) * m1L * m1L)
    r0Lo = (P36 * (2 * n + 1) * m0L * m2L) // ((2 * n + 3) * m1H * m1H)
    r1Hi = ceil_div(P36 * (2 * n + 3) * m1H * m3H, (2 * n + 5) * m2L * m2L)
    r1Lo = (P36 * (2 * n + 3) * m1L * m3L) // ((2 * n + 5) * m2H * m2H)
    assert m0L > 0 and m1L > 0 and m2L > 0 and m3L > 0
    assert r0Hi < P36 and r1Hi < P36 and r0Lo <= P36 and r1Lo <= P36
    L0, U0, L1, U1 = P36 - r0Hi, P36 - r0Lo, P36 - r1Hi, P36 - r1Lo
    assert U0 > 0 and U1 > 0 and check_jump_sq36(L1, U0) and check_jump_sq36(L0, U1), f"Row {n} jump fail!"
    j1 = 1.0 / math.sqrt(L1 / P36) - 1.0 / math.sqrt(U0 / P36)
    j2 = 1.0 / math.sqrt(L0 / P36) - 1.0 / math.sqrt(U1 / P36)
    return max(j1, j2)


def build_simpson_tree(N, g_vals, fuel, start, length, leaf_fuel):
    if fuel == 0:
        if length == 0:
            return {"kind": "leaf", "fuel": 0, "start": start, "len": 0, "val": []}
        return {"kind": "leaf", "fuel": 0, "start": start, "len": length, "val": vec_scale(simp_weight(N, start), g_vals[start])}
    if length == 0:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 0, "val": []}
    if length == 1:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 1, "val": vec_scale(simp_weight(N, start), g_vals[start])}
    half = length // 2
    left = build_simpson_tree(N, g_vals, fuel - 1, start, half, leaf_fuel)
    right = build_simpson_tree(N, g_vals, fuel - 1, start + half, length - half, leaf_fuel)
    val = vec_add(left["val"], right["val"])
    if fuel <= leaf_fuel:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": length, "val": val}
    return {"kind": "node", "fuel": fuel, "start": start, "len": length, "left": left, "right": right, "val": val}


def collect_leaves(node, out):
    if node["kind"] == "leaf":
        node["leaf_idx"] = len(out)
        out.append(node)
    else:
        collect_leaves(node["left"], out)
        collect_leaves(node["right"], out)


def format_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def format_pair_list(xs):
    return "[" + ", ".join(f"({a}, {b})" for a, b in xs) + "]"


def format_mom_list(xs):
    return "[" + ", ".join(f"({'true' if ok else 'false'}, {lo}, {hi})" for ok, lo, hi in xs) + "]"


def build_tree_term(prefix, node):
    if node["kind"] == "leaf":
        return f"{prefix}_L{node['leaf_idx']:02d}"
    return f"(simpRangeVecSum_pair rfl rfl {build_tree_term(prefix, node['left'])} {build_tree_term(prefix, node['right'])})"


def compute_xi_band(name, kStart, kEnd, cNum, cDen, aCent, bCent, N, fuel, leaf_fuel):
    m = kEnd - kStart + 1
    aN = aCent * (P36 // 100)
    bN = bCent * (P36 // 100)
    assert (bN - aN) % (2 * N) == 0
    hN = (bN - aN) // (2 * N)
    assert hN % 2 == 0
    half_hN = hN // 2
    assert 2 * N + 1 <= (1 << fuel)
    assert 8 * N < (1 << 13)
    assert half_hN <= P36 // 10

    eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
    eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
    eL, eH = exp_pos36_small(half_hN, half_hN)

    g_vals = [
        xi_band_packed36_win(kStart, m, aN, hN, cNum, cDen, eA12L, eA12H, eA2L, eA2H, eL, eH, i)
        for i in range(2 * N + 1)
    ]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]

    e2BLo = exp_pos36_any(2 * bN, 2 * bN)[0]
    xBLoN = lo_mul36(PI_LO36, e2BLo)
    e45BHiN = exp_pos36_any((9 * bN) // 2, (9 * bN + 1) // 2)[1]
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]
    e2_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in range(50, 146, 2)}

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    mLo, mHi = {}, {}
    worst_rel = 0.0
    for r in range(m):
        k = kStart + r
        sLo = (sumVec[r] * hN) // (3 * P36)
        sHi = (sumVec[m + r] * hN + (3 * P36 - 1)) // (3 * P36)
        best = None
        for u0 in range(50, 144, 2):
            u0N = u0 * (P36 // 100)
            e2 = e2_cache[u0]
            for ut in range(max(50, u0 - 36), min(u0 + 2, 126), 2):
                utN = ut * (P36 // 100)
                e2t = e2_cache[ut]
                ok, M4Hi = xi_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
                if not ok:
                    continue
                errS = xi_err_simp_hi36(M4Hi, bN - aN, hN)
                if best is None or errS < best[0]:
                    best = (errS, u0, ut, e2, e2t)
        assert best is not None, f"{name}: no valid (u0, ut) at k={k}"
        errS, u0, ut, e2, e2t = best
        errL = xi_err_left_hi36(k, aN, cNum, cDen)
        errR = xi_err_right_hi36(k, bN, cNum, cDen, xBLoN, e45BHiN, eNegxBHiN)
        assert errS < sLo, f"{name}: errS >= sLo at k={k}"
        mLo[k] = sLo - errS
        mHi[k] = sHi + errS + errL + errR
        worst_rel = max(worst_rel, (mHi[k] - mLo[k]) / mLo[k])
        u0s.append(u0)
        uts.append(ut)
        e2s.append(e2)
        e2ts.append(e2t)
        moms.append((True, mLo[k], mHi[k]))

    worst_j = 0.0
    for n in range(kStart, kEnd - 2):
        worst_j = max(worst_j, check_row_nat36(n, mLo[n], mHi[n], mLo[n + 1], mHi[n + 1], mLo[n + 2], mHi[n + 2], mLo[n + 3], mHi[n + 3]))
    print(
        f"[{name}] n={kStart}..{kEnd-3} PASS | N={N} fuel={fuel} leaves={len(leaves)} "
        f"max_leaf_len={max(lf['len'] for lf in leaves)} worst_rel={worst_rel:.2e} worst_jump={worst_j:.5f}"
    )
    return {
        "name": name, "prefix": name.lower(), "kStart": kStart, "kEnd": kEnd, "m": m,
        "cNum": cNum, "cDen": cDen, "aN": aN, "bN": bN, "hN": hN, "half_hN": half_hN,
        "N": N, "fuel": fuel, "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H), "eH": (eL, eH),
        "xBLoN": xBLoN, "e45BHiN": e45BHiN, "eNegxBHiN": eNegxBHiN,
        "u0s": u0s, "uts": uts, "e2s": e2s, "e2ts": e2ts, "moms": moms,
        "leaves": leaves, "tree": tree, "sumVec": sumVec,
    }


def render_band_section(band):
    p = band["prefix"]
    kStart, m, N, fuel = band["kStart"], band["m"], band["N"], band["fuel"]
    aN, bN, hN, half_hN = band["aN"], band["bN"], band["hN"], band["half_hN"]
    cNum, cDen = band["cNum"], band["cDen"]
    eA12L, eA12H = band["eA12"]
    eA2L, eA2H = band["eA2"]
    eL, eH = band["eH"]
    xBLoN, e45BHiN, eNegxBHiN = band["xBLoN"], band["e45BHiN"], band["eNegxBHiN"]
    nHi = kStart + m - 4

    lines = []
    lines.append(f"-- Band {band['name']}: n = {kStart}..{nHi} (N = {N}, m = {m}, c = {cNum}/{cDen})")
    lines.append(
        f"private abbrev {p}G : ℕ → List ℕ := xiBandPacked36Win {kStart} {m} {aN} {hN} {cNum} {cDen} "
        f"{eA12L} {eA12H} {eA2L} {eA2H} {eL} {eH}"
    )
    for lf in band["leaves"]:
        idx = lf["leaf_idx"]
        lines.append(
            f"private theorem {p}_L{idx:02d} : "
            f"simpRangeVecSum {N} {p}G {lf['fuel']} {lf['start']} {lf['len']} = "
            f"{format_nat_list(lf['val'])} := rfl"
        )
    lines.append(f"private def {p}SumVec : List ℕ := {format_nat_list(band['sumVec'])}")
    lines.append(f"private def {p}U0s : List ℕ := {format_nat_list(band['u0s'])}")
    lines.append(f"private def {p}Uts : List ℕ := {format_nat_list(band['uts'])}")
    lines.append(f"private def {p}E2s : List (ℕ × ℕ) := {format_pair_list(band['e2s'])}")
    lines.append(f"private def {p}E2ts : List (ℕ × ℕ) := {format_pair_list(band['e2ts'])}")
    lines.append(f"private def {p}Moms : List (Bool × ℕ × ℕ) := {format_mom_list(band['moms'])}")
    lines.append(
        f"private theorem {p}_eA12 : expPos36_any ({aN} / 2) (({aN} + 1) / 2) = ({eA12L}, {eA12H}) := rfl"
    )
    lines.append(
        f"private theorem {p}_eA2 : expPos36_any (2 * {aN}) (2 * {aN}) = ({eA2L}, {eA2H}) := rfl"
    )
    lines.append(
        f"private theorem {p}_eH : expPos36_small {half_hN} {half_hN} = ({eL}, {eH}) := rfl"
    )
    lines.append(f"private theorem {p}_sum : simpRangeVecSum {N} {p}G {fuel} 0 {2 * N + 1} = {p}SumVec :=")
    lines.append(f"  ({build_tree_term(p, band['tree'])}).trans rfl")
    lines.append(
        f"private theorem {p}_bVals : "
        f"(loMul36 PI_LO36 (expPos36_any (2 * {bN}) (2 * {bN})).1, "
        f"(expPos36_any ((9 * {bN}) / 2) ((9 * {bN} + 1) / 2)).2) = ({xBLoN}, {e45BHiN}) := rfl"
    )
    lines.append(f"private theorem {p}_eNeg : (expNeg36_bracket {xBLoN} ({xBLoN} + 1)).2 = {eNegxBHiN} := rfl")
    lines.append(f"private theorem {p}_e2s : expPosList36 {p}U0s = {p}E2s := rfl")
    lines.append(f"private theorem {p}_e2ts : expPosList36 {p}Uts = {p}E2ts := rfl")
    lines.append(
        f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
        f"xiBandMomentCert36 {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
        f"{xBLoN} {e45BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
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
        f"xiCheckBandCert36 {kStart} {m} {N} {aN} {bN} {half_hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms = true := rfl"
    )
    lines.append(f"/-- Certified degree-3 cubic Jensen hyperbolicity for Riemann `ξ(s)` on `{kStart} ≤ n ≤ {nHi}`. -/")
    lines.append(f"theorem xi_{p}_deg3_jensen_hyperbolic (n : ℕ) (hlo : {kStart} ≤ n) (hhi : n ≤ {nHi}) :")
    lines.append("    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) :=")
    lines.append(
        f"  xi_band_all_rows_deg3_hyperbolic (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
        f"{p}_eA12 {p}_eA2 {p}_eH {p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
    )
    lines.append("")
    return "\n".join(lines)


def emit_prefix_module(bands):
    header = """module

public import RiemannHypothesis.Research.XiP36BandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiPrefixBands1To49

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36WindowNodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36BandCertEngine

@[expose] public section

private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}
    (h0 : (len == 0) = false) (h1 : (len == 1) = false)
    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)
    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :
    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by
  unfold simpRangeVecSum
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [hl, hr]

"""
    body = "\n".join(render_band_section(b) for b in bands)
    b0, b1 = bands[0], bands[1]
    split_pt = b0["kStart"] + b0["m"] - 4
    comb = f"""/-- Certified degree-3 cubic Jensen hyperbolicity for Riemann `ξ(s)` on `1 ≤ n ≤ 49`. -/
theorem xi_prefix_1_to_49_deg3_jensen_hyperbolic (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 49) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) := by
  by_cases h : n ≤ {split_pt}
  · exact xi_{b0['prefix']}_deg3_jensen_hyperbolic n hlo h
  · exact xi_{b1['prefix']}_deg3_jensen_hyperbolic n (by linarith) hhi

end

#print axioms xi_prefix_1_to_49_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiPrefixBands1To49
"""
    return header + body + comb


def emit_capstone():
    return """module

public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
public import RiemannHypothesis.Research.XiPrefixBands1To49
public import RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNCubicJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiPrefixBands1To49
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe50CubicTailTheorem

@[expose] public section

/-- **`GRH15` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR RIEMANN `ξ(s)`):**
    For EVERY natural number `n : ℕ`, the degree-3 Riemann–Pólya Jensen polynomial `J^{3,n}_ξ(X)`
    is unconditionally hyperbolic (all 3 roots real). Combines:
    - `n = 0`: certified `P12` enclosure (`xi_deg3_jensen_hyperbolic_row0`),
    - `1 ≤ n ≤ 49`: TWO certified `P36` single-pass bands `X1 (1..24)` & `X2 (25..49)`
      (`xi_prefix_1_to_49_deg3_jensen_hyperbolic`),
    - `50 ≤ n`: unconditional Cramér–Rao + sharpened Brascamp–Lieb + matched-`9 y_n` MGF tail
      (`xi_all_n_ge_50_deg3_jensen_hyperbolic`). -/
theorem xi_all_n_deg3_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 3 n) := by
  by_cases h0 : n = 0
  · subst h0
    exact xi_deg3_jensen_hyperbolic_row0
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    by_cases h49 : n ≤ 49
    · exact xi_prefix_1_to_49_deg3_jensen_hyperbolic n h1 h49
    · exact xi_all_n_ge_50_deg3_jensen_hyperbolic n (by linarith)

end

#print axioms xi_all_n_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNCubicJensenTheorem
"""


def main():
    x1 = compute_xi_band("X1", 1, 27, 9, 10, 0, 160, 320, 10, 4)
    x2 = compute_xi_band("X2", 25, 52, 6, 5, 68, 164, 384, 10, 4)

    out_dir = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research")
    p_pref = os.path.join(out_dir, "XiPrefixBands1To49.lean")
    p_cap = os.path.join(out_dir, "XiAllNCubicJensenTheorem.lean")
    pref_src = emit_prefix_module([x1, x2])
    cap_src = emit_capstone()
    with open(p_pref, "w") as f:
        f.write(pref_src)
    with open(p_cap, "w") as f:
        f.write(cap_src)
    print(f"Wrote {p_pref} ({len(pref_src.splitlines())} lines)")
    print(f"Wrote {p_cap} ({len(cap_src.splitlines())} lines)")


if __name__ == "__main__":
    main()
