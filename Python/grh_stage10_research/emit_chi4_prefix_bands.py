#!/usr/bin/env python3
"""
Emit pure-Nat P36 binary-tree band certificates for L(s, chi_{-4}) cubic Jensen
hyperbolicity on n = 1..74, plus the unconditional all-n capstone theorem.
Bit-exact mirror of FixedPoint36SimpsonEngine + Chi4P36NodeAndM4Engine + Chi4P36BandCertEngine.
"""
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

import test_pure_nat_cert as eng


def vec_add(xs, ys):
    if not xs:
        return ys
    if not ys:
        return xs
    return [x + y for x, y in zip(xs, ys)]


def vec_scale(w, xs):
    return [w * x for x in xs]


def chi4_band_packed36(kStart, m, aN, hN, cNum, cDen, i):
    uN = aN + i * hN
    phiLo, phiHi = eng.chi4PhiNode36(uN)
    wLo = (cDen * uN) // cNum
    wHi = eng.ceilDiv(cDen * uN, cNum)
    w2Lo = eng.loSq36(wLo)
    w2Hi = eng.hiSq36(wHi)
    pLo = eng.loPow36(8, wLo, 2 * kStart)
    pHi = eng.hiPow36(8, wHi, 2 * kStart)
    lo_list = []
    hi_list = []
    for _ in range(m):
        lo_list.append(eng.loMul36(pLo, phiLo))
        hi_list.append(eng.hiMul36(pHi, phiHi))
        pLo = eng.loMul36(pLo, w2Lo)
        pHi = eng.hiMul36(pHi, w2Hi)
    return lo_list + hi_list


def build_simpson_tree(N, g_vals, fuel, start, length, leaf_fuel):
    """Mirror simpRangeVecSum exactly and collect leaves at depth leaf_fuel."""
    if fuel == 0:
        if length == 0:
            return {"kind": "leaf", "fuel": 0, "start": start, "len": 0, "val": []}
        return {
            "kind": "leaf",
            "fuel": 0,
            "start": start,
            "len": length,
            "val": vec_scale(eng.simpWeight(N, start), g_vals[start]),
        }
    if length == 0:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": 0, "val": []}
    if length == 1:
        return {
            "kind": "leaf",
            "fuel": fuel,
            "start": start,
            "len": 1,
            "val": vec_scale(eng.simpWeight(N, start), g_vals[start]),
        }
    half = length // 2
    left = build_simpson_tree(N, g_vals, fuel - 1, start, half, leaf_fuel)
    right = build_simpson_tree(N, g_vals, fuel - 1, start + half, length - half, leaf_fuel)
    val = vec_add(left["val"], right["val"])
    if fuel <= leaf_fuel:
        return {"kind": "leaf", "fuel": fuel, "start": start, "len": length, "val": val}
    return {
        "kind": "node",
        "fuel": fuel,
        "start": start,
        "len": length,
        "left": left,
        "right": right,
        "val": val,
    }


def collect_leaves(node, out):
    if node["kind"] == "leaf":
        idx = len(out)
        node["leaf_idx"] = idx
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
    lt = build_tree_term(prefix, node["left"])
    rt = build_tree_term(prefix, node["right"])
    return f"(simpRangeVecSum_pair rfl rfl {lt} {rt})"


def compute_band(name, kStart, kEnd, cNum, cDen, aNum, bNum, N, fuel, leaf_fuel):
    m = kEnd - kStart + 1
    P36 = eng.P36
    aN = aNum * (P36 // 100)
    bN = bNum * (P36 // 100)
    hN = (bN - aN) // (2 * N)
    assert hN * 2 * N == bN - aN
    assert 2 * N + 1 <= (1 << fuel)

    g_vals = [chi4_band_packed36(kStart, m, aN, hN, cNum, cDen, i) for i in range(2 * N + 1)]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]

    e2BLo, _ = eng.expPos36_any(2 * bN, 2 * bN)
    xBLoN = eng.loMul36(eng.PI4_LO36, e2BLo)
    e15BHiN = eng.expPos36_any((3 * bN) // 2, (3 * bN + 1) // 2)[1]
    eNegxBHiN = eng.expNeg36_bracket(xBLoN, xBLoN + 1)[1]

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    mLo, mHi = {}, {}
    for r in range(m):
        k = kStart + r
        sLo = (sumVec[r] * hN) // (3 * P36)
        sHi = (sumVec[m + r] * hN + (3 * P36 - 1)) // (3 * P36)
        u0N, utN, M4Hi = eng.find_best_u0_ut(k, cNum, cDen)
        u0s.append(u0N // (P36 // 100))
        uts.append(utN // (P36 // 100))
        e2s.append(eng.expPos36_any(2 * u0N, 2 * u0N))
        e2ts.append(eng.expPos36_any(2 * utN, 2 * utN))
        errS = eng.chi4ErrSimpHi36(M4Hi, bN - aN, hN)
        errL = eng.chi4ErrLeftHi36(k, aN, cNum, cDen)
        errR = eng.chi4ErrRightHi36(k, bN, cNum, cDen, xBLoN, e15BHiN, eNegxBHiN)
        assert sLo > errS, f"{name}: sLo <= errS at k={k}"
        mLo[k] = sLo - errS
        mHi[k] = sHi + errS + errL + errR
        moms.append((True, mLo[k], mHi[k]))

    worst = 0.0
    for n in range(kStart, kEnd - 2):
        j = eng.checkRowNat36(
            n, mLo[n], mHi[n], mLo[n + 1], mHi[n + 1], mLo[n + 2], mHi[n + 2], mLo[n + 3], mHi[n + 3]
        )
        worst = max(worst, j)
    print(
        f"[{name}] n={kStart}..{kEnd-3} PASS | N={N} fuel={fuel} leaves={len(leaves)} "
        f"max_leaf_len={max(lf['len'] for lf in leaves)} worst_jump={worst:.5f}"
    )
    return {
        "name": name,
        "prefix": name.lower(),
        "kStart": kStart,
        "kEnd": kEnd,
        "m": m,
        "cNum": cNum,
        "cDen": cDen,
        "aN": aN,
        "bN": bN,
        "hN": hN,
        "N": N,
        "fuel": fuel,
        "xBLoN": xBLoN,
        "e15BHiN": e15BHiN,
        "eNegxBHiN": eNegxBHiN,
        "u0s": u0s,
        "uts": uts,
        "e2s": e2s,
        "e2ts": e2ts,
        "moms": moms,
        "leaves": leaves,
        "tree": tree,
        "sumVec": sumVec,
    }


def render_band_section(band):
    p = band["prefix"]
    kStart = band["kStart"]
    m = band["m"]
    N = band["N"]
    fuel = band["fuel"]
    aN = band["aN"]
    bN = band["bN"]
    hN = band["hN"]
    cNum = band["cNum"]
    cDen = band["cDen"]
    xBLoN = band["xBLoN"]
    e15BHiN = band["e15BHiN"]
    eNegxBHiN = band["eNegxBHiN"]
    nHi = kStart + m - 4

    lines = []
    lines.append(f"-- Band {band['name']}: n = {kStart}..{nHi} (N = {N}, m = {m}, c = {cNum}/{cDen})")
    lines.append(
        f"private abbrev {p}G : ℕ → List ℕ := chi4BandPacked36 {kStart} {m} {aN} {hN} {cNum} {cDen}"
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
    tree_term = build_tree_term(p, band["tree"])
    lines.append(
        f"private theorem {p}_sum : simpRangeVecSum {N} {p}G {fuel} 0 {2 * N + 1} = {p}SumVec :="
    )
    lines.append(f"  ({tree_term}).trans rfl")
    lines.append(
        f"private theorem {p}_bVals : "
        f"(loMul36 PI4_LO36 (expPos36_any (2 * {bN}) (2 * {bN})).1, "
        f"(expPos36_any ((3 * {bN}) / 2) ((3 * {bN} + 1) / 2)).2) = ({xBLoN}, {e15BHiN}) := rfl"
    )
    lines.append(
        f"private theorem {p}_eNeg : (expNeg36_bracket {xBLoN} ({xBLoN} + 1)).2 = {eNegxBHiN} := rfl"
    )
    lines.append(
        f"private theorem {p}_e2s : expPosList36 {p}U0s = {p}E2s := rfl"
    )
    lines.append(
        f"private theorem {p}_e2ts : expPosList36 {p}Uts = {p}E2ts := rfl"
    )
    lines.append(
        f"private abbrev {p}MCert : ℕ → Bool × ℕ × ℕ := "
        f"bandMomentCert36 {kStart} {m} {aN} {bN} {hN} {cNum} {cDen} "
        f"{xBLoN} {e15BHiN} {eNegxBHiN} {p}U0s {p}Uts {p}E2s {p}E2ts {p}SumVec"
    )
    # Chunk buildMomFrom into slices of 6 moments each so every rfl stays tiny in depth & heartbeats
    chunk_sz = 6
    chunks = []
    idx = 0
    while idx < m:
        sz = min(chunk_sz, m - idx)
        c_idx = len(chunks)
        chunks.append((c_idx, idx, sz, band["moms"][idx:idx + sz]))
        lines.append(
            f"private theorem {p}_M{c_idx} : "
            f"buildMomFrom {p}MCert {idx} {sz} = {format_mom_list(band['moms'][idx:idx + sz])} := rfl"
        )
        idx += sz
    # Combine chunks via buildMomFrom_append
    lines.append(f"private theorem {p}_moms : buildMomFrom {p}MCert 0 {m} = {p}Moms := by")
    # Build left-associated chain: buildMomFrom f 0 (s0 + s1 + ...) = chunk0 ++ chunk1 ++ ...
    cur_len = chunks[0][2]
    lines.append(f"  have h0 : buildMomFrom {p}MCert 0 {cur_len} = {format_mom_list(chunks[0][3])} := {p}_M0")
    for c_idx, start_i, sz, vals in chunks[1:]:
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
        f"checkBandCert36 {kStart} {m} {N} {aN} {bN} {hN} {cNum} {cDen} {p}U0s {p}Uts {p}Moms = true := rfl"
    )
    lines.append(
        f"/-- Certified degree-3 cubic Jensen hyperbolicity for `L(s, χ_{{-4}})` on `{kStart} ≤ n ≤ {nHi}`. -/"
    )
    lines.append(
        f"theorem chi4_{p}_deg3_jensen_hyperbolic (n : ℕ) (hlo : {kStart} ≤ n) (hhi : n ≤ {nHi}) :"
    )
    lines.append(
        f"    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) :="
    )
    lines.append(
        f"  chi4_band_all_rows_deg3_hyperbolic (by norm_num : {2 * N + 1} ≤ 2 ^ {fuel}) "
        f"{p}_sum {p}_bVals {p}_eNeg {p}_e2s {p}_e2ts {p}_moms {p}_cert n hlo (by linarith)"
    )
    lines.append("")
    return "\n".join(lines)


def emit_band_module(mod_name, bands, range_lo, range_hi, range_thm_name):
    header = f"""module

public import RiemannHypothesis.Research.Chi4P36BandCertEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine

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
    body = "\n".join(render_band_section(b) for b in bands)
    b0, b1 = bands[0], bands[1]
    split_pt = b0["kStart"] + b0["m"] - 4
    comb = f"""/-- Certified degree-3 cubic Jensen hyperbolicity for `L(s, χ_{{-4}})` on `{range_lo} ≤ n ≤ {range_hi}`. -/
theorem {range_thm_name} (n : ℕ) (hlo : {range_lo} ≤ n) (hhi : n ≤ {range_hi}) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  by_cases h : n ≤ {split_pt}
  · exact chi4_{b0['prefix']}_deg3_jensen_hyperbolic n hlo h
  · exact chi4_{b1['prefix']}_deg3_jensen_hyperbolic n (by linarith) hhi

end

#print axioms {range_thm_name}

end ExactFlickerTheorem.RiemannHypothesis.Research.{mod_name}
"""
    return header + body + comb


def emit_capstone():
    return """module

public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
public import RiemannHypothesis.Research.Chi4PrefixBands1To34
public import RiemannHypothesis.Research.Chi4PrefixBands35To74
public import RiemannHypothesis.Research.Chi4AllNGe75CubicTailTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNCubicJensenTheorem

open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4PrefixBands1To34
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4PrefixBands35To74
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe75CubicTailTheorem

@[expose] public section

/-- **`GRH10` CAPSTONE (UNCONDITIONAL ALL-`n` DEGREE-3 CUBIC JENSEN HYPERBOLICITY FOR `L(s, χ_{-4})`):**
    For EVERY natural number `n : ℕ`, the degree-3 Jensen polynomial `J^{3,n}_{χ_{-4}}(X)`
    of the Dirichlet `L`-function `L(s, χ_{-4})` is unconditionally hyperbolic (all 3 roots real).
    Combines:
    - `n = 0`: certified `P12` enclosure (`chi4_deg3_jensen_hyperbolic_row0`),
    - `1 ≤ n ≤ 34`: certified `P36` single-pass bands `B1`, `B2` (`chi4_prefix_1_to_34_deg3_jensen_hyperbolic`),
    - `35 ≤ n ≤ 74`: certified `P36` single-pass bands `B3`, `B4` (`chi4_prefix_35_to_74_deg3_jensen_hyperbolic`),
    - `75 ≤ n`: unconditional Cramér–Rao + Brascamp–Lieb + MGF tail (`chi4_all_n_ge_75_deg3_jensen_hyperbolic`). -/
theorem chi4_all_n_deg3_jensen_hyperbolic (n : ℕ) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 3 n) := by
  by_cases h0 : n = 0
  · subst h0
    exact chi4_deg3_jensen_hyperbolic_row0
  · have h1 : 1 ≤ n := Nat.pos_of_ne_zero h0
    by_cases h34 : n ≤ 34
    · exact chi4_prefix_1_to_34_deg3_jensen_hyperbolic n h1 h34
    · by_cases h74 : n ≤ 74
      · exact chi4_prefix_35_to_74_deg3_jensen_hyperbolic n (by linarith) h74
      · exact chi4_all_n_ge_75_deg3_jensen_hyperbolic n (by linarith)

end

#print axioms chi4_all_n_deg3_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNCubicJensenTheorem
"""


def main():
    b1 = compute_band("B1", 1, 17, 1, 1, 0, 220, 220, 9, 4)
    b2 = compute_band("B2", 15, 37, 5, 4, 70, 230, 320, 10, 4)
    b3 = compute_band("B3", 35, 57, 8, 5, 104, 232, 320, 10, 4)
    b4 = compute_band("B4", 55, 77, 2, 1, 120, 235, 460, 10, 4)

    out_dir = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research")
    p1 = os.path.join(out_dir, "Chi4PrefixBands1To34.lean")
    p2 = os.path.join(out_dir, "Chi4PrefixBands35To74.lean")
    p3 = os.path.join(out_dir, "Chi4AllNCubicJensenTheorem.lean")

    s1 = emit_band_module("Chi4PrefixBands1To34", [b1, b2], 1, 34, "chi4_prefix_1_to_34_deg3_jensen_hyperbolic")
    s2 = emit_band_module("Chi4PrefixBands35To74", [b3, b4], 35, 74, "chi4_prefix_35_to_74_deg3_jensen_hyperbolic")
    s3 = emit_capstone()

    for path, content in [(p1, s1), (p2, s2), (p3, s3)]:
        with open(path, "w") as f:
            f.write(content)
        print(f"Wrote {os.path.basename(path)}: {len(content.splitlines())} lines, {len(content):,} bytes")


if __name__ == "__main__":
    main()
