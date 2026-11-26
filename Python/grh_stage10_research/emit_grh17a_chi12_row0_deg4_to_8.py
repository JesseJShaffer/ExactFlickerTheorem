#!/usr/bin/env python3
"""
Emit Chi12Row0Deg4To8JensenTheorem.lean (`GRH17a`):
Certifies Row-0 Degrees 1 <= d <= 8 (linear through octic) for L(s, chi_{+12})
using pure-Nat P36 Simpson quadrature (`k = 0..8, c = 1/1`) and
HigherDegJensenHyperbolicityBridge.jensenPoly_row0_hyperbolic_of_signAlt36.
"""
import math
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

from probe_grh12_p36_cert import (
    P36, ceil_div, lo_mul36, exp_pos36_small, exp_pos36_any, exp_neg36_bracket,
)
from emit_grh16_chi12_prefix_bands import (
    PI12_LO36, chi12_band_packed36_win, chi12_scaled_m4_check_and_hi36,
    chi12_err_simp_hi36, chi12_err_left_hi36, chi12_err_right_hi36,
    build_simpson_tree, collect_leaves, format_nat_list, format_pair_list,
    build_tree_term,
)


def jensen_term_scale(d, k, p, q):
    return (
        math.comb(d, k)
        * math.factorial(k)
        * (math.factorial(2 * d) // math.factorial(2 * k))
        * (p ** k)
        * (q ** (d - k))
    )


def check_jensen_sign_alt36(d, moms, r_nodes):
    assert d >= 1 and len(moms) == d + 1 and len(r_nodes) == d + 1
    assert moms[d][0] > 0
    for i in range(d):
        p0, q0 = r_nodes[i]
        p1, q1 = r_nodes[i + 1]
        assert q0 > 0 and q1 > 0 and p1 * q0 < p0 * q1
    min_ratio = float("inf")
    for j, (p, q) in enumerate(r_nodes):
        eL = eH = oL = oH = 0
        for k in range(d + 1):
            sc = jensen_term_scale(d, k, p, q)
            bL, bH = moms[k]
            if k % 2 == 0:
                eL += sc * bL
                eH += sc * bH
            else:
                oL += sc * bL
                oH += sc * bH
        if (d - j) % 2 == 0:
            assert oH < eL, f"d={d} j={j} node=({p},{q}) expected >0 failed: eL={eL}, oH={oH}"
            min_ratio = min(min_ratio, (eL - oH) / max(1, eL))
        else:
            assert eH < oL, f"d={d} j={j} node=({p},{q}) expected <0 failed: oL={oL}, eH={eH}"
            min_ratio = min(min_ratio, (oL - eH) / max(1, oL))
    return min_ratio


def compute_chi12_row0_moms9(bCent=260, N=260, fuel=10, leaf_fuel=4):
    kStart, m = 0, 9
    cNum, cDen = 1, 1
    aN = 0
    bN = bCent * (P36 // 100)
    assert (bN - aN) % (2 * N) == 0, f"bN={bN} not divisible by 2*N={2*N}"
    hN = (bN - aN) // (2 * N)
    assert hN % 2 == 0
    half_hN = hN // 2
    assert 2 * N + 1 <= (1 << fuel)
    assert 8 * N < (1 << 13)
    assert half_hN <= P36 // 16

    eA12L, eA12H = exp_pos36_any(aN // 2, (aN + 1) // 2)
    eA2L, eA2H = exp_pos36_any(2 * aN, 2 * aN)
    eL, eH = exp_pos36_small(half_hN, half_hN)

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
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    e2_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in range(140, 250, 2)}
    e2t_cache = {u: exp_pos36_any(2 * u * (P36 // 100), 2 * u * (P36 // 100)) for u in range(50, 140, 4)}

    u0s, uts, e2s, e2ts, moms = [], [], [], [], []
    for k in range(m):
        sLo = (sumVec[k] * hN) // (3 * P36)
        sHi = (sumVec[m + k] * hN + (3 * P36 - 1)) // (3 * P36)
        best = None
        for u0 in range(140, 250, 2):
            u0N = u0 * (P36 // 100)
            e2 = e2_cache[u0]
            for ut in range(50, 140, 4):
                utN = ut * (P36 // 100)
                e2t = e2t_cache[ut]
                ok, M4Hi = chi12_scaled_m4_check_and_hi36(k, cNum, cDen, u0N, utN, e2[0], e2[1], e2t[0], e2t[1])
                if not ok:
                    continue
                errS = chi12_err_simp_hi36(M4Hi, bN - aN, hN)
                if best is None or errS < best[0]:
                    best = (errS, u0, ut, e2, e2t)
        assert best is not None, f"No valid (u0, ut) at k={k}"
        errS, u0, ut, e2, e2t = best
        errL = chi12_err_left_hi36(k, aN, cNum, cDen)
        errR = chi12_err_right_hi36(k, bN, cNum, cDen, xBLoN, e05BHiN, eNegxBHiN)
        assert errL == 0
        assert errS < sLo, f"errS >= sLo at k={k}: errS={errS}, sLo={sLo}"
        mL = sLo - errS
        mH = sHi + errS + errR
        rel = (mH - mL) / mL
        print(f"k={k}: M_k in [{mL/P36:.8f}, {mH/P36:.8f}] rel={rel:.2e} (u0={u0}, ut={ut}, errS/P36={errS/P36:.2e}, errR/P36={errR/P36:.2e})")
        u0s.append(u0)
        uts.append(ut)
        e2s.append(e2)
        e2ts.append(e2t)
        moms.append((mL, mH))

    nodes_map = {
        4: [(20, 1), (15, 1), (9, 1), (5, 1), (0, 1)],
        5: [(23, 1), (18, 1), (13, 1), (8, 1), (4, 1), (0, 1)],
        6: [(26, 1), (21, 1), (16, 1), (11, 1), (7, 1), (3, 1), (0, 1)],
        7: [(29, 1), (24, 1), (19, 1), (14, 1), (10, 1), (6, 1), (3, 1), (0, 1)],
        8: [(32, 1), (27, 1), (21, 1), (17, 1), (13, 1), (9, 1), (6, 1), (3, 1), (0, 1)],
    }
    for d, r_nodes in nodes_map.items():
        mr = check_jensen_sign_alt36(d, moms[: d + 1], r_nodes)
        print(f"Row-0 d={d} PASS! min_margin={mr:.3e} nodes={r_nodes}")

    return {
        "bCent": bCent, "N": N, "fuel": fuel, "aN": aN, "bN": bN, "hN": hN, "half_hN": half_hN,
        "eA12": (eA12L, eA12H), "eA2": (eA2L, eA2H), "eH": (eL, eH),
        "xBLoN": xBLoN, "e05BHiN": e05BHiN, "eNegxBHiN": eNegxBHiN,
        "u0s": u0s, "uts": uts, "e2s": e2s, "e2ts": e2ts, "moms": moms,
        "leaves": leaves, "tree": tree, "sumVec": sumVec, "nodes_map": nodes_map,
    }


def emit_lean(data):
    N, fuel = data["N"], data["fuel"]
    bCent, bN, hN, half_hN = data["bCent"], data["bN"], data["hN"], data["half_hN"]
    eA12L, eA12H = data["eA12"]
    eA2L, eA2H = data["eA2"]
    eL, eH = data["eH"]
    xBLoN, e05BHiN, eNegxBHiN = data["xBLoN"], data["e05BHiN"], data["eNegxBHiN"]

    lines = [
        "module",
        "",
        "public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "public import RiemannHypothesis.Research.Chi12P36BandCertEngine",
        "public import RiemannHypothesis.Research.Chi12AllNCubicJensenTheorem",
        "",
        "set_option autoImplicit false",
        "",
        "namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12Row0Deg4To8JensenTheorem",
        "",
        "open MeasureTheory Filter Set Topology",
        "open scoped Classical BigOperators",
        "open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12WindowedDeriv4AndTailBounds",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36WindowNodeAndM4Engine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12P36BandCertEngine",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNCubicJensenTheorem",
        "open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge",
        "",
        "@[expose] public section",
        "",
        "-- ============================================================================",
        f"-- SECTION 1: `P36` SIMPSON LEAVES FOR `L(s, χ_{{+12}})` (`k = 0..8, B = {bCent/100:.2f}, N = {N}`)",
        "-- ============================================================================",
        "",
        f"private def c12_bN : ℕ := {bN}",
        f"private def c12_halfHN : ℕ := {half_hN}",
        f"private def c12_hN : ℕ := {hN}",
        f"private def c12_eA12L : ℕ := {eA12L}",
        f"private def c12_eA12H : ℕ := {eA12H}",
        f"private def c12_eA2L : ℕ := {eA2L}",
        f"private def c12_eA2H : ℕ := {eA2H}",
        f"private def c12_eL : ℕ := {eL}",
        f"private def c12_eH : ℕ := {eH}",
        "private theorem c12_eA12_eq : expPos36_any (0 / 2) ((0 + 1) / 2) = (c12_eA12L, c12_eA12H) := rfl",
        "private theorem c12_eA2_eq : expPos36_any (2 * 0) (2 * 0) = (c12_eA2L, c12_eA2H) := rfl",
        "private theorem c12_eH_eq : expPos36_small c12_halfHN c12_halfHN = (c12_eL, c12_eH) := rfl",
        "private abbrev c12_g : ℕ → List ℕ :=",
        "  chi12BandPacked36Win 0 9 0 c12_hN 1 1 c12_eA12L c12_eA12H c12_eA2L c12_eA2H c12_eL c12_eH",
        "",
    ]

    for lf in data["leaves"]:
        idx = lf["leaf_idx"]
        lines.append(
            f"private theorem c12_L{idx:02d} : "
            f"simpRangeVecSum {N} c12_g {lf['fuel']} {lf['start']} {lf['len']} = "
            f"{format_nat_list(lf['val'])} := rfl"
        )

    lines.extend([
        "",
        "private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}",
        "    (h0 : (len == 0) = false) (h1 : (len == 1) = false)",
        "    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)",
        "    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :",
        "    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by",
        "  unfold simpRangeVecSum",
        "  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]",
        "  rw [hl, hr]",
        "",
        f"private def c12_sumVec : List ℕ := {format_nat_list(data['sumVec'])}",
        f"private theorem c12_sum_eq : simpRangeVecSum {N} c12_g {fuel} 0 {2 * N + 1} = c12_sumVec :=",
        f"  ({build_tree_term('c12', data['tree'])}).trans rfl",
        "",
        f"private def c12_xBLoN : ℕ := {xBLoN}",
        f"private def c12_e05BHiN : ℕ := {e05BHiN}",
        f"private def c12_eNegxBHiN : ℕ := {eNegxBHiN}",
        "private theorem c12_bVals_eq : (loMul36 PI12_LO36 (expPos36_any (2 * c12_bN) (2 * c12_bN)).1,",
        "    (expPos36_any (c12_bN / 2) ((c12_bN + 1) / 2)).2) = (c12_xBLoN, c12_e05BHiN) := rfl",
        "private theorem c12_eNeg_eq : (expNeg36_bracket c12_xBLoN (c12_xBLoN + 1)).2 = c12_eNegxBHiN := rfl",
        "",
        f"private def c12_u0s : List ℕ := {format_nat_list(data['u0s'])}",
        f"private def c12_uts : List ℕ := {format_nat_list(data['uts'])}",
        f"private def c12_e2s : List (ℕ × ℕ) := {format_pair_list(data['e2s'])}",
        f"private def c12_e2ts : List (ℕ × ℕ) := {format_pair_list(data['e2ts'])}",
        "private theorem c12_e2s_eq : expPosList36 c12_u0s = c12_e2s := rfl",
        "private theorem c12_e2ts_eq : expPosList36 c12_uts = c12_e2ts := rfl",
        "",
        f"private def c12_moms9 : List (ℕ × ℕ) := {format_pair_list(data['moms'])}",
        "",
        "-- ============================================================================",
        "-- SECTION 2: SOUNDNESS OF CERTIFIED `P36` MOMENT BRACKETS `M_0..M_8` FOR `χ_{+12}`",
        "-- ============================================================================",
        "",
        "private def c12_checkK (k : ℕ) : Bool :=",
        "  let mc := chi12BandMomentCert36 0 9 0 c12_bN c12_hN 1 1 c12_xBLoN c12_e05BHiN c12_eNegxBHiN",
        "    c12_u0s c12_uts c12_e2s c12_e2ts c12_sumVec k",
        "  let b := c12_moms9.getD k (0, 0)",
        "  mc.1 && (b.1 == mc.2.1) && (b.2 == mc.2.2)",
        "",
        "private theorem expPosList36_getD_r0 :",
        "    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →",
        "      (expPosList36 xs).getD r (0, 0) =",
        "        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))",
        "  | [], _, hr => absurd hr (Nat.not_lt_zero _)",
        "  | _ :: _, 0, _ => rfl",
        "  | _ :: xs, r + 1, hr => expPosList36_getD_r0 xs r (Nat.lt_of_succ_lt_succ hr)",
        "",
    ])

    for k in range(9):
        lines.append(f"private theorem c12_chk_{k} : c12_checkK {k} = true := rfl")

    lines.extend([
        "",
        "private theorem chi12_moms9_sound : ∀ k : ℕ, k ≤ 8 →",
        "    (((c12_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤ (((c12_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by",
        f"  have hB : ({bCent} / 100 : ℝ) = (c12_bN : ℝ) / (P36 : ℝ) := by unfold c12_bN P36; norm_num",
        "  have hA : (0 : ℝ) = ((0 : ℕ) : ℝ) / (P36 : ℝ) := by simp",
        f"  have hh : (({bCent} / 100 : ℝ) - 0) / (2 * ({N} : ℝ)) = (c12_hN : ℝ) / (P36 : ℝ) := by unfold c12_hN P36; norm_num",
        f"  have hfuel : 2 * {N} + 1 ≤ 2 ^ {fuel} := by norm_num",
        "  have hABn : 0 < c12_bN := by unfold c12_bN; norm_num",
        "  have hb3 : c12_bN ≤ 3 * P36 := by unfold c12_bN P36; norm_num",
        "  have hhh_le : c12_halfHN ≤ P36 / 16 := by unfold c12_halfHN P36; norm_num",
        "  have heA12_s := expPos36_any_sound (x := (0 : ℝ) / 2) (by unfold P36; norm_num)",
        "    (by norm_num : ((0 / 2 : ℕ) : ℝ) / (P36 : ℝ) ≤ (0 : ℝ) / 2)",
        "    (by unfold P36; norm_num : (0 : ℝ) / 2 ≤ (((0 + 1) / 2 : ℕ) : ℝ) / (P36 : ℝ))",
        "  rw [c12_eA12_eq] at heA12_s",
        "  have heA2_s := expPos36_any_sound (x := 2 * (0 : ℝ)) (by unfold P36; norm_num)",
        "    (by norm_num : ((2 * 0 : ℕ) : ℝ) / (P36 : ℝ) ≤ 2 * (0 : ℝ))",
        "    (by norm_num : 2 * (0 : ℝ) ≤ ((2 * 0 : ℕ) : ℝ) / (P36 : ℝ))",
        "  rw [c12_eA2_eq] at heA2_s",
        "  have heH_s := expPos36_small_sound (wLo := c12_halfHN) (wHi := c12_halfHN)",
        "    (w := (c12_halfHN : ℝ) / (P36 : ℝ)) hhh_le le_rfl le_rfl",
        "  rw [c12_eH_eq] at heH_s",
        "  obtain ⟨hxB, he05⟩ := Prod.mk.inj c12_bVals_eq",
        "  have h1c : ∀ k : ℕ, (fun u : ℝ => (u / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) ^ (2 * k) * chi12Phi u) =",
        "      fun u => u ^ (2 * k) * chi12Phi u := fun k => by ext u; simp",
        "  have hstep_k : ∀ k : ℕ, k < 9 → c12_checkK k = true →",
        "      (((c12_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤ (((c12_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk9 hck => by",
        "    unfold c12_checkK at hck; dsimp only at hck",
        "    obtain ⟨hck, hb2_b⟩ := bool_and_split hck",
        "    obtain ⟨hok, hb1_b⟩ := bool_and_split hck",
        "    unfold chi12BandMomentCert36 at hok hb1_b hb2_b; dsimp only at hok hb1_b hb2_b",
        "    rw [Nat.zero_add] at hok hb1_b hb2_b",
        "    obtain ⟨hok, hsLo_b⟩ := bool_and_split hok",
        "    obtain ⟨hok, hrate_b⟩ := bool_and_split hok",
        "    obtain ⟨hm4_b, hk255_b⟩ := bool_and_split hok",
        f"    have hsimp := chi12_band_packed_simpson_bracket36 (kStart := 0) (m := 9) (N := {N}) (fuel := {fuel})",
        f"      (aN := 0) (half_hN := c12_halfHN) (cNum := 1) (cDen := 1) (r := k) (A := 0) (B := {bCent} / 100)",
        "      (by norm_num) hfuel (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk9 hA",
        "      (by rw [show 2 * c12_halfHN = c12_hN from rfl]; exact hh)",
        "      heA12_s.2.1 heA12_s.2.2 heA2_s.2.1 heA2_s.2.2 heH_s.2.1 heH_s.2.2",
        "    dsimp only at hsimp; rw [Nat.zero_add] at hsimp",
        f"    rw [show 2 * {N} + 1 = {2 * N + 1} from rfl, show 2 * c12_halfHN = c12_hN from rfl, c12_sum_eq] at hsimp",
        "    have he2_r : expPos36_any (2 * (c12_u0s.getD k 0 * (P36 / 100))) (2 * (c12_u0s.getD k 0 * (P36 / 100))) =",
        "        ((c12_e2s.getD k (0, 0)).1, (c12_e2s.getD k (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c12_e2s_eq]; exact (expPosList36_getD_r0 c12_u0s k hk9).symm",
        "    have he2t_r : expPos36_any (2 * (c12_uts.getD k 0 * (P36 / 100))) (2 * (c12_uts.getD k 0 * (P36 / 100))) =",
        "        ((c12_e2ts.getD k (0, 0)).1, (c12_e2ts.getD k (0, 0)).2) := by",
        "      rw [Prod.mk.eta, ← c12_e2ts_eq]; exact (expPosList36_getD_r0 c12_uts k hk9).symm",
        f"    have hM4 := chi12_scaled_M4_simpson_err_sound (k := k) (N := {N}) (aN := 0) (bN := c12_bN) (hN := c12_hN)",
        f"      (cNum := 1) (cDen := 1) (A := 0) (B := {bCent} / 100) (by norm_num) hm4_b he2_r he2t_r hA hB hABn.le hh",
        "    dsimp only at hM4",
        "    have htails := chi12_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := c12_bN) (cNum := 1) (cDen := 1)",
        f"      (A := 0) (B := {bCent} / 100) (by norm_num) (by norm_num) hABn hb3 (Nat.le_of_ble_eq_true hk255_b)",
        "      hA hB (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)",
        "    dsimp only at htails; rw [hxB, he05, c12_eNeg_eq] at htails",
        "    have hs_abs := abs_le.mp hM4",
        "    have hlt := Nat.le_of_ble_eq_true hsLo_b",
        "    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b",
        "    rw [← h1c k, htails.1, hb1, hb2]",
        "    constructor",
        "    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp.1, hs_abs.1, htails.2.1, htails.2.2.2.1]",
        "    · push_cast; repeat rw [add_div]",
        "      linarith [hsimp.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]",
        "  intro k hk",
        "  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k'",
    ])
    for k in range(9):
        lines.append(f"  · exact hstep_k {k} (by norm_num) c12_chk_{k}")
    lines.extend([
        "  · exfalso; linarith",
        "",
        "-- ============================================================================",
        "-- SECTION 3 (`GRH17a`): UNCONDITIONAL ROW-0 DEGREES `d = 4, 5, 6, 7, 8` FOR `L(s, χ_{+12})`",
        "-- ============================================================================",
        "",
        "private theorem c12_moms_take_sound (d : ℕ) (hd : d ≤ 8) :",
        "    ∀ k : ℕ, k ≤ d →",
        "      ((((c12_moms9.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤",
        "        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ∧",
        "      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u) ≤",
        "        ((((c12_moms9.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by",
        "  have htake : (c12_moms9.take (d + 1)).getD k (0, 0) = c12_moms9.getD k (0, 0) := by",
        "    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]",
        "  rw [htake]; exact chi12_moms9_sound k (hk.trans hd)",
        "",
    ])

    deg_names = {4: "Quartic", 5: "Quintic", 6: "Sextic", 7: "Septic", 8: "Octic"}
    for idx, d in enumerate([4, 5, 6, 7, 8], start=1):
        nd_str = format_pair_list(data["nodes_map"][d])
        lines.extend([
            f"/-- **`GRH17a.{idx}` (Unconditional Row-0 Degree-{d} {deg_names[d]} Jensen Hyperbolicity for `L(s, χ_{{+12}})`):** -/",
            f"theorem chi12_deg{d}_jensen_hyperbolic_row0 :",
            f"    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) {d} 0) :=",
            "  jensenPoly_row0_hyperbolic_of_signAlt36",
            "    (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi12Phi u)",
            f"    (moms := c12_moms9.take {d + 1}) (rNodes := {nd_str})",
            f"    (fun _ _ => rfl) (c12_moms_take_sound {d} (by norm_num)) rfl",
            "",
        ])

    lines.extend([
        "/-- **`GRH17a` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 8` Jensen Hyperbolicity for `L(s, χ_{+12})`):**",
        "    Combines linear (`d = 1`), GRH13 (`d = 2`), GRH16 (`d = 3`), and certified `P36` sign-alternation",
        "    (`d = 4, 5, 6, 7, 8`) with pure-integer rational nodes (`q = 1`). -/",
        "theorem chi12_all_deg_le_8_jensen_hyperbolic_row0 :",
        "    ∀ d : ℕ, 1 ≤ d → d ≤ 8 →",
        "      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) d 0) := by",
        "  intro d hd1 hd8",
        "  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d'",
        "  · exfalso; linarith",
        "  · exact HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic 1).1.ne'",
        "  · exact (dirichlet_chi12_all_n_turan_and_deg2_jensen_hyperbolic 0).2.2",
        "  · exact chi12_all_n_deg3_jensen_hyperbolic 0",
        "  · exact chi12_deg4_jensen_hyperbolic_row0",
        "  · exact chi12_deg5_jensen_hyperbolic_row0",
        "  · exact chi12_deg6_jensen_hyperbolic_row0",
        "  · exact chi12_deg7_jensen_hyperbolic_row0",
        "  · exact chi12_deg8_jensen_hyperbolic_row0",
        "  · exfalso; linarith",
        "",
        "end",
        "",
        "#print axioms chi12_deg4_jensen_hyperbolic_row0",
        "#print axioms chi12_deg5_jensen_hyperbolic_row0",
        "#print axioms chi12_deg6_jensen_hyperbolic_row0",
        "#print axioms chi12_deg7_jensen_hyperbolic_row0",
        "#print axioms chi12_deg8_jensen_hyperbolic_row0",
        "#print axioms chi12_all_deg_le_8_jensen_hyperbolic_row0",
        "",
        "end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12Row0Deg4To8JensenTheorem",
        "",
    ])
    return "\n".join(lines)


def main():
    data = compute_chi12_row0_moms9(bCent=260, N=260, fuel=10, leaf_fuel=4)
    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "Chi12Row0Deg4To8JensenTheorem.lean")
    src = emit_lean(data)
    with open(out_path, "w") as f:
        f.write(src)
    print(f"Wrote {out_path} ({len(src.splitlines())} lines, {len(data['leaves'])} leaves)")


if __name__ == "__main__":
    main()
