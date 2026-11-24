#!/usr/bin/env python3
"""
Emit ExactFlickerTheorem/RiemannHypothesis/Research/XiRow0Deg4To8JensenTheorem.lean
(GRH12c2): Unconditional Row-0 Degree d = 4, 5, 6, 7, 8 (and bundled 1 <= d <= 8)
Jensen Hyperbolicity for the Riemann xi(s) function at P36 = 10^{36}!

Matches XiP36Deriv4AndTailBounds.lean and HigherDegJensenHyperbolicityBridge.lean BIT-FOR-BIT!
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
from emit_chi4_prefix_bands import build_simpson_tree, collect_leaves, build_tree_term
from emit_grh12_chi4_deg4to8_cert import check_sign_alt36


def xi_phi_node36_py(eL, eH, i):
    e12L = lo_pow36(13, eL, i)
    e12H = hi_pow36(13, eH, i)
    e2L = lo_pow36(13, eL, 4 * i)
    e2H = hi_pow36(13, eH, 4 * i)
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
    return 2 * lo_mul36(e12L, t1L + t2L + t3L), 2 * hi_mul36(e12H, t1H + t2H + t3H + 10**19)


def xi_band_packed36_py(eL, eH, m, hN, i):
    uN = i * hN
    phiL, phiH = xi_phi_node36_py(eL, eH, i)
    u2L = lo_sq36(uN)
    u2H = hi_sq36(uN)
    pL = P36
    pH = P36
    lo_list = []
    hi_list = []
    for _ in range(m):
        lo_list.append(lo_mul36(pL, phiL))
        hi_list.append(hi_mul36(pH, phiH))
        pL = lo_mul36(pL, u2L)
        pH = hi_mul36(pH, u2H)
    return lo_list + hi_list


def xi_m4_hi36_py(k, u0N, e2Lo, e2Hi, e2tLo):
    twoA = 2 * lo_mul36(PI_LO36, e2Lo)
    lam1 = twoA - (5 * P36) // 2
    lam2 = twoA - (9 * P36) // 2
    lam3 = twoA - (13 * P36) // 2
    lam4 = twoA - (17 * P36) // 2
    lam5 = twoA - (21 * P36) // 2
    lam6 = twoA - (25 * P36) // 2
    expoHi = hi_mul36(PI_HI36, hi_mul36(2 * u0N - P36, e2Hi))
    prefMain = exp_pos36_any(0, expoHi)[1]
    lamT = (7 * lo_mul36(PI_LO36, e2tLo)) // 2
    pi1 = PI_HI36
    pi2 = hi_sq36(pi1)
    pi3 = hi_mul36(pi2, pi1)
    pi4 = hi_sq36(pi2)
    pi5 = hi_mul36(pi4, pi1)
    pi6 = hi_sq36(pi3)

    f0 = lambda p: hi_mul36(prefMain, 12 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 8 * hi_mul36(pi2, tangent_pow36(p, lam2))) + 53 * tangent_pow36(p, lamT)
    f1 = lambda p: hi_mul36(prefMain, 30 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 60 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 16 * hi_mul36(pi3, tangent_pow36(p, lam3))) + 649 * tangent_pow36(p, lamT)
    f2 = lambda p: hi_mul36(prefMain, 75 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 330 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 224 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 32 * hi_mul36(pi4, tangent_pow36(p, lam4))) + 11163 * tangent_pow36(p, lamT)
    f3 = lambda p: hi_mul36(prefMain, 188 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 1635 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 2116 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 720 * hi_mul36(pi4, tangent_pow36(p, lam4)) + 64 * hi_mul36(pi5, tangent_pow36(p, lam5))) + 247249 * tangent_pow36(p, lamT)
    f4 = lambda p: hi_mul36(prefMain, 469 * hi_mul36(pi1, tangent_pow36(p, lam1)) + 7733 * hi_mul36(pi2, tangent_pow36(p, lam2)) + 17024 * hi_mul36(pi3, tangent_pow36(p, lam3)) + 10352 * hi_mul36(pi4, tangent_pow36(p, lam4)) + 2112 * hi_mul36(pi5, tangent_pow36(p, lam5)) + 128 * hi_mul36(pi6, tangent_pow36(p, lam6))) + 6697879 * tangent_pow36(p, lamT)

    m = 2 * k
    if k == 0:
        return f4(0)
    elif k == 1:
        return 12 * f2(0) + 8 * f3(1) + f4(2)
    else:
        return (
            m * (m - 1) * (m - 2) * (m - 3) * f0(m - 4)
            + 4 * m * (m - 1) * (m - 2) * f1(m - 3)
            + 6 * m * (m - 1) * f2(m - 2)
            + 4 * m * f3(m - 1)
            + f4(m)
        )


def main():
    m = 9
    bN = 13 * (P36 // 10)
    N = 520
    half_hN = 625 * (P36 // 1000000)  # 0.000625 * P36
    hN = 2 * half_hN                  # 0.00125 * P36
    assert bN == 2 * N * hN
    fuel = 11  # 2^11 = 2048 >= 1041 = 2*520 + 1
    leaf_fuel = 5  # 2^5 = 32 -> 64 leaves of <= 17 nodes each!
    eL, eH = exp_pos36_small(half_hN, half_hN)
    e2tLo, e2tHi = exp_pos36_any(P36, P36)

    print("Computing 1041 fast P36 nodes for Riemann xi(s) (k=0..8)...")
    g_vals = [xi_band_packed36_py(eL, eH, m, hN, i) for i in range(2 * N + 1)]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]
    print(f"  Built binary tree with {len(leaves)} leaves (leaf_fuel={leaf_fuel})")

    u0s = []
    e2s = []
    moms9 = []
    tailI = 10**23
    for k in range(9):
        best_err = None
        best_u0 = 50
        best_e2 = None
        for u0 in range(50, 95, 5):
            u0N = u0 * (P36 // 100)
            e2 = exp_pos36_any(2 * u0N, 2 * u0N)
            m4 = xi_m4_hi36_py(k, u0N, e2[0], e2[1], e2tLo)
            err = ceil_div(hi_mul36(hi_mul36(m4, bN), hi_sq36(hi_sq36(hN))), 180)
            if best_err is None or err < best_err:
                best_err = err
                best_u0 = u0
                best_e2 = e2
        u0s.append(best_u0)
        e2s.append(best_e2)
        sLo = (sumVec[k] * hN) // (3 * P36)
        sHi = (sumVec[m + k] * hN + (3 * P36 - 1)) // (3 * P36)
        assert best_err < sLo
        moms9.append((sLo - best_err, sHi + best_err + tailI))
        print(f"  xi k={k}: u0={best_u0}, M_{k} in [{moms9[k][0]/P36:.12e}, {moms9[k][1]/P36:.12e}] (err={best_err/P36:.2e})")

    rNodes_map = {
        4: [(82, 1), (70, 1), (52, 1), (34, 1), (0, 1)],
        5: [(90, 1), (79, 1), (62, 1), (46, 1), (30, 1), (0, 1)],
        6: [(98, 1), (88, 1), (71, 1), (56, 1), (42, 1), (27, 1), (0, 1)],
        7: [(106, 1), (95, 1), (79, 1), (65, 1), (51, 1), (38, 1), (25, 1), (0, 1)],
        8: [(113, 1), (103, 1), (86, 1), (72, 1), (59, 1), (47, 1), (35, 1), (23, 1), (0, 1)],
    }
    for d, rns in rNodes_map.items():
        check_sign_alt36(d, moms9[: d + 1], rns)
        print(f"  VERIFIED xi checkJensenSignAlt36 d={d} = true!")

    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "XiRow0Deg4To8JensenTheorem.lean")
    lines = []
    lines.append("module")
    lines.append("")
    lines.append("public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge")
    lines.append("public import RiemannHypothesis.Research.XiP36NodeAndM4Engine")
    lines.append("public import RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem")
    lines.append("public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem")
    lines.append("public import RiemannHypothesis.Research.Chi4P36BandCertEngine")
    lines.append("")
    lines.append("set_option autoImplicit false")
    lines.append("")
    lines.append("namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem")
    lines.append("")
    lines.append("open MeasureTheory Filter Set Topology")
    lines.append("open scoped Classical BigOperators")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.CsordasNorfolkVargaTuranTheorem")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.SimpsonDeriv4LeibnizEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36Deriv4AndTailBounds")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.XiP36NodeAndM4Engine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("-- ============================================================================")
    lines.append("-- SECTION 1: FAST PRECOMPUTED-POWER `P36` SIMPSON LEAVES (`k = 0..8, B = 1.3, N = 520`)")
    lines.append("-- ============================================================================")
    lines.append("")
    lines.append(f"private def xi_bN : ℕ := {bN}")
    lines.append(f"private def xi_halfHN : ℕ := {half_hN}")
    lines.append(f"private def xi_hN : ℕ := {hN}")
    lines.append(f"private def xi_eL : ℕ := {eL}")
    lines.append(f"private def xi_eH : ℕ := {eH}")
    lines.append("private theorem xi_eHalf_eq : expPos36_small xi_halfHN xi_halfHN = (xi_eL, xi_eH) := rfl")
    lines.append("private def xi_g := xiBandPacked36 xi_eL xi_eH 9 xi_hN")
    lines.append("")
    for lf in leaves:
        idx = lf["leaf_idx"]
        val_str = "[" + ", ".join(str(x) for x in lf["val"]) + "]"
        lines.append(
            f"private theorem xi_L{idx:02d} : simpRangeVecSum 520 xi_g {lf['fuel']} {lf['start']} {lf['len']} = {val_str} := rfl"
        )
    lines.append("")
    lines.append("private theorem simpRangeVecSum_pair {N fuel start len : ℕ} {g : ℕ → List ℕ} {vl vr : List ℕ}")
    lines.append("    (h0 : (len == 0) = false) (h1 : (len == 1) = false)")
    lines.append("    (hl : simpRangeVecSum N g fuel start (len / 2) = vl)")
    lines.append("    (hr : simpRangeVecSum N g fuel (start + len / 2) (len - len / 2) = vr) :")
    lines.append("    simpRangeVecSum N g (fuel + 1) start len = vecAdd vl vr := by")
    lines.append("  unfold simpRangeVecSum")
    lines.append("  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]")
    lines.append("  rw [hl, hr]")
    lines.append("")
    sum_str = "[" + ", ".join(str(x) for x in sumVec) + "]"
    lines.append(f"private def xi_sumVec : List ℕ := {sum_str}")
    lines.append("private theorem xi_sum_eq : simpRangeVecSum 520 xi_g 11 0 1041 = xi_sumVec :=")
    lines.append(f"  {build_tree_term('xi', tree)}.trans rfl")
    lines.append("")
    lines.append(f"private def xi_e2tLo : ℕ := {e2tLo}")
    lines.append(f"private def xi_e2tHi : ℕ := {e2tHi}")
    lines.append("private theorem xi_e2t_eq : expPos36_any P36 P36 = (xi_e2tLo, xi_e2tHi) := rfl")
    lines.append(f"private def xi_u0s : List ℕ := {u0s}")
    e2s_str = "[" + ", ".join(f"({a}, {b})" for a, b in e2s) + "]"
    lines.append(f"private def xi_e2s : List (ℕ × ℕ) := {e2s_str}")
    lines.append("private theorem xi_e2s_eq : expPosList36 xi_u0s = xi_e2s := rfl")
    moms9_str = "[" + ", ".join(f"({a}, {b})" for a, b in moms9) + "]"
    lines.append(f"private def xi_moms9 : List (ℕ × ℕ) := {moms9_str}")
    lines.append("")
    lines.append("private def xi_checkK (k : ℕ) : Bool :=")
    lines.append("  let u0N := xi_u0s.getD k 0 * (P36 / 100)")
    lines.append("  let e2 := xi_e2s.getD k (0, 0)")
    lines.append("  let errS := chi4ErrSimpHi36 (xiM4Hi36 k u0N e2.1 e2.2 xi_e2tLo) xi_bN xi_hN")
    lines.append("  let sLo := (xi_sumVec.getD k 0 * xi_hN) / (3 * P36)")
    lines.append("  let sHi := (xi_sumVec.getD (9 + k) 0 * xi_hN + (3 * P36 - 1)) / (3 * P36)")
    lines.append("  let m4Ok := xiM4Check36 k u0N e2.1 e2.2 xi_e2tLo")
    lines.append("  let b := xi_moms9.getD k (0, 0)")
    lines.append("  m4Ok && Nat.blt errS sLo && (b.1 == sLo - errS) && (b.2 == sHi + errS + 10 ^ 23)")
    lines.append("")
    lines.append("private theorem expPosList36_getD_local :")
    lines.append("    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →")
    lines.append("      (expPosList36 xs).getD r (0, 0) =")
    lines.append("        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))")
    lines.append("  | [], _, hr => absurd hr (Nat.not_lt_zero _)")
    lines.append("  | _ :: _, 0, _ => rfl")
    lines.append("  | _ :: xs, r + 1, hr => expPosList36_getD_local xs r (Nat.lt_of_succ_lt_succ hr)")
    lines.append("")
    for k in range(9):
        lines.append(f"private theorem xi_chk_{k} : xi_checkK {k} = true := rfl")
    lines.append("")
    lines.append("private theorem xi_moms9_sound : ∀ k : ℕ, k ≤ 8 →")
    lines.append("    (((xi_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧")
    lines.append("    xiPolyaMoments k ≤ (((xi_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by")
    lines.append("  have hB : (13 / 10 : ℝ) = (xi_bN : ℝ) / (P36 : ℝ) := by unfold xi_bN P36; norm_num")
    lines.append("  have hh : ((13 / 10 : ℝ) - 0) / (2 * (520 : ℝ)) = ((2 * xi_halfHN : ℕ) : ℝ) / (P36 : ℝ) := by unfold xi_halfHN P36; norm_num")
    lines.append("  have hh' : ((13 / 10 : ℝ) - 0) / (2 * (520 : ℝ)) = (xi_hN : ℝ) / (P36 : ℝ) := by unfold xi_hN P36; norm_num")
    lines.append("  have heh := expPos36_small_sound (wLo := xi_halfHN) (wHi := xi_halfHN) (w := (xi_halfHN : ℝ) / (P36 : ℝ))")
    lines.append("    (by unfold xi_halfHN P36; norm_num) le_rfl le_rfl")
    lines.append("  rw [xi_eHalf_eq] at heh")
    lines.append("  have hstep : ∀ k : ℕ, k ≤ 8 → xi_checkK k = true →")
    lines.append("      (((xi_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧")
    lines.append("      xiPolyaMoments k ≤ (((xi_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk8 hck => by")
    lines.append("    unfold xi_checkK at hck; dsimp only at hck")
    lines.append("    obtain ⟨hck, hb2_b⟩ := bool_and_split hck")
    lines.append("    obtain ⟨hck, hb1_b⟩ := bool_and_split hck")
    lines.append("    obtain ⟨hm4_b, hsLo_b⟩ := bool_and_split hck")
    lines.append("    have hsimp := xi_row0_packed_simpson_bracket36 (eL := xi_eL) (eH := xi_eH) (half_hN := xi_halfHN)")
    lines.append("      (m := 9) (N := 520) (fuel := 11) (r := k) (B := 13 / 10)")
    lines.append("      (by norm_num) (by norm_num) (by norm_num) (by linarith) heh.2.1 heh.2.2 hh")
    lines.append("    dsimp only at hsimp")
    lines.append("    rw [show 2 * 520 + 1 = 1041 from rfl, show 2 * xi_halfHN = xi_hN from rfl,")
    lines.append("      show xiBandPacked36 xi_eL xi_eH 9 xi_hN = xi_g from rfl, xi_sum_eq] at hsimp")
    lines.append("    have he2_k : expPos36_any (2 * (xi_u0s.getD k 0 * (P36 / 100))) (2 * (xi_u0s.getD k 0 * (P36 / 100))) =")
    lines.append("        ((xi_e2s.getD k (0, 0)).1, (xi_e2s.getD k (0, 0)).2) := by")
    lines.append("      rw [Prod.mk.eta, ← xi_e2s_eq]; exact (expPosList36_getD_local xi_u0s k (by change k < 9; linarith)).symm")
    lines.append("    have hM4 := xi_M4_simpson_err_sound (k := k) (N := 520) (bN := xi_bN) (hN := xi_hN) (B := 13 / 10)")
    lines.append("      (by norm_num) hm4_b he2_k xi_e2t_eq hB hh'")
    lines.append("    have htail := xi_right_tail_bound36 hk8")
    lines.append("    have hs_abs := abs_le.mp hM4")
    lines.append("    have hlt := Nat.le_of_ble_eq_true hsLo_b")
    lines.append("    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b")
    lines.append("    unfold xiPolyaMoments")
    lines.append("    rw [integral_Ioi_split_at (by norm_num : (0 : ℝ) ≤ 13 / 10) htail.1, hb1, hb2]")
    lines.append("    constructor")
    lines.append("    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp.1, hs_abs.1, htail.2.1]")
    lines.append("    · rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_div, add_div]; linarith [hsimp.2, hs_abs.2, htail.2.2]")
    lines.append("  intro k hk")
    lines.append("  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k'")
    for k in range(9):
        lines.append(f"  · exact hstep {k} (by norm_num) xi_chk_{k}")
    lines.append("  · exfalso; linarith")
    lines.append("")
    lines.append("-- ============================================================================")
    lines.append("-- SECTION 2 (`GRH12c`): UNCONDITIONAL ROW-0 DEGREES `d = 4, 5, 6, 7, 8` FOR RIEMANN `ξ(s)`")
    lines.append("-- ============================================================================")
    lines.append("")
    lines.append("private theorem xi_moms_take_sound (d : ℕ) (hd : d ≤ 8) :")
    lines.append("    ∀ k : ℕ, k ≤ d →")
    lines.append("      ((((xi_moms9.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ xiPolyaMoments k ∧")
    lines.append("      xiPolyaMoments k ≤ ((((xi_moms9.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by")
    lines.append("  have htake : (xi_moms9.take (d + 1)).getD k (0, 0) = xi_moms9.getD k (0, 0) := by")
    lines.append("    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]")
    lines.append("  rw [htake]; exact xi_moms9_sound k (hk.trans hd)")
    lines.append("")
    names = {4: "Quartic", 5: "Quintic", 6: "Sextic", 7: "Septic", 8: "Octic"}
    for d in range(4, 9):
        rns_str = "[" + ", ".join(f"({p}, {q})" for p, q in rNodes_map[d]) + "]"
        lines.append(f"/-- **`GRH12c.{d-3}` (Unconditional Row-0 Degree-{d} {names[d]} Jensen Hyperbolicity for Riemann `ξ(s)`):** -/")
        lines.append(f"theorem xi_deg{d}_jensen_hyperbolic_row0 :")
        lines.append(f"    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma {d} 0) :=")
        lines.append(f"  jensenPoly_row0_hyperbolic_of_signAlt36")
        lines.append(f"    (M := xiPolyaMoments) (moms := xi_moms9.take {d + 1}) (rNodes := {rns_str})")
        lines.append(f"    (fun _ _ => rfl) (xi_moms_take_sound {d} (by norm_num)) rfl")
        lines.append("")
    lines.append("/-- **`GRH12c` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 8` Jensen Hyperbolicity for Riemann `ξ(s)`):**")
    lines.append("    Combines linear (`d = 1`), Csordas–Norfolk–Varga/GRH4 (`d = 2`), GRH7d (`d = 3`),")
    lines.append("    and certified `P36` sign-alternation (`d = 4, 5, 6, 7, 8`). -/")
    lines.append("theorem xi_all_deg_le_8_jensen_hyperbolic_row0 :")
    lines.append("    ∀ d : ℕ, 1 ≤ d → d ≤ 8 → IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma d 0) := by")
    lines.append("  intro d hd1 hd8")
    lines.append("  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d'")
    lines.append("  · exfalso; linarith")
    lines.append("  · exact HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic 1).1.ne'")
    lines.append("  · exact (csordas_norfolk_varga_xi_turan_and_deg2_jensen_hyperbolic 0).2.2")
    lines.append("  · exact xi_deg3_jensen_hyperbolic_row0")
    lines.append("  · exact xi_deg4_jensen_hyperbolic_row0")
    lines.append("  · exact xi_deg5_jensen_hyperbolic_row0")
    lines.append("  · exact xi_deg6_jensen_hyperbolic_row0")
    lines.append("  · exact xi_deg7_jensen_hyperbolic_row0")
    lines.append("  · exact xi_deg8_jensen_hyperbolic_row0")
    lines.append("  · exfalso; linarith")
    lines.append("")
    lines.append("end")
    lines.append("")
    for d in range(4, 9):
        lines.append(f"#print axioms xi_deg{d}_jensen_hyperbolic_row0")
    lines.append("#print axioms xi_all_deg_le_8_jensen_hyperbolic_row0")
    lines.append("")
    lines.append("end ExactFlickerTheorem.RiemannHypothesis.Research.XiRow0Deg4To8JensenTheorem")
    lines.append("")

    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
