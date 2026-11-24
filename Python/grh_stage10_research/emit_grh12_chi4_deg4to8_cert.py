#!/usr/bin/env python3
"""
Emit ExactFlickerTheorem/RiemannHypothesis/Research/Chi4Row0Deg4To8JensenTheorem.lean
(GRH12b): Unconditional Row-0 Degree d = 4, 5, 6, 7, 8 (and bundled 1 <= d <= 8)
Jensen Hyperbolicity for Dirichlet L(s, chi_{-4}) at P36 = 10^{36}!

Matches FixedPoint36SimpsonEngine, Chi4P36NodeAndM4Engine, Chi4P36BandCertEngine,
and HigherDegJensenHyperbolicityBridge BIT-FOR-BIT!
"""

import math
import os
import sys

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(SCRIPT_DIR, "..", ".."))
sys.path.insert(0, SCRIPT_DIR)

from probe_grh12_p36_cert import (
    P36, PI4_LO36, PI4_HI36, ceil_div, lo_mul36, hi_mul36, lo_sq36, hi_sq36,
    lo_pow36, hi_pow36, exp_pos36_any, exp_neg36_bracket, chi4_phi_node36,
)
from probe_grh12_tangent_p36 import chi4_m4_hi36, chi4_err_simp_hi36
from emit_chi4_prefix_bands import vec_add, vec_scale, build_simpson_tree, collect_leaves, build_tree_term


def chi4_band_packed36_py(kStart, m, aN, hN, cNum, cDen, i):
    uN = aN + i * hN
    phiLo, phiHi = chi4_phi_node36(uN)
    wLo = (cDen * uN) // cNum
    wHi = ceil_div(cDen * uN, cNum)
    w2Lo = lo_sq36(wLo)
    w2Hi = hi_sq36(wHi)
    pLo = lo_pow36(8, wLo, 2 * kStart)
    pHi = hi_pow36(8, wHi, 2 * kStart)
    lo_list = []
    hi_list = []
    for _ in range(m):
        lo_list.append(lo_mul36(pLo, phiLo))
        hi_list.append(hi_mul36(pHi, phiHi))
        pLo = lo_mul36(pLo, w2Lo)
        pHi = hi_mul36(pHi, w2Hi)
    return lo_list + hi_list


def check_sign_alt36(d, moms, rNodes):
    f2d = math.factorial(2 * d)
    assert len(moms) == d + 1 and len(rNodes) == d + 1
    assert moms[d][0] > 0
    for j in range(d):
        assert rNodes[j][1] > 0 and rNodes[j + 1][1] > 0
        assert rNodes[j + 1][0] * rNodes[j][1] < rNodes[j][0] * rNodes[j + 1][1]
    for j, (p, q) in enumerate(rNodes):
        evenLo = evenHi = oddLo = oddHi = 0
        for k in range(d + 1):
            sc = math.comb(d, k) * math.factorial(k) * (f2d // math.factorial(2 * k)) * (p ** k) * (q ** (d - k))
            if k % 2 == 0:
                evenLo += sc * moms[k][0]
                evenHi += sc * moms[k][1]
            else:
                oddLo += sc * moms[k][0]
                oddHi += sc * moms[k][1]
        if (d - j) % 2 == 0:
            assert oddHi < evenLo, f"Failed pos at d={d}, j={j}: oddHi={oddHi}, evenLo={evenLo}"
        else:
            assert evenHi < oddLo, f"Failed neg at d={d}, j={j}: evenHi={evenHi}, oddLo={oddLo}"
    return True


def main():
    # Single pass: kStart = 0, m = 9 (k = 0..8), A = 0, B = 2.2, N = 440, h = 0.0025, c = 1/1
    kStart, m = 0, 9
    aN = 0
    bN = 22 * (P36 // 10)
    N = 440
    hN = 25 * (P36 // 10000)  # 0.0025 * P36
    assert bN - aN == 2 * N * hN
    cNum, cDen = 1, 1
    fuel = 10  # 2^10 = 1024 >= 881 = 2*440 + 1
    leaf_fuel = 4  # 2^4 = 16 -> 64 leaves of <= 14 nodes each

    print("Computing 881 packed P36 nodes for chi_{-4} (k=0..8)...")
    g_vals = [chi4_band_packed36_py(kStart, m, aN, hN, cNum, cDen, i) for i in range(2 * N + 1)]
    tree = build_simpson_tree(N, g_vals, fuel, 0, 2 * N + 1, leaf_fuel)
    leaves = []
    collect_leaves(tree, leaves)
    sumVec = tree["val"]
    print(f"  Built binary tree with {len(leaves)} leaves (leaf_fuel={leaf_fuel})")

    # Compute bVals and eNeg
    xBLoN = lo_mul36(PI4_LO36, exp_pos36_any(2 * bN, 2 * bN)[0])
    e15BHiN = exp_pos36_any((3 * bN) // 2, (3 * bN + 1) // 2)[1]
    eNegxBHiN = exp_neg36_bracket(xBLoN, xBLoN + 1)[1]

    # Pick best u0s (in 1/100) for k = 1..8, ut = 60 for all k = 1..8
    u0s_1to8 = []
    uts_1to8 = [60] * 8
    e2s_1to8 = []
    e2ts_1to8 = []
    moms9 = []

    # k = 0: uniform |chi4WSeries chi4WP4 u| <= 650000 on u >= 0
    # simp_err <= 650000 * (22/10) * (25/10000)^4 / 180 = 3.103298611...e-7 <= 32 * 10^28 / P36
    err0_N = 32 * 10**28
    assert 650000 * 22 * (25**4) * P36 <= err0_N * 10 * (10000**4) * 180
    # Right tail for k = 0: exact chi4ErrRightHi36
    rateLo0 = 2 * xBLoN - ((3 * P36) // 2 + ceil_div(0, bN))
    tail0_N = ceil_div(8 * hi_mul36(hi_mul36(hi_pow36(8, bN, 0), e15BHiN), eNegxBHiN) * P36, rateLo0)
    sLo0 = (sumVec[0] * hN) // (3 * P36)
    sHi0 = (sumVec[m + 0] * hN + (3 * P36 - 1)) // (3 * P36)
    assert err0_N < sLo0
    moms9.append((sLo0 - err0_N, sHi0 + err0_N + tail0_N))
    print(f"  k=0: M_0 in [{moms9[0][0]/P36:.12e}, {moms9[0][1]/P36:.12e}] (err0={err0_N/P36:.2e}, tail0={tail0_N/P36:.2e})")

    # k = 1..8: exact chi4M4Hi36 + chi4ErrSimpHi36 + chi4ErrRightHi36
    errSimp_1to8 = []
    tail_1to8 = []
    for k in range(1, 9):
        best = None
        best_u0 = 100
        for u0 in range(100, 155, 5):
            u0N = u0 * (P36 // 100)
            utN = 60 * (P36 // 100)
            m4 = chi4_m4_hi36(k, cNum, cDen, u0N, utN)
            err = chi4_err_simp_hi36(m4, bN - aN, hN)
            if best is None or err < best:
                best = err
                best_u0 = u0
        u0s_1to8.append(best_u0)
        e2 = exp_pos36_any(2 * (best_u0 * (P36 // 100)), 2 * (best_u0 * (P36 // 100)))
        e2t = exp_pos36_any(2 * (60 * (P36 // 100)), 2 * (60 * (P36 // 100)))
        e2s_1to8.append(e2)
        e2ts_1to8.append(e2t)
        rateLo = 2 * xBLoN - ((3 * P36) // 2 + ceil_div(2 * k * P36 * P36, bN))
        assert rateLo > 0
        tailK = ceil_div(8 * hi_mul36(hi_mul36(hi_pow36(8, bN, 2 * k), e15BHiN), eNegxBHiN) * P36, rateLo)
        sLo = (sumVec[k] * hN) // (3 * P36)
        sHi = (sumVec[m + k] * hN + (3 * P36 - 1)) // (3 * P36)
        assert best < sLo
        moms9.append((sLo - best, sHi + best + tailK))
        errSimp_1to8.append(best)
        tail_1to8.append(tailK)
        print(f"  k={k}: u0={best_u0}, M_{k} in [{moms9[k][0]/P36:.12e}, {moms9[k][1]/P36:.12e}] (err={best/P36:.2e}, tail={tailK/P36:.2e})")

    # Verify all 5 degrees d = 4, 5, 6, 7, 8!
    rNodes_map = {
        4: [(34, 1), (28, 1), (18, 1), (10, 1), (0, 1)],
        5: [(39, 1), (33, 1), (24, 1), (16, 1), (9, 1), (0, 1)],
        6: [(44, 1), (37, 1), (28, 1), (21, 1), (14, 1), (8, 1), (0, 1)],
        7: [(48, 1), (42, 1), (33, 1), (25, 1), (19, 1), (13, 1), (7, 1), (0, 1)],
        8: [(52, 1), (46, 1), (37, 1), (30, 1), (23, 1), (17, 1), (23, 2), (6, 1), (0, 1)],
    }
    for d, rns in rNodes_map.items():
        check_sign_alt36(d, moms9[: d + 1], rns)
        print(f"  VERIFIED checkJensenSignAlt36 d={d} = true!")

    # Emit Lean 4.36 module!
    out_path = os.path.join(REPO_ROOT, "RiemannHypothesis", "Research", "Chi4Row0Deg4To8JensenTheorem.lean")
    lines = []
    lines.append("module")
    lines.append("")
    lines.append("public import RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge")
    lines.append("public import RiemannHypothesis.Research.Chi4P36BandCertEngine")
    lines.append("public import RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem")
    lines.append("")
    lines.append("set_option autoImplicit false")
    lines.append("")
    lines.append("namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem")
    lines.append("")
    lines.append("open MeasureTheory Filter Set Topology")
    lines.append("open scoped Classical BigOperators")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint12SimpsonEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.FixedPoint36SimpsonEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4WindowedDeriv4AndTailBounds")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36NodeAndM4Engine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4P36BandCertEngine")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.XiAndChi4CubicJensenTheorem")
    lines.append("open ExactFlickerTheorem.RiemannHypothesis.Research.HigherDegJensenHyperbolicityBridge")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("-- ============================================================================")
    lines.append("-- SECTION 1: `k = 0` UNIFORM 4TH-DERIVATIVE SIMPSON ERROR ON `[0, 2.2]`")
    lines.append("-- ============================================================================")
    lines.append("")
    lines.append("private theorem chi4_k0_simpsonAB_err_440 :")
    lines.append("    |(∫ u in (0 : ℝ)..(22 / 10 : ℝ), ((u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u)) -")
    lines.append("      compositeSimpsonAB (fun u => (u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u) 0 (22 / 10) 440| ≤")
    lines.append(f"      ({err0_N} : ℝ) / (P36 : ℝ) := by")
    lines.append("  have hfun : (fun u : ℝ => (u / ((1 : ℕ) / (1 : ℕ))) ^ (2 * 0) * chi4Phi u) = chi4Phi := by")
    lines.append("    ext u; simp")
    lines.append("  rw [hfun]")
    lines.append("  have hdb := chi4_deriv4_exp_envelope")
    lines.append("  have he2_lo : (738 / 100 : ℝ) ≤ Real.exp (2 * (1 : ℝ)) := by")
    lines.append("    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 7")
    lines.append("    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,")
    lines.append("      pow_zero, pow_one, div_one, zero_add] at hs")
    lines.append("    norm_num at hs")
    lines.append("    have hsq : Real.exp (2 * (1 : ℝ)) = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf")
    lines.append("    rw [hsq]; exact (by norm_num : (738 / 100 : ℝ) ≤ (2718 / 1000) ^ 2).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 2)")
    lines.append("  have he_half_hi : Real.exp (1 / 2 : ℝ) ≤ 1649 / 1000 := by")
    lines.append("    have hbd := Real.exp_bound (x := (1 / 2 : ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 7) (by norm_num)")
    lines.append("    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,")
    lines.append("      pow_zero, pow_one, div_one, zero_add] at hbd")
    lines.append("    have h1 := (abs_le.mp hbd).2")
    lines.append("    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1; norm_num at h1; linarith")
    lines.append("  have he2_hi : Real.exp (2 * (1 : ℝ)) ≤ 74 / 10 := by")
    lines.append("    have h4 : Real.exp (2 * (1 : ℝ)) = (Real.exp (1 / 2 : ℝ)) ^ 4 := by rw [← Real.exp_natCast_mul]; congr 1; norm_num")
    lines.append("    rw [h4]; exact (pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi 4).trans (by norm_num)")
    lines.append("  have hexp6_hi : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) ≤ 405 := by")
    lines.append("    have harg : (Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) ≤ 6 := by nlinarith [Real.pi_lt_d4]")
    lines.append("    have h1 : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) ≤ (Real.exp (1 / 2 : ℝ)) ^ 12 := by")
    lines.append("      rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.mpr (by linarith)")
    lines.append("    exact h1.trans ((pow_le_pow_left₀ (Real.exp_pos _).le he_half_hi 12).trans (by norm_num))")
    lines.append("  have hmain_bd : ∀ a : ℝ, a ≤ 19 / 2 → ∀ u : ℝ, 0 ≤ u →")
    lines.append("      Real.exp (a * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ 405 := fun a ha u hu => by")
    lines.append("    have hlam : 0 < 2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a := by nlinarith [Real.pi_gt_d4]")
    lines.append("    have he_le1 : Real.exp (-((2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u)) ≤ 1 := by")
    lines.append("      exact Real.exp_le_one_iff.mpr (by nlinarith)")
    lines.append("    have h2 : Real.exp (a * u - (Real.pi / 4) * Real.exp (2 * u)) ≤")
    lines.append("        Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) * 1 := by")
    lines.append("      have hexp : Real.exp (2 * (1 : ℝ)) * (1 + 2 * (u - 1)) ≤ Real.exp (2 * u) := by")
    lines.append("        have h0 := Real.add_one_le_exp (2 * (u - 1))")
    lines.append("        have hm := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (2 * 1)).le")
    lines.append("        rw [← Real.exp_add, show 2 * (1 : ℝ) + 2 * (u - 1) = 2 * u by ring] at hm; linarith")
    lines.append("      have htan : (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) * (1 + 2 * (u - 1)) ≤ (Real.pi / 4) * Real.exp (2 * u) := by")
    lines.append("        have hm := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ Real.pi / 4); linarith")
    lines.append("      have hex : a * u - (Real.pi / 4) * Real.exp (2 * u) ≤")
    lines.append("          (Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) - (2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u := by linarith")
    lines.append("      have hle := Real.exp_le_exp.mpr hex")
    lines.append("      have hsplit : Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ)) -")
    lines.append("          (2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u) =")
    lines.append("          Real.exp ((Real.pi / 4) * (2 * (1 : ℝ) - 1) * Real.exp (2 * (1 : ℝ))) *")
    lines.append("          Real.exp (-((2 * (Real.pi / 4) * Real.exp (2 * (1 : ℝ)) - a) * u)) := by")
    lines.append("        rw [sub_eq_add_neg, Real.exp_add]")
    lines.append("      rw [hsplit] at hle")
    lines.append("      exact hle.trans (mul_le_mul_of_nonneg_left he_le1 (Real.exp_pos _).le)")
    lines.append("    linarith")
    lines.append("  have htail_bd : ∀ u : ℝ, 0 ≤ u → Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ 1 / 40 := fun u hu => by")
    lines.append("    have h1 : (375 / 100 : ℝ) ≤ 5 * (Real.pi / 4) * Real.exp (2 * u) := by")
    lines.append("      nlinarith [Real.pi_gt_d4, Real.one_le_exp (show 0 ≤ 2 * u by linarith)]")
    lines.append("    have h2 : Real.exp (-(5 * (Real.pi / 4) * Real.exp (2 * u))) ≤ Real.exp (-(375 / 100 : ℝ)) := Real.exp_le_exp.mpr (by linarith)")
    lines.append("    have h3 : (40 : ℝ) ≤ Real.exp (375 / 100 : ℝ) := by")
    lines.append("      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 375 / 100) 11")
    lines.append("      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,")
    lines.append("        pow_zero, pow_one, div_one, zero_add] at hs")
    lines.append("      norm_num at hs; linarith")
    lines.append("    rw [Real.exp_neg (375 / 100 : ℝ)] at h2; exact h2.trans ((inv_anti₀ (by norm_num) h3).trans (by norm_num))")
    lines.append("  have hcap : ∀ u ∈ Set.Icc (0 : ℝ) (22 / 10), |chi4WSeries chi4WP4 u| ≤ 650000 := fun u hu => by")
    lines.append("    have h4 := hdb.2.2.2.2.2.2.2.2 u hu.1")
    lines.append("    have hp4 : Real.pi / 4 ≤ 79 / 100 := by linarith [Real.pi_lt_d4]")
    lines.append("    have hp4_nn : 0 ≤ Real.pi / 4 := by positivity")
    lines.append("    have hp2 : (Real.pi / 4) ^ 2 ≤ (79 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hp4_nn hp4 2")
    lines.append("    have hp3 : (Real.pi / 4) ^ 3 ≤ (79 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hp4_nn hp4 3")
    lines.append("    have hp44 : (Real.pi / 4) ^ 4 ≤ (79 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hp4_nn hp4 4")
    lines.append("    have e0 := hmain_bd (3 / 2) (by norm_num) u hu.1")
    lines.append("    have e1 := hmain_bd (7 / 2) (by norm_num) u hu.1")
    lines.append("    have e2 := hmain_bd (11 / 2) (by norm_num) u hu.1")
    lines.append("    have e3 := hmain_bd (15 / 2) (by norm_num) u hu.1")
    lines.append("    have e4 := hmain_bd (19 / 2) (by norm_num) u hu.1")
    lines.append("    have et := htail_bd u hu.1")
    lines.append("    have m1 : (Real.pi / 4) * Real.exp ((7 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ (79 / 100) * 405 :=")
    lines.append("      mul_le_mul hp4 e1 (Real.exp_pos _).le (by norm_num)")
    lines.append("    have m2 : (Real.pi / 4) ^ 2 * Real.exp ((11 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ (79 / 100) ^ 2 * 405 :=")
    lines.append("      mul_le_mul hp2 e2 (Real.exp_pos _).le (by norm_num)")
    lines.append("    have m3 : (Real.pi / 4) ^ 3 * Real.exp ((15 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ (79 / 100) ^ 3 * 405 :=")
    lines.append("      mul_le_mul hp3 e3 (Real.exp_pos _).le (by norm_num)")
    lines.append("    have m4 : (Real.pi / 4) ^ 4 * Real.exp ((19 / 2 : ℝ) * u - (Real.pi / 4) * Real.exp (2 * u)) ≤ (79 / 100) ^ 4 * 405 :=")
    lines.append("      mul_le_mul hp44 e4 (Real.exp_pos _).le (by norm_num)")
    lines.append("    linarith")
    lines.append("  have herr := composite_simpsonAB_error_bound (M4 := 650000) (by norm_num) (by norm_num : 1 ≤ 440)")
    lines.append("    (fun u _ => hdb.1 u) (fun u _ => hdb.2.1 u) (fun u _ => hdb.2.2.1 u) (fun u _ => hdb.2.2.2.1 u) hcap")
    lines.append("  refine herr.trans ?_; unfold P36; norm_num")
    lines.append("")
    lines.append("-- ============================================================================")
    lines.append("-- SECTION 2: PACKED `P36` BINARY-TREE SIMPSON LEAVES (`k = 0..8, B = 2.2, N = 440`)")
    lines.append("-- ============================================================================")
    lines.append("")
    lines.append(f"private def c4_bN : ℕ := {bN}")
    lines.append(f"private def c4_hN : ℕ := {hN}")
    lines.append("private def c4_g := chi4BandPacked36 0 9 0 c4_hN 1 1")
    lines.append("")
    for lf in leaves:
        idx = lf["leaf_idx"]
        val_str = "[" + ", ".join(str(x) for x in lf["val"]) + "]"
        lines.append(
            f"private theorem c4_L{idx:02d} : simpRangeVecSum 440 c4_g {lf['fuel']} {lf['start']} {lf['len']} = {val_str} := rfl"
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
    lines.append(f"private def c4_sumVec : List ℕ := {sum_str}")
    lines.append("private theorem c4_sum_eq : simpRangeVecSum 440 c4_g 10 0 881 = c4_sumVec :=")
    lines.append(f"  {build_tree_term('c4', tree)}.trans rfl")
    lines.append("")
    lines.append(f"private def c4_xBLoN : ℕ := {xBLoN}")
    lines.append(f"private def c4_e15BHiN : ℕ := {e15BHiN}")
    lines.append(f"private def c4_eNegxBHiN : ℕ := {eNegxBHiN}")
    lines.append("private theorem c4_bVals_eq : (loMul36 PI4_LO36 (expPos36_any (2 * c4_bN) (2 * c4_bN)).1,")
    lines.append("    (expPos36_any ((3 * c4_bN) / 2) ((3 * c4_bN + 1) / 2)).2) = (c4_xBLoN, c4_e15BHiN) := rfl")
    lines.append("private theorem c4_eNeg_eq : (expNeg36_bracket c4_xBLoN (c4_xBLoN + 1)).2 = c4_eNegxBHiN := rfl")
    lines.append("")
    lines.append(f"private def c4_u0s : List ℕ := {u0s_1to8}")
    lines.append(f"private def c4_uts : List ℕ := {uts_1to8}")
    e2s_str = "[" + ", ".join(f"({a}, {b})" for a, b in e2s_1to8) + "]"
    e2ts_str = "[" + ", ".join(f"({a}, {b})" for a, b in e2ts_1to8) + "]"
    lines.append(f"private def c4_e2s : List (ℕ × ℕ) := {e2s_str}")
    lines.append(f"private def c4_e2ts : List (ℕ × ℕ) := {e2ts_str}")
    lines.append("private theorem c4_e2s_eq : expPosList36 c4_u0s = c4_e2s := rfl")
    lines.append("private theorem c4_e2ts_eq : expPosList36 c4_uts = c4_e2ts := rfl")
    lines.append("")
    moms9_str = "[" + ", ".join(f"({a}, {b})" for a, b in moms9) + "]"
    lines.append(f"private def c4_moms9 : List (ℕ × ℕ) := {moms9_str}")
    lines.append("")
    lines.append("-- Pre-verified moment bracket sound check for `k = 1..8`")
    lines.append("private def c4_checkK (k : ℕ) : Bool :=")
    lines.append("  let r := k - 1")
    lines.append("  let u0N := c4_u0s.getD r 0 * (P36 / 100)")
    lines.append("  let utN := c4_uts.getD r 0 * (P36 / 100)")
    lines.append("  let e2 := c4_e2s.getD r (0, 0)")
    lines.append("  let e2t := c4_e2ts.getD r (0, 0)")
    lines.append("  let errS := chi4ErrSimpHi36 (chi4M4Hi36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2) c4_bN c4_hN")
    lines.append("  let errR := chi4ErrRightHi36 k c4_bN 1 1 c4_xBLoN c4_e15BHiN c4_eNegxBHiN")
    lines.append("  let sLo := (c4_sumVec.getD k 0 * c4_hN) / (3 * P36)")
    lines.append("  let sHi := (c4_sumVec.getD (9 + k) 0 * c4_hN + (3 * P36 - 1)) / (3 * P36)")
    lines.append("  let rateOk := Nat.blt ((3 * P36) / 2 + ceilDiv (2 * k * P36 * P36) c4_bN) (2 * c4_xBLoN)")
    lines.append("  let m4Ok := chi4M4Check36 k 1 1 u0N utN e2.1 e2.2 e2t.1 e2t.2")
    lines.append("  let b := c4_moms9.getD k (0, 0)")
    lines.append("  m4Ok && rateOk && Nat.blt errS sLo && (b.1 == sLo - errS) && (b.2 == sHi + errS + errR)")
    lines.append("")
    lines.append("private theorem expPosList36_getD_local :")
    lines.append("    ∀ (xs : List ℕ) (r : ℕ), r < xs.length →")
    lines.append("      (expPosList36 xs).getD r (0, 0) =")
    lines.append("        expPos36_any (2 * (xs.getD r 0 * (P36 / 100))) (2 * (xs.getD r 0 * (P36 / 100)))")
    lines.append("  | [], _, hr => absurd hr (Nat.not_lt_zero _)")
    lines.append("  | _ :: _, 0, _ => rfl")
    lines.append("  | _ :: xs, r + 1, hr => expPosList36_getD_local xs r (Nat.lt_of_succ_lt_succ hr)")
    lines.append("")
    for k in range(1, 9):
        lines.append(f"private theorem c4_chk_{k} : c4_checkK {k} = true := rfl")
    lines.append("")
    lines.append("private theorem chi4_moms9_sound : ∀ k : ℕ, k ≤ 8 →")
    lines.append("    (((c4_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧")
    lines.append("    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ (((c4_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := by")
    lines.append("  have hB : (22 / 10 : ℝ) = (c4_bN : ℝ) / (P36 : ℝ) := by unfold c4_bN P36; norm_num")
    lines.append("  have hA : (0 : ℝ) = ((0 : ℕ) : ℝ) / (P36 : ℝ) := by simp")
    lines.append("  have hh : ((22 / 10 : ℝ) - 0) / (2 * (440 : ℝ)) = (c4_hN : ℝ) / (P36 : ℝ) := by unfold c4_hN P36; norm_num")
    lines.append("  have hu_le : 0 + 2 * 440 * c4_hN ≤ 3 * P36 := by unfold c4_hN P36; norm_num")
    lines.append("  have hfuel : 2 * 440 + 1 ≤ 2 ^ 10 := by norm_num")
    lines.append("  have hABn : 0 < c4_bN := by unfold c4_bN; norm_num")
    lines.append("  have hb3 : c4_bN ≤ 3 * P36 := by unfold c4_bN P36; norm_num")
    lines.append("  obtain ⟨hxB, he15⟩ := Prod.mk.inj c4_bVals_eq")
    lines.append("  have h1c : ∀ k : ℕ, (fun u : ℝ => (u / (((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) ^ (2 * k) * chi4Phi u) =")
    lines.append("      fun u => u ^ (2 * k) * chi4Phi u := fun k => by ext u; simp")
    lines.append("  have hstep_k : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → c4_checkK k = true →")
    lines.append("      (((c4_moms9.getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤ (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧")
    lines.append("      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤ (((c4_moms9.getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk1 hk8 hck => by")
    lines.append("    unfold c4_checkK at hck; dsimp only at hck")
    lines.append("    obtain ⟨hck, hb2_b⟩ := bool_and_split hck")
    lines.append("    obtain ⟨hck, hb1_b⟩ := bool_and_split hck")
    lines.append("    obtain ⟨hck, hsLo_b⟩ := bool_and_split hck")
    lines.append("    obtain ⟨hm4_b, hrate_b⟩ := bool_and_split hck")
    lines.append("    have hsimp := chi4_band_packed_simpson_bracket36 (kStart := 0) (m := 9) (N := 440) (fuel := 10)")
    lines.append("      (aN := 0) (hN := c4_hN) (cNum := 1) (cDen := 1) (r := k) (A := 0) (B := 22 / 10)")
    lines.append("      (by norm_num) hfuel (by norm_num) (by norm_num) (by norm_num) (by linarith) hA hh hu_le")
    lines.append("    dsimp only at hsimp; rw [Nat.zero_add] at hsimp")
    lines.append("    rw [show 2 * 440 + 1 = 881 from rfl, show chi4BandPacked36 0 9 0 c4_hN 1 1 = c4_g from rfl, c4_sum_eq] at hsimp")
    lines.append("    have hr_lt : k - 1 < 8 := Nat.sub_lt_left_of_lt_add hk1 (by linarith)")
    lines.append("    have he2_r : expPos36_any (2 * (c4_u0s.getD (k - 1) 0 * (P36 / 100))) (2 * (c4_u0s.getD (k - 1) 0 * (P36 / 100))) =")
    lines.append("        ((c4_e2s.getD (k - 1) (0, 0)).1, (c4_e2s.getD (k - 1) (0, 0)).2) := by")
    lines.append("      rw [Prod.mk.eta, ← c4_e2s_eq]; exact (expPosList36_getD_local c4_u0s (k - 1) hr_lt).symm")
    lines.append("    have he2t_r : expPos36_any (2 * (c4_uts.getD (k - 1) 0 * (P36 / 100))) (2 * (c4_uts.getD (k - 1) 0 * (P36 / 100))) =")
    lines.append("        ((c4_e2ts.getD (k - 1) (0, 0)).1, (c4_e2ts.getD (k - 1) (0, 0)).2) := by")
    lines.append("      rw [Prod.mk.eta, ← c4_e2ts_eq]; exact (expPosList36_getD_local c4_uts (k - 1) hr_lt).symm")
    lines.append("    have hM4 := chi4_scaled_M4_simpson_err_sound (k := k) (N := 440) (aN := 0) (bN := c4_bN) (hN := c4_hN)")
    lines.append("      (cNum := 1) (cDen := 1) (A := 0) (B := 22 / 10) (by norm_num) hm4_b he2_r he2t_r hA hB hABn.le hh")
    lines.append("    dsimp only at hM4; rw [Nat.sub_zero] at hM4")
    lines.append("    have htails := chi4_scaled_window_tails_nat36 (k := k) (aN := 0) (bN := c4_bN) (cNum := 1) (cDen := 1)")
    lines.append("      (A := 0) (B := 22 / 10) (by norm_num) (by norm_num) hABn hb3 (by linarith) hA hB (by rw [hxB]; exact Nat.le_of_ble_eq_true hrate_b)")
    lines.append("    dsimp only at htails; rw [hxB, he15, c4_eNeg_eq] at htails")
    lines.append("    have hs_abs := abs_le.mp hM4")
    lines.append("    have hlt := Nat.le_of_ble_eq_true hsLo_b")
    lines.append("    have hb1 := eq_of_beq hb1_b; have hb2 := eq_of_beq hb2_b")
    lines.append("    have hleft0 : chi4ErrLeftHi36 k 0 1 1 = 0 := rfl")
    lines.append("    rw [hleft0, Nat.cast_zero, zero_div] at htails")
    lines.append("    rw [← h1c k, htails.1, hb1, hb2]")
    lines.append("    constructor")
    lines.append("    · rw [Nat.cast_sub (Nat.le_of_succ_le hlt), sub_div]; linarith [hsimp.1, hs_abs.1, htails.2.1, htails.2.2.2.1]")
    lines.append("    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div]")
    lines.append("      linarith [hsimp.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]")
    lines.append("  intro k hk")
    lines.append("  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by")
    lines.append("    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k'")
    lines.append("    · exact Or.inl rfl")
    lines.append("    · exact Or.inr (Or.inl rfl)")
    lines.append("    · exact Or.inr (Or.inr (Or.inl rfl))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))")
    lines.append("    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))")
    lines.append("    · exfalso; linarith")
    lines.append("  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl")
    lines.append("  · -- `k = 0`")
    lines.append("    have hsimp := chi4_band_packed_simpson_bracket36 (kStart := 0) (m := 9) (N := 440) (fuel := 10)")
    lines.append("      (aN := 0) (hN := c4_hN) (cNum := 1) (cDen := 1) (r := 0) (A := 0) (B := 22 / 10)")
    lines.append("      (by norm_num) hfuel (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hh hu_le")
    lines.append("    dsimp only at hsimp; rw [Nat.zero_add] at hsimp")
    lines.append("    rw [show 2 * 440 + 1 = 881 from rfl, show chi4BandPacked36 0 9 0 c4_hN 1 1 = c4_g from rfl, c4_sum_eq] at hsimp")
    lines.append("    have hrate0 : (3 * P36) / 2 + ceilDiv (2 * 0 * P36 * P36) c4_bN < 2 * c4_xBLoN := by")
    lines.append("      unfold P36 c4_bN c4_xBLoN ceilDiv; norm_num")
    lines.append("    have htails := chi4_scaled_window_tails_nat36 (k := 0) (aN := 0) (bN := c4_bN) (cNum := 1) (cDen := 1)")
    lines.append("      (A := 0) (B := 22 / 10) (by norm_num) (by norm_num) hABn hb3 (by norm_num) hA hB (by rw [hxB]; exact hrate0)")
    lines.append("    dsimp only at htails; rw [hxB, he15, c4_eNeg_eq] at htails")
    lines.append("    have hleft0 : chi4ErrLeftHi36 0 0 1 1 = 0 := rfl")
    lines.append("    rw [hleft0, Nat.cast_zero, zero_div] at htails")
    lines.append("    have hs_abs := abs_le.mp chi4_k0_simpsonAB_err_440")
    lines.append(f"    have hb1_eq : (c4_moms9.getD 0 (0, 0)).1 = (c4_sumVec.getD 0 0 * c4_hN) / (3 * P36) - {err0_N} := rfl")
    lines.append(f"    have hb2_eq : (c4_moms9.getD 0 (0, 0)).2 = (c4_sumVec.getD (9 + 0) 0 * c4_hN + (3 * P36 - 1)) / (3 * P36) + {err0_N} +")
    lines.append("        chi4ErrRightHi36 0 c4_bN 1 1 c4_xBLoN c4_e15BHiN c4_eNegxBHiN := rfl")
    lines.append(f"    have hlt0 : {err0_N} ≤ (c4_sumVec.getD 0 0 * c4_hN) / (3 * P36) := by")
    lines.append("      have : (c4_sumVec.getD 0 0 * c4_hN) / (3 * P36) = " + str(sLo0) + " := rfl")
    lines.append("      rw [this]; norm_num")
    lines.append("    rw [← h1c 0, htails.1, hb1_eq, hb2_eq]")
    lines.append("    constructor")
    lines.append("    · rw [Nat.cast_sub hlt0, sub_div]; linarith [hsimp.1, hs_abs.1, htails.2.1, htails.2.2.2.1]")
    lines.append(f"    · rw [Nat.cast_add, Nat.cast_add, add_div, add_div,")
    lines.append(f"        show (({err0_N} : ℕ) : ℝ) = {err0_N} by norm_num]")
    lines.append("      linarith [hsimp.2, hs_abs.2, htails.2.2.1, htails.2.2.2.2]")
    for k in range(1, 9):
        lines.append(f"  · exact hstep_k {k} (by norm_num) (by norm_num) c4_chk_{k}")
    lines.append("")
    lines.append("-- ============================================================================")
    lines.append("-- SECTION 3 (`GRH12b`): UNCONDITIONAL ROW-0 DEGREES `d = 4, 5, 6, 7, 8` FOR `L(s, χ_{-4})`")
    lines.append("-- ============================================================================")
    lines.append("")
    lines.append("private theorem c4_moms_take_sound (d : ℕ) (hd : d ≤ 8) :")
    lines.append("    ∀ k : ℕ, k ≤ d →")
    lines.append("      ((((c4_moms9.take (d + 1)).getD k (0, 0)).1 : ℕ) : ℝ) / (P36 : ℝ) ≤")
    lines.append("        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ∧")
    lines.append("      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u) ≤")
    lines.append("        ((((c4_moms9.take (d + 1)).getD k (0, 0)).2 : ℕ) : ℝ) / (P36 : ℝ) := fun k hk => by")
    lines.append("  have htake : (c4_moms9.take (d + 1)).getD k (0, 0) = c4_moms9.getD k (0, 0) := by")
    lines.append("    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, Nat.lt_succ_of_le hk, ↓reduceIte]")
    lines.append("  rw [htake]; exact chi4_moms9_sound k (hk.trans hd)")
    lines.append("")
    names = {4: "Quartic", 5: "Quintic", 6: "Sextic", 7: "Septic", 8: "Octic"}
    for d in range(4, 9):
        rns_str = "[" + ", ".join(f"({p}, {q})" for p, q in rNodes_map[d]) + "]"
        lines.append(f"/-- **`GRH12b.{d-3}` (Unconditional Row-0 Degree-{d} {names[d]} Jensen Hyperbolicity for `L(s, χ_{{-4}})`):** -/")
        lines.append(f"theorem chi4_deg{d}_jensen_hyperbolic_row0 :")
        lines.append(f"    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) {d} 0) :=")
        lines.append(f"  jensenPoly_row0_hyperbolic_of_signAlt36")
        lines.append(f"    (M := fun k => ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * k) * chi4Phi u)")
        lines.append(f"    (moms := c4_moms9.take {d + 1}) (rNodes := {rns_str})")
        lines.append(f"    (fun _ _ => rfl) (c4_moms_take_sound {d} (by norm_num)) rfl")
        lines.append("")
    lines.append("/-- **`GRH12b` CAPSTONE (Unconditional Row-0 Degrees `1 ≤ d ≤ 8` Jensen Hyperbolicity for `L(s, χ_{-4})`):**")
    lines.append("    Combines linear (`d = 1`), Csordas–Norfolk–Varga/GRH7b (`d = 2`), GRH7d/GRH10 (`d = 3`),")
    lines.append("    and certified `P36` sign-alternation (`d = 4, 5, 6, 7, 8`). -/")
    lines.append("theorem chi4_all_deg_le_8_jensen_hyperbolic_row0 :")
    lines.append("    ∀ d : ℕ, 1 ≤ d → d ≤ 8 →")
    lines.append("      IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) d 0) := by")
    lines.append("  intro d hd1 hd8")
    lines.append("  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d'")
    lines.append("  · exfalso; linarith")
    lines.append("  · exact HigherDegJensenHyperbolicityBridge.jensenPoly_deg1_hyperbolic (dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic 1).1.ne'")
    lines.append("  · exact (dirichlet_chi4_all_n_turan_and_deg2_jensen_hyperbolic 0).2.2")
    lines.append("  · exact chi4_deg3_jensen_hyperbolic_row0")
    lines.append("  · exact chi4_deg4_jensen_hyperbolic_row0")
    lines.append("  · exact chi4_deg5_jensen_hyperbolic_row0")
    lines.append("  · exact chi4_deg6_jensen_hyperbolic_row0")
    lines.append("  · exact chi4_deg7_jensen_hyperbolic_row0")
    lines.append("  · exact chi4_deg8_jensen_hyperbolic_row0")
    lines.append("  · exfalso; linarith")
    lines.append("")
    lines.append("end")
    lines.append("")
    for d in range(4, 9):
        lines.append(f"#print axioms chi4_deg{d}_jensen_hyperbolic_row0")
    lines.append("#print axioms chi4_all_deg_le_8_jensen_hyperbolic_row0")
    lines.append("")
    lines.append("end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4Row0Deg4To8JensenTheorem")
    lines.append("")

    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"Wrote {out_path} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
