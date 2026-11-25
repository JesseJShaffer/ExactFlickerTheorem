module

public import RiemannHypothesis.Research.Chi4QuarticTailEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletChi4TuranJensenTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4SharpBLAndMGFBoost
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4FourthMomentAndV3Bounds
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi4QuarticTailEngine

@[expose] public section

-- ============================================================================
-- ALL 17 VERIFIED ANALYTIC REGIMES COVERING EVERY `n ≥ 120` TO `∞` (`χ_{-4}`)
-- ============================================================================

private theorem chi4_deg4_tail_DA1_DA4 {n : ℕ} (hn : 120 ≤ n)
    (hsy : (18 / 5 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
  have hcurv := chi4_curv_169 hn
  by_cases h10 : (10 : ℝ) ≤ sy
  · -- Regime DA1: `n ≥ 120`, `sy ≥ 10`
    refine chi4_deg4_tail_regime (nLo := 120) (c := 169) (sy_lo := 10) (inv_sq2n := 27 / 2500) (t0 := 129 / 2000)
      (B_hi := 2007 / 10000) (psiN := 160667 / 10000) (spsi := 10021 / 2500) (s1 := -12 / 5) (s3 := 43 / 20)
      (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcurv h10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    set y := (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)
    have hy_pos : 0 < y := (chi4_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
    refine ⟨2 * (n : ℝ) / y ^ 2, by positivity,
      chi4_h_inf_triv (by linarith) (by norm_num) hcurv (by linarith) (by nlinarith), ?_⟩
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hy_pos).ne']
    have : (120 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  · by_cases h65 : (13 / 2 : ℝ) ≤ sy
    · -- Regime DA2: `n ≥ 120`, `sy ∈ [13/2, 10]`
      have he := exp_le_of_div8' (y := 2 * (1 - 849 / 1000) * 10) (bHi := 18233 / 12500) (hi := 20493 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_tail_regime (nLo := 120) (c := 169) (sy_lo := 13 / 2) (inv_sq2n := 27 / 2500) (t0 := 129 / 2000)
        (B_hi := 301 / 1000) (psiN := 65883 / 10000) (spsi := 6417 / 2500) (s1 := -12 / 5) (s3 := 21 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h65 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 120) (θ := 849 / 1000) (sy_lo := 13 / 2) (sy_hi := 10) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv h65 (by linarith)
          (exp_cond_of_box' (10 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h65 (by linarith) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · by_cases h45 : (9 / 2 : ℝ) ≤ sy
      · -- Regime DA3: `n ≥ 120`, `sy ∈ [9/2, 13/2]`
        have he := exp_le_of_div8' (y := 2 * (1 - 829 / 1000) * (9 / 2)) (bHi := 121213 / 100000) (hi := 4661 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi4_deg4_tail_regime (nLo := 120) (c := 169) (sy_lo := 9 / 2) (inv_sq2n := 27 / 2500) (t0 := 129 / 2000)
          (B_hi := 4213 / 10000) (psiN := 52127 / 10000) (spsi := 1427 / 625) (s1 := -9 / 4) (s3 := 41 / 20)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv h45 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (chi4_H_spec_theta (nLo := 120) (θ := 829 / 1000) (sy_lo := 9 / 2) (sy_hi := 13 / 2) (by norm_num) hn (by norm_num)
            (by norm_num) (by norm_num) hcurv h45 (by linarith)
            (exp_cond_of_anti' (13 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h45 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      · -- Regime DA4: `n ≥ 120`, `sy ∈ [18/5, 9/2]`
        have he := exp_le_of_div8' (y := 2 * (1 - 4 / 5) * (18 / 5)) (bHi := 59861 / 50000) (hi := 4221 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi4_deg4_tail_regime (nLo := 120) (c := 169) (sy_lo := 18 / 5) (inv_sq2n := 27 / 2500) (t0 := 129 / 2000)
          (B_hi := 2569 / 5000) (psiN := 37197 / 10000) (spsi := 19287 / 10000) (s1 := -43 / 20) (s3 := 2)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv hsy (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (chi4_H_spec_theta (nLo := 120) (θ := 4 / 5) (sy_lo := 18 / 5) (sy_hi := 9 / 2) (by norm_num) hn (by norm_num)
            (by norm_num) (by norm_num) hcurv hsy (by linarith)
            (exp_cond_of_anti' (9 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem chi4_deg4_tail_DB0_DB1 {n : ℕ} (hn : 650 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
  by_cases h36 : (18 / 5 : ℝ) ≤ sy
  · exact chi4_deg4_tail_DA1_DA4 (by linarith) h36
  · have hcurv := chi4_curv_496 hn
    have hsy_lo : (1417 / 500 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 650) (c := 496) (sy0 := 1417 / 500) (eHi := 36183 / 125)
      (by norm_num) hn (by norm_num) (by norm_num) hcurv
      (exp_le_of_div8' (bHi := 40619 / 20000) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h325 : (13 / 4 : ℝ) ≤ sy
    · -- Regime DB0: `n ≥ 650`, `sy ∈ [13/4, 18/5]`
      have he := exp_le_of_div8' (y := 2 * (1 - 81 / 100) * (13 / 4)) (bHi := 116693 / 100000) (hi := 3439 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_tail_regime (nLo := 650) (c := 496) (sy_lo := 13 / 4) (inv_sq2n := 47 / 10000) (t0 := 139 / 5000)
        (B_hi := 5419 / 10000) (psiN := 1349 / 400) (spsi := 3673 / 2000) (s1 := -41 / 20) (s3 := 39 / 20)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h325 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 650) (θ := 81 / 100) (sy_lo := 13 / 4) (sy_hi := 18 / 5) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv h325 (by linarith)
          (exp_cond_of_anti' (18 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h325 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · -- Regime DB1: `n ≥ 650`, `sy ∈ [1417/500, 13/4]`
      have he := exp_le_of_div8' (y := 2 * (1 - 831 / 1000) * (1417 / 500)) (bHi := 1409 / 1250) (hi := 2607 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_tail_regime (nLo := 650) (c := 496) (sy_lo := 1417 / 500) (inv_sq2n := 47 / 10000) (t0 := 139 / 5000)
        (B_hi := 1219 / 2000) (psiN := 35093 / 10000) (spsi := 9367 / 5000) (s1 := -39 / 20) (s3 := 19 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 650) (θ := 831 / 1000) (sy_lo := 1417 / 500) (sy_hi := 13 / 4) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
          (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem chi4_deg4_box_310_to_650 {n : ℕ} (hn_lo : 310 ≤ n) (hn_hi : n ≤ 650)
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ 18 / 5) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h325 : (13 / 4 : ℝ) ≤ sy
  · -- Regime DC0a: `310 ≤ n ≤ 650`, `sy ∈ [13/4, 18/5]`
    have hcurv_p := chi4_curv_305 (show 309 ≤ n - 1 by linarith)
    have hcurv_n := chi4_curv_305 (show 309 ≤ n by linarith)
    have hsyp_lo : (2521 / 1000 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
      simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 309) (c := 305) (sy0 := 2521 / 1000) (eHi := 77393 / 500)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 187809 / 100000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    have he := exp_le_of_div8' (y := 2 * (1 - 811 / 1000) * (13 / 4)) (bHi := 116599 / 100000) (hi := 3417 / 1000)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact chi4_deg4_box_regime (nLo := 310) (nHi := 650) (c := 305) (sy_lo := 13 / 4) (sy_hi := 18 / 5)
      (sy_prev_lo := 2521 / 1000) (inv_sq2n := 67 / 10000) (inv_sq2n_p := 17 / 2500) (sqN_hi := 18035 / 500)
      (t_lo := 277 / 10000) (t_hi := 201 / 5000) (B_hi := 5477 / 10000) (B_prev := 6799 / 10000)
      (η := 4997 / 5000) (R_max := 5211 / 5000) (psiN := 33953 / 10000) (K3_left := 289 / 1000) (K3_right := 1523 / 1000)
      (s1 := -11 / 5) (s3 := 19 / 10)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcurv_p h325 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (chi4_H_spec_theta (nLo := 310) (θ := 811 / 1000) (sy_lo := 13 / 4) (sy_hi := 18 / 5) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv_n h325 hsy_hi
        (exp_cond_of_anti' (18 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h325 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · by_cases h500 : 500 ≤ n
    · -- Regime DC1a: `500 ≤ n ≤ 650`, `sy ∈ [681/250, 13/4]`
      have hcurv_p := chi4_curv_416 (show 499 ≤ n - 1 by linarith)
      have hcurv_n := chi4_curv_416 (show 499 ≤ n by linarith)
      have hsy_lo : (681 / 250 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 500) (c := 416) (sy0 := 681 / 250) (eHi := 232301 / 1000)
        (by norm_num) h500 (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 98793 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have hsyp_lo : (1361 / 500 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
          (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
        simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 499) (c := 416) (sy0 := 1361 / 500) (eHi := 231371 / 1000)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 197487 / 100000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 419 / 500) * (681 / 250)) (bHi := 6979 / 6250) (hi := 1209 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 500) (nHi := 650) (c := 416) (sy_lo := 681 / 250) (sy_hi := 13 / 4)
        (sy_prev_lo := 1361 / 500) (inv_sq2n := 53 / 10000) (inv_sq2n_p := 53 / 10000) (sqN_hi := 18035 / 500)
        (t_lo := 277 / 10000) (t_hi := 317 / 10000) (B_hi := 6323 / 10000) (B_prev := 6327 / 10000)
        (η := 2499 / 2500) (R_max := 10269 / 10000) (psiN := 36559 / 10000) (K3_left := 109 / 500) (K3_right := 971 / 1000)
        (s1 := -21 / 10) (s3 := 37 / 20)
        (by norm_num) h500 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 500) (θ := 419 / 500) (sy_lo := 681 / 250) (sy_hi := 13 / 4) (by norm_num) h500 (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith)
          (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime DC1b: `310 ≤ n ≤ 500`, `sy ∈ [2523/1000, 13/4]`
      have hcurv_p := chi4_curv_305 (show 309 ≤ n - 1 by linarith)
      have hcurv_n := chi4_curv_305 (show 309 ≤ n by linarith)
      have hsy_lo : (2523 / 1000 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 310) (c := 305) (sy0 := 2523 / 1000) (eHi := 155401 / 1000)
        (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 93951 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have hsyp_lo : (2521 / 1000 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
          (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
        simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 309) (c := 305) (sy0 := 2521 / 1000) (eHi := 77393 / 500)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 187809 / 100000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 427 / 500) * (2523 / 1000)) (bHi := 109647 / 100000) (hi := 209 / 100)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 310) (nHi := 500) (c := 305) (sy_lo := 2523 / 1000) (sy_hi := 13 / 4)
        (sy_prev_lo := 2521 / 1000) (inv_sq2n := 67 / 10000) (inv_sq2n_p := 17 / 2500) (sqN_hi := 31639 / 1000)
        (t_lo := 79 / 2500) (t_hi := 201 / 5000) (B_hi := 3397 / 5000) (B_prev := 6799 / 10000)
        (η := 4997 / 5000) (R_max := 5201 / 5000) (psiN := 40087 / 10000) (K3_left := 38 / 125) (K3_right := 159 / 125)
        (s1 := -41 / 20) (s3 := 9 / 5)
        (by norm_num) hn_lo (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 310) (θ := 427 / 500) (sy_lo := 2523 / 1000) (sy_hi := 13 / 4) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith)
          (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem chi4_deg4_box_150_to_310 {n : ℕ} (hn_lo : 150 ≤ n) (hn_hi : n ≤ 310)
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ 13 / 4) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h200 : 200 ≤ n
  · have hcurv_p := chi4_curv_231 (show 199 ≤ n - 1 by linarith)
    have hcurv_n := chi4_curv_231 (show 199 ≤ n by linarith)
    have hsyp_lo : (1169 / 500 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
      simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 199) (c := 231) (sy0 := 1169 / 500) (eHi := 107343 / 1000)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 17941 / 10000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h265 : (53 / 20 : ℝ) ≤ sy
    · -- Regime DC2a: `200 ≤ n ≤ 310`, `sy ∈ [53/20, 13/4]`
      have he := exp_le_of_div8' (y := 2 * (1 - 211 / 250) * (53 / 20)) (bHi := 13861 / 12500) (hi := 2287 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 200) (nHi := 310) (c := 231) (sy_lo := 53 / 20) (sy_hi := 13 / 4)
        (sy_prev_lo := 1169 / 500) (inv_sq2n := 21 / 2500) (inv_sq2n_p := 21 / 2500) (sqN_hi := 1246 / 50)
        (t_lo := 401 / 10000) (t_hi := 1 / 20) (B_hi := 6583 / 10000) (B_prev := 7307 / 10000)
        (η := 999 / 1000) (R_max := 10573 / 10000) (psiN := 18951 / 5000) (K3_left := 333 / 1000) (K3_right := 357 / 250)
        (s1 := -21 / 10) (s3 := 7 / 4)
        (by norm_num) h200 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p h265 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 200) (θ := 211 / 250) (sy_lo := 53 / 20) (sy_hi := 13 / 4) (by norm_num) h200 (by norm_num)
          (by norm_num) (by norm_num) hcurv_n h265 hsy_hi
          (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) h265 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime DC2b: `200 ≤ n ≤ 310`, `sy ∈ [117/50, 53/20]`
      have hsy_lo : (117 / 50 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 200) (c := 231) (sy0 := 117 / 50) (eHi := 4311 / 40)
        (by norm_num) h200 (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 359 / 200) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 873 / 1000) * (117 / 50)) (bHi := 107713 / 100000) (hi := 453 / 250)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 200) (nHi := 310) (c := 231) (sy_lo := 117 / 50) (sy_hi := 53 / 20)
        (sy_prev_lo := 1169 / 500) (inv_sq2n := 21 / 2500) (inv_sq2n_p := 21 / 2500) (sqN_hi := 1246 / 50)
        (t_lo := 401 / 10000) (t_hi := 1 / 20) (B_hi := 7301 / 10000) (B_prev := 7307 / 10000)
        (η := 999 / 1000) (R_max := 10547 / 10000) (psiN := 9233 / 2500) (K3_left := 347 / 1000) (K3_right := 341 / 250)
        (s1 := -41 / 20) (s3 := 17 / 10)
        (by norm_num) h200 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 200) (θ := 873 / 1000) (sy_lo := 117 / 50) (sy_hi := 53 / 20) (by norm_num) h200 (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith)
          (exp_cond_of_anti' (53 / 20 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · have hn200 : n ≤ 200 := by linarith
    have hcurv_p := chi4_curv_193 (show 149 ≤ n - 1 by linarith)
    have hcurv_n := chi4_curv_193 (show 149 ≤ n by linarith)
    have hsyp_lo : (2219 / 1000 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
        (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
      simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 149) (c := 193) (sy0 := 2219 / 1000) (eHi := 10576 / 125)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 174151 / 100000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h265 : (53 / 20 : ℝ) ≤ sy
    · -- Regime DC3a: `150 ≤ n ≤ 200`, `sy ∈ [53/20, 13/4]`
      have he := exp_le_of_div8' (y := 2 * (1 - 169 / 200) * (53 / 20)) (bHi := 22163 / 20000) (hi := 1137 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 150) (nHi := 200) (c := 193) (sy_lo := 53 / 20) (sy_hi := 13 / 4)
        (sy_prev_lo := 2219 / 1000) (inv_sq2n := 97 / 10000) (inv_sq2n_p := 97 / 10000) (sqN_hi := 801 / 40)
        (t_lo := 499 / 10000) (t_hi := 577 / 10000) (B_hi := 6637 / 10000) (B_prev := 769 / 1000)
        (η := 9987 / 10000) (R_max := 2679 / 2500) (psiN := 38151 / 10000) (K3_left := 343 / 1000) (K3_right := 717 / 500)
        (s1 := -43 / 20) (s3 := 17 / 10)
        (by norm_num) hn_lo hn200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p h265 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 150) (θ := 169 / 200) (sy_lo := 53 / 20) (sy_hi := 13 / 4) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n h265 hsy_hi
          (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) h265 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime DC3b: `150 ≤ n ≤ 200`, `sy ∈ [1111/500, 53/20]`
      have hsy_lo : (1111 / 500 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 150) (c := 193) (sy0 := 1111 / 500) (eHi := 42559 / 500)
        (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 87141 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 887 / 1000) * (1111 / 500)) (bHi := 106479 / 100000) (hi := 1653 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 150) (nHi := 200) (c := 193) (sy_lo := 1111 / 500) (sy_hi := 53 / 20)
        (sy_prev_lo := 2219 / 1000) (inv_sq2n := 97 / 10000) (inv_sq2n_p := 97 / 10000) (sqN_hi := 801 / 40)
        (t_lo := 499 / 10000) (t_hi := 577 / 10000) (B_hi := 96 / 125) (B_prev := 769 / 1000)
        (η := 9987 / 10000) (R_max := 2671 / 2500) (psiN := 8011 / 2000) (K3_left := 371 / 1000) (K3_right := 137 / 100)
        (s1 := -41 / 20) (s3 := 33 / 20)
        (by norm_num) hn_lo hn200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 150) (θ := 887 / 1000) (sy_lo := 1111 / 500) (sy_hi := 53 / 20) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith)
          (exp_cond_of_anti' (53 / 20 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem chi4_deg4_box_120_to_150 {n : ℕ} (hn_lo : 120 ≤ n) (hn_hi : n ≤ 150)
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u)) ≤ 13 / 4) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  have hcurv_p := chi4_curv_168 (show 119 ≤ n - 1 by linarith)
  have hcurv_n := chi4_curv_168 (show 119 ≤ n by linarith)
  have hsyp_lo : (2127 / 1000 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
    simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 119) (c := 168) (sy0 := 2127 / 1000) (eHi := 17597 / 250)
      (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
      (exp_le_of_div8' (bHi := 170191 / 100000) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
  by_cases h265 : (53 / 20 : ℝ) ≤ sy
  · -- Regime DC4a: `120 ≤ n ≤ 150`, `sy ∈ [53/20, 13/4]`
    have he := exp_le_of_div8' (y := 2 * (1 - 169 / 200) * (53 / 20)) (bHi := 22163 / 20000) (hi := 1137 / 500)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact chi4_deg4_box_regime (nLo := 120) (nHi := 150) (c := 168) (sy_lo := 53 / 20) (sy_hi := 13 / 4)
      (sy_prev_lo := 2127 / 1000) (inv_sq2n := 27 / 2500) (inv_sq2n_p := 109 / 10000) (sqN_hi := 347 / 20)
      (t_lo := 36 / 625) (t_hi := 129 / 2000) (B_hi := 418 / 625) (B_prev := 4011 / 5000)
      (η := 9983 / 10000) (R_max := 10859 / 10000) (psiN := 38183 / 10000) (K3_left := 361 / 1000) (K3_right := 1491 / 1000)
      (s1 := -43 / 20) (s3 := 17 / 10)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcurv_p h265 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (chi4_H_spec_theta (nLo := 120) (θ := 169 / 200) (sy_lo := 53 / 20) (sy_hi := 13 / 4) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv_n h265 hsy_hi
        (exp_cond_of_anti' (13 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) h265 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · by_cases h228 : (57 / 25 : ℝ) ≤ sy
    · -- Regime DC4b: `120 ≤ n ≤ 150`, `sy ∈ [57/25, 53/20]`
      have he := exp_le_of_div8' (y := 2 * (1 - 22 / 25) * (57 / 25)) (bHi := 2677 / 2500) (hi := 1729 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 120) (nHi := 150) (c := 168) (sy_lo := 57 / 25) (sy_hi := 53 / 20)
        (sy_prev_lo := 2127 / 1000) (inv_sq2n := 27 / 2500) (inv_sq2n_p := 109 / 10000) (sqN_hi := 347 / 20)
        (t_lo := 36 / 625) (t_hi := 129 / 2000) (B_hi := 3789 / 5000) (B_prev := 4011 / 5000)
        (η := 9983 / 10000) (R_max := 541 / 500) (psiN := 19259 / 5000) (K3_left := 381 / 1000) (K3_right := 1423 / 1000)
        (s1 := -41 / 20) (s3 := 33 / 20)
        (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p h228 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 120) (θ := 22 / 25) (sy_lo := 57 / 25) (sy_hi := 53 / 20) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n h228 (by linarith)
          (exp_cond_of_anti' (53 / 20 : ℝ) (by norm_num) (by norm_num) (by norm_num) h228 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime DC4c: `120 ≤ n ≤ 150`, `sy ∈ [2131/1000, 57/25]`
      have hsy_lo : (2131 / 1000 : ℝ) ≤ sy := chi4_sy_ge_of_mgf_boost (n0 := 120) (c := 168) (sy0 := 2131 / 1000) (eHi := 14191 / 200)
        (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 85181 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 899 / 1000) * (2131 / 1000)) (bHi := 105529 / 100000) (hi := 1539 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi4_deg4_box_regime (nLo := 120) (nHi := 150) (c := 168) (sy_lo := 2131 / 1000) (sy_hi := 57 / 25)
        (sy_prev_lo := 2127 / 1000) (inv_sq2n := 27 / 2500) (inv_sq2n_p := 109 / 10000) (sqN_hi := 347 / 20)
        (t_lo := 36 / 625) (t_hi := 129 / 2000) (B_hi := 1001 / 1250) (B_prev := 4011 / 5000)
        (η := 9983 / 10000) (R_max := 2699 / 2500) (psiN := 36123 / 10000) (K3_left := 77 / 200) (K3_right := 691 / 500)
        (s1 := -2) (s3 := 8 / 5)
        (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi4_H_spec_theta (nLo := 120) (θ := 899 / 1000) (sy_lo := 2131 / 1000) (sy_hi := 57 / 25) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith)
          (exp_cond_of_anti' (57 / 25 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

/-- **`GRH18b` UNCONDITIONAL ALL-`n ≥ 120` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY THEOREM (`L(s, χ_{-4})`):**
    For EVERY `n ≥ 120`, `J^{4,n}_{χ_{-4}}(X)` has 4 distinct real roots. -/
theorem chi4_all_n_ge_120_deg4_jensen_hyperbolic (n : ℕ) (hn : 120 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 4 chi4Z .odd1) 4 n) := by
  by_cases h650 : 650 ≤ n
  · exact chi4_deg4_tail_DB0_DB1 h650
  · have hn650 : n ≤ 650 := by linarith
    set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi4Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u))
    by_cases h36 : (18 / 5 : ℝ) ≤ sy
    · exact chi4_deg4_tail_DA1_DA4 hn h36
    · by_cases h310 : 310 ≤ n
      · exact chi4_deg4_box_310_to_650 h310 hn650 (by linarith)
      · have hn310 : n ≤ 310 := by linarith
        by_cases h325 : (13 / 4 : ℝ) ≤ sy
        · -- Regime DC0b: `120 ≤ n ≤ 310`, `sy ∈ [13/4, 18/5]`
          have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
          have hcurv_p := chi4_curv_168 (show 119 ≤ n - 1 by linarith)
          have hcurv_n := chi4_curv_168 (show 119 ≤ n by linarith)
          have hsyp_lo : (2127 / 1000 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi4Phi u) /
              (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n - 1)) * chi4Phi u)) := by
            simpa [hnm1] using chi4_sy_ge_of_mgf_boost (n := n - 1) (n0 := 119) (c := 168) (sy0 := 2127 / 1000) (eHi := 17597 / 250)
              (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
              (exp_le_of_div8' (bHi := 170191 / 100000) (by norm_num) (by norm_num)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
          have he := exp_le_of_div8' (y := 2 * (1 - 203 / 250) * (13 / 4)) (bHi := 14563 / 12500) (hi := 679 / 200)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact chi4_deg4_box_regime (nLo := 120) (nHi := 310) (c := 168) (sy_lo := 13 / 4) (sy_hi := 18 / 5)
            (sy_prev_lo := 2127 / 1000) (inv_sq2n := 27 / 2500) (inv_sq2n_p := 109 / 10000) (sqN_hi := 1246 / 50)
            (t_lo := 401 / 10000) (t_hi := 129 / 2000) (B_hi := 2809 / 5000) (B_prev := 4011 / 5000)
            (η := 9983 / 10000) (R_max := 2739 / 2500) (psiN := 34241 / 10000) (K3_left := 113 / 250) (K3_right := 2383 / 1000)
            (s1 := -11 / 5) (s3 := 7 / 4)
            (by norm_num) hn hn310 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p h325 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (chi4_H_spec_theta (nLo := 120) (θ := 203 / 250) (sy_lo := 13 / 4) (sy_hi := 18 / 5) (by norm_num) hn (by norm_num)
              (by norm_num) (by norm_num) hcurv_n h325 (by linarith)
              (exp_cond_of_anti' (18 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h325 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        · by_cases h150 : 150 ≤ n
          · exact chi4_deg4_box_150_to_310 h150 hn310 (by linarith)
          · exact chi4_deg4_box_120_to_150 hn (by linarith) (by linarith)

end

#print axioms chi4_all_n_ge_120_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi4AllNGe120QuarticTailTheorem
