module

public import RiemannHypothesis.Research.XiQuarticTailEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaKernelAndXiMomentsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiCramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticTwoSidedV3Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.XiSharpBLAndFourthMoment
open ExactFlickerTheorem.RiemannHypothesis.Research.XiQuarticTailEngine

@[expose] public section

-- ============================================================================
-- ALL 25 VERIFIED ANALYTIC REGIMES COVERING EVERY `n ≥ 140` TO `∞` (`ξ(s)`)
-- ============================================================================

private theorem xi_deg4_tail_XA1_XA4 {n : ℕ} (hn : 140 ≤ n)
    (hsy : (7 / 2 : ℝ) ≤ Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hcurv := xi_curv_331 hn
  by_cases h10 : (10 : ℝ) ≤ sy
  · -- Regime XA1: `n ≥ 140`, `sy ≥ 10`
    refine xi_deg4_tail_regime (nLo := 140) (c := 331) (sy_lo := 10) (inv_sq2n := 3 / 2500) (t0 := 597 / 10000)
      (B_hi := 1959 / 10000) (psiN := 40143 / 2500) (spsi := 5009 / 1250) (s1 := -12 / 5) (s3 := 43 / 20)
      (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcurv h10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    set y := xiPolyaMoments (n + 1) / xiPolyaMoments n
    have hy_pos : 0 < y := (xi_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
    refine ⟨2 * (n : ℝ) / y ^ 2, by positivity, xi_h_inf_triv (by linarith) (by norm_num) hcurv (by linarith) (by nlinarith), ?_⟩
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hy_pos).ne']
    have : (140 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  · by_cases h65 : (13 / 2 : ℝ) ≤ sy
    · -- Regime XA2: `n ≥ 140`, `sy ∈ [13/2, 10]`
      have he := exp_le_of_div8' (y := 2 * (1 - 849 / 1000) * (10)) (bHi := 18233 / 12500) (hi := 20493 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_tail_regime (nLo := 140) (c := 331) (sy_lo := 13 / 2) (inv_sq2n := 3 / 2500) (t0 := 597 / 10000)
        (B_hi := 1469 / 5000) (psiN := 16461 / 2500) (spsi := 25661 / 10000) (s1 := -12 / 5) (s3 := 21 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h65 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 140) (θ := 849 / 1000) (sy_lo := 13 / 2) (sy_hi := 10) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) hcurv h65 (by linarith) (exp_cond_of_box' (10 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h65 (by linarith) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · by_cases h45 : (9 / 2 : ℝ) ≤ sy
      · -- Regime XA3: `n ≥ 140`, `sy ∈ [9/2, 13/2]`
        have he := exp_le_of_div8' (y := 2 * (1 - 829 / 1000) * (9 / 2)) (bHi := 121213 / 100000) (hi := 4661 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_tail_regime (nLo := 140) (c := 331) (sy_lo := 9 / 2) (inv_sq2n := 3 / 2500) (t0 := 597 / 10000)
          (B_hi := 4113 / 10000) (psiN := 3256 / 625) (spsi := 913 / 400) (s1 := -9 / 4) (s3 := 21 / 10)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv h45 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 140) (θ := 829 / 1000) (sy_lo := 9 / 2) (sy_hi := 13 / 2) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) hcurv h45 (by linarith) (exp_cond_of_anti' (13 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h45 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      · -- Regime XA4: `n ≥ 140`, `sy ∈ [7/2, 9/2]`
        have he := exp_le_of_div8' (y := 2 * (1 - 401 / 500) * (7 / 2)) (bHi := 118917 / 100000) (hi := 4)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_tail_regime (nLo := 140) (c := 331) (sy_lo := 7 / 2) (inv_sq2n := 3 / 2500) (t0 := 597 / 10000)
          (B_hi := 5141 / 10000) (psiN := 9401 / 2500) (spsi := 1212 / 625) (s1 := -43 / 20) (s3 := 2)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv hsy (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 140) (θ := 401 / 500) (sy_lo := 7 / 2) (sy_hi := 9 / 2) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) hcurv hsy (by linarith) (exp_cond_of_anti' (9 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem xi_deg4_tail_XB0_XB1 {n : ℕ} (hn : 2400 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  by_cases h35 : (7 / 2 : ℝ) ≤ sy
  · exact xi_deg4_tail_XA1_XA4 (by linarith) h35
  · have hcurv := xi_curv_1881 hn
    have hsy_lo : (701 / 250 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 2400) (c := 1881) (sy0 := 701 / 250) (eHi := 136301 / 500)
      (by norm_num) hn (by norm_num) (by norm_num) hcurv
      (exp_le_of_div8' (bHi := 201577 / 100000) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XB0: `n ≥ 2400`, `sy ∈ [14/5, 7/2]`
      have he := exp_le_of_div8' (y := 2 * (1 - 104 / 125) * (14 / 5)) (bHi := 703 / 625) (hi := 2563 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_tail_regime (nLo := 2400) (c := 1881) (sy_lo := 14 / 5) (inv_sq2n := 3 / 10000) (t0 := 29 / 2000)
        (B_hi := 6081 / 10000) (psiN := 937 / 250) (spsi := 242 / 125) (s1 := -19 / 10) (s3 := 19 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h28 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 2400) (θ := 104 / 125) (sy_lo := 14 / 5) (sy_hi := 7 / 2) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) hcurv h28 (by linarith) (exp_cond_of_anti' (7 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h28 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · -- Regime XB1: `n ≥ 2400`, `sy ∈ [701/250, 14/5]`
      have he := exp_le_of_div8' (y := 2 * (1 - 104 / 125) * (701 / 250)) (bHi := 112499 / 100000) (hi := 1283 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_tail_regime (nLo := 2400) (c := 1881) (sy_lo := 701 / 250) (inv_sq2n := 3 / 10000) (t0 := 29 / 2000)
        (B_hi := 3037 / 5000) (psiN := 15311 / 5000) (spsi := 7 / 4) (s1 := -39 / 20) (s3 := 19 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 2400) (θ := 104 / 125) (sy_lo := 701 / 250) (sy_hi := 14 / 5) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem xi_deg4_box_500_to_2400 {n : ℕ} (hn_lo : 500 ≤ n) (hn_hi : n ≤ 2400)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h1200 : 1200 ≤ n
  · have hcurv_p := xi_curv_1197 (show 1199 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_1197 (show 1199 ≤ n by linarith)
    have hsyp_lo : (314 / 125 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
      simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 1199) (c := 1197) (sy0 := 314 / 125) (eHi := 152019 / 1000)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 93693 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XC0a: `1200 ≤ n ≤ 2400`, `sy ∈ [14/5, 7/2]`
      have he := exp_le_of_div8' (y := 2 * (1 - 104 / 125) * (14 / 5)) (bHi := 703 / 625) (hi := 2563 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_box_regime (nLo := 1200) (nHi := 2400) (c := 1197) (sy_lo := 14 / 5) (sy_hi := 7 / 2)
        (sy_prev_lo := 314 / 125) (inv_sq2n := 1 / 2000) (inv_sq2n_p := 1 / 2000) (sqN_hi := 6929 / 100)
        (t_lo := 9 / 625) (t_hi := 41 / 2000) (B_hi := 6081 / 10000) (B_prev := 6677 / 10000)
        (η := 4999 / 5000) (w := 1) (R_max := 10099 / 10000) (psiN := 2343 / 625) (K3_left := 301 / 1000) (K3_right := 343 / 500)
        (s1 := -21 / 10) (s3 := 39 / 20)
        (by norm_num) h1200 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p h28 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 1200) (θ := 104 / 125) (sy_lo := 14 / 5) (sy_hi := 7 / 2) (by norm_num) h1200 (by norm_num)
          (by norm_num) (by norm_num) hcurv_n h28 hsy_hi (exp_cond_of_anti' (7 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h28 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime XC1a: `1200 ≤ n ≤ 2400`, `sy ∈ [314/125, 14/5]`
      have hsy_lo : (314 / 125 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 1200) (c := 1197) (sy0 := 314 / 125) (eHi := 152019 / 1000)
        (by norm_num) h1200 (by norm_num) (by norm_num) hcurv_n
        (exp_le_of_div8' (bHi := 93693 / 50000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 427 / 500) * (314 / 125)) (bHi := 109603 / 100000) (hi := 2083 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_box_regime (nLo := 1200) (nHi := 2400) (c := 1197) (sy_lo := 314 / 125) (sy_hi := 14 / 5)
        (sy_prev_lo := 314 / 125) (inv_sq2n := 1 / 2000) (inv_sq2n_p := 1 / 2000) (sqN_hi := 6929 / 100)
        (t_lo := 9 / 625) (t_hi := 41 / 2000) (B_hi := 833 / 1250) (B_prev := 6677 / 10000)
        (η := 4999 / 5000) (w := 1) (R_max := 2523 / 2500) (psiN := 2183 / 625) (K3_left := 287 / 1000) (K3_right := 319 / 500)
        (s1 := -41 / 20) (s3 := 19 / 10)
        (by norm_num) h1200 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 1200) (θ := 427 / 500) (sy_lo := 314 / 125) (sy_hi := 14 / 5) (by norm_num) h1200 (by norm_num)
          (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · have hn1200 : n ≤ 1200 := by linarith
    by_cases h28 : (14 / 5 : ℝ) ≤ sy
    · -- Regime XC0b: `500 ≤ n ≤ 1200`, `sy ∈ [14/5, 7/2]`
      have hcurv_p := xi_curv_693 (show 499 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_693 (show 499 ≤ n by linarith)
      have hsyp_lo : (269 / 125 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
        simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 499) (c := 693) (sy0 := 269 / 125) (eHi := 18499 / 250)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 85629 / 50000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8' (y := 2 * (1 - 833 / 1000) * (14 / 5)) (bHi := 112401 / 100000) (hi := 637 / 250)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact xi_deg4_box_regime (nLo := 500) (nHi := 1200) (c := 693) (sy_lo := 14 / 5) (sy_hi := 7 / 2)
        (sy_prev_lo := 269 / 125) (inv_sq2n := 7 / 10000) (inv_sq2n_p := 7 / 10000) (sqN_hi := 49)
        (t_lo := 51 / 2500) (t_hi := 317 / 10000) (B_hi := 3049 / 5000) (B_prev := 3811 / 5000)
        (η := 2499 / 2500) (w := 1) (R_max := 10221 / 10000) (psiN := 1509 / 400) (K3_left := 479 / 1000) (K3_right := 1083 / 1000)
        (s1 := -21 / 10) (s3 := 19 / 10)
        (by norm_num) hn_lo hn1200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hcurv_p h28 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (xi_H_spec_theta (nLo := 500) (θ := 833 / 1000) (sy_lo := 14 / 5) (sy_hi := 7 / 2) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv_n h28 hsy_hi (exp_cond_of_anti' (7 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h28 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · by_cases h800 : 800 ≤ n
      · -- Regime XC1b: `800 ≤ n ≤ 1200`, `sy ∈ [469/200, 14/5]`
        have hcurv_p := xi_curv_926 (show 799 ≤ n - 1 by linarith)
        have hcurv_n := xi_curv_926 (show 799 ≤ n by linarith)
        have hsyp_lo : (293 / 125 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
          simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 799) (c := 926) (sy0 := 293 / 125) (eHi := 54319 / 500)
            (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
            (exp_le_of_div8' (bHi := 179679 / 100000) (by norm_num) (by norm_num)
              (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have hsy_lo : (469 / 200 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 800) (c := 926) (sy0 := 469 / 200) (eHi := 13607 / 125)
          (by norm_num) h800 (by norm_num) (by norm_num) hcurv_n
          (exp_le_of_div8' (bHi := 44931 / 25000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have he := exp_le_of_div8' (y := 2 * (1 - 871 / 1000) * (469 / 200)) (bHi := 6741 / 6250) (hi := 229 / 125)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 800) (nHi := 1200) (c := 926) (sy_lo := 469 / 200) (sy_hi := 14 / 5)
          (sy_prev_lo := 293 / 125) (inv_sq2n := 1 / 2000) (inv_sq2n_p := 3 / 5000) (sqN_hi := 49)
          (t_lo := 51 / 2500) (t_hi := 1 / 40) (B_hi := 7057 / 10000) (B_prev := 1417 / 2000)
          (η := 9997 / 10000) (w := 1) (R_max := 10119 / 10000) (psiN := 38553 / 10000) (K3_left := 311 / 1000) (K3_right := 73 / 125)
          (s1 := -2) (s3 := 37 / 20)
          (by norm_num) h800 hn1200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 800) (θ := 871 / 1000) (sy_lo := 469 / 200) (sy_hi := 14 / 5) (by norm_num) h800 (by norm_num)
            (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · -- Regime XC1c: `500 ≤ n ≤ 800`, `sy ∈ [2153/1000, 14/5]`
        have hcurv_p := xi_curv_693 (show 499 ≤ n - 1 by linarith)
        have hcurv_n := xi_curv_693 (show 499 ≤ n by linarith)
        have hsyp_lo : (269 / 125 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
          simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 499) (c := 693) (sy0 := 269 / 125) (eHi := 18499 / 250)
            (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
            (exp_le_of_div8' (bHi := 85629 / 50000) (by norm_num) (by norm_num)
              (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have hsy_lo : (2153 / 1000 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 500) (c := 693) (sy0 := 2153 / 1000) (eHi := 14829 / 200)
          (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
          (exp_le_of_div8' (bHi := 171301 / 100000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have he := exp_le_of_div8' (y := 2 * (1 - 447 / 500) * (2153 / 1000)) (bHi := 6617 / 6250) (hi := 1579 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 500) (nHi := 800) (c := 693) (sy_lo := 2153 / 1000) (sy_hi := 14 / 5)
          (sy_prev_lo := 269 / 125) (inv_sq2n := 7 / 10000) (inv_sq2n_p := 7 / 10000) (sqN_hi := 40013 / 1000)
          (t_lo := 249 / 10000) (t_hi := 317 / 10000) (B_hi := 7581 / 10000) (B_prev := 3811 / 5000)
          (η := 2499 / 2500) (w := 1) (R_max := 509 / 500) (psiN := 439 / 100) (K3_left := 419 / 1000) (K3_right := 721 / 1000)
          (s1 := -2) (s3 := 9 / 5)
          (by norm_num) hn_lo (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 500) (θ := 447 / 500) (sy_lo := 2153 / 1000) (sy_hi := 14 / 5) (by norm_num) hn_lo (by norm_num)
            (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem xi_deg4_box_200_to_500 {n : ℕ} (hn_lo : 200 ≤ n) (hn_hi : n ≤ 500)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h28 : (14 / 5 : ℝ) ≤ sy
  · -- Regime XC0c: `200 ≤ n ≤ 500`, `sy ∈ [14/5, 7/2]`
    have hcurv_p := xi_curv_404 (show 199 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_404 (show 199 ≤ n by linarith)
    have hsyp_lo : (1789 / 1000 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
      simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 199) (c := 404) (sy0 := 1789 / 1000) (eHi := 35803 / 1000)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 156401 / 100000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    have he := exp_le_of_div8' (y := 2 * (1 - 833 / 1000) * (14 / 5)) (bHi := 112401 / 100000) (hi := 637 / 250)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact xi_deg4_box_regime (nLo := 200) (nHi := 500) (c := 404) (sy_lo := 14 / 5) (sy_hi := 7 / 2)
      (sy_prev_lo := 1789 / 1000) (inv_sq2n := 1 / 1000) (inv_sq2n_p := 11 / 10000) (sqN_hi := 31639 / 1000)
      (t_lo := 79 / 2500) (t_hi := 1 / 20) (B_hi := 1531 / 2500) (B_prev := 357 / 400)
      (η := 2497 / 2500) (w := 1) (R_max := 1051 / 1000) (psiN := 18891 / 5000) (K3_left := 367 / 500) (K3_right := 807 / 500)
      (s1 := -21 / 10) (s3 := 9 / 5)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcurv_p h28 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (xi_H_spec_theta (nLo := 200) (θ := 833 / 1000) (sy_lo := 14 / 5) (sy_hi := 7 / 2) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv_n h28 hsy_hi (exp_cond_of_anti' (7 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h28 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · by_cases h300 : 300 ≤ n
    · have hcurv_p := xi_curv_511 (show 299 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_511 (show 299 ≤ n by linarith)
      have hsyp_lo : (487 / 250 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
        simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 299) (c := 511) (sy0 := 487 / 250) (eHi := 49207 / 1000)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 162743 / 100000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC2a: `300 ≤ n ≤ 500`, `sy ∈ [11/5, 14/5]`
        have he := exp_le_of_div8' (y := 2 * (1 - 111 / 125) * (11 / 5)) (bHi := 53177 / 50000) (hi := 1637 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 300) (nHi := 500) (c := 511) (sy_lo := 11 / 5) (sy_hi := 14 / 5)
          (sy_prev_lo := 487 / 250) (inv_sq2n := 9 / 10000) (inv_sq2n_p := 9 / 10000) (sqN_hi := 31639 / 1000)
          (t_lo := 79 / 2500) (t_hi := 51 / 1250) (B_hi := 7463 / 10000) (B_prev := 4149 / 5000)
          (η := 9993 / 10000) (w := 1) (R_max := 2057 / 2000) (psiN := 42487 / 10000) (K3_left := 523 / 1000) (K3_right := 451 / 500)
          (s1 := -2) (s3 := 7 / 4)
          (by norm_num) h300 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p h22 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 300) (θ := 111 / 125) (sy_lo := 11 / 5) (sy_hi := 14 / 5) (by norm_num) h300 (by norm_num)
            (by norm_num) (by norm_num) hcurv_n h22 (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h22 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · -- Regime XC2b: `300 ≤ n ≤ 500`, `sy ∈ [1949/1000, 11/5]`
        have hsy_lo : (1949 / 1000 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 300) (c := 511) (sy0 := 1949 / 1000) (eHi := 24653 / 500)
          (by norm_num) h300 (by norm_num) (by norm_num) hcurv_n
          (exp_le_of_div8' (bHi := 5087 / 3125) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have he := exp_le_of_div8' (y := 2 * (1 - 927 / 1000) * (1949 / 1000)) (bHi := 103621 / 100000) (hi := 133 / 100)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 300) (nHi := 500) (c := 511) (sy_lo := 1949 / 1000) (sy_hi := 11 / 5)
          (sy_prev_lo := 487 / 250) (inv_sq2n := 9 / 10000) (inv_sq2n_p := 9 / 10000) (sqN_hi := 31639 / 1000)
          (t_lo := 79 / 2500) (t_hi := 51 / 1250) (B_hi := 8237 / 10000) (B_prev := 4149 / 5000)
          (η := 9993 / 10000) (w := 1) (R_max := 10267 / 10000) (psiN := 40473 / 10000) (K3_left := 493 / 1000) (K3_right := 169 / 200)
          (s1 := -39 / 20) (s3 := 17 / 10)
          (by norm_num) h300 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 300) (θ := 927 / 1000) (sy_lo := 1949 / 1000) (sy_hi := 11 / 5) (by norm_num) h300 (by norm_num)
            (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (11 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · have hn300 : n ≤ 300 := by linarith
      have hcurv_p := xi_curv_404 (show 199 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_404 (show 199 ≤ n by linarith)
      have hsyp_lo : (1789 / 1000 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
        simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 199) (c := 404) (sy0 := 1789 / 1000) (eHi := 35803 / 1000)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 156401 / 100000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC3a: `200 ≤ n ≤ 300`, `sy ∈ [11/5, 14/5]`
        have he := exp_le_of_div8' (y := 2 * (1 - 111 / 125) * (11 / 5)) (bHi := 53177 / 50000) (hi := 1637 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 200) (nHi := 300) (c := 404) (sy_lo := 11 / 5) (sy_hi := 14 / 5)
          (sy_prev_lo := 1789 / 1000) (inv_sq2n := 1 / 1000) (inv_sq2n_p := 11 / 10000) (sqN_hi := 6129 / 250)
          (t_lo := 407 / 10000) (t_hi := 1 / 20) (B_hi := 1493 / 2000) (B_prev := 357 / 400)
          (η := 2497 / 2500) (w := 1) (R_max := 1039 / 1000) (psiN := 42523 / 10000) (K3_left := 593 / 1000) (K3_right := 957 / 1000)
          (s1 := -2) (s3 := 17 / 10)
          (by norm_num) hn_lo hn300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p h22 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 200) (θ := 111 / 125) (sy_lo := 11 / 5) (sy_hi := 14 / 5) (by norm_num) hn_lo (by norm_num)
            (by norm_num) (by norm_num) hcurv_n h22 (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h22 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · by_cases h20 : (2 : ℝ) ≤ sy
        · -- Regime XC3b: `200 ≤ n ≤ 300`, `sy ∈ [2, 11/5]`
          have he := exp_le_of_div8' (y := 2 * (1 - 459 / 500) * (2)) (bHi := 52093 / 50000) (hi := 1389 / 1000)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact xi_deg4_box_regime (nLo := 200) (nHi := 300) (c := 404) (sy_lo := 2) (sy_hi := 11 / 5)
            (sy_prev_lo := 1789 / 1000) (inv_sq2n := 1 / 1000) (inv_sq2n_p := 11 / 10000) (sqN_hi := 6129 / 250)
            (t_lo := 407 / 10000) (t_hi := 1 / 20) (B_hi := 4037 / 5000) (B_prev := 357 / 400)
            (η := 2497 / 2500) (w := 1) (R_max := 648 / 625) (psiN := 7693 / 2000) (K3_left := 109 / 200) (K3_right := 903 / 1000)
            (s1 := -39 / 20) (s3 := 33 / 20)
            (by norm_num) hn_lo hn300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p h20 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (xi_H_spec_theta (nLo := 200) (θ := 459 / 500) (sy_lo := 2) (sy_hi := 11 / 5) (by norm_num) hn_lo (by norm_num)
              (by norm_num) (by norm_num) hcurv_n h20 (by linarith) (exp_cond_of_anti' (11 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h20 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        · -- Regime XC3c: `200 ≤ n ≤ 300`, `sy ∈ [1791/1000, 2]`
          have hsy_lo : (1791 / 1000 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 200) (c := 404) (sy0 := 1791 / 1000) (eHi := 17973 / 500)
            (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
            (exp_le_of_div8' (bHi := 156479 / 100000) (by norm_num) (by norm_num)
              (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
          have he := exp_le_of_div8' (y := 2 * (1 - 479 / 500) * (1791 / 1000)) (bHi := 101899 / 100000) (hi := 1163 / 1000)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact xi_deg4_box_regime (nLo := 200) (nHi := 300) (c := 404) (sy_lo := 1791 / 1000) (sy_hi := 2)
            (sy_prev_lo := 1789 / 1000) (inv_sq2n := 1 / 1000) (inv_sq2n_p := 11 / 10000) (sqN_hi := 6129 / 250)
            (t_lo := 407 / 10000) (t_hi := 1 / 20) (B_hi := 8823 / 10000) (B_prev := 357 / 400)
            (η := 2497 / 2500) (w := 1) (R_max := 10361 / 10000) (psiN := 1061 / 250) (K3_left := 561 / 1000) (K3_right := 443 / 500)
            (s1 := -37 / 20) (s3 := 8 / 5)
            (by norm_num) hn_lo hn300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (xi_H_spec_theta (nLo := 200) (θ := 479 / 500) (sy_lo := 1791 / 1000) (sy_hi := 2) (by norm_num) hn_lo (by norm_num)
              (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (2 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem xi_deg4_box_140_to_200 {n : ℕ} (hn_lo : 140 ≤ n) (hn_hi : n ≤ 200)
    (hsy_hi : Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n) ≤ 7 / 2) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  set sy := Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
  have hnm1 : (n - 1) + 1 = n := Nat.sub_add_cancel (by linarith)
  by_cases h28 : (14 / 5 : ℝ) ≤ sy
  · -- Regime XC0d: `140 ≤ n ≤ 200`, `sy ∈ [14/5, 7/2]`
    have hcurv_p := xi_curv_330 (show 139 ≤ n - 1 by linarith)
    have hcurv_n := xi_curv_330 (show 139 ≤ n by linarith)
    have hsyp_lo : (413 / 250 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
      simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 139) (c := 330) (sy0 := 413 / 250) (eHi := 27223 / 1000)
        (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
        (exp_le_of_div8' (bHi := 30227 / 20000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    have he := exp_le_of_div8' (y := 2 * (1 - 833 / 1000) * (14 / 5)) (bHi := 112401 / 100000) (hi := 637 / 250)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact xi_deg4_box_regime (nLo := 140) (nHi := 200) (c := 330) (sy_lo := 14 / 5) (sy_hi := 7 / 2)
      (sy_prev_lo := 413 / 250) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 801 / 40)
      (t_lo := 499 / 10000) (t_hi := 597 / 10000) (B_hi := 607 / 1000) (B_prev := 9557 / 10000)
      (η := 4991 / 5000) (w := 1) (R_max := 2111 / 2000) (psiN := 18911 / 5000) (K3_left := 131 / 200) (K3_right := 139 / 125)
      (s1 := -43 / 20) (s3 := 9 / 5)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hcurv_p h28 hsy_hi hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (xi_H_spec_theta (nLo := 140) (θ := 833 / 1000) (sy_lo := 14 / 5) (sy_hi := 7 / 2) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv_n h28 hsy_hi (exp_cond_of_anti' (7 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) h28 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · by_cases h160 : 160 ≤ n
    · have hcurv_p := xi_curv_356 (show 159 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_356 (show 159 ≤ n by linarith)
      have hsyp_lo : (1703 / 1000 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
        simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 159) (c := 356) (sy0 := 1703 / 1000) (eHi := 6029 / 200)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 76537 / 50000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC4a: `160 ≤ n ≤ 200`, `sy ∈ [11/5, 14/5]`
        have he := exp_le_of_div8' (y := 2 * (1 - 889 / 1000) * (11 / 5)) (bHi := 13287 / 12500) (hi := 163 / 100)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 160) (nHi := 200) (c := 356) (sy_lo := 11 / 5) (sy_hi := 14 / 5)
          (sy_prev_lo := 1703 / 1000) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 801 / 40)
          (t_lo := 499 / 10000) (t_hi := 559 / 10000) (B_hi := 3723 / 5000) (B_prev := 931 / 1000)
          (η := 1997 / 2000) (w := 1) (R_max := 1043 / 1000) (psiN := 42787 / 10000) (K3_left := 599 / 1000) (K3_right := 431 / 500)
          (s1 := -2) (s3 := 17 / 10)
          (by norm_num) h160 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p h22 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 160) (θ := 889 / 1000) (sy_lo := 11 / 5) (sy_hi := 14 / 5) (by norm_num) h160 (by norm_num)
            (by norm_num) (by norm_num) hcurv_n h22 (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h22 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · by_cases h19 : (19 / 10 : ℝ) ≤ sy
        · -- Regime XC4b: `160 ≤ n ≤ 200`, `sy ∈ [19/10, 11/5]`
          have he := exp_le_of_div8' (y := 2 * (1 - 117 / 125) * (19 / 10)) (bHi := 103087 / 100000) (hi := 319 / 250)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact xi_deg4_box_regime (nLo := 160) (nHi := 200) (c := 356) (sy_lo := 19 / 10) (sy_hi := 11 / 5)
            (sy_prev_lo := 1703 / 1000) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 801 / 40)
            (t_lo := 499 / 10000) (t_hi := 559 / 10000) (B_hi := 2101 / 2500) (B_prev := 931 / 1000)
            (η := 1997 / 2000) (w := 1) (R_max := 5207 / 5000) (psiN := 42653 / 10000) (K3_left := 143 / 250) (K3_right := 83 / 100)
            (s1 := -39 / 20) (s3 := 33 / 20)
            (by norm_num) h160 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p h19 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (xi_H_spec_theta (nLo := 160) (θ := 117 / 125) (sy_lo := 19 / 10) (sy_hi := 11 / 5) (by norm_num) h160 (by norm_num)
              (by norm_num) (by norm_num) hcurv_n h19 (by linarith) (exp_cond_of_anti' (11 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h19 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        · -- Regime XC4c: `160 ≤ n ≤ 200`, `sy ∈ [341/200, 19/10]`
          have hsy_lo : (341 / 200 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 160) (c := 356) (sy0 := 341 / 200) (eHi := 30267 / 1000)
            (by norm_num) h160 (by norm_num) (by norm_num) hcurv_n
            (exp_le_of_div8' (bHi := 153151 / 100000) (by norm_num) (by norm_num)
              (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
          have he := exp_le_of_div8' (y := 2 * (1 - 979 / 1000) * (341 / 200)) (bHi := 1009 / 1000) (hi := 43 / 40)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact xi_deg4_box_regime (nLo := 160) (nHi := 200) (c := 356) (sy_lo := 341 / 200) (sy_hi := 19 / 10)
            (sy_prev_lo := 1703 / 1000) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 801 / 40)
            (t_lo := 499 / 10000) (t_hi := 559 / 10000) (B_hi := 4583 / 5000) (B_prev := 931 / 1000)
            (η := 1997 / 2000) (w := 1) (R_max := 5203 / 5000) (psiN := 22169 / 5000) (K3_left := 567 / 1000) (K3_right := 407 / 500)
            (s1 := -37 / 20) (s3 := 31 / 20)
            (by norm_num) h160 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (xi_H_spec_theta (nLo := 160) (θ := 979 / 1000) (sy_lo := 341 / 200) (sy_hi := 19 / 10) (by norm_num) h160 (by norm_num)
              (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (19 / 10 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · have hn160 : n ≤ 160 := by linarith
      have hcurv_p := xi_curv_330 (show 139 ≤ n - 1 by linarith)
      have hcurv_n := xi_curv_330 (show 139 ≤ n by linarith)
      have hsyp_lo : (413 / 250 : ℝ) ≤ Real.sqrt (xiPolyaMoments n / xiPolyaMoments (n - 1)) := by
        simpa [hnm1] using xi_sy_ge_of_mgf_boost (n := n - 1) (n0 := 139) (c := 330) (sy0 := 413 / 250) (eHi := 27223 / 1000)
          (by norm_num) (by linarith) (by norm_num) (by norm_num) hcurv_p
          (exp_le_of_div8' (bHi := 30227 / 20000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      by_cases h22 : (11 / 5 : ℝ) ≤ sy
      · -- Regime XC5a: `140 ≤ n ≤ 160`, `sy ∈ [11/5, 14/5]`
        have he := exp_le_of_div8' (y := 2 * (1 - 889 / 1000) * (11 / 5)) (bHi := 13287 / 12500) (hi := 163 / 100)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact xi_deg4_box_regime (nLo := 140) (nHi := 160) (c := 330) (sy_lo := 11 / 5) (sy_hi := 14 / 5)
          (sy_prev_lo := 413 / 250) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 17917 / 1000)
          (t_lo := 279 / 5000) (t_hi := 597 / 10000) (B_hi := 743 / 1000) (B_prev := 9557 / 10000)
          (η := 4991 / 5000) (w := 1) (R_max := 2091 / 2000) (psiN := 21403 / 5000) (K3_left := 609 / 1000) (K3_right := 102 / 125)
          (s1 := -41 / 20) (s3 := 17 / 10)
          (by norm_num) hn_lo hn160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hcurv_p h22 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (xi_H_spec_theta (nLo := 140) (θ := 889 / 1000) (sy_lo := 11 / 5) (sy_hi := 14 / 5) (by norm_num) hn_lo (by norm_num)
            (by norm_num) (by norm_num) hcurv_n h22 (by linarith) (exp_cond_of_anti' (14 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h22 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · by_cases h19 : (19 / 10 : ℝ) ≤ sy
        · -- Regime XC5b: `140 ≤ n ≤ 160`, `sy ∈ [19/10, 11/5]`
          have he := exp_le_of_div8' (y := 2 * (1 - 117 / 125) * (19 / 10)) (bHi := 103087 / 100000) (hi := 319 / 250)
            (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
          exact xi_deg4_box_regime (nLo := 140) (nHi := 160) (c := 330) (sy_lo := 19 / 10) (sy_hi := 11 / 5)
            (sy_prev_lo := 413 / 250) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 17917 / 1000)
            (t_lo := 279 / 5000) (t_hi := 597 / 10000) (B_hi := 1049 / 1250) (B_prev := 9557 / 10000)
            (η := 4991 / 5000) (w := 1) (R_max := 10443 / 10000) (psiN := 2667 / 625) (K3_left := 29 / 50) (K3_right := 397 / 500)
            (s1 := -39 / 20) (s3 := 8 / 5)
            (by norm_num) hn_lo hn160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hcurv_p h19 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (xi_H_spec_theta (nLo := 140) (θ := 117 / 125) (sy_lo := 19 / 10) (sy_hi := 11 / 5) (by norm_num) hn_lo (by norm_num)
              (by norm_num) (by norm_num) hcurv_n h19 (by linarith) (exp_cond_of_anti' (11 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h19 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
            (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        · by_cases h175 : (7 / 4 : ℝ) ≤ sy
          · -- Regime XC5c: `140 ≤ n ≤ 160`, `sy ∈ [7/4, 19/10]`
            have he := exp_le_of_div8' (y := 2 * (1 - 121 / 125) * (7 / 4)) (bHi := 10141 / 10000) (hi := 1119 / 1000)
              (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
            exact xi_deg4_box_regime (nLo := 140) (nHi := 160) (c := 330) (sy_lo := 7 / 4) (sy_hi := 19 / 10)
              (sy_prev_lo := 413 / 250) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 17917 / 1000)
              (t_lo := 279 / 5000) (t_hi := 597 / 10000) (B_hi := 8969 / 10000) (B_prev := 9557 / 10000)
              (η := 4991 / 5000) (w := 1) (R_max := 5219 / 5000) (psiN := 5209 / 1250) (K3_left := 141 / 250) (K3_right := 157 / 200)
              (s1 := -37 / 20) (s3 := 8 / 5)
              (by norm_num) hn_lo hn160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hcurv_p h175 (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (xi_H_spec_theta (nLo := 140) (θ := 121 / 125) (sy_lo := 7 / 4) (sy_hi := 19 / 10) (by norm_num) hn_lo (by norm_num)
                (by norm_num) (by norm_num) hcurv_n h175 (by linarith) (exp_cond_of_anti' (19 / 10 : ℝ) (by norm_num) (by norm_num) (by norm_num) h175 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          · -- Regime XC5d: `140 ≤ n ≤ 160`, `sy ∈ [331/200, 7/4]`
            have hsy_lo : (331 / 200 : ℝ) ≤ sy := xi_sy_ge_of_mgf_boost (n0 := 140) (c := 330) (sy0 := 331 / 200) (eHi := 13693 / 500)
              (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv_n
              (exp_le_of_div8' (bHi := 9453 / 6250) (by norm_num) (by norm_num)
                (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
            have he := exp_le_of_div8' (y := 2 * (1 - 124 / 125) * (331 / 200)) (bHi := 25083 / 25000) (hi := 1027 / 1000)
              (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
            exact xi_deg4_box_regime (nLo := 140) (nHi := 160) (c := 330) (sy_lo := 331 / 200) (sy_hi := 7 / 4)
              (sy_prev_lo := 413 / 250) (inv_sq2n := 3 / 2500) (inv_sq2n_p := 3 / 2500) (sqN_hi := 17917 / 1000)
              (t_lo := 279 / 5000) (t_hi := 597 / 10000) (B_hi := 586 / 625) (B_prev := 9557 / 10000)
              (η := 4991 / 5000) (w := 1) (R_max := 2087 / 2000) (psiN := 41829 / 10000) (K3_left := 559 / 1000) (K3_right := 39 / 50)
              (s1 := -9 / 5) (s3 := 31 / 20)
              (by norm_num) hn_lo hn160 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hcurv_p hsy_lo (by linarith) hsyp_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (xi_H_spec_theta (nLo := 140) (θ := 124 / 125) (sy_lo := 331 / 200) (sy_hi := 7 / 4) (by norm_num) hn_lo (by norm_num)
                (by norm_num) (by norm_num) hcurv_n hsy_lo (by linarith) (exp_cond_of_anti' (7 / 4 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
              (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

/-- **`GRH18` UNCONDITIONAL ALL-`n ≥ 140` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY THEOREM (RIEMANN `ξ(s)`):**
    For EVERY `n ≥ 140`, `J^{4,n}_ξ(X)` has 4 distinct real roots. -/
theorem xi_all_n_ge_140_deg4_jensen_hyperbolic (n : ℕ) (hn : 140 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly xiPolyaJensenGamma 4 n) := by
  by_cases h2400 : 2400 ≤ n
  · exact xi_deg4_tail_XB0_XB1 h2400
  · have hn2400 : n ≤ 2400 := by linarith
    by_cases h35 : (7 / 2 : ℝ) ≤ Real.sqrt (xiPolyaMoments (n + 1) / xiPolyaMoments n)
    · exact xi_deg4_tail_XA1_XA4 hn h35
    · by_cases h500 : 500 ≤ n
      · exact xi_deg4_box_500_to_2400 h500 hn2400 (by linarith)
      · by_cases h200 : 200 ≤ n
        · exact xi_deg4_box_200_to_500 h200 (by linarith) (by linarith)
        · exact xi_deg4_box_140_to_200 hn (by linarith) (by linarith)

end

#print axioms xi_all_n_ge_140_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.XiAllNGe140QuarticTailTheorem
