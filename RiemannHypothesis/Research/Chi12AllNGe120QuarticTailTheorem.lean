module

public import RiemannHypothesis.Research.Chi12QuarticTailEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem

open MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletMultiCharTuranTheorems
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletCharTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12LogDerivAndBLEnvelope
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12CramerRaoBrascampLiebSandwich
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12FourthMomentAndV3Bounds
open ExactFlickerTheorem.RiemannHypothesis.Research.QuarticJensenHyperbolicityBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Chi12QuarticTailEngine

@[expose] public section

-- ============================================================================
-- ALL 16 VERIFIED ANALYTIC REGIMES COVERING EVERY `n ≥ 120` TO `∞`
-- ============================================================================

private theorem chi12_deg4_tail_A1_A4 {n : ℕ} (hn : 120 ≤ n)
    (hsy : (19 / 5 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
  have hcurv := chi12_curv_112 hn
  by_cases h10 : (10 : ℝ) ≤ sy
  · -- Regime A1: `n ≥ 120`, `sy ≥ 10` (`u_* < s_y`)
    refine chi12_deg4_tail_regime (nLo := 120) (c := 112) (sy_lo := 10) (inv_sq2n := 323 / 5000) (t0 := 129 / 2000)
      (B_hi := 2151 / 10000) (psiN := 160667 / 10000) (spsi := 10021 / 2500) (s1 := -11 / 5) (s3 := 21 / 10)
      (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hcurv h10 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    set y := (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)
    have hy_pos : 0 < y := (chi12_all_n_cramerRao_and_brascampLieb_turan_sandwich n).2.1
    refine ⟨2 * (n : ℝ) / y ^ 2, by positivity,
      chi12_h_inf_triv (by linarith) (by norm_num) hcurv (by linarith) (by nlinarith), ?_⟩
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hy_pos).ne']
    have : (120 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  · by_cases h7 : (7 : ℝ) ≤ sy
    · -- Regime A2: `n ≥ 120`, `sy ∈ [7, 10]`
      have heA2 := exp_le_of_div8 (y := 2 * (1 - 169 / 200) * 10) (bHi := 14733 / 10000) (hi := 22199 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_tail_regime (nLo := 120) (c := 112) (sy_lo := 7) (inv_sq2n := 323 / 5000) (t0 := 129 / 2000)
        (B_hi := 3011 / 10000) (psiN := 64577 / 10000) (spsi := 25413 / 10000) (s1 := -11 / 5) (s3 := 21 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h7 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 120) (θ := 169 / 200) (sy_lo := 7) (sy_hi := 10) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv h7 (by linarith)
          (exp_cond_of_box (10 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7 (by linarith) heA2 (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · by_cases h5 : (5 : ℝ) ≤ sy
      · -- Regime A3: `n ≥ 120`, `sy ∈ [5, 7]`
        have heA3 := exp_le_of_div8 (y := 2 * (1 - 167 / 200) * 7) (bHi := 33369 / 25000) (hi := 403 / 40)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi12_deg4_tail_regime (nLo := 120) (c := 112) (sy_lo := 5) (inv_sq2n := 323 / 5000) (t0 := 129 / 2000)
          (B_hi := 821 / 2000) (psiN := 13821 / 2500) (spsi := 23513 / 10000) (s1 := -11 / 5) (s3 := 21 / 10)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv h5 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (chi12_H_spec_theta (nLo := 120) (θ := 167 / 200) (sy_lo := 5) (sy_hi := 7) (by norm_num) hn (by norm_num)
            (by norm_num) (by norm_num) hcurv h5 (by linarith)
            (exp_cond_of_box (7 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 (by linarith) heA3 (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
      · -- Regime A4: `n ≥ 120`, `sy ∈ [19/5, 5]`
        have heA4 := exp_le_of_div8 (y := 2 * (1 - 4 / 5) * (19 / 5)) (bHi := 4837 / 4000) (hi := 4573 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi12_deg4_tail_regime (nLo := 120) (c := 112) (sy_lo := 19 / 5) (inv_sq2n := 323 / 5000) (t0 := 129 / 2000)
          (B_hi := 5251 / 10000) (psiN := 19743 / 5000) (spsi := 1242 / 625) (s1 := -21 / 10) (s3 := 2)
          (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) hcurv hsy (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (chi12_H_spec_theta (nLo := 120) (θ := 4 / 5) (sy_lo := 19 / 5) (sy_hi := 5) (by norm_num) hn (by norm_num)
            (by norm_num) (by norm_num) hcurv hsy (by linarith)
            (exp_cond_of_anti (5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy (by linarith) (by norm_num) (by norm_num) heA4 (by norm_num)) (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
          (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem chi12_deg4_tail_B1_B2 {n : ℕ} (hn : 500 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
  by_cases h38 : (19 / 5 : ℝ) ≤ sy
  · exact chi12_deg4_tail_A1_A4 (by linarith) h38
  · have hcurv := chi12_curv_205 (by linarith : 300 ≤ n)
    have hsy_lo : (159 / 50 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 500) (c := 205) (sy0 := 159 / 50) (eHi := 289133 / 500)
      (by norm_num) hn (by norm_num) (by norm_num) hcurv
      (exp_le_of_div8 (bHi := 44289 / 20000) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    by_cases h34 : (17 / 5 : ℝ) ≤ sy
    · -- Regime B1: `n ≥ 500`, `sy ∈ [17/5, 19/5]`
      have heB1 := exp_le_of_div8 (y := 2 * (1 - 81 / 100) * (17 / 5)) (bHi := 14691 / 12500) (hi := 3641 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_tail_regime (nLo := 500) (c := 205) (sy_lo := 17 / 5) (inv_sq2n := 317 / 10000) (t0 := 317 / 10000)
        (B_hi := 339 / 625) (psiN := 8783 / 2500) (spsi := 2343 / 1250) (s1 := -21 / 10) (s3 := 19 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv h34 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 500) (θ := 81 / 100) (sy_lo := 17 / 5) (sy_hi := 19 / 5) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv h34 (by linarith)
          (exp_cond_of_anti (19 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h34 (by linarith) (by norm_num) (by norm_num) heB1 (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
    · -- Regime B2: `n ≥ 500`, `sy ∈ [159/50, 17/5]`
      have heB2 := exp_le_of_div8 (y := 2 * (1 - 41 / 50) * (159 / 50)) (bHi := 23077 / 20000) (hi := 1571 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_tail_regime (nLo := 500) (c := 205) (sy_lo := 159 / 50) (inv_sq2n := 317 / 10000) (t0 := 317 / 10000)
        (B_hi := 5749 / 10000) (psiN := 1709 / 500) (spsi := 2311 / 1250) (s1 := -21 / 10) (s3 := 19 / 10)
        (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 500) (θ := 41 / 50) (sy_lo := 159 / 50) (sy_hi := 17 / 5) (by norm_num) hn (by norm_num)
          (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
          (exp_cond_of_anti (17 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) heB2 (by norm_num)) (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))
        (fun t ht0 htle => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_tail ht0 htle (by norm_num))

private theorem chi12_deg4_box_C1m_C2m {n : ℕ} (hn_lo : 120 ≤ n) (hn_hi : n ≤ 500)
    (hsy_lo : (74 / 25 : ℝ) ≤ Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)))
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ≤ 19 / 5) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
  have hcurv := chi12_curv_112 hn_lo
  by_cases h34 : (17 / 5 : ℝ) ≤ sy
  · -- Regime C1m: `120 ≤ n ≤ 500`, `sy ∈ [17/5, 19/5]`
    have he := exp_le_of_div8 (y := 2 * (1 - 81 / 100) * (17 / 5)) (bHi := 14691 / 12500) (hi := 3641 / 1000)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact chi12_deg4_box_regime (nLo := 120) (nHi := 500) (c := 112) (sy_lo := 17 / 5) (sy_hi := 19 / 5)
      (inv_sq2n := 323 / 5000) (sqN_hi := 31639 / 1000) (t_lo := 79 / 2500) (t_hi := 129 / 2000)
      (B_hi := 5789 / 10000) (psiN := 35243 / 10000) (spsi := 9387 / 5000) (K3_left := 257 / 500) (s1 := -2) (s3 := 19 / 10)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv h34 hsy_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (chi12_H_spec_theta (nLo := 120) (θ := 81 / 100) (sy_lo := 17 / 5) (sy_hi := 19 / 5) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv h34 hsy_hi
        (exp_cond_of_anti (19 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) h34 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · -- Regime C2m: `120 ≤ n ≤ 500`, `sy ∈ [74/25, 17/5]`
    have he := exp_le_of_div8 (y := 2 * (1 - 827 / 1000) * (74 / 25)) (bHi := 56829 / 50000) (hi := 557 / 200)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact chi12_deg4_box_regime (nLo := 120) (nHi := 500) (c := 112) (sy_lo := 74 / 25) (sy_hi := 17 / 5)
      (inv_sq2n := 323 / 5000) (sqN_hi := 31639 / 1000) (t_lo := 79 / 2500) (t_hi := 129 / 2000)
      (B_hi := 261 / 400) (psiN := 17861 / 5000) (spsi := 18901 / 10000) (K3_left := 571 / 1000) (s1 := -2) (s3 := 9 / 5)
      (by norm_num) hn_lo hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (chi12_H_spec_theta (nLo := 120) (θ := 827 / 1000) (sy_lo := 74 / 25) (sy_hi := 17 / 5) (by norm_num) hn_lo (by norm_num)
        (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
        (exp_cond_of_anti (17 / 5 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem chi12_deg4_box_150_to_300 {n : ℕ} (hn_lo : 150 ≤ n) (hn_hi : n ≤ 300)
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ≤ 74 / 25) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
  by_cases h200 : 200 ≤ n
  · -- Regime C3: `200 ≤ n ≤ 300`, `sy ∈ [557/200, 74/25]`
    have hcurv := chi12_curv_156 h200
    have hsy_lo : (557 / 200 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 200) (c := 156) (sy0 := 557 / 200) (eHi := 6561 / 25)
      (by norm_num) h200 (by norm_num) (by norm_num) hcurv
      (exp_le_of_div8 (bHi := 100311 / 50000) (by norm_num) (by norm_num)
        (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
    have he := exp_le_of_div8 (y := 2 * (1 - 209 / 250) * (557 / 200)) (bHi := 3503 / 3125) (hi := 2493 / 1000)
      (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
    exact chi12_deg4_box_regime (nLo := 200) (nHi := 300) (c := 156) (sy_lo := 557 / 200) (sy_hi := 74 / 25)
      (inv_sq2n := 1 / 20) (sqN_hi := 6129 / 250) (t_lo := 407 / 10000) (t_hi := 1 / 20)
      (B_hi := 831 / 1250) (psiN := 33251 / 10000) (spsi := 3647 / 2000) (K3_left := 61 / 200) (s1 := -2) (s3 := 9 / 5)
      (by norm_num) h200 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo hsy_hi (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (chi12_H_spec_theta (nLo := 200) (θ := 209 / 250) (sy_lo := 557 / 200) (sy_hi := 74 / 25) (by norm_num) h200 (by norm_num)
        (by norm_num) (by norm_num) hcurv hsy_lo hsy_hi
        (exp_cond_of_anti (74 / 25 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · have hn200 : n ≤ 200 := by linarith
    have hcurv := chi12_curv_129 hn_lo
    by_cases h2785 : (557 / 200 : ℝ) ≤ sy
    · -- Regime C4: `150 ≤ n ≤ 200`, `sy ∈ [557/200, 74/25]`
      have he := exp_le_of_div8 (y := 2 * (1 - 837 / 1000) * (557 / 200)) (bHi := 56009 / 50000) (hi := 62 / 25)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_box_regime (nLo := 150) (nHi := 200) (c := 129) (sy_lo := 557 / 200) (sy_hi := 74 / 25)
        (inv_sq2n := 289 / 5000) (sqN_hi := 801 / 40) (t_lo := 499 / 10000) (t_hi := 577 / 10000)
        (B_hi := 1353 / 2000) (psiN := 8369 / 2500) (spsi := 18297 / 10000) (K3_left := 157 / 500) (s1 := -2) (s3 := 9 / 5)
        (by norm_num) hn_lo hn200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv h2785 hsy_hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 150) (θ := 837 / 1000) (sy_lo := 557 / 200) (sy_hi := 74 / 25) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv h2785 hsy_hi
          (exp_cond_of_anti (74 / 25 : ℝ) (by norm_num) (by norm_num) (by norm_num) h2785 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime C5: `150 ≤ n ≤ 200`, `sy ∈ [667/250, 557/200]`
      have hsy_lo : (667 / 250 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 150) (c := 129) (sy0 := 667 / 250) (eHi := 103843 / 500)
        (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv
        (exp_le_of_div8 (bHi := 194839 / 100000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8 (y := 2 * (1 - 211 / 250) * (667 / 250)) (bHi := 55483 / 50000) (hi := 2299 / 1000)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_box_regime (nLo := 150) (nHi := 200) (c := 129) (sy_lo := 667 / 250) (sy_hi := 557 / 200)
        (inv_sq2n := 289 / 5000) (sqN_hi := 801 / 40) (t_lo := 499 / 10000) (t_hi := 577 / 10000)
        (B_hi := 1403 / 2000) (psiN := 6567 / 2000) (spsi := 18121 / 10000) (K3_left := 323 / 1000) (s1 := -2) (s3 := 17 / 10)
        (by norm_num) hn_lo hn200 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 150) (θ := 211 / 250) (sy_lo := 667 / 250) (sy_hi := 557 / 200) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
          (exp_cond_of_anti (557 / 200 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

private theorem chi12_deg4_box_120_to_150 {n : ℕ} (hn_lo : 120 ≤ n) (hn_hi : n ≤ 150)
    (hsy_hi : Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u)) ≤ 74 / 25) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
    (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
  by_cases h135 : 135 ≤ n
  · have hcurv := chi12_curv_121 h135
    by_cases h2785 : (557 / 200 : ℝ) ≤ sy
    · -- Regime C6: `135 ≤ n ≤ 150`, `sy ∈ [557/200, 74/25]`
      have he := exp_le_of_div8 (y := 2 * (1 - 419 / 500) * (557 / 200)) (bHi := 5597 / 5000) (hi := 1233 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_box_regime (nLo := 135) (nHi := 150) (c := 121) (sy_lo := 557 / 200) (sy_hi := 74 / 25)
        (inv_sq2n := 609 / 10000) (sqN_hi := 347 / 20) (t_lo := 36 / 625) (t_hi := 38 / 625)
        (B_hi := 6813 / 10000) (psiN := 4211 / 1250) (spsi := 3671 / 2000) (K3_left := 59 / 200) (s1 := -2) (s3 := 17 / 10)
        (by norm_num) h135 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv h2785 hsy_hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 135) (θ := 419 / 500) (sy_lo := 557 / 200) (sy_hi := 74 / 25) (by norm_num) h135 (by norm_num)
          (by norm_num) (by norm_num) hcurv h2785 hsy_hi
          (exp_cond_of_anti (74 / 25 : ℝ) (by norm_num) (by norm_num) (by norm_num) h2785 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · -- Regime C7: `135 ≤ n ≤ 150`, `sy ∈ [1311/500, 557/200]`
      have hsy_lo : (1311 / 500 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 135) (c := 121) (sy0 := 1311 / 500) (eHi := 18943 / 100)
        (by norm_num) h135 (by norm_num) (by norm_num) hcurv
        (exp_le_of_div8 (bHi := 192611 / 100000) (by norm_num) (by norm_num)
          (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
      have he := exp_le_of_div8 (y := 2 * (1 - 106 / 125) * (1311 / 500)) (bHi := 110477 / 100000) (hi := 111 / 50)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_box_regime (nLo := 135) (nHi := 150) (c := 121) (sy_lo := 1311 / 500) (sy_hi := 557 / 200)
        (inv_sq2n := 609 / 10000) (sqN_hi := 347 / 20) (t_lo := 36 / 625) (t_hi := 38 / 625)
        (B_hi := 448 / 625) (psiN := 16819 / 5000) (spsi := 18341 / 10000) (K3_left := 77 / 250) (s1 := -2) (s3 := 17 / 10)
        (by norm_num) h135 hn_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 135) (θ := 106 / 125) (sy_lo := 1311 / 500) (sy_hi := 557 / 200) (by norm_num) h135 (by norm_num)
          (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
          (exp_cond_of_anti (557 / 200 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
  · have hn135 : n ≤ 135 := by linarith
    have hcurv := chi12_curv_112 hn_lo
    by_cases h2785 : (557 / 200 : ℝ) ≤ sy
    · -- Regime C8: `120 ≤ n ≤ 135`, `sy ∈ [557/200, 74/25]`
      have he := exp_le_of_div8 (y := 2 * (1 - 419 / 500) * (557 / 200)) (bHi := 5597 / 5000) (hi := 1233 / 500)
        (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
      exact chi12_deg4_box_regime (nLo := 120) (nHi := 135) (c := 112) (sy_lo := 557 / 200) (sy_hi := 74 / 25)
        (inv_sq2n := 323 / 5000) (sqN_hi := 16463 / 1000) (t_lo := 607 / 10000) (t_hi := 129 / 2000)
        (B_hi := 6873 / 10000) (psiN := 33703 / 10000) (spsi := 18359 / 10000) (K3_left := 77 / 250) (s1 := -2) (s3 := 17 / 10)
        (by norm_num) hn_lo hn135 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv h2785 hsy_hi (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (chi12_H_spec_theta (nLo := 120) (θ := 419 / 500) (sy_lo := 557 / 200) (sy_hi := 74 / 25) (by norm_num) hn_lo (by norm_num)
          (by norm_num) (by norm_num) hcurv h2785 hsy_hi
          (exp_cond_of_anti (74 / 25 : ℝ) (by norm_num) (by norm_num) (by norm_num) h2785 hsy_hi (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
        (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
    · by_cases h263 : (263 / 100 : ℝ) ≤ sy
      · -- Regime C9: `120 ≤ n ≤ 135`, `sy ∈ [263/100, 557/200]`
        have he := exp_le_of_div8 (y := 2 * (1 - 106 / 125) * (263 / 100)) (bHi := 110511 / 100000) (hi := 89 / 40)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi12_deg4_box_regime (nLo := 120) (nHi := 135) (c := 112) (sy_lo := 263 / 100) (sy_hi := 557 / 200)
          (inv_sq2n := 323 / 5000) (sqN_hi := 16463 / 1000) (t_lo := 607 / 10000) (t_hi := 129 / 2000)
          (B_hi := 7213 / 10000) (psiN := 16827 / 5000) (spsi := 9173 / 5000) (K3_left := 321 / 1000) (s1 := -2) (s3 := 17 / 10)
          (by norm_num) hn_lo hn135 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv h263 (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
          (chi12_H_spec_theta (nLo := 120) (θ := 106 / 125) (sy_lo := 263 / 100) (sy_hi := 557 / 200) (by norm_num) hn_lo (by norm_num)
            (by norm_num) (by norm_num) hcurv h263 (by linarith)
            (exp_cond_of_anti (557 / 200 : ℝ) (by norm_num) (by norm_num) (by norm_num) h263 (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
      · -- Regime C10: `120 ≤ n ≤ 135`, `sy ∈ [2573/1000, 263/100]`
        have hsy_lo : (2573 / 1000 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 120) (c := 112) (sy0 := 2573 / 1000) (eHi := 42937 / 250)
          (by norm_num) hn_lo (by norm_num) (by norm_num) hcurv
          (exp_le_of_div8 (bHi := 95133 / 50000) (by norm_num) (by norm_num)
            (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
        have he := exp_le_of_div8 (y := 2 * (1 - 853 / 1000) * (2573 / 1000)) (bHi := 54959 / 50000) (hi := 2131 / 1000)
          (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)
        exact chi12_deg4_box_regime (nLo := 120) (nHi := 135) (c := 112) (sy_lo := 2573 / 1000) (sy_hi := 263 / 100)
          (inv_sq2n := 323 / 5000) (sqN_hi := 16463 / 1000) (t_lo := 607 / 10000) (t_hi := 129 / 2000)
          (B_hi := 7347 / 10000) (psiN := 32609 / 10000) (spsi := 9029 / 5000) (K3_left := 13 / 40) (s1 := -2) (s3 := 33 / 20)
          (by norm_num) hn_lo hn135 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcurv hsy_lo (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
          (chi12_H_spec_theta (nLo := 120) (θ := 853 / 1000) (sy_lo := 2573 / 1000) (sy_hi := 263 / 100) (by norm_num) hn_lo (by norm_num)
            (by norm_num) (by norm_num) hcurv hsy_lo (by linarith)
            (exp_cond_of_anti (263 / 100 : ℝ) (by norm_num) (by norm_num) (by norm_num) hsy_lo (by linarith) (by norm_num) (by norm_num) he (by norm_num)) (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))
          (fun t hlo hhi => by unfold quarticOuterPoly; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]; exact poly4_lt_zero_of_interval (by norm_num) hlo hhi (by norm_num))

/-- **`GRH17b` UNCONDITIONAL ALL-`n ≥ 120` DEGREE-4 QUARTIC JENSEN HYPERBOLICITY THEOREM (`L(s, χ_{+12})`):**
    For EVERY `n ≥ 120`, `J^{4,n}_{χ_{+12}}(X)` has 4 distinct real roots. -/
theorem chi12_all_n_ge_120_deg4_jensen_hyperbolic (n : ℕ) (hn : 120 ≤ n) :
    IsHyperbolicRealPoly (jensenPoly (charPolyaJensenGamma 12 chi12Z .even0) 4 n) := by
  by_cases h500 : 500 ≤ n
  · exact chi12_deg4_tail_B1_B2 h500
  · have hn500 : n ≤ 500 := by linarith
    set sy := Real.sqrt ((∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * chi12Phi u) /
      (∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * chi12Phi u))
    by_cases h38 : (19 / 5 : ℝ) ≤ sy
    · exact chi12_deg4_tail_A1_A4 hn h38
    · by_cases h296 : (74 / 25 : ℝ) ≤ sy
      · exact chi12_deg4_box_C1m_C2m hn hn500 h296 (by linarith)
      · by_cases h300 : 300 ≤ n
        · exfalso
          have hsy300 : (74 / 25 : ℝ) ≤ sy := chi12_sy_ge_of_mgf (n0 := 300) (c := 205) (sy0 := 74 / 25) (eHi := 372419 / 1000)
            (by norm_num) h300 (by norm_num) (by norm_num) (chi12_curv_205 h300)
            (exp_le_of_div8 (bHi := 104797 / 50000) (by norm_num) (by norm_num)
              (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (by norm_num)) (by norm_num)
          linarith
        · by_cases h150 : 150 ≤ n
          · exact chi12_deg4_box_150_to_300 h150 (by linarith) (by linarith)
          · exact chi12_deg4_box_120_to_150 hn (by linarith) (by linarith)

end

#print axioms chi12_all_n_ge_120_deg4_jensen_hyperbolic

end ExactFlickerTheorem.RiemannHypothesis.Research.Chi12AllNGe120QuarticTailTheorem
