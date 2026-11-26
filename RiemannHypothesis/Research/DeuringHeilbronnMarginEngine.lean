module

public import RiemannHypothesis.Research.BorelLocalZeroDensityEngine
public import RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnMarginEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.BorelLocalZeroDensityEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine

@[expose] public section

/-!
# Deuring–Heilbronn Turán Margin & Peeled Cauchy/Dyadic Engine (`GRH32`, Part 3a)

Provides the elementary numerical Turán-vs-tail exponential margin (`turan_lhs_exp_lower_bound`)
and the unified Dirichlet peeled Cauchy + dyadic annulus error decomposition
(`dirichlet_peeled_near_and_error`) used by `linnik_turan_repulsion_from_f1_clean`.
-/

public lemma real_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn0 : 0 ≤ x ^ n := pow_nonneg hx0 n
    have hxn1 : x ^ n ≤ 1 := pow_le_one₀ hx0 hx1
    calc 1 - x ^ (n + 1) = (1 - x ^ n) + x ^ n * (1 - x) := by rw [pow_succ]; ring
      _ ≤ (n : ℝ) * (1 - x) + 1 * (1 - x) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring

public lemma nat_succ_le_ten_pow (k : ℕ) : ((k + 1 : ℕ) : ℝ) ≤ (10 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h1 : ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    calc ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := h1
      _ ≤ 2 * (10 : ℝ) ^ n := by gcongr
      _ ≤ 10 * (10 : ℝ) ^ n := by gcongr; norm_num
      _ = (10 : ℝ) ^ (n + 1) := by rw [pow_succ']

private lemma turan_vs_tail_margin_case_P2_le_M {M P₂ : ℕ} (_hP2_le : P₂ ≤ M) :
    (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (max 15 (6 * M) + 8 * P₂) ≤
      (1 / 2 : ℝ) * (((1 / 720 : ℝ) ^ M) * (4 / 5 : ℝ) ^ (max 15 (6 * M) + 8 * P₂ + M)) := by
  set m₀ : ℕ := max 15 (6 * M)
  have h298 : (2 : ℝ) * (1 / 9 : ℝ) ^ 8 ≤ (4 / 5 : ℝ) ^ 8 := by norm_num
  have hP2_term : (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (8 * P₂) ≤ (4 / 5 : ℝ) ^ (8 * P₂) := by
    rw [pow_mul (1 / 9 : ℝ) 8 P₂, ← mul_pow, pow_mul (4 / 5 : ℝ) 8 P₂]
    exact pow_le_pow_left₀ (by positivity) h298 P₂
  have hm0_term : (61000 : ℝ) * (1 / 9 : ℝ) ^ m₀ ≤
      (1 / 2 : ℝ) * ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m₀ + M)) := by
    rcases le_or_gt M 2 with hM2 | hM3
    · have hm0_eq : m₀ = 15 := max_eq_left (by linarith)
      rw [hm0_eq]
      have h720 : (1 / 720 : ℝ) ^ 2 ≤ (1 / 720 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hM2
      have h45 : (4 / 5 : ℝ) ^ (15 + 2) ≤ (4 / 5 : ℝ) ^ (15 + M) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by linarith)
      calc (61000 : ℝ) * (1 / 9 : ℝ) ^ 15
          ≤ (1 / 2 : ℝ) * ((1 / 720 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ (15 + 2)) := by norm_num
        _ ≤ (1 / 2 : ℝ) * ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (15 + M)) := by gcongr
    · have hm0_eq : m₀ = 6 * M := max_eq_right (by linarith)
      rw [hm0_eq, show 6 * M + M = 7 * M by ring, pow_mul (1 / 9 : ℝ) 6 M,
        pow_mul (4 / 5 : ℝ) 7 M]
      have hbase_le : (1 / 9 : ℝ) ^ 6 ≤ (1 / 151 : ℝ) * ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) := by
        norm_num
      have hpow_le : ((1 / 9 : ℝ) ^ 6) ^ M ≤
          (1 / 151 : ℝ) ^ M * ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) ^ M := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hbase_le M
      have h151 : (122000 : ℝ) * (1 / 151 : ℝ) ^ M ≤ 1 := by
        have hM_pow : (1 / 151 : ℝ) ^ M ≤ (1 / 151 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hM3
        calc (122000 : ℝ) * (1 / 151 : ℝ) ^ M ≤ (122000 : ℝ) * (1 / 151 : ℝ) ^ 3 := by gcongr
          _ ≤ 1 := by norm_num
      rw [← mul_pow]
      calc (61000 : ℝ) * ((1 / 9 : ℝ) ^ 6) ^ M
          ≤ (61000 : ℝ) * ((1 / 151 : ℝ) ^ M * ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) ^ M) := by gcongr
        _ = (1 / 2 : ℝ) * ((122000 : ℝ) * (1 / 151 : ℝ) ^ M) *
              ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) ^ M := by ring
        _ ≤ (1 / 2 : ℝ) * 1 * ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) ^ M := by gcongr
        _ = (1 / 2 : ℝ) * ((1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 7) ^ M := by ring
  calc (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (m₀ + 8 * P₂)
      = ((61000 : ℝ) * (1 / 9 : ℝ) ^ m₀) * ((2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (8 * P₂)) := by
          rw [pow_add]; ring
    _ ≤ ((1 / 2 : ℝ) * ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m₀ + M))) * (4 / 5 : ℝ) ^ (8 * P₂) := by
          exact mul_le_mul hm0_term hP2_term (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) * ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m₀ + 8 * P₂ + M)) := by
          rw [show m₀ + 8 * P₂ + M = (m₀ + M) + 8 * P₂ by ring, pow_add]; ring

private lemma turan_vs_tail_margin_case_M_lt_P2 {M P₂ : ℕ} :
    (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (max 15 (6 * M) + 8 * P₂) ≤
      (1 / 2 : ℝ) * ((4 / 5 : ℝ) ^ 17 * (((1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15) ^ P₂)) := by
  set m₀ : ℕ := max 15 (6 * M)
  have hm0_ge : 15 ≤ m₀ := le_max_left 15 (6 * M)
  have h19_le : (1 / 9 : ℝ) ^ m₀ ≤ (1 / 9 : ℝ) ^ 15 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm0_ge
  have hP2_base : (2 : ℝ) * (1 / 9 : ℝ) ^ 8 ≤ (1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15 := by norm_num
  have h61000 : (61000 : ℝ) * (1 / 9 : ℝ) ^ 15 ≤ (1 / 2 : ℝ) * (4 / 5 : ℝ) ^ 17 := by norm_num
  calc (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (m₀ + 8 * P₂)
      = ((61000 : ℝ) * (1 / 9 : ℝ) ^ m₀) * ((2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (8 * P₂)) := by
          rw [pow_add]; ring
    _ ≤ ((61000 : ℝ) * (1 / 9 : ℝ) ^ 15) * ((2 : ℝ) * (1 / 9 : ℝ) ^ 8) ^ P₂ := by
          rw [pow_mul (1 / 9 : ℝ) 8 P₂, ← mul_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h19_le (by norm_num)) le_rfl (by positivity) (by positivity)
    _ ≤ ((1 / 2 : ℝ) * (4 / 5 : ℝ) ^ 17) * ((1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15) ^ P₂ := by
          exact mul_le_mul h61000 (pow_le_pow_left₀ (by positivity) hP2_base P₂) (by positivity) (by positivity)
    _ = (1 / 2 : ℝ) * ((4 / 5 : ℝ) ^ 17 * (((1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15) ^ P₂)) := by ring

public lemma turan_lhs_exp_lower_bound {M P₂ : ℕ} {lam : ℝ} (hM1 : 1 ≤ M) (hP2 : 1 ≤ P₂)
    (hlam : 0 < lam) (hM_ub : (M : ℝ) ≤ 1634 + 5920 * lam) (hP2_ub : (P₂ : ℝ) ≤ 8 + 8 * lam) :
    (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ (max 15 (6 * M) + 8 * P₂) ≤
      (1 / 2 : ℝ) * (((M : ℝ) / (10 * Real.exp 1 * ((max 15 (6 * M) + 8 * P₂ + M : ℕ) : ℝ))) ^ M *
        (4 / 5 : ℝ) ^ (max 15 (6 * M) + 8 * P₂ + M)) ∧
    Real.exp (-20000 - 75000 * lam) ≤
      (1 / 400 : ℝ) / ((max 15 (6 * M) + 8 * P₂ + M : ℕ) : ℝ) *
        (((M : ℝ) / (10 * Real.exp 1 * ((max 15 (6 * M) + 8 * P₂ + M : ℕ) : ℝ))) ^ M *
          (4 / 5 : ℝ) ^ (max 15 (6 * M) + 8 * P₂ + M)) := by
  set m₀ : ℕ := max 15 (6 * M)
  set m : ℕ := m₀ + 8 * P₂
  have hmM_pos : (0 : ℝ) < ((m + M : ℕ) : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have he_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h27_lt_e : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hm_sum_ub : ((m + M : ℕ) : ℝ) ≤ 42000 * (1 + lam) := by
    have hm₀_le : m₀ ≤ 15 + 6 * M := max_le (by linarith) (by linarith)
    have hm_le : ((m + M : ℕ) : ℝ) ≤ 15 + 7 * (M : ℝ) + 8 * (P₂ : ℝ) := by
      dsimp only [m]
      have h1 : m₀ + 8 * P₂ + M ≤ 15 + 7 * M + 8 * P₂ := by linarith
      exact_mod_cast h1
    linarith
  have hm_sum_exp : ((m + M : ℕ) : ℝ) ≤ 42000 * Real.exp lam := by
    calc ((m + M : ℕ) : ℝ) ≤ 42000 * (1 + lam) := hm_sum_ub
      _ ≤ 42000 * Real.exp lam := by gcongr; linarith [Real.add_one_le_exp lam]
  have hinv_sum : Real.exp (-17 - lam) ≤ (1 / 400 : ℝ) / ((m + M : ℕ) : ℝ) := by
    have h42_e : (400 : ℝ) * 42000 ≤ Real.exp 17 := by
      calc (400 : ℝ) * 42000 ≤ (27 / 10 : ℝ) ^ 17 := by norm_num
        _ ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) h27_lt_e.le 17
        _ = Real.exp 17 := by rw [← Real.exp_natCast_mul]; norm_num
    calc Real.exp (-17 - lam) = (Real.exp 17 * Real.exp lam)⁻¹ := by
          rw [show (-17 - lam : ℝ) = -(17 + lam) by ring, Real.exp_neg, Real.exp_add]
      _ ≤ ((400 * 42000 : ℝ) * Real.exp lam)⁻¹ := by gcongr
      _ = (1 / 400 : ℝ) / (42000 * Real.exp lam) := by ring
      _ ≤ (1 / 400 : ℝ) / ((m + M : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hmM_pos hm_sum_exp
  rcases le_or_gt P₂ M with hP2_le | hM_lt
  · have hm_le_24M : m + M ≤ 24 * M := by
      dsimp only [m, m₀]
      rcases le_or_gt M 2 with hM2 | hM3
      · rw [max_eq_left (by linarith)]
        rcases Nat.lt_or_ge M 2 with hM1_eq | hM2_eq
        · have : M = 1 := by linarith
          subst this; linarith
        · have : M = 2 := by linarith
          subst this; linarith
      · rw [max_eq_right (by linarith)]; linarith
    have hbase_lhs : (1 / 720 : ℝ) ≤ (M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h1 : ((m + M : ℕ) : ℝ) ≤ 24 * (M : ℝ) := by exact_mod_cast hm_le_24M
      nlinarith [he_lt3, hM_pos]
    have hpow_lhs : (1 / 720 : ℝ) ^ M ≤
        ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M :=
      pow_le_pow_left₀ (by norm_num) hbase_lhs M
    have h1 := (turan_vs_tail_margin_case_P2_le_M hP2_le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_lhs (by positivity)) (by norm_num))
    have h_lb : Real.exp (-18000 - 66000 * lam) ≤
        ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m + M)) := by
      rcases le_or_gt M 2 with hM2 | hM3
      · have hmM33 : m + M ≤ 33 := by
          dsimp only [m, m₀]; rw [max_eq_left (by linarith)]; linarith
        have h45 : (4 / 5 : ℝ) ^ 33 ≤ (4 / 5 : ℝ) ^ (m + M) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hmM33
        have h720 : (1 / 720 : ℝ) ^ 2 ≤ (1 / 720 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hM2
        have hexp22 : Real.exp (-22 : ℝ) ≤ (1 / 720 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 33 := by
          have h22_e : (720 : ℝ) ^ 2 * (5 / 4 : ℝ) ^ 33 ≤ Real.exp 22 := by
            calc (720 : ℝ) ^ 2 * (5 / 4 : ℝ) ^ 33 ≤ (27 / 10 : ℝ) ^ 22 := by norm_num
              _ ≤ (Real.exp 1) ^ 22 := pow_le_pow_left₀ (by norm_num) h27_lt_e.le 22
              _ = Real.exp 22 := by rw [← Real.exp_natCast_mul]; norm_num
          calc Real.exp (-22 : ℝ) = (Real.exp 22)⁻¹ := Real.exp_neg 22
            _ ≤ ((720 : ℝ) ^ 2 * (5 / 4 : ℝ) ^ 33)⁻¹ := inv_anti₀ (by positivity) h22_e
            _ = (1 / 720 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 33 := by norm_num
        calc Real.exp (-18000 - 66000 * lam) ≤ Real.exp (-22 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ (1 / 720 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ 33 := hexp22
          _ ≤ (1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m + M) := by gcongr
      · have hmM15 : m + M ≤ 15 * M := by
          dsimp only [m, m₀]; rw [max_eq_right (by linarith)]; linarith
        have h45_15 : (4 / 5 : ℝ) ^ (15 * M) ≤ (4 / 5 : ℝ) ^ (m + M) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hmM15
        have h11_base : Real.exp (-11 : ℝ) ≤ (1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 15 := by
          have h11_e : (720 : ℝ) * (5 / 4 : ℝ) ^ 15 ≤ Real.exp 11 := by
            calc (720 : ℝ) * (5 / 4 : ℝ) ^ 15 ≤ (27 / 10 : ℝ) ^ 11 := by norm_num
              _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h27_lt_e.le 11
              _ = Real.exp 11 := by rw [← Real.exp_natCast_mul]; norm_num
          calc Real.exp (-11 : ℝ) = (Real.exp 11)⁻¹ := Real.exp_neg 11
            _ ≤ ((720 : ℝ) * (5 / 4 : ℝ) ^ 15)⁻¹ := inv_anti₀ (by positivity) h11_e
            _ = (1 / 720 : ℝ) * (4 / 5 : ℝ) ^ 15 := by norm_num
        have hexp_11M : Real.exp (-11 * (M : ℝ)) ≤ (1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (15 * M) := by
          rw [show (-11 * (M : ℝ)) = (M : ℕ) * (-11 : ℝ) by ring, Real.exp_natCast_mul,
            pow_mul (4 / 5 : ℝ) 15 M, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) h11_base M
        calc Real.exp (-18000 - 66000 * lam) ≤ Real.exp (-11 * (M : ℝ)) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ (1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (15 * M) := hexp_11M
          _ ≤ (1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m + M) := by gcongr
    have h2 : Real.exp (-20000 - 75000 * lam) ≤ (1 / 400 : ℝ) / ((m + M : ℕ) : ℝ) *
        (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M)) := by
      calc Real.exp (-20000 - 75000 * lam)
          ≤ Real.exp (-17 - lam + (-18000 - 66000 * lam)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-17 - lam) * Real.exp (-18000 - 66000 * lam) := Real.exp_add _ _
        _ ≤ ((1 / 400 : ℝ) / ((m + M : ℕ) : ℝ)) * ((1 / 720 : ℝ) ^ M * (4 / 5 : ℝ) ^ (m + M)) :=
              mul_le_mul hinv_sum h_lb (by positivity) (by positivity)
        _ ≤ ((1 / 400 : ℝ) / ((m + M : ℕ) : ℝ)) *
              (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M)) := by
              gcongr
    exact ⟨h1, h2⟩
  · have hm_le_24P : m + M ≤ 24 * P₂ := by
      dsimp only [m, m₀]
      rcases le_or_gt M 2 with hM2 | hM3
      · rw [max_eq_left (by linarith)]
        have hP3 : 2 ≤ P₂ := by linarith
        linarith
      · rw [max_eq_right (by linarith)]; linarith
    have hinv_lhs_ub : (10 * Real.exp 1 * ((m + M : ℕ) : ℝ) / (M : ℝ)) ^ M ≤ (2160 : ℝ) ^ P₂ := by
      have hPM_le : ((P₂ : ℝ) / (M : ℝ)) ^ M ≤ (Real.exp ((P₂ : ℝ) / (M : ℝ))) ^ M :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((P₂ : ℝ) / (M : ℝ))]) M
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hM_pos.ne'] at hPM_le
      have hexp_le_3 : Real.exp (P₂ : ℝ) ≤ (3 : ℝ) ^ P₂ := by
        calc Real.exp (P₂ : ℝ) = Real.exp ((P₂ : ℕ) * (1 : ℝ)) := by simp
          _ = (Real.exp 1) ^ P₂ := Real.exp_natCast_mul _ _
          _ ≤ (3 : ℝ) ^ P₂ := pow_le_pow_left₀ (by positivity) he_lt3.le P₂
      have hbase : 10 * Real.exp 1 * ((m + M : ℕ) : ℝ) / (M : ℝ) ≤ 720 * ((P₂ : ℝ) / (M : ℝ)) := by
        have h1 : ((m + M : ℕ) : ℝ) ≤ 24 * (P₂ : ℝ) := by exact_mod_cast hm_le_24P
        rw [mul_div_assoc', div_le_div_iff₀ hM_pos hM_pos]
        calc 10 * Real.exp 1 * ((m + M : ℕ) : ℝ) * (M : ℝ)
            ≤ 10 * 3 * (24 * (P₂ : ℝ)) * (M : ℝ) := by gcongr
          _ = 720 * (P₂ : ℝ) * (M : ℝ) := by ring
      have h720_le : (720 : ℝ) ^ M ≤ (720 : ℝ) ^ P₂ :=
        pow_le_pow_right₀ (by norm_num) hM_lt.le
      calc (10 * Real.exp 1 * ((m + M : ℕ) : ℝ) / (M : ℝ)) ^ M
          ≤ (720 * ((P₂ : ℝ) / (M : ℝ))) ^ M := pow_le_pow_left₀ (by positivity) hbase M
        _ = (720 : ℝ) ^ M * ((P₂ : ℝ) / (M : ℝ)) ^ M := mul_pow _ _ _
        _ ≤ (720 : ℝ) ^ P₂ * (3 : ℝ) ^ P₂ :=
              mul_le_mul h720_le (hPM_le.trans hexp_le_3) (by positivity) (by positivity)
        _ = (2160 : ℝ) ^ P₂ := by rw [← mul_pow]; norm_num
    have hpow_lhs : (1 / 2160 : ℝ) ^ P₂ ≤
        ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M := by
      rw [one_div, inv_pow, ← inv_div (10 * Real.exp 1 * ((m + M : ℕ) : ℝ)) (M : ℝ), inv_pow]
      exact inv_anti₀ (by positivity) hinv_lhs_ub
    have hm_exp_split : m + M ≤ 17 + 15 * P₂ := by
      dsimp only [m, m₀]
      rcases le_or_gt M 2 with hM2 | hM3
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
    have h45_split : (4 / 5 : ℝ) ^ 17 * ((4 / 5 : ℝ) ^ 15) ^ P₂ ≤ (4 / 5 : ℝ) ^ (m + M) := by
      rw [← pow_mul (4 / 5 : ℝ) 15 P₂, ← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_exp_split
    have h1 : (61000 : ℝ) * (2 : ℝ) ^ P₂ * (1 / 9 : ℝ) ^ m ≤
        (1 / 2 : ℝ) * (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M *
          (4 / 5 : ℝ) ^ (m + M)) :=
      (turan_vs_tail_margin_case_M_lt_P2 (M := M) (P₂ := P₂)).trans (by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (4 / 5 : ℝ) ^ 17 * ((1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15) ^ P₂
            = (1 / 2160 : ℝ) ^ P₂ * ((4 / 5 : ℝ) ^ 17 * ((4 / 5 : ℝ) ^ 15) ^ P₂) := by
                rw [mul_pow]; ring
          _ ≤ ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M) :=
                mul_le_mul hpow_lhs h45_split (by positivity) (by positivity))
    have h_lb : Real.exp (-200 - 100 * lam) ≤
        ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M) := by
      have h5 : Real.exp (-5 : ℝ) ≤ (4 / 5 : ℝ) ^ 17 := by
        have h5e : (5 / 4 : ℝ) ^ 17 ≤ Real.exp 5 := by
          calc (5 / 4 : ℝ) ^ 17 ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h27_lt_e.le 5
            _ = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
        calc Real.exp (-5 : ℝ) = (Real.exp 5)⁻¹ := Real.exp_neg 5
          _ ≤ ((5 / 4 : ℝ) ^ 17)⁻¹ := inv_anti₀ (by positivity) h5e
          _ = (4 / 5 : ℝ) ^ 17 := by norm_num
      have h12 : Real.exp (-12 : ℝ) ≤ (1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15 := by
        have h12e : (2160 : ℝ) * (5 / 4 : ℝ) ^ 15 ≤ Real.exp 12 := by
          calc (2160 : ℝ) * (5 / 4 : ℝ) ^ 15 ≤ (27 / 10 : ℝ) ^ 12 := by norm_num
            _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) h27_lt_e.le 12
            _ = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
        calc Real.exp (-12 : ℝ) = (Real.exp 12)⁻¹ := Real.exp_neg 12
          _ ≤ ((2160 : ℝ) * (5 / 4 : ℝ) ^ 15)⁻¹ := inv_anti₀ (by positivity) h12e
          _ = (1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15 := by norm_num
      calc Real.exp (-200 - 100 * lam)
          ≤ Real.exp ((-5 : ℝ) + (P₂ : ℕ) * (-12 : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-5 : ℝ) * (Real.exp (-12 : ℝ)) ^ P₂ := by rw [Real.exp_add, Real.exp_natCast_mul]
        _ ≤ (4 / 5 : ℝ) ^ 17 * ((1 / 2160 : ℝ) * (4 / 5 : ℝ) ^ 15) ^ P₂ :=
              mul_le_mul h5 (pow_le_pow_left₀ (by positivity) h12 P₂) (by positivity) (by positivity)
        _ = (1 / 2160 : ℝ) ^ P₂ * ((4 / 5 : ℝ) ^ 17 * ((4 / 5 : ℝ) ^ 15) ^ P₂) := by rw [mul_pow]; ring
        _ ≤ ((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M) :=
              mul_le_mul hpow_lhs h45_split (by positivity) (by positivity)
    have h2 : Real.exp (-20000 - 75000 * lam) ≤ (1 / 400 : ℝ) / ((m + M : ℕ) : ℝ) *
        (((M : ℝ) / (10 * Real.exp 1 * ((m + M : ℕ) : ℝ))) ^ M * (4 / 5 : ℝ) ^ (m + M)) := by
      calc Real.exp (-20000 - 75000 * lam)
          ≤ Real.exp (-17 - lam + (-200 - 100 * lam)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-17 - lam) * Real.exp (-200 - 100 * lam) := Real.exp_add _ _
        _ ≤ ((1 / 400 : ℝ) / ((m + M : ℕ) : ℝ)) * _ :=
              mul_le_mul hinv_sum h_lb (by positivity) (by positivity)
    exact ⟨h1, h2⟩

public lemma dirichlet_peeled_near_and_error {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {δ L : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 400)
    (y : ℝ) (hL_log : Real.log ((N : ℝ) * (|y| + 3)) ≤ L) :
    ∃ Z_near : Finset ℂ,
      (∀ ρ ∈ Z_near, ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) (10 * δ) ∧
        DirichletCharacter.LFunction ψ ρ = 0 ∧
        1 ≤ (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat ∧
        ‖((1 + δ : ℝ) : ℂ) + Complex.I * y - ρ‖ < 9 * δ) ∧
      (∀ ρ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + Complex.I * y) (5 / 12 : ℝ),
        DirichletCharacter.LFunction ψ ρ = 0 →
        ‖((1 + δ : ℝ) : ℂ) + Complex.I * y - ρ‖ < 9 * δ → ρ ∈ Z_near) ∧
      (∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
        740 * (δ * L) + 77) ∧
      ∀ k : ℕ, 15 ≤ k →
        ‖(δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
            iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
              DirichletCharacter.LFunction ψ w) (((1 + δ : ℝ) : ℂ) + Complex.I * y)) +
          ∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            ((δ : ℂ) / (((1 + δ : ℝ) : ℂ) + Complex.I * y - ρ)) ^ (k + 1)‖ ≤
          (17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k := by
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + Complex.I * (y : ℂ)
  have hs₀_eq : ((1 + δ : ℂ) + Complex.I * y) = s₀ := by dsimp only [s₀]; push_cast; rfl
  set Lψ : ℝ := Real.log ((N : ℝ) * (|y| + 3))
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hLψ_gt : (5 / 3 : ℝ) < Lψ :=
    lt_of_lt_of_le five_thirds_lt_log_six (Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg y]))
  have hLψ_pos : 0 < Lψ := by linarith
  have hL_pos : 0 < L := hLψ_pos.trans_le hL_log
  obtain ⟨Z_all, hZ_props, hZ_mem, hZ_full, hZ_bound⟩ :=
    dirichletL_peeled_iteratedDeriv_decomp hN2 hψ hδ_pos (by linarith : δ ≤ 1 / 30) y
  rw [hs₀_eq] at hZ_props hZ_mem hZ_bound
  set Z_near : Finset ℂ := Z_all.filter (fun ρ => ‖s₀ - ρ‖ < 9 * δ)
  set Z_far : Finset ℂ := Z_all.filter (fun ρ => 9 * δ ≤ ‖s₀ - ρ‖)
  have hdisj : Disjoint Z_near Z_far :=
    Finset.disjoint_filter.mpr fun ρ _ h1 h2 => not_le.mpr h1 h2
  have hunion : Z_near ∪ Z_far = Z_all := by
    ext ρ; simp only [Z_near, Z_far, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases lt_or_ge ‖s₀ - ρ‖ (9 * δ) with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h1⟩]
  have hZ_near_props : ∀ ρ ∈ Z_near, ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) (10 * δ) ∧
      DirichletCharacter.LFunction ψ ρ = 0 ∧
      1 ≤ (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat ∧
      ‖s₀ - ρ‖ < 9 * δ := fun ρ hρ => by
    have hm := Finset.mem_filter.mp hρ
    obtain ⟨_, hρ0, hord⟩ := hZ_props ρ hm.1
    refine ⟨?_, hρ0, hord, hm.2⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : ρ - ((1 : ℂ) + Complex.I * y) = (δ : ℂ) - (s₀ - ρ) := by
      dsimp only [s₀]; push_cast; ring
    calc ‖ρ - ((1 : ℂ) + Complex.I * y)‖ = ‖(δ : ℂ) - (s₀ - ρ)‖ := by rw [hdiff]
      _ ≤ ‖(δ : ℂ)‖ + ‖s₀ - ρ‖ := norm_sub_le _ _
      _ ≤ δ + 9 * δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]; gcongr; exact hm.2.le
      _ = 10 * δ := by ring
  have hZ_near_cnt : ∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤
      740 * (δ * L) + 77 := by
    have hbc := (dirichletL_bc_local_zero_density hN2 hψ y (by positivity : 0 < 10 * δ)
      (by linarith : 10 * δ ≤ 1 / 30) Z_near fun ρ hρ => ⟨(hZ_near_props ρ hρ).1, (hZ_near_props ρ hρ).2.1⟩).2
    calc ∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ)
        ≤ 74 * (10 * δ) * Lψ + 77 := hbc
      _ ≤ 740 * (δ * L) + 77 := by nlinarith [hδ_pos, hL_log]
  refine ⟨Z_near, hZ_near_props, fun ρ hρ_cb hρ0 hlt => ?_, hZ_near_cnt, fun k _ => ?_⟩
  · exact Finset.mem_filter.mpr ⟨hZ_mem ρ hρ_cb hρ0, hlt⟩
  · have hterm_mul : ∀ ρ ∈ Z_all,
        (δ : ℂ) ^ (k + 1) * (((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          (s₀ - ρ) ^ (-(k + 1 : ℤ))) =
        ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1) := fun ρ _ => by
      rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, div_pow]
      ring
    have hsplit : (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
            DirichletCharacter.LFunction ψ w) s₀) +
        ∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1) =
        (δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
            DirichletCharacter.LFunction ψ w) s₀ +
          ∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            (s₀ - ρ) ^ (-(k + 1 : ℤ))) -
        ∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1) := by
      rw [mul_add, Finset.mul_sum]
      have hsum_all : (∑ ρ ∈ Z_all, (δ : ℂ) ^ (k + 1) *
            (((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
              (s₀ - ρ) ^ (-(k + 1 : ℤ)))) =
          (∑ ρ ∈ Z_near, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1)) +
          ∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1) := by
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · exact Finset.sum_congr rfl fun ρ hρ => hterm_mul ρ (Finset.mem_filter.mp hρ).1
        · exact Finset.sum_congr rfl fun ρ hρ => hterm_mul ρ (Finset.mem_filter.mp hρ).1
      rw [hsum_all]; ring
    rw [hsplit]
    have h_tri := norm_sub_le
      ((δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
        iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
          DirichletCharacter.LFunction ψ w) s₀ +
        ∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          (s₀ - ρ) ^ (-(k + 1 : ℤ))))
      (∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
        ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1))
    have hcauchy_part : ‖(δ : ℂ) ^ (k + 1) * (((-1 : ℂ) ^ k / (Nat.factorial k : ℂ)) *
          iteratedDeriv k (fun w => -deriv (DirichletCharacter.LFunction ψ) w /
            DirichletCharacter.LFunction ψ w) s₀ +
          ∑ ρ ∈ Z_all, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            (s₀ - ρ) ^ (-(k + 1 : ℤ)))‖ ≤
        (108 * (δ * L) + 1) * (1 / 9 : ℝ) ^ k := by
      have hbc := hZ_bound k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hlog_inv : max 0 (Real.log (1 / (18 * δ * Lψ))) ≤ 1 / (30 * δ) := by
        refine max_le (by positivity) ?_
        have h_pos : 0 < 1 / (18 * δ * Lψ) := by positivity
        have h1 : Real.log (1 / (18 * δ * Lψ)) ≤ 1 / (18 * δ * Lψ) := by
          linarith [Real.log_le_sub_one_of_pos h_pos]
        exact h1.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith))
      have hk10 : ((k + 1 : ℕ) : ℝ) * ((18 / 5 : ℝ) * δ) ^ k ≤ (1 / 9 : ℝ) ^ k := by
        have hpow_100 : ((18 / 5 : ℝ) * δ) ^ k ≤ (1 / 100 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith : (18 / 5 : ℝ) * δ ≤ 1 / 100) k
        calc ((k + 1 : ℕ) : ℝ) * ((18 / 5 : ℝ) * δ) ^ k
            ≤ (10 : ℝ) ^ k * (1 / 100 : ℝ) ^ k :=
              mul_le_mul (nat_succ_le_ten_pow k) hpow_100 (by positivity) (by positivity)
          _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
          _ ≤ (1 / 9 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hmul_c : δ ^ (k + 1) * ((k + 1 : ℝ) * (30 * Lψ + 4 * max 0 (Real.log (1 / (18 * δ * Lψ)))) *
            (18 / 5 : ℝ) ^ (k + 1)) ≤ (108 * (δ * L) + 1) * (1 / 9 : ℝ) ^ k := by
        have hpow_eq : δ ^ (k + 1) * (18 / 5 : ℝ) ^ (k + 1) =
            ((18 / 5 : ℝ) * δ) * ((18 / 5 : ℝ) * δ) ^ k := by
          rw [← mul_pow, pow_succ']; ring
        have hmax_c : 4 * max 0 (Real.log (1 / (18 * δ * Lψ))) * ((18 / 5 : ℝ) * δ) ≤ 12 / 25 := by
          calc 4 * max 0 (Real.log (1 / (18 * δ * Lψ))) * ((18 / 5 : ℝ) * δ)
              ≤ 4 * (1 / (30 * δ)) * ((18 / 5 : ℝ) * δ) := by gcongr
            _ = 12 / 25 := by field_simp [hδ_pos.ne']; norm_num
        have hmain_c : 30 * Lψ * ((18 / 5 : ℝ) * δ) ≤ 108 * (δ * L) := by
          have h1 : 30 * Lψ * ((18 / 5 : ℝ) * δ) = 108 * (δ * Lψ) := by ring
          rw [h1]; gcongr
        calc δ ^ (k + 1) * ((k + 1 : ℝ) * (30 * Lψ + 4 * max 0 (Real.log (1 / (18 * δ * Lψ)))) *
              (18 / 5 : ℝ) ^ (k + 1))
            = (30 * Lψ * ((18 / 5 : ℝ) * δ) + 4 * max 0 (Real.log (1 / (18 * δ * Lψ))) * ((18 / 5 : ℝ) * δ)) *
                (((k + 1 : ℕ) : ℝ) * ((18 / 5 : ℝ) * δ) ^ k) := by
              rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
              calc δ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (30 * Lψ + 4 * max 0 (Real.log (1 / (18 * δ * Lψ)))) *
                    (18 / 5 : ℝ) ^ (k + 1))
                  = (30 * Lψ + 4 * max 0 (Real.log (1 / (18 * δ * Lψ)))) *
                      (δ ^ (k + 1) * (18 / 5 : ℝ) ^ (k + 1)) * ((k + 1 : ℕ) : ℝ) := by ring
                _ = _ := by rw [hpow_eq]; ring
          _ ≤ (108 * (δ * L) + 1) * (1 / 9 : ℝ) ^ k :=
              mul_le_mul (by linarith) hk10 (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left hbc (pow_nonneg hδ_pos.le _)).trans hmul_c
    have hfar_part : ‖∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
          ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
        (16400 * (δ * L) + 20) * (1 / 9 : ℝ) ^ k := by
      have h_local : ∀ r : ℝ, 0 < r → r ≤ 1 / 30 →
          ∑ ρ ∈ Z_all.filter (fun ρ => ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) r),
            ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤ 74 * r * L + 77 :=
        fun r hr0 hr30 => by
          have hbc := (dirichletL_bc_local_zero_density hN2 hψ y hr0 hr30
            (Z_all.filter (fun ρ => ρ ∈ Metric.closedBall ((1 : ℂ) + Complex.I * y) r))
            fun ρ hρ => by
              have hm := Finset.mem_filter.mp hρ
              exact ⟨hm.2, (hZ_props ρ hm.1).2.1⟩).2
          exact hbc.trans (by gcongr)
      have hdy := dyadic_annulus_zero_sum_le (δ := δ) (r_near := 9 * δ) (L := L) (y := y)
        hδ_pos (by linarith : δ ≤ 1 / 120) (by linarith : 3 * δ ≤ 9 * δ) hL_pos Z_all
        (fun ρ => ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ))
        (fun _ _ => Nat.cast_nonneg _) h_local (hZ_full.trans (by gcongr))
        (by linarith : 1 ≤ k)
      rw [hs₀_eq] at hdy
      have hnorm_sum : ‖∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
            ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1)‖ ≤
          ∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
            ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ρ _ => ?_)
        rw [norm_mul, Complex.norm_natCast, norm_pow]
      have h40_le : (40 * δ : ℝ) ^ k ≤ (1 / 9 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith : 40 * δ ≤ 1 / 9) k
      have h_eq9 : δ / (9 * δ) = 1 / 9 := by field_simp [hδ_pos.ne']
      have h19k : (1 / 9 : ℝ) ^ (k + 1) = (1 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := pow_succ' _ _
      have h40k : (40 * δ : ℝ) ^ (k + 1) = (40 * δ) * (40 * δ : ℝ) ^ k := pow_succ' _ _
      calc ‖∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) *
              ((δ : ℂ) / (s₀ - ρ)) ^ (k + 1)‖
          ≤ ∑ ρ ∈ Z_far, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) *
              ‖(δ : ℂ) / (s₀ - ρ)‖ ^ (k + 1) := hnorm_sum
        _ ≤ 350 * (9 * δ * L) * (δ / (9 * δ)) ^ (k + 1) + 154 * (δ / (9 * δ)) ^ (k + 1) +
              400 * L * (40 * δ) ^ (k + 1) := hdy
        _ = (350 * (δ * L) + 154 / 9) * (1 / 9 : ℝ) ^ k +
              16000 * (δ * L) * (40 * δ : ℝ) ^ k := by rw [h_eq9, h19k, h40k]; ring
        _ ≤ (350 * (δ * L) + 20) * (1 / 9 : ℝ) ^ k + 16000 * (δ * L) * (1 / 9 : ℝ) ^ k := by gcongr; norm_num
        _ ≤ (16400 * (δ * L) + 20) * (1 / 9 : ℝ) ^ k := by
              have h19nn : 0 ≤ (1 / 9 : ℝ) ^ k := by positivity
              nlinarith [mul_nonneg hδ_pos.le hL_pos.le]
    calc _ ≤ _ + _ := h_tri
      _ ≤ (108 * (δ * L) + 1) * (1 / 9 : ℝ) ^ k + (16400 * (δ * L) + 20) * (1 / 9 : ℝ) ^ k :=
            add_le_add hcauchy_part hfar_part
      _ ≤ (17000 * (δ * L) + 100) * (1 / 9 : ℝ) ^ k := by
            have h19nn : 0 ≤ (1 / 9 : ℝ) ^ k := by positivity
            nlinarith [mul_nonneg hδ_pos.le hL_pos.le]

#print axioms real_one_sub_pow_le
#print axioms nat_succ_le_ten_pow
#print axioms turan_lhs_exp_lower_bound
#print axioms dirichlet_peeled_near_and_error

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnMarginEngine
