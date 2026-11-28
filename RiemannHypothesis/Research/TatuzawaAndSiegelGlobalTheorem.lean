module

public import RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
public import RiemannHypothesis.Research.PrimeExBiquadraticProfileEngine
public import RiemannHypothesis.Research.PrimeExBiquadraticDehydrationEngine
public import RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticDehydrationEngine

@[expose] public section

/-!
# Global Tatuzawa (`1951`), Siegel's Theorem (`1935`), and `Q1-OBS` (`GRH57a` Module 2B-2)

Built on `EstermannTaylorAndHeckeEngine` (`GRH57a` 2A) and `PrimeExBiquadraticDehydrationEngine` (2B-1):
1. `tatuzawa_global_pairwise_exclusion`: for all `ε ∈ (0, 1/12)`, no two distinct real primitive
   characters can simultaneously violate `(1/2000) * ε * q^(-ε) < L(1, χ).re` (via Hecke +
   `GRH31` Page `1/383` + Estermann biquadratic lower bound).
2. `tatuzawa_global_at_most_one_exceptional_real_char` & `tatuzawa_global_hemisphere_real_axis_transfer`:
   at most one exceptional real primitive character for each `ε ∈ (0, 1/12)` with `#085` South-Pole
   real-axis & open-disk transfer.
3. `siegel_theorem_all_real_primitive_chars`: unconditional Siegel (1935) for all `ε > 0` and all
   real primitive characters (`q ≥ 2`).
4. `q1_obs_singleton_positivity_saturation`: formalizes `F_β(s) = (s - β)/(s - 1)` saturation.
-/

-- ============================================================================
-- SECTION 1: ELEMENTARY EXPONENTIAL HELPERS & GLOBAL TATUZAWA (1951)
-- ============================================================================

private lemma x_mul_exp_neg_le_exp_neg_one (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h1 : x ≤ Real.exp (x - 1) := by linarith [Real.add_one_le_exp (x - 1)]
  rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at h1
  calc x * Real.exp (-x)
      ≤ (Real.exp x * Real.exp (-1)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-1) := by
        rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  rw [Real.exp_neg, ← one_div]
  exact div_lt_div_of_pos_left zero_lt_one (by norm_num) h2e

private lemma tatuzawa_step1_hecke_fires {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12)
    {q : ℕ} (hq3 : 3 ≤ q) :
    (1 / 2000 : ℝ) * ε * (q : ℝ) ^ (-ε) < 1 / (100 * Real.log (3 * (q : ℝ))) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog3 : Real.log 3 < 11 / 10 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 3001 / 1000)).trans
      log_three_point_zero_zero_one_lt
  have hlog_q_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hlog3q_pos : 0 < Real.log (3 * (q : ℝ)) := Real.log_pos (by linarith)
  have hqrpow_le1 : (q : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hterm1 : ε * Real.log 3 * (q : ℝ) ^ (-ε) < 11 / 120 := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    calc ε * Real.log 3 * (q : ℝ) ^ (-ε)
        ≤ ε * Real.log 3 * 1 := mul_le_mul_of_nonneg_left hqrpow_le1 (by positivity)
      _ = ε * Real.log 3 := mul_one _
      _ < (1 / 12 : ℝ) * (11 / 10 : ℝ) := mul_lt_mul'' hε12 hlog3 hε0.le hlog3_pos.le
      _ = 11 / 120 := by norm_num
  have hterm2 : ε * Real.log (q : ℝ) * (q : ℝ) ^ (-ε) < 1 / 2 := by
    have hrp : (q : ℝ) ^ (-ε) = Real.exp (-(ε * Real.log (q : ℝ))) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_neg, mul_comm]
    rw [hrp]
    exact (x_mul_exp_neg_le_exp_neg_one (ε * Real.log (q : ℝ))).trans_lt exp_neg_one_lt_half
  have hprod_lt1 : (1 / 20 : ℝ) * ε * (q : ℝ) ^ (-ε) * Real.log (3 * (q : ℝ)) < 1 := by
    rw [Real.log_mul (by norm_num) hq_pos.ne']
    have heq : (1 / 20 : ℝ) * ε * (q : ℝ) ^ (-ε) * (Real.log 3 + Real.log (q : ℝ)) =
        (1 / 20 : ℝ) * (ε * Real.log 3 * (q : ℝ) ^ (-ε) +
          ε * Real.log (q : ℝ) * (q : ℝ) ^ (-ε)) := by ring
    rw [heq]
    linarith
  rw [lt_div_iff₀ (by positivity)]
  linarith

private lemma tatuzawa_est_numeric_contradiction
    {ε q₁R q₂R β₁ lam₁₂ : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12)
    (hq₁R : 3 ≤ q₁R) (hq₂R : 3 ≤ q₂R) (hβ₁_lt : β₁ < 1)
    (h1mβ₁_lt : 1 - β₁ < (1 / 400 : ℝ) * ε * q₁R ^ (-ε))
    (hlam_pos : 0 < lam₁₂)
    (hU_pos : 0 < ε * Real.log (q₁R * q₂R))
    (hlam_div_lt : lam₁₂ / (1 - β₁) <
      (383 / 4000000 : ℝ) * (ε * Real.log (q₁R * q₂R)) *
        (ε * Real.log (q₁R * q₂R) + 11 / 120) *
        Real.exp (-(ε * Real.log (q₁R * q₂R))))
    (hhalf_le : 1 / 2 ≤ lam₁₂ * (2 - β₁) ^
      (max 1 (Nat.ceil (Real.log (8 * (28000 * q₁R * q₂R)) / Real.log (4 / 3)))) /
      (1 - β₁)) :
    False := by
  set U : ℝ := ε * Real.log (q₁R * q₂R)
  set B₁₂ : ℝ := 28000 * q₁R * q₂R
  set M₁₂ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁₂) / Real.log (4 / 3)))
  have hM₁₂_le : (M₁₂ : ℝ) ≤ 1 + (7 / 2 : ℝ) * Real.log (224000 * (q₁R * q₂R)) := by
    have h8B_eq : 8 * B₁₂ = 224000 * (q₁R * q₂R) := by dsimp only [B₁₂]; ring
    have h8B_ge1 : 1 ≤ 8 * B₁₂ := by rw [h8B_eq]; nlinarith
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    by_cases hmax : 1 ≤ Nat.ceil (Real.log (8 * B₁₂) / Real.log (4 / 3))
    · dsimp only [M₁₂]
      rw [max_eq_right hmax]
      have hceil := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h8B_ge1) hlog43_pos.le)
      have hdiv_le : Real.log (8 * B₁₂) / Real.log (4 / 3 : ℝ) ≤ (7 / 2 : ℝ) * Real.log (8 * B₁₂) := by
        calc Real.log (8 * B₁₂) / Real.log (4 / 3 : ℝ)
            ≤ Real.log (8 * B₁₂) / (2 / 7 : ℝ) :=
              div_le_div_of_nonneg_left (Real.log_nonneg h8B_ge1) (by norm_num) two_sevenths_lt_log_four_thirds.le
          _ = (7 / 2 : ℝ) * Real.log (8 * B₁₂) := by ring
      have hle_B : (Nat.ceil (Real.log (8 * B₁₂) / Real.log (4 / 3)) : ℝ) ≤
          1 + (7 / 2 : ℝ) * Real.log (8 * B₁₂) := by linarith
      rw [← h8B_eq]
      exact hle_B
    · dsimp only [M₁₂]; rw [max_eq_left (Nat.le_of_not_ge hmax), Nat.cast_one]
      have hq12_ge1 : (1 : ℝ) ≤ q₁R * q₂R :=
        one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      have hlog_nn : 0 ≤ Real.log (224000 * (q₁R * q₂R)) := Real.log_nonneg (by linarith)
      linarith
  have h1mβ₁_cap : 1 - β₁ < 1 / 4800 := by
    have hq₁_rpow_le1 : q₁R ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc 1 - β₁ < (1 / 400 : ℝ) * ε * q₁R ^ (-ε) := h1mβ₁_lt
      _ ≤ (1 / 400 : ℝ) * ε * 1 := mul_le_mul_of_nonneg_left hq₁_rpow_le1 (by positivity)
      _ < (1 / 400 : ℝ) * (1 / 12) * 1 := by gcongr
      _ = 1 / 4800 := by norm_num
  have h1mβ₁_eps : 1 - β₁ ≤ (1 / 400 : ℝ) * ε := by
    have hq₁_rpow_le1 : q₁R ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    calc 1 - β₁ ≤ (1 / 400 : ℝ) * ε * q₁R ^ (-ε) := h1mβ₁_lt.le
      _ ≤ (1 / 400 : ℝ) * ε * 1 := mul_le_mul_of_nonneg_left hq₁_rpow_le1 (by positivity)
      _ = (1 / 400 : ℝ) * ε := mul_one _
  have hpow_lt : (2 - β₁) ^ M₁₂ < 3 * Real.exp ((1 / 100 : ℝ) * U) := by
    have hlog224 : Real.log (224000 : ℝ) < 126 / 10 := by
      have hlt : (224000 : ℝ) < (2 : ℝ) ^ 18 := by norm_num
      have hlog := Real.log_lt_log (by norm_num) hlt
      rw [Real.log_pow, Nat.cast_ofNat] at hlog
      linarith [log_two_lt_seven_tenths]
    have hconst_exp : (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) / 4800 < 1 := by linarith
    have hexp_M : (M₁₂ : ℝ) * (1 - β₁) < 1 + (1 / 100 : ℝ) * U := by
      have h1 : (M₁₂ : ℝ) * (1 - β₁) ≤
          (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) * (1 - β₁) +
          ((7 / 2 : ℝ) * Real.log (q₁R * q₂R)) * (1 - β₁) := by
        rw [Real.log_mul (by norm_num) (by positivity)] at hM₁₂_le
        have hmul := mul_le_mul_of_nonneg_right hM₁₂_le (by linarith : 0 ≤ 1 - β₁)
        linarith
      have h2 : (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) * (1 - β₁) < 1 := by
        have hpos_c : 0 < 1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ) := by
          have : 0 ≤ Real.log (224000 : ℝ) := Real.log_nonneg (by norm_num); positivity
        calc (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) * (1 - β₁)
            < (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) * (1 / 4800) := mul_lt_mul_of_pos_left h1mβ₁_cap hpos_c
          _ = (1 + (7 / 2 : ℝ) * Real.log (224000 : ℝ)) / 4800 := by ring
          _ < 1 := hconst_exp
      have h3 : ((7 / 2 : ℝ) * Real.log (q₁R * q₂R)) * (1 - β₁) ≤ (1 / 100 : ℝ) * U := by
        have hlog12_nn : 0 ≤ Real.log (q₁R * q₂R) :=
          Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
        calc ((7 / 2 : ℝ) * Real.log (q₁R * q₂R)) * (1 - β₁)
            ≤ ((7 / 2 : ℝ) * Real.log (q₁R * q₂R)) * ((1 / 400 : ℝ) * ε) :=
              mul_le_mul_of_nonneg_left h1mβ₁_eps (by positivity)
          _ = (7 / 800 : ℝ) * U := by dsimp only [U]; ring
          _ ≤ (1 / 100 : ℝ) * U := by linarith
      linarith
    have hexp1_3 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (2 - β₁) ^ M₁₂ ≤ (Real.exp (1 - β₁)) ^ M₁₂ :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (1 - β₁)]) M₁₂
      _ = Real.exp ((M₁₂ : ℝ) * (1 - β₁)) := by rw [← Real.exp_natCast_mul, mul_comm]
      _ < Real.exp (1 + (1 / 100 : ℝ) * U) := Real.exp_lt_exp.mpr hexp_M
      _ = Real.exp 1 * Real.exp ((1 / 100 : ℝ) * U) := Real.exp_add 1 _
      _ < 3 * Real.exp ((1 / 100 : ℝ) * U) := mul_lt_mul_of_pos_right hexp1_3 (Real.exp_pos _)
  have hfinal : lam₁₂ * (2 - β₁) ^ M₁₂ / (1 - β₁) < 1 / 2 := by
    have h1 : lam₁₂ * (2 - β₁) ^ M₁₂ / (1 - β₁) <
        ((383 / 4000000 : ℝ) * U * (U + 11 / 120) * Real.exp (-U)) *
          (3 * Real.exp ((1 / 100 : ℝ) * U)) := by
      rw [mul_div_right_comm]
      exact mul_lt_mul'' hlam_div_lt hpow_lt (div_nonneg hlam_pos.le (sub_pos.mpr hβ₁_lt).le)
        (pow_nonneg (by linarith) M₁₂)
    have hU920 : U * Real.exp (-(9 / 20 : ℝ) * U) < 10 / 9 := by
      have heq : U * Real.exp (-(9 / 20 : ℝ) * U) =
          (20 / 9 : ℝ) * (((9 / 20 : ℝ) * U) * Real.exp (-((9 / 20 : ℝ) * U))) := by ring
      rw [heq]
      calc (20 / 9 : ℝ) * (((9 / 20 : ℝ) * U) * Real.exp (-((9 / 20 : ℝ) * U)))
          ≤ (20 / 9 : ℝ) * Real.exp (-1) := by gcongr; exact x_mul_exp_neg_le_exp_neg_one _
        _ < (20 / 9 : ℝ) * (1 / 2) := by gcongr; exact exp_neg_one_lt_half
        _ = 10 / 9 := by norm_num
    have hU2_920 : (U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U) < 10 / 9 + 11 / 120 := by
      have hexp_le1 : Real.exp (-(9 / 20 : ℝ) * U) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have heq : (U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U) =
          U * Real.exp (-(9 / 20 : ℝ) * U) + (11 / 120) * Real.exp (-(9 / 20 : ℝ) * U) := by ring
      rw [heq]
      linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 11 / 120) hexp_le1]
    have hexp_9100 : Real.exp (-(9 / 100 : ℝ) * U) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hsplit : ((383 / 4000000 : ℝ) * U * (U + 11 / 120) * Real.exp (-U)) *
          (3 * Real.exp ((1 / 100 : ℝ) * U)) =
        (1149 / 4000000 : ℝ) * (U * Real.exp (-(9 / 20 : ℝ) * U)) *
          ((U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U)) * Real.exp (-(9 / 100 : ℝ) * U) := by
      have hexp_id : Real.exp (-U) * Real.exp ((1 / 100 : ℝ) * U) =
          Real.exp (-(9 / 20 : ℝ) * U) * Real.exp (-(9 / 20 : ℝ) * U) *
            Real.exp (-(9 / 100 : ℝ) * U) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc ((383 / 4000000 : ℝ) * U * (U + 11 / 120) * Real.exp (-U)) *
              (3 * Real.exp ((1 / 100 : ℝ) * U))
          = (1149 / 4000000 : ℝ) * U * (U + 11 / 120) *
              (Real.exp (-U) * Real.exp ((1 / 100 : ℝ) * U)) := by ring
        _ = (1149 / 4000000 : ℝ) * U * (U + 11 / 120) *
              (Real.exp (-(9 / 20 : ℝ) * U) * Real.exp (-(9 / 20 : ℝ) * U) *
                Real.exp (-(9 / 100 : ℝ) * U)) := by rw [hexp_id]
        _ = (1149 / 4000000 : ℝ) * (U * Real.exp (-(9 / 20 : ℝ) * U)) *
              ((U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U)) *
                Real.exp (-(9 / 100 : ℝ) * U) := by ring
    have hbound : (1149 / 4000000 : ℝ) * (U * Real.exp (-(9 / 20 : ℝ) * U)) *
          ((U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U)) * Real.exp (-(9 / 100 : ℝ) * U) <
        1 / 2 := by
      have hnn1 : 0 ≤ U * Real.exp (-(9 / 20 : ℝ) * U) := by positivity
      have hnn2 : 0 ≤ (U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U) := by positivity
      calc (1149 / 4000000 : ℝ) * (U * Real.exp (-(9 / 20 : ℝ) * U)) *
              ((U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U)) * Real.exp (-(9 / 100 : ℝ) * U)
          ≤ (1149 / 4000000 : ℝ) * (U * Real.exp (-(9 / 20 : ℝ) * U)) *
              ((U + 11 / 120) * Real.exp (-(9 / 20 : ℝ) * U)) * 1 := by gcongr
        _ < (1149 / 4000000 : ℝ) * (10 / 9 : ℝ) * (10 / 9 + 11 / 120) * 1 := by gcongr
        _ < 1 / 2 := by norm_num
    have hlt_prod := h1.trans_eq hsplit
    exact hlt_prod.trans hbound
  linarith

private lemma tatuzawa_global_pairwise_exclusion_le
    {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) (hle : q₁ ≤ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : q₁ = q₂ → ¬ HEq χ₁ χ₂)
    (hL₁ : (DirichletCharacter.LFunction χ₁ 1).re ≤ (1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε))
    (hL₂ : (DirichletCharacter.LFunction χ₂ 1).re ≤ (1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) :
    False := by
  have h₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hq₁ h₁p
  have h₂_ne1 : χ₂ ≠ 1 := ne_one_of_isPrimitive_two_le hq₂ h₂p
  have hψ_ne1 : DirichletCharacter.mul χ₁ χ₂ ≠ 1 :=
    mul_ne_one_of_distinct_real_primitive h₁p h₂p h₂2 hdist
  obtain ⟨hq₁3, hlog3q₁⟩ := three_le_of_char_ne_one h₁_ne1
  obtain ⟨hq₂3, _⟩ := three_le_of_char_ne_one h₂_ne1
  have hq₁R : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁3
  have hq₂R : (3 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂3
  have hq₁₂R : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by linarith
  have hNe_lcm : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  set ψ := DirichletCharacter.mul χ₁ χ₂
  have hψ2 : ψ ^ 2 = 1 := by
    dsimp only [ψ, DirichletCharacter.mul]
    rw [mul_pow, ← map_pow, ← map_pow, h₁2, h₂2, map_one, map_one, one_mul]
  -- Step 1: Hecke fires on both χ₁ and χ₂
  have hh₁ := effective_hecke_real_zero_and_bracket h₁_ne1 h₁2
  have hh₂ := effective_hecke_real_zero_and_bracket h₂_ne1 h₂2
  obtain ⟨β₁, hβ₁_lo, hβ₁_lt, hz₁⟩ := hh₁.1 (hL₁.trans_lt (tatuzawa_step1_hecke_fires hε0 hε12 hq₁3))
  obtain ⟨β₂, hβ₂_lo, hβ₂_lt, hz₂⟩ := hh₂.1 (hL₂.trans_lt (tatuzawa_step1_hecke_fires hε0 hε12 hq₂3))
  have h1mβ₁_lt : 1 - β₁ < (1 / 400 : ℝ) * ε * (q₁ : ℝ) ^ (-ε) := by
    have hbr := (hh₁.2 β₁ hβ₁_lo.le hβ₁_lt hz₁).2
    linarith
  have h1mβ₂_lt : 1 - β₂ < (1 / 400 : ℝ) * ε * (q₂ : ℝ) ^ (-ε) := by
    have hbr := (hh₂.2 β₂ hβ₂_lo.le hβ₂_lt hz₂).2
    linarith
  -- Step 2: GRH31 Page captures β₂
  have hlog12_pos : 0 < Real.log ((q₁ : ℝ) * (q₂ : ℝ)) := Real.log_pos (by nlinarith)
  have hlog12_le : Real.log ((q₁ : ℝ) * (q₂ : ℝ)) ≤ 2 * Real.log (q₂ : ℝ) := by
    calc Real.log ((q₁ : ℝ) * (q₂ : ℝ)) ≤ Real.log ((q₂ : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (q₂ : ℝ) := by rw [Real.log_pow]; norm_num
  have hβ₂_page : 1 - (1 / 383 : ℝ) / Real.log ((q₁ : ℝ) * (q₂ : ℝ)) ≤ β₂ := by
    have h1m_pos : 0 ≤ 1 - β₂ := by linarith
    have hprod_lt : 383 * (1 - β₂) * Real.log ((q₁ : ℝ) * (q₂ : ℝ)) < 1 := by
      have hlogq₂_pos : 0 < Real.log (q₂ : ℝ) := Real.log_pos (by linarith)
      have hqr_nn : 0 ≤ (q₂ : ℝ) ^ (-ε) := Real.rpow_nonneg hq₂_pos.le _
      have hrp : (q₂ : ℝ) ^ (-ε) = Real.exp (-(ε * Real.log (q₂ : ℝ))) := by
        rw [Real.rpow_def_of_pos hq₂_pos, mul_neg, mul_comm]
      calc 383 * (1 - β₂) * Real.log ((q₁ : ℝ) * (q₂ : ℝ))
          ≤ 383 * ((1 / 400 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) * (2 * Real.log (q₂ : ℝ)) := by gcongr
        _ = (383 / 200 : ℝ) * ((ε * Real.log (q₂ : ℝ)) * Real.exp (-(ε * Real.log (q₂ : ℝ)))) := by
            rw [hrp]; ring
        _ ≤ (383 / 200 : ℝ) * Real.exp (-1) := by
            gcongr; exact x_mul_exp_neg_le_exp_neg_one _
        _ < (383 / 200 : ℝ) * (1 / 2) := by gcongr; exact exp_neg_one_lt_half
        _ < 1 := by norm_num
    rw [sub_le_comm, le_div_iff₀ hlog12_pos]
    linarith
  -- Step 3: GRH31 Page exclusion pushes β₁ outside the Page window
  have hβ₁_out : β₁ < 1 - (1 / 383 : ℝ) / Real.log ((q₁ : ℝ) * (q₂ : ℝ)) := by
    by_contra hle_page
    exact universal_page_two_conductor_siegel_uniqueness hq₁ hq₂ h₁p h₂p h₁2 h₂2 hdist
      (not_lt.mp hle_page) hβ₁_lt hβ₂_page hβ₂_lt hz₁ hz₂
  have hinv_β₁ : 1 / (1 - β₁) < 383 * Real.log ((q₁ : ℝ) * (q₂ : ℝ)) := by
    have h1 : (1 / 383 : ℝ) / Real.log ((q₁ : ℝ) * (q₂ : ℝ)) < 1 - β₁ := by linarith
    rw [div_lt_iff₀ hlog12_pos] at h1
    rw [div_lt_iff₀ (by linarith : 0 < 1 - β₁)]
    linarith
  -- Step 4: Estermann biquadratic lower bound at s = β₁ yields 1/2 ≤ ... < 1/2
  have h78 : (7 / 8 : ℝ) ≤ β₁ := by
    have : 1 / (20 * Real.log (3 * (q₁ : ℝ))) < 1 / 40 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
    linarith
  have hest := estermann_biquadratic_lower_bound h₁_ne1 h₂_ne1 hψ_ne1 h₁2 h₂2 h78 hβ₁_lt
  simp only [hz₁, mul_zero, zero_mul, Complex.zero_re] at hest
  set lam₁₂ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re *
    (DirichletCharacter.LFunction χ₂ 1).re * (DirichletCharacter.LFunction ψ 1).re
  set B₁₂ : ℝ := 28000 * (q₁ : ℝ) * (q₂ : ℝ)
  set M₁₂ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁₂) / Real.log (4 / 3)))
  have hhalf_le : 1 / 2 ≤ lam₁₂ * (2 - β₁) ^ M₁₂ / (1 - β₁) := by
    dsimp only [lam₁₂, B₁₂, M₁₂] at hest ⊢; linarith
  set U : ℝ := ε * Real.log ((q₁ : ℝ) * (q₂ : ℝ))
  have hU_pos : 0 < U := mul_pos hε0 hlog12_pos
  have hL1_pos := LFunction_apply_one_re_pos h₁_ne1 h₁2
  have hL2_pos := LFunction_apply_one_re_pos h₂_ne1 h₂2
  have hLψ_pos := LFunction_apply_one_re_pos hψ_ne1 hψ2
  have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂))
      (Nat.lcm_dvd (Nat.dvd_mul_right q₁ q₂) (Nat.dvd_mul_left q₂ q₁))
  have hlcm_pos : (0 : ℝ) < (Nat.lcm q₁ q₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hLψ_bd : (DirichletCharacter.LFunction ψ 1).re ≤ Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) :=
    (LFunction_norm_le_log_at_one hψ_ne1).2.trans (Real.log_le_log (by positivity) (by linarith))
  have hlog3_lt : Real.log 3 < 11 / 10 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 3001 / 1000)).trans
      log_three_point_zero_zero_one_lt
  have hεlog3p : ε * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) < U + 11 / 120 := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hε3 : ε * Real.log 3 < 11 / 120 := by
      have : ε * Real.log 3 < (1 / 12 : ℝ) * (11 / 10 : ℝ) :=
        mul_lt_mul'' hε12 hlog3_lt hε0.le (Real.log_pos (by norm_num)).le
      linarith
    linarith [show ε * (Real.log 3 + Real.log ((q₁ : ℝ) * (q₂ : ℝ))) = ε * Real.log 3 + U by
      dsimp only [U]; ring]
  have hqr_prod : (q₁ : ℝ) ^ (-ε) * (q₂ : ℝ) ^ (-ε) = Real.exp (-U) := by
    rw [← Real.mul_rpow hq₁_pos.le hq₂_pos.le, Real.rpow_def_of_pos (mul_pos hq₁_pos hq₂_pos)]
    congr 1; dsimp only [U]; ring
  have hlam_div_lt : lam₁₂ / (1 - β₁) <
      (383 / 4000000 : ℝ) * U * (U + 11 / 120) * Real.exp (-U) := by
    have hlam_pos : 0 < lam₁₂ := by dsimp only [lam₁₂]; positivity
    have h1 : lam₁₂ * (1 / (1 - β₁)) ≤
        ((1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε)) * ((1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) *
          Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) * (1 / (1 - β₁)) := by
      dsimp only [lam₁₂]; gcongr
    have h2 : ((1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε)) * ((1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) *
          Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) * (1 / (1 - β₁)) <
        ((1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε)) * ((1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) *
          Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) * (383 * Real.log ((q₁ : ℝ) * (q₂ : ℝ))) := by
      have hc_pos : 0 < ((1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε)) *
          ((1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
        have : 0 < Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := Real.log_pos (by nlinarith)
        positivity
      exact mul_lt_mul_of_pos_left hinv_β₁ hc_pos
    have heq2 : ((1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε)) * ((1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) *
          Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) * (383 * Real.log ((q₁ : ℝ) * (q₂ : ℝ))) =
        (383 / 4000000 : ℝ) * U * (ε * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ)))) * Real.exp (-U) := by
      rw [← hqr_prod]; dsimp only [U]; ring
    have h3 : (383 / 4000000 : ℝ) * U * (ε * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ)))) * Real.exp (-U) <
        (383 / 4000000 : ℝ) * U * (U + 11 / 120) * Real.exp (-U) := by gcongr
    rw [div_eq_mul_inv, ← one_div]
    linarith [h1.trans_lt (h2.trans_eq heq2 |>.trans h3)]
  exact tatuzawa_est_numeric_contradiction hε0 hε12 hq₁R hq₂R hβ₁_lt h1mβ₁_lt
    (by dsimp only [lam₁₂]; positivity) hU_pos hlam_div_lt hhalf_le

public theorem tatuzawa_global_pairwise_exclusion
    {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12)
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive)
    (h₁2 : χ₁ ^ 2 = 1) (h₂2 : χ₂ ^ 2 = 1)
    (hdist : q₁ = q₂ → ¬ HEq χ₁ χ₂)
    (hL₁ : (DirichletCharacter.LFunction χ₁ 1).re ≤ (1 / 2000 : ℝ) * ε * (q₁ : ℝ) ^ (-ε))
    (hL₂ : (DirichletCharacter.LFunction χ₂ 1).re ≤ (1 / 2000 : ℝ) * ε * (q₂ : ℝ) ^ (-ε)) :
    False := by
  rcases le_total q₁ q₂ with hle | hle
  · exact tatuzawa_global_pairwise_exclusion_le hε0 hε12 hq₁ hq₂ hle h₁p h₂p h₁2 h₂2 hdist hL₁ hL₂
  · exact tatuzawa_global_pairwise_exclusion_le hε0 hε12 hq₂ hq₁ hle h₂p h₁p h₂2 h₁2
      (fun h heq => hdist h.symm heq.symm) hL₂ hL₁

private lemma strip_width_lt_hecke_threshold {ε : ℝ} (hε0 : 0 < ε) (hε12 : ε < 1 / 12)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) :
    (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 <
      1 / (20 * Real.log (3 * (q : ℝ))) := by
  have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hq hp
  obtain ⟨hq3, hL2⟩ := three_le_of_char_ne_one hχ_ne1
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_rpow : (q : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hL_pos : 0 < Real.log (3 * (q : ℝ)) := by linarith
  have hnum_lt : (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) < 1 / 20 * Real.log (3 * (q : ℝ)) := by
    calc (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε)
        ≤ (1 / 58000 : ℝ) * ε * 1 := mul_le_mul_of_nonneg_left hq_rpow (by positivity)
      _ < (1 / 58000 : ℝ) * (1 / 12) * 1 := by gcongr
      _ < (1 / 20 : ℝ) * 2 := by norm_num
      _ < (1 / 20 : ℝ) * Real.log (3 * (q : ℝ)) := by gcongr
  rw [div_lt_div_iff₀ (sq_pos_of_pos hL_pos) (by positivity)]
  nlinarith [sq_pos_of_pos hL_pos]

public theorem tatuzawa_global_at_most_one_exceptional_real_char :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 12 →
      ∃ q₀ : ℕ, ∃ χ₀ : DirichletCharacter ℂ q₀,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
          χ.IsPrimitive → χ ^ 2 = 1 → (q = q₀ → ¬ HEq χ χ₀) →
            (1 / 2000 : ℝ) * ε * (q : ℝ) ^ (-ε) < (DirichletCharacter.LFunction χ 1).re ∧
            ∀ β : ℝ,
              1 - (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 ≤ β →
              β < 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  intro ε hε0 hε12
  have h_excl_beta : ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
      χ.IsPrimitive → χ ^ 2 = 1 →
      (1 / 2000 : ℝ) * ε * (q : ℝ) ^ (-ε) < (DirichletCharacter.LFunction χ 1).re →
      ∀ β : ℝ,
        1 - (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 ≤ β →
        β < 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
    intro q _ hq χ hp h2 hL_gt β hβ_lo hβ_lt hz
    have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hq hp
    have hL_pos : 0 < Real.log (3 * (q : ℝ)) := by linarith [(three_le_of_char_ne_one hχ_ne1).2]
    have hw_lt := strip_width_lt_hecke_threshold hε0 hε12 hq hp
    have h1m_le : 1 - 1 / (20 * Real.log (3 * (q : ℝ))) ≤ β := by linarith
    have hbr := ((effective_hecke_real_zero_and_bracket hχ_ne1 h2).2 β h1m_le hβ_lt hz).1
    have h_lt : (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 <
        (DirichletCharacter.LFunction χ 1).re / (29 * (Real.log (3 * (q : ℝ))) ^ 2) := by
      have heq : (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 =
          ((1 / 2000 : ℝ) * ε * (q : ℝ) ^ (-ε)) / (29 * (Real.log (3 * (q : ℝ))) ^ 2) := by ring
      rw [heq]
      exact div_lt_div_of_pos_right hL_gt (by positivity)
    linarith
  by_cases hex : ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀),
      2 ≤ q₀ ∧ χ₀.IsPrimitive ∧ χ₀ ^ 2 = 1 ∧
      (DirichletCharacter.LFunction χ₀ 1).re ≤ (1 / 2000 : ℝ) * ε * (q₀ : ℝ) ^ (-ε)
  · obtain ⟨q₀, _, χ₀, hq₀, h₀p, h₀2, hL₀⟩ := hex
    refine ⟨q₀, χ₀, fun {q} _ hq {χ} hp h2 hdist => ?_⟩
    have hL_gt : (1 / 2000 : ℝ) * ε * (q : ℝ) ^ (-ε) < (DirichletCharacter.LFunction χ 1).re := by
      by_contra hle
      exact tatuzawa_global_pairwise_exclusion hε0 hε12 hq hq₀ hp h₀p h2 h₀2 hdist (not_lt.mp hle) hL₀
    exact ⟨hL_gt, h_excl_beta hq hp h2 hL_gt⟩
  · push Not at hex
    refine ⟨2, (1 : DirichletCharacter ℂ 2), fun {q} hNe hq {χ} hp h2 _ => ?_⟩
    have hL_gt := hex q hNe χ hq hp h2
    exact ⟨hL_gt, h_excl_beta hq hp h2 hL_gt⟩

private lemma generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {u : ℂ} (hu : ‖u‖ < 1)
    (hL : DirichletCharacter.LFunction χ (1 / (1 - u)) ≠ 0) :
    generalCharUnitDiskH N χ u ≠ 0 := by
  have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
  obtain ⟨⟨_, hs0, _⟩, _, _, _, _⟩ := mobius_crescent_exact hu1
  set s : ℂ := 1 / (1 - u)
  have hcomp_ne : DirichletCharacter.completedLFunction χ s ≠ 0 := fun h0 => by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h0, zero_div] at hL
    exact hL rfl
  have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by linarith)))
  unfold generalCharUnitDiskH
  rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
  exact mul_ne_zero hpow_ne hcomp_ne

public theorem tatuzawa_global_hemisphere_real_axis_transfer :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 12 →
      ∃ q₀ : ℕ, ∃ χ₀ : DirichletCharacter ℂ q₀,
        ∀ {q : ℕ} [NeZero q], 2 ≤ q → ∀ {χ : DirichletCharacter ℂ q},
          χ.IsPrimitive → χ ^ 2 = 1 → (q = q₀ → ¬ HEq χ χ₀) →
            (∀ r : ℝ,
              -((1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2) ≤ r →
              r < 1 → generalCharUnitDiskH q χ (r : ℂ) ≠ 0) ∧
            (∀ u ∈ Metric.ball (0 : ℂ)
              (min (1 / (18732 * Real.log (4 * (q : ℝ))))
                ((1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2)),
              generalCharUnitDiskH q χ u ≠ 0) := by
  intro ε hε0 hε12
  obtain ⟨q₀, χ₀, hTat⟩ := tatuzawa_global_at_most_one_exceptional_real_char ε hε0 hε12
  refine ⟨q₀, χ₀, fun {q} _ hq {χ} hp h2 hdist => ?_⟩
  have hχ_ne1 : χ ≠ 1 := ne_one_of_isPrimitive_two_le hq hp
  have hw_lt1 : (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 < 1 / 2 := by
    have h1 := strip_width_lt_hecke_threshold hε0 hε12 hq hp
    have hL2 := (three_le_of_char_ne_one hχ_ne1).2
    have : 1 / (20 * Real.log (3 * (q : ℝ))) < 1 / 2 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num) (by linarith)
    linarith
  have h_real_seg : ∀ r : ℝ,
      -((1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2) ≤ r →
      r < 1 → generalCharUnitDiskH q χ (r : ℂ) ≠ 0 := by
    intro r hr_lo hr_lt
    have hu_lt1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, hr_lt⟩
    have hsC : (1 : ℂ) / (1 - (r : ℂ)) = ((1 / (1 - r) : ℝ) : ℂ) := by push_cast; rfl
    by_cases hr0 : 0 ≤ r
    · have hs_ge1 : 1 ≤ (1 / (1 - (r : ℂ))).re := by
        rw [hsC, Complex.ofReal_re, le_div_iff₀ (by linarith)]; linarith
      exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hq hp hu_lt1
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hs_ge1)
    · have hr_neg : r < 0 := not_le.mp hr0
      set β : ℝ := 1 / (1 - r)
      have h1mβ_lt : 1 - β < (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 := by
        have h1eq : 1 - β = (-r) / (1 - r) := by
          dsimp only [β]; field_simp [show 1 - r ≠ 0 by linarith]; ring
        have hdiv : (-r) / (1 - r) < -r := div_lt_self (by linarith) (by linarith)
        linarith
      have hβ_lt : β < 1 := by dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
      have hL_ne := (hTat hq hp h2 hdist).2 β (by linarith) hβ_lt
      rw [← hsC] at hL_ne
      exact generalCharUnitDiskH_ne_zero_of_LFunction_ne_zero hq hp hu_lt1 hL_ne
  refine ⟨h_real_seg, fun u hu => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hu_off : u ∈ Metric.ball (0 : ℂ) (1 / (18732 * Real.log (4 * (q : ℝ)))) := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hu (min_le_left _ _)
  have hu_tat : ‖u‖ < (1 / 58000 : ℝ) * ε * (q : ℝ) ^ (-ε) / (Real.log (3 * (q : ℝ))) ^ 2 :=
    lt_of_lt_of_le hu (min_le_right _ _)
  by_cases him : u.im = 0
  · have hu_eq : u = (u.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hu_eq, Complex.norm_real, Real.norm_eq_abs] at hu_tat
    rw [hu_eq]
    exact h_real_seg u.re (by linarith [(abs_lt.mp hu_tat).1]) (by linarith [(abs_lt.mp hu_tat).2])
  · exact (generalCharUnitDiskH_real_hemisphere_off_real_and_siegel_disk hq hp h2 hχ_ne1).1 u hu_off him

-- ============================================================================
-- SECTION 2: SIEGEL'S THEOREM (1935) & `Q1-OBS` SATURATION
-- ============================================================================

private lemma siegel_tatuzawa_non_exceptional {ε ε' : ℝ} (hε : 0 < ε) (hε'_pos : 0 < ε')
    (hε'_half : ε' ≤ ε / 2) {q : ℕ} (hq : 2 ≤ q) :
    let C_tat : ℝ := (1 / 58000 : ℝ) * ε' * ε ^ 2 / (16 * (3 : ℝ) ^ (ε / 2))
    C_tat * (q : ℝ) ^ (-ε) ≤
      (1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε') / (Real.log (3 * (q : ℝ))) ^ 2 ∧
    C_tat * (q : ℝ) ^ (-ε) ≤ (1 / 2000 : ℝ) * ε' * (q : ℝ) ^ (-ε') := by
  intro C_tat
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_sq_le : (Real.log (3 * (q : ℝ))) ^ 2 ≤
      (16 / ε ^ 2) * (3 : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) := by
    have h1 : Real.log (3 * (q : ℝ)) ≤ (4 / ε) * (3 : ℝ) ^ (ε / 4) * (q : ℝ) ^ (ε / 4) := by
      have h := Real.log_le_rpow_div (by positivity : 0 ≤ 3 * (q : ℝ)) (by linarith : 0 < ε / 4)
      rw [Real.mul_rpow (by norm_num) hq_pos.le] at h
      linarith [show (3 : ℝ) ^ (ε / 4) * (q : ℝ) ^ (ε / 4) / (ε / 4) =
        (4 / ε) * (3 : ℝ) ^ (ε / 4) * (q : ℝ) ^ (ε / 4) by ring]
    have hnn : 0 ≤ Real.log (3 * (q : ℝ)) := Real.log_nonneg (by linarith)
    have hsq := pow_le_pow_left₀ hnn h1 2
    have hrhs : ((4 / ε) * (3 : ℝ) ^ (ε / 4) * (q : ℝ) ^ (ε / 4)) ^ 2 =
        (16 / ε ^ 2) * (3 : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) := by
      have h3 : ((3 : ℝ) ^ (ε / 4)) ^ 2 = (3 : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (ε / 4) * ((2 : ℕ) : ℝ) = ε / 2 by ring]
      have hqpow : ((q : ℝ) ^ (ε / 4)) ^ 2 = (q : ℝ) ^ (ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          show (ε / 4) * ((2 : ℕ) : ℝ) = ε / 2 by ring]
      calc ((4 / ε) * (3 : ℝ) ^ (ε / 4) * (q : ℝ) ^ (ε / 4)) ^ 2
          = (4 / ε) ^ 2 * ((3 : ℝ) ^ (ε / 4)) ^ 2 * ((q : ℝ) ^ (ε / 4)) ^ 2 := by ring
        _ = (16 / ε ^ 2) * (3 : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2) := by rw [h3, hqpow]; ring
    linarith
  have hlog_ge1 : 1 ≤ Real.log (3 * (q : ℝ)) :=
    (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith))).le
  have hrpow_cmp : (q : ℝ) ^ (-(ε / 2)) ≤ (q : ℝ) ^ (-ε') :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hC_tat_strip : C_tat * (q : ℝ) ^ (-ε) ≤
      (1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε') / (Real.log (3 * (q : ℝ))) ^ 2 := by
    have hq_inv : (q : ℝ) ^ (-ε) * (q : ℝ) ^ (ε / 2) = (q : ℝ) ^ (-(ε / 2)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    calc C_tat * (q : ℝ) ^ (-ε)
        = ((1 / 58000 : ℝ) * ε' * ((q : ℝ) ^ (-ε) * (q : ℝ) ^ (ε / 2))) /
            ((16 / ε ^ 2) * (3 : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) := by
          dsimp only [C_tat]; field_simp [hε.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
      _ = ((1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-(ε / 2))) /
            ((16 / ε ^ 2) * (3 : ℝ) ^ (ε / 2) * (q : ℝ) ^ (ε / 2)) := by rw [hq_inv]
      _ ≤ ((1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε')) / (Real.log (3 * (q : ℝ))) ^ 2 :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_sq_le
  have hC_tat_L1 : C_tat * (q : ℝ) ^ (-ε) ≤ (1 / 2000 : ℝ) * ε' * (q : ℝ) ^ (-ε') := by
    have h1 : (1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε') / (Real.log (3 * (q : ℝ))) ^ 2 ≤
        (1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε') / 1 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have h2 : (1 / 58000 : ℝ) * ε' * (q : ℝ) ^ (-ε') / 1 ≤
        (1 / 2000 : ℝ) * ε' * (q : ℝ) ^ (-ε') := by
      rw [div_one]; gcongr; norm_num
    exact hC_tat_strip.trans (h1.trans h2)
  exact ⟨hC_tat_strip, hC_tat_L1⟩

public theorem siegel_theorem_all_real_primitive_chars :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ {q : ℕ} [NeZero q], 2 ≤ q →
      ∀ {χ : DirichletCharacter ℂ q}, χ.IsPrimitive → χ ^ 2 = 1 →
        C * (q : ℝ) ^ (-ε) < (DirichletCharacter.LFunction χ 1).re ∧
        ∀ β : ℝ, 1 - C * (q : ℝ) ^ (-ε) ≤ β → β < 1 →
          DirichletCharacter.LFunction χ (β : ℂ) ≠ 0 := by
  intro ε hε
  set ε' : ℝ := min (ε / 2) (1 / 13)
  have hε'_pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  have hε'_lt : ε' < 1 / 12 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_half : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨q₀, χ₀, hTat⟩ := tatuzawa_global_at_most_one_exceptional_real_char ε' hε'_pos hε'_lt
  set C_tat : ℝ := (1 / 58000 : ℝ) * ε' * ε ^ 2 / (16 * (3 : ℝ) ^ (ε / 2))
  have hC_tat_pos : 0 < C_tat := by dsimp only [C_tat]; positivity
  by_cases hex : ∃ (hNe₀ : NeZero q₀), 2 ≤ q₀ ∧ χ₀.IsPrimitive ∧ χ₀ ^ 2 = 1
  · obtain ⟨hNe₀, hq₀2, h₀p, h₀2⟩ := hex
    have hχ₀_ne1 : χ₀ ≠ 1 := ne_one_of_isPrimitive_two_le hq₀2 h₀p
    set L₀ : ℝ := (DirichletCharacter.LFunction χ₀ 1).re
    have hL₀_pos : 0 < L₀ := LFunction_apply_one_re_pos hχ₀_ne1 h₀2
    have hlog₀_pos : 0 < Real.log (3 * (q₀ : ℝ)) := by linarith [(three_le_of_char_ne_one hχ₀_ne1).2]
    set δ₀ : ℝ := min (1 / (20 * Real.log (3 * (q₀ : ℝ))))
      (L₀ / (29 * (Real.log (3 * (q₀ : ℝ))) ^ 2))
    have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
    set C_exc : ℝ := min (L₀ / 2) (δ₀ / 2) * (q₀ : ℝ) ^ ε
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by linarith : 0 < q₀)
    have hC_exc_pos : 0 < C_exc := by dsimp only [C_exc]; positivity
    refine ⟨min C_tat C_exc, lt_min hC_tat_pos hC_exc_pos, fun {q} _ hq {χ} hp h2 => ?_⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    by_cases hsame : q = q₀ ∧ HEq χ χ₀
    · obtain ⟨rfl, heq⟩ := hsame
      obtain rfl : χ = χ₀ := eq_of_heq heq
      have hC_q : min C_tat C_exc * (q : ℝ) ^ (-ε) ≤ min (L₀ / 2) (δ₀ / 2) := by
        calc min C_tat C_exc * (q : ℝ) ^ (-ε)
            ≤ C_exc * (q : ℝ) ^ (-ε) := by gcongr; exact min_le_right _ _
          _ = min (L₀ / 2) (δ₀ / 2) * ((q : ℝ) ^ ε * (q : ℝ) ^ (-ε)) := by
              dsimp only [C_exc]; ring
          _ = min (L₀ / 2) (δ₀ / 2) := by
              rw [← Real.rpow_add hq_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      refine ⟨lt_of_le_of_lt (hC_q.trans (min_le_left _ _)) (by linarith), fun β hβ_lo hβ_lt hz => ?_⟩
      have h1m_le : 1 - 1 / (20 * Real.log (3 * (q : ℝ))) ≤ β := by
        have hmin1 := min_le_left (1 / (20 * Real.log (3 * (q : ℝ))))
          (L₀ / (29 * (Real.log (3 * (q : ℝ))) ^ 2))
        have hmin2 := min_le_right (L₀ / 2) (δ₀ / 2)
        have hδ₀_def : δ₀ ≤ 1 / (20 * Real.log (3 * (q : ℝ))) := hmin1
        linarith
      have hbr := ((effective_hecke_real_zero_and_bracket hχ₀_ne1 h2).2 β h1m_le hβ_lt hz).1
      have hle_half : 1 - β ≤ (L₀ / (29 * (Real.log (3 * (q : ℝ))) ^ 2)) / 2 := by
        have hmin1 := min_le_right (1 / (20 * Real.log (3 * (q : ℝ))))
          (L₀ / (29 * (Real.log (3 * (q : ℝ))) ^ 2))
        have hmin2 := min_le_right (L₀ / 2) (δ₀ / 2)
        have hδ₀_def : δ₀ ≤ L₀ / (29 * (Real.log (3 * (q : ℝ))) ^ 2) := hmin1
        linarith
      have : 0 < L₀ / (29 * (Real.log (3 * (q : ℝ))) ^ 2) := by positivity
      linarith
    · have hdist : q = q₀ → ¬ HEq χ χ₀ := fun h heq => hsame ⟨h, heq⟩
      obtain ⟨hL_tat, hβ_tat⟩ := hTat hq hp h2 hdist
      obtain ⟨hC_tat_strip, hC_tat_L1⟩ := siegel_tatuzawa_non_exceptional hε hε'_pos hε'_half hq
      have hC_le : min C_tat C_exc * (q : ℝ) ^ (-ε) ≤ C_tat * (q : ℝ) ^ (-ε) := by
        gcongr; exact min_le_left _ _
      exact ⟨lt_of_le_of_lt (hC_le.trans hC_tat_L1) hL_tat,
        fun β hβ_lo hβ_lt => hβ_tat β (by linarith) hβ_lt⟩
  · refine ⟨C_tat, hC_tat_pos, fun {q} hNe hq {χ} hp h2 => ?_⟩
    have hdist : q = q₀ → ¬ HEq χ χ₀ := by
      rintro rfl heq
      obtain rfl : χ = χ₀ := eq_of_heq heq
      exact hex ⟨hNe, hq, hp, h2⟩
    obtain ⟨hL_tat, hβ_tat⟩ := hTat hq hp h2 hdist
    obtain ⟨hC_tat_strip, hC_tat_L1⟩ := siegel_tatuzawa_non_exceptional hε hε'_pos hε'_half hq
    exact ⟨lt_of_le_of_lt hC_tat_L1 hL_tat, fun β hβ_lo hβ_lt => hβ_tat β (by linarith) hβ_lt⟩

private lemma iteratedDeriv_sub_one_inv_local (n : ℕ) :
    ∀ z : ℂ, z ≠ 1 →
      iteratedDeriv n (fun w : ℂ => (w - 1)⁻¹) z =
        (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * (z - 1) ^ (-(n + 1 : ℤ)) := by
  induction n with
  | zero => intro z _; simp [zpow_neg]
  | succ n ih =>
    intro z hz
    have hev : iteratedDeriv n (fun w : ℂ => (w - 1)⁻¹) =ᶠ[𝓝 z]
        fun w : ℂ => (-1 : ℂ) ^ n * (Nat.factorial n : ℂ) * ((w - 1)⁻¹) ^ (n + 1) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun w hw => by
        rw [ih w hw, zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, ← inv_pow]
    have hinv : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-((z - 1)⁻¹) ^ 2) z := by
      have h1 := ((hasDerivAt_id z).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hz)
      refine h1.congr_deriv ?_
      simp only [id_eq]
      field_simp [sub_ne_zero.mpr hz]
    have hpow : HasDerivAt (fun w : ℂ => ((w - 1)⁻¹) ^ (n + 1))
        ((n + 1 : ℂ) * ((z - 1)⁻¹) ^ n * (-((z - 1)⁻¹) ^ 2)) z := by
      have h2 := (hasDerivAt_pow (n + 1) ((z - 1)⁻¹)).comp z hinv
      refine h2.congr_deriv ?_
      push_cast; ring
    rw [iteratedDeriv_succ, hev.deriv_eq, (hpow.const_mul ((-1 : ℂ) ^ n * (Nat.factorial n : ℂ))).deriv,
      Nat.factorial_succ, pow_succ, zpow_neg,
      show ((n + 1 : ℕ) + 1 : ℤ) = ((n + 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, ← inv_pow]
    push_cast; ring

public theorem q1_obs_singleton_positivity_saturation :
    (∀ β : ℝ, 0 < β → β < 1 →
      let F_β : ℂ → ℂ := fun s => (s - (β : ℂ)) / (s - 1)
      F_β (β : ℂ) = 0 ∧
      1 < (F_β 2).re ∧
      (∀ s : ℂ, s ≠ 1 → F_β s = 1 + ((1 - β : ℝ) : ℂ) / (s - 1)) ∧
      (∀ s ∈ Metric.ball (2 : ℂ) 1,
        HasSum (fun m : ℕ => ((1 : ℝ) : ℂ) * (2 - s) ^ m) ((s - 1)⁻¹) ∧
        HasSum (fun m : ℕ => (if m = 0 then (2 - β : ℂ) else (1 - β : ℂ)) * (2 - s) ^ m)
          (F_β s)) ∧
      (∀ m : ℕ, (0 : ℝ) ≤ 1 ∧
        (∀ s : ℝ, s ≤ 2 → 0 ≤ (2 - s) ^ m) ∧
        (-1 : ℂ) ^ m * iteratedDeriv m F_β 2 / (Nat.factorial m : ℂ) =
          if m = 0 then ((2 - β : ℝ) : ℂ) else ((1 - β : ℝ) : ℂ))) ∧
    Filter.Tendsto (fun β : ℝ => 1 - β) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun β _ hβ1 => ?_, ?_⟩
  · intro F_β
    have hF_split : ∀ s : ℂ, s ≠ 1 → F_β s = 1 + ((1 - β : ℝ) : ℂ) / (s - 1) := fun s hs => by
      dsimp only [F_β]; push_cast; field_simp [sub_ne_zero.mpr hs]; ring
    have hFβ : F_β (β : ℂ) = 0 := by dsimp only [F_β]; simp
    have hF2 : 1 < (F_β 2).re := by
      have h21 : (2 : ℂ) ≠ 1 := by norm_num
      rw [hF_split 2 h21, show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.add_re,
        Complex.one_re, Complex.ofReal_re]
      linarith
    have hball : ∀ s ∈ Metric.ball (2 : ℂ) 1,
        HasSum (fun m : ℕ => ((1 : ℝ) : ℂ) * (2 - s) ^ m) ((s - 1)⁻¹) ∧
        HasSum (fun m : ℕ => (if m = 0 then (2 - β : ℂ) else (1 - β : ℂ)) * (2 - s) ^ m)
          (F_β s) := fun s hs => by
      have hnorm : ‖2 - s‖ < 1 := by
        rw [norm_sub_rev]; simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h1m : 1 - (2 - s) = s - 1 := by ring
      have hgeom : HasSum (fun m : ℕ => ((1 : ℝ) : ℂ) * (2 - s) ^ m) ((s - 1)⁻¹) := by
        simpa only [Complex.ofReal_one, one_mul, h1m] using hasSum_geometric_of_norm_lt_one hnorm
      have hs1 : s ≠ 1 := fun h => by rw [h] at hnorm; norm_num at hnorm
      have hF_geom : HasSum (fun m : ℕ => (if m = 0 then (2 - β : ℂ) else (1 - β : ℂ)) * (2 - s) ^ m)
          (F_β s) := by
        have hmul := hgeom.mul_left ((1 - β : ℝ) : ℂ)
        have hsum_eq : (fun m : ℕ => ((1 - β : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * (2 - s) ^ m)) =
            (fun m : ℕ => (1 - (β : ℂ)) * (2 - s) ^ m) := by
          ext m; push_cast; ring
        rw [hsum_eq, ← div_eq_mul_inv] at hmul
        have hadd := (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).add hmul
        rw [← hF_split s hs1] at hadd
        refine hadd.congr_fun fun m => ?_
        rcases m with _ | m
        · simp; ring
        · simp
      exact ⟨hgeom, hF_geom⟩
    have hcoeff : ∀ m : ℕ, (0 : ℝ) ≤ 1 ∧ (∀ s : ℝ, s ≤ 2 → 0 ≤ (2 - s) ^ m) ∧
        (-1 : ℂ) ^ m * iteratedDeriv m F_β 2 / (Nat.factorial m : ℂ) =
          if m = 0 then ((2 - β : ℝ) : ℂ) else ((1 - β : ℝ) : ℂ) := fun m => by
      refine ⟨zero_le_one, fun s hs => pow_nonneg (by linarith) m, ?_⟩
      rcases m with _ | m
      · have h21 : (2 : ℂ) ≠ 1 := by norm_num
        simp only [pow_zero, one_mul, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
          div_one, ↓reduceIte, hF_split 2 h21, show (2 : ℂ) - 1 = 1 by norm_num, div_one]
        push_cast; ring
      · have hev : F_β =ᶠ[𝓝 (2 : ℂ)] fun w : ℂ => 1 + ((1 - β : ℝ) : ℂ) * (w - 1)⁻¹ :=
          Filter.eventually_of_mem (isOpen_ne.mem_nhds (by norm_num : (2 : ℂ) ≠ 1)) fun w hw => by
            rw [hF_split w hw, div_eq_mul_inv]
        have hinv_an : AnalyticAt ℂ (fun w : ℂ => ((1 - β : ℝ) : ℂ) * (w - 1)⁻¹) 2 :=
          analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).inv (by norm_num))
        rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_add analyticAt_const.contDiffAt hinv_an.contDiffAt,
          iteratedDeriv_const]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
        have hsmul : (fun w : ℂ => ((1 - β : ℝ) : ℂ) * (w - 1)⁻¹) =
            ((1 - β : ℝ) : ℂ) • (fun w : ℂ => (w - 1)⁻¹) := by ext w; simp [smul_eq_mul]
        rw [hsmul, iteratedDeriv_const_smul_field,
          iteratedDeriv_sub_one_inv_local (m + 1) 2 (by norm_num),
          show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one, smul_eq_mul]
        have hfn : (Nat.factorial (m + 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hneg1 : (-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        calc (-1 : ℂ) ^ (m + 1) * (((1 - β : ℝ) : ℂ) *
                ((-1 : ℂ) ^ (m + 1) * (Nat.factorial (m + 1) : ℂ))) / (Nat.factorial (m + 1) : ℂ)
            = ((1 - β : ℝ) : ℂ) * ((-1 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (m + 1)) *
                ((Nat.factorial (m + 1) : ℂ) / (Nat.factorial (m + 1) : ℂ)) := by ring
          _ = ((1 - β : ℝ) : ℂ) := by rw [hneg1, div_self hfn, mul_one, mul_one]
    exact ⟨hFβ, hF2, hF_split, hball, hcoeff⟩
  · have ht : Filter.Tendsto (fun β : ℝ => 1 - β) (𝓝 (1 : ℝ)) (𝓝 (1 - 1 : ℝ)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto
    rw [sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds

end

#print axioms tatuzawa_global_pairwise_exclusion
#print axioms tatuzawa_global_at_most_one_exceptional_real_char
#print axioms tatuzawa_global_hemisphere_real_axis_transfer
#print axioms siegel_theorem_all_real_primitive_chars
#print axioms q1_obs_singleton_positivity_saturation

end ExactFlickerTheorem.RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem