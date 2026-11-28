module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
public import RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine
public import RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
public import RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnLinnikTuranEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.TatuzawaAndSiegelGlobalTheorem
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine

@[expose] public section

/-!
# Unconditional Deuring–Heilbronn Repulsion, `GRH32` Discharge & `Q1-DH-OBS` (`GRH57b`)

Closes the unconditional Deuring–Heilbronn repulsion theorem across all conductors `N₁, N₂ ≥ 2`:
1. `unconditional_deuring_heilbronn_distinct_chars`:
   `min (1 / 44) ((1 / 520) / L * log (10^{-16} / ((1 - β₁) * L))) ≤ 1 - ρ₂.re`.
2. `unconditional_deuring_heilbronn_self_repulsion`: same bound for distinct zeros `ρ₁ ≠ β₁` of `χ₁`.
3. `linnik_turan_repulsion_unconditional`: discharges `h_f1_clean` in `GRH32` unconditionally.
4. `dhContractUnconditional`, `dhContractUnconditional_beats_bc10e`,
   `unconditional_deuring_heilbronn_strip_hypothesis`, and
   `unconditional_deuring_heilbronn_window_hemisphere_widening` (zero external hypotheses!).
5. `q1_dh_obs_self_exclusion_and_power_sum_barrier`: connects Deuring–Heilbronn to Siegel's
   global theorem and formalizes the `M = 3` one-sided Turán polynomial-window obstruction.
-/

noncomputable section

-- ============================================================================
-- SECTION 1: ALL-CONDUCTOR DISTINCT-CHARACTER & SELF-REPULSION THEOREMS
-- ============================================================================

public theorem unconditional_deuring_heilbronn_distinct_chars {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L))) ≤
      1 - ρ₂.re := by
  intro L
  have hN1_3 : 3 ≤ N₁ := three_le_of_primitive_two_le hN₁ h₁p
  have hχ₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hL_gt : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3))) by dsimp only [L]; ring]
    exact log_two_le_gt_two hN1_3 (by nlinarith [abs_nonneg ρ₂.im])
  have hN1_exp : (N₁ : ℝ) ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]
    have h2 : (1 : ℝ) ≤ (N₂ : ℝ) * (|ρ₂.im| + 3) := by nlinarith [abs_nonneg ρ₂.im]
    calc (N₁ : ℝ) = (N₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) := by gcongr
      _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
  refine unconditional_dh_core (χ₂ := χ₂) hN1_3 hχ₁_ne1 h₁2 hβ₁_lt hβ₁_zero hρ₂_re hL_gt hN1_exp le_rfl (fun _ => by positivity) ?_
  intro Z_nat X _ hX hρ₂_lo
  refine ⟨0, ?_, fun _ _ _ => by simp⟩
  have hsh := shift3_distinct_char_bound (Z := Z_nat) hN₁ hN₂ h₁p h₂p h₁2 hdist hρ₂_lo hρ₂_re hρ₂_zero hX
  have hexp2L : (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 = Real.exp (2 * L) := by
    rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp, Real.exp_log (by positivity)]; ring
  rw [sub_zero, ← hexp2L]; exact hsh.trans_eq (by ring)

public theorem unconditional_deuring_heilbronn_self_repulsion {N₁ : ℕ} [NeZero N₁]
    (hN₁ : 2 ≤ N₁) {χ₁ : DirichletCharacter ℂ N₁}
    (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₁ : ℂ} (hρ₁_re : ρ₁.re < 1) (hρ₁_zero : DirichletCharacter.LFunction χ₁ ρ₁ = 0)
    (hρ₁_ne : ρ₁ ≠ (β₁ : ℂ)) :
    let L₁ : ℝ := Real.log ((N₁ : ℝ) * (|ρ₁.im| + 3))
    min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L₁ * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L₁))) ≤
      1 - ρ₁.re := by
  intro L₁
  have hN1_3 : 3 ≤ N₁ := three_le_of_primitive_two_le hN₁ h₁p
  have hχ₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have hL1_gt : 2 < L₁ := log_two_le_gt_two hN1_3 (by linarith [abs_nonneg ρ₁.im])
  have hN1_exp : (N₁ : ℝ) ≤ Real.exp L₁ := by
    rw [Real.exp_log (by positivity)]
    have h3 : (1 : ℝ) ≤ |ρ₁.im| + 3 := by linarith [abs_nonneg ρ₁.im]
    calc (N₁ : ℝ) = (N₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₁ : ℝ) * (|ρ₁.im| + 3) := by gcongr
  set C_self : ℝ := 93660 * ((1 - β₁) * L₁)
  have hC_nn : 0 ≤ C_self := by dsimp only [C_self]; positivity
  have hC_bd : (1 - β₁) * L₁ < (10 : ℝ) ^ (-16 : ℤ) → C_self ≤ 100000 * ((1 - β₁) * L₁) := fun _ => by
    dsimp only [C_self]; linarith [mul_pos (sub_pos.mpr hβ₁_lt) (by linarith : 0 < L₁)]
  refine unconditional_dh_core (χ₂ := χ₁) hN1_3 hχ₁_ne1 h₁2 hβ₁_lt hβ₁_zero hρ₁_re hL1_gt hN1_exp hC_nn hC_bd ?_
  intro Z_nat X hZ_nat hX hρ₁_lo
  have hsh := shift3_self_repulsion_bound (Z := Z_nat) hZ_nat hN₁ h₁p h₁2 hρ₁_lo hρ₁_re hρ₁_zero hX
  set R_self : ℂ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ)⁻¹)) *
    DirichletCharacter.LFunction χ₁ 1 * ((selbergS Z_nat N₁ χ₁ : ℝ) : ℂ)⁻¹ *
    riesz4Mellin (1 - ρ₁) * (X : ℂ) ^ (1 - ρ₁)
  refine ⟨R_self, ?_, fun hβ₁_44 hε_lt hL1_nn => ?_⟩
  · have hexp2L : (N₁ : ℝ) ^ 2 * (|ρ₁.im| + 3) ^ 2 = Real.exp (2 * L₁) := by
      rw [show Real.exp (2 * L₁) = (Real.exp L₁) ^ 2 by rw [← Real.exp_natCast_mul]; simp, Real.exp_log (by positivity)]; ring
    rw [← hexp2L]; exact hsh.trans_eq (by ring)
  · have h_norm_gap : 1 / (18732 * L₁) ≤ ‖1 - ρ₁‖ := by
      by_cases him : ρ₁.im ≠ 0
      · have hre_lt : ρ₁.re < 1 - 1 / (18732 * L₁) := by
          by_contra hge
          exact dirichletL_real_deLaValleePoussin_zero_free_off_real h₁2 hχ₁_ne1 him (not_lt.mp hge) hρ₁_zero
        exact (by linarith : 1 / (18732 * L₁) ≤ 1 - ρ₁.re).trans ((by simp [le_abs_self] : 1 - ρ₁.re ≤ |(1 - ρ₁).re|).trans (Complex.abs_re_le_norm _))
      · have him0 : ρ₁.im = 0 := not_ne_iff.mp him
        have hρ_eq : ρ₁ = (ρ₁.re : ℂ) := Complex.ext rfl (by simp [him0])
        have h_siegel := dirichletL_real_siegel_zero_at_most_one_simple h₁2 hχ₁_ne1
        have hlog3_le : Real.log (3 * (N₁ : ℝ)) ≤ L₁ := Real.log_le_log (by positivity) (by nlinarith [abs_nonneg ρ₁.im])
        have h3R : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1_3
        have hlog3_pos : 0 < Real.log (3 * (N₁ : ℝ)) := Real.log_pos (by linarith)
        have h3 : 1 / (18732 * L₁) ≤ 1 / (18732 * Real.log (3 * (N₁ : ℝ))) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
        have hβ₁_ge : 1 - 1 / (18732 * Real.log (3 * (N₁ : ℝ))) ≤ β₁ := by
          have h1 : 1 - β₁ < (10 : ℝ) ^ (-16 : ℤ) / L₁ := (lt_div_iff₀ (by linarith)).mpr hε_lt
          have h2 : (10 : ℝ) ^ (-16 : ℤ) / L₁ ≤ 1 / (18732 * L₁) := by
            rw [← div_div, div_le_div_iff_of_pos_right (by linarith : 0 < L₁)]; norm_num
          linarith
        have hρ_lt : ρ₁.re < 1 - 1 / (18732 * Real.log (3 * (N₁ : ℝ))) := by
          by_contra hge
          exact hρ₁_ne (by rw [hρ_eq, h_siegel.2 ρ₁.re β₁ (not_lt.mp hge) hρ₁_re hβ₁_ge hβ₁_lt (by rw [← hρ_eq]; exact hρ₁_zero) hβ₁_zero])
        exact (by linarith : 1 / (18732 * L₁) ≤ 1 - ρ₁.re).trans ((by simp [le_abs_self] : 1 - ρ₁.re ≤ |(1 - ρ₁).re|).trans (Complex.abs_re_le_norm _))
    have hM_ub : ‖riesz4Mellin (1 - ρ₁)‖ ≤ (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re * C_self := by
      have h1 : ‖riesz4Mellin (1 - ρ₁)‖ ≤ 1 / ‖1 - ρ₁‖ := riesz4Mellin_self_pole_norm_le hρ₁_re
      have h2 : 1 / ‖1 - ρ₁‖ ≤ 18732 * L₁ := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h_norm_gap)]
        calc (1 : ℝ) = (18732 * L₁) * (1 / (18732 * L₁)) := by field_simp [show L₁ ≠ 0 by linarith]
          _ ≤ (18732 * L₁) * ‖1 - ρ₁‖ := by gcongr
      have h4 : 1 ≤ 5 * (1 - β₁) * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re := by
        have hlow := (riesz4Mellin_real_pole_lower_bound hβ₁_44 hβ₁_lt).1
        have hpos : 0 < 5 * (1 - β₁) := by linarith [sub_pos.mpr hβ₁_lt]
        have hm := mul_le_mul_of_nonneg_left hlow hpos.le
        refine le_trans ?_ hm
        rw [show 5 * (1 - β₁) * (1 / 5 / (1 - β₁)) = 1 by field_simp [(sub_pos.mpr hβ₁_lt).ne']]
      calc ‖riesz4Mellin (1 - ρ₁)‖ ≤ 18732 * L₁ := h1.trans h2
        _ ≤ (5 * (1 - β₁) * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re) * (18732 * L₁) := le_mul_of_one_le_left (by positivity) h4
        _ = (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re * C_self := by dsimp only [C_self]; ring
    have hE_norm : ‖∏ p ∈ N₁.primeFactors, (1 - (p : ℂ)⁻¹)‖ = ∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hE_eq : (∏ p ∈ N₁.primeFactors, (1 - (p : ℂ)⁻¹)) = ((∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) : ℝ) : ℂ) := by
        push_cast; rfl
      have hE_nn : 0 ≤ ∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_nonneg fun p hp => by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
        linarith [inv_le_one_of_one_le₀ hp1]
      rw [hE_eq, Complex.norm_real, Real.norm_of_nonneg hE_nn]
    have hL1_norm : ‖DirichletCharacter.LFunction χ₁ 1‖ = (DirichletCharacter.LFunction χ₁ 1).re := by
      have him : (DirichletCharacter.LFunction χ₁ 1).im = 0 := by
        have hc := LFunction_conj_of_sq_eq_one hχ₁_ne1 h₁2 1; rw [map_one] at hc
        linarith [Complex.conj_im (DirichletCharacter.LFunction χ₁ 1) ▸ congrArg Complex.im hc]
      conv_lhs =>
        rw [show DirichletCharacter.LFunction χ₁ 1 = ((DirichletCharacter.LFunction χ₁ 1).re : ℂ) from Complex.ext rfl him,
          Complex.norm_real, Real.norm_of_nonneg hL1_nn]
    have hS_norm : ‖((selbergS Z_nat N₁ χ₁ : ℝ) : ℂ)⁻¹‖ = (selbergS Z_nat N₁ χ₁)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [selbergS_ge_one hZ_nat χ₁ h₁2])]
    have hX_norm : ‖(X : ℂ) ^ (1 - ρ₁)‖ = X ^ (1 - ρ₁.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
    dsimp only [R_self]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hE_norm, hL1_norm, hS_norm, hX_norm]
    calc (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re *
          (selbergS Z_nat N₁ χ₁)⁻¹ * ‖riesz4Mellin (1 - ρ₁)‖ * X ^ (1 - ρ₁.re)
        ≤ (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re *
          (selbergS Z_nat N₁ χ₁)⁻¹ * ((riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re * C_self) * X ^ (1 - ρ₁.re) := by
          have hS_nn : 0 ≤ (selbergS Z_nat N₁ χ₁)⁻¹ := inv_nonneg.mpr (by linarith [selbergS_ge_one hZ_nat χ₁ h₁2])
          have hE_nn : 0 ≤ ∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) := by rw [← hE_norm]; exact norm_nonneg _
          gcongr
      _ = _ := by ring

-- ============================================================================
-- SECTION 2: VERBATIM `GRH32` `h_f1_clean` DISCHARGE & `#085` WIDENING
-- ============================================================================

public theorem linnik_turan_repulsion_unconditional {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 1600 : ℝ) ((1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L))) ≤
      1 - ρ₂.re := by
  intro L
  by_cases hgoal : min (1 / 1600 : ℝ) ((1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re
  · exact hgoal
  have hnot : 1 - ρ₂.re < min (1 / 1600 : ℝ) ((1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L))) :=
    not_le.mp hgoal
  have h1600 : 1 - ρ₂.re < 1 / 1600 := lt_of_lt_of_le hnot (min_le_left _ _)
  have hlog_lt : 1 - ρ₂.re < (1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L)) :=
    lt_of_lt_of_le hnot (min_le_right _ _)
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hL_gt2 : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3))) by dsimp only [L]; ring]
    exact log_two_le_gt_two (three_le_of_primitive_two_le hN₁ h₁p) (by nlinarith [abs_nonneg ρ₂.im])
  have hlog_pos : 0 < Real.log (Real.exp (-20000) / ((1 - β₁) * L)) :=
    pos_of_mul_pos_right (by linarith [sub_pos.mpr hρ₂_re] : 0 < (1 / 75000 : ℝ) / L * _) (by positivity)
  have hε_lt_exp : (1 - β₁) * L < Real.exp (-20000) := by
    have h1 : 1 < Real.exp (-20000) / ((1 - β₁) * L) := (Real.log_pos_iff (by positivity)).mp hlog_pos
    exact (one_lt_div (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))).mp h1
  refine linnik_turan_repulsion_from_f1_clean hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hρ₂_re hρ₂_zero ?_
  intro L' δ _ ρ₁ hρ₁_ball hρ₁_zero hρ₁_ne
  have hL'_eq : L' = L := rfl
  rw [hL'_eq] at *
  have hχ₁_ne1 : χ₁ ≠ 1 := ne_one_of_isPrimitive_two_le hN₁ h₁p
  have hρ₁_re : ρ₁.re < 1 := by
    by_contra hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (Or.inl hχ₁_ne1) (not_lt.mp hge) hρ₁_zero
  have hself := unconditional_deuring_heilbronn_self_repulsion hN₁ h₁p h₁2 hβ₁_lt hβ₁_zero hρ₁_re hρ₁_zero hρ₁_ne
  set L₁ : ℝ := Real.log ((N₁ : ℝ) * (|ρ₁.im| + 3))
  have hδ_nn : 0 ≤ δ := le_max_of_le_right (by linarith [sub_pos.mpr hρ₂_re])
  have h9δ_44 : 9 * δ ≤ 1 / 44 := by
    have hδ_le_400 : δ ≤ 1 / 400 := max_le (min_le_left _ _) (by linarith)
    linarith
  have him_bd : |ρ₁.im| ≤ 1 := by
    have hb := mem_closedBall_iff_norm.mp hρ₁_ball
    have h1 : |ρ₁.im| ≤ ‖((1 + δ : ℝ) : ℂ) - ρ₁‖ := by
      have : ρ₁.im = -(((1 + δ : ℝ) : ℂ) - ρ₁).im := by simp
      rw [this, abs_neg]; exact Complex.abs_im_le_norm _
    linarith [hb, norm_sub_rev ρ₁ ((1 + δ : ℝ) : ℂ)]
  have hL1_gt : 2 < L₁ := log_two_le_gt_two (three_le_of_primitive_two_le hN₁ h₁p) (by linarith [abs_nonneg ρ₁.im])
  have hL1_le_L : L₁ ≤ L := by
    have him_le : |ρ₁.im| + 3 ≤ 2 * (|ρ₂.im| + 3) := by linarith [him_bd, abs_nonneg ρ₂.im]
    have hprod : (|ρ₁.im| + 3) ≤ (N₂ : ℝ) * (|ρ₂.im| + 3) :=
      him_le.trans (mul_le_mul_of_nonneg_right hN2R (by linarith [abs_nonneg ρ₂.im]))
    refine Real.log_le_log (by positivity) ?_
    calc (N₁ : ℝ) * (|ρ₁.im| + 3) ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) :=
          mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg N₁)
      _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
  have h_exp_lt_16 : Real.exp (-20000) < (10 : ℝ) ^ (-16 : ℤ) := by
    rw [show (10 : ℝ) ^ (-16 : ℤ) = Real.exp (Real.log ((10 : ℝ) ^ (-16 : ℤ))) by rw [Real.exp_log (by positivity)]]
    refine Real.exp_lt_exp.mpr ?_
    have hl10 := log_constants_upper.1
    rw [Real.log_zpow]; push_cast; linarith
  have h_log_cmp : (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) ≤
      (1 / 520 : ℝ) / L₁ * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L₁)) := by
    have h_arg_le : (10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L) ≤ (10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L₁) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith)) (by gcongr)
    have h_log_pos_16 : 0 < Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) :=
      Real.log_pos ((one_lt_div (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))).mpr (hε_lt_exp.trans h_exp_lt_16))
    have h_log_le := Real.log_le_log (by positivity) h_arg_le
    have h_pref_le : (1 / 520 : ℝ) / L ≤ (1 / 520 : ℝ) / L₁ :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hL1_le_L
    exact mul_le_mul h_pref_le h_log_le h_log_pos_16.le (by positivity)
  have h_9_le : 9 * δ ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by
    have h_log_20k : 19950 ≤ Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by
      have h1 : Real.exp 19950 ≤ (10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L) := by
        rw [le_div_iff₀ (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))]
        calc Real.exp 19950 * ((1 - β₁) * L) ≤ Real.exp 19950 * Real.exp (-20000) := by gcongr
          _ = Real.exp (-50) := by rw [← Real.exp_add]; norm_num
          _ ≤ (10 : ℝ) ^ (-16 : ℤ) := by
              rw [show (10 : ℝ) ^ (-16 : ℤ) = Real.exp (Real.log ((10 : ℝ) ^ (-16 : ℤ))) by rw [Real.exp_log (by positivity)]]
              refine Real.exp_le_exp.mpr ?_
              have hl10 := log_constants_upper.1
              rw [Real.log_zpow]; push_cast; linarith
      exact (Real.log_exp 19950).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    have h_arm1 : 9 * min (1 / 400 : ℝ) (1 / L) ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by
      calc 9 * min (1 / 400 : ℝ) (1 / L) ≤ 9 * (1 / L) := by gcongr; exact min_le_right _ _
        _ ≤ (1 / 520 : ℝ) / L * 19950 := by rw [div_mul_eq_mul_div, mul_one_div]; gcongr; norm_num
        _ ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by gcongr
    have h_arm2 : 9 * (4 * (1 - ρ₂.re)) ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by
      have h_log_cmp2 : Real.log (Real.exp (-20000) / ((1 - β₁) * L)) ≤ Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right h_exp_lt_16.le (by positivity))
      calc 9 * (4 * (1 - ρ₂.re)) = 36 * (1 - ρ₂.re) := by ring
        _ ≤ 36 * ((1 / 75000 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L))) := by gcongr
        _ ≤ (1 / 520 : ℝ) / L * Real.log (Real.exp (-20000) / ((1 - β₁) * L)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
            rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        _ ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by gcongr
    exact (mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 9)).symm ▸ max_le h_arm1 h_arm2
  have h1ρ : 9 * δ ≤ 1 - ρ₁.re := (le_min h9δ_44 (h_9_le.trans h_log_cmp)).trans hself
  have hre_le : 1 - ρ₁.re ≤ (((1 + δ : ℝ) : ℂ) - ρ₁).re := by simp [hδ_nn]
  exact h1ρ.trans (hre_le.trans (Complex.re_le_norm _))

public noncomputable def dhContractUnconditional : DeuringHeilbronnStripContract where
  c₁ := 1 / 1040
  c₂ := 1 / (2 * 10 ^ 16)
  δ_abs := 1 / 45
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

public theorem dhContractUnconditional_beats_bc10e :
    dhContractBC10e.c₁ < dhContractUnconditional.c₁ ∧
    dhContractBC10e.c₂ < dhContractUnconditional.c₂ ∧
    dhContractBC10e.δ_abs < dhContractUnconditional.δ_abs := by
  unfold dhContractBC10e dhContractUnconditional
  norm_num

public theorem unconditional_deuring_heilbronn_strip_hypothesis {Q N₁ : ℕ} [NeZero N₁]
    (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁}
    (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) :
    DeuringHeilbronnStripHypothesis dhContractUnconditional Q χ₁ β₁ := by
  intro N₂ hNe₂ hN₂ hN₂Q χ₂ h₂p hdist s hs_lo hs_lt him hs_zero
  set LQ : ℝ := Real.log (4 * (Q : ℝ))
  set L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|s.im| + 3))
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hLQ_pos : 0 < LQ := Real.log_pos (by linarith)
  have hL_gt2 : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|s.im| + 3))) by dsimp only [L]; ring]
    exact log_two_le_gt_two (three_le_of_primitive_two_le hN₁ h₁p) (by nlinarith [abs_nonneg s.im])
  have hL_lt : L < 2 * LQ := by
    have h1 : (N₁ * N₂ : ℝ) * (|s.im| + 3) < (4 * (Q : ℝ)) ^ 2 := by
      have hq1 : (N₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₁Q
      have hq2 : (N₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₂Q
      have hi : |s.im| + 3 ≤ 4 := by linarith
      have hQQ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (Q : ℝ) * (Q : ℝ) :=
        mul_le_mul hq1 hq2 (Nat.cast_nonneg N₂) (by linarith)
      have h4Q : 4 * ((Q : ℝ) * (Q : ℝ)) < (4 * (Q : ℝ)) ^ 2 := by nlinarith [hQR]
      calc (N₁ * N₂ : ℝ) * (|s.im| + 3) ≤ ((N₁ : ℝ) * (N₂ : ℝ)) * 4 := by gcongr
        _ ≤ 4 * ((Q : ℝ) * (Q : ℝ)) := by linarith
        _ < (4 * (Q : ℝ)) ^ 2 := h4Q
    calc L < Real.log ((4 * (Q : ℝ)) ^ 2) := Real.log_lt_log (by positivity) h1
      _ = 2 * LQ := by rw [Real.log_pow]; push_cast; rfl
  have hDH := unconditional_deuring_heilbronn_distinct_chars hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hs_lt hs_zero
  by_cases hneg : Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ)) ≤ 0
  · have h_w_le0 : dhWidth dhContractUnconditional ((1 - β₁) * LQ) Q ≤ 0 := by
      unfold dhWidth dhContractUnconditional; dsimp only
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) hLQ_pos.le)
    linarith [sub_pos.mpr hs_lt]
  · have hlog_pos : 0 < Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ)) := not_le.mp hneg
    have h_arg_le : (1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ) ≤ (10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L) := by
      rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos) (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))]
      have h216 : (1 / (2 * 10 ^ 16) : ℝ) * 2 = (10 : ℝ) ^ (-16 : ℤ) := by norm_num
      calc (1 / (2 * 10 ^ 16) : ℝ) * ((1 - β₁) * L)
          ≤ (1 / (2 * 10 ^ 16) : ℝ) * ((1 - β₁) * (2 * LQ)) := by gcongr
        _ = ((1 / (2 * 10 ^ 16) : ℝ) * 2) * ((1 - β₁) * LQ) := by ring
        _ = (10 : ℝ) ^ (-16 : ℤ) * ((1 - β₁) * LQ) := by rw [h216]
    have hlog_le : Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ)) ≤
        Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) :=
      Real.log_le_log (div_pos (by norm_num) (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos)) h_arg_le
    have hpref_lt : (1 / 1040 : ℝ) / LQ < (1 / 520 : ℝ) / L := by
      rw [div_lt_div_iff₀ hLQ_pos (by linarith)]; linarith
    have h_arm_lt : ((1 / 1040 : ℝ) * Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ))) / LQ <
        (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) := by
      rw [mul_div_right_comm]
      calc (1 / 1040 : ℝ) / LQ * Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ))
          < (1 / 520 : ℝ) / L * Real.log ((1 / (2 * 10 ^ 16) : ℝ) / ((1 - β₁) * LQ)) :=
            mul_lt_mul_of_pos_right hpref_lt hlog_pos
        _ ≤ (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hwidth_lt : dhWidth dhContractUnconditional ((1 - β₁) * LQ) Q <
        min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L))) := by
      unfold dhWidth dhContractUnconditional; dsimp only
      exact lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt h_arm_lt)
    linarith [hs_lo, hDH, hwidth_lt]

public theorem unconditional_deuring_heilbronn_window_hemisphere_widening
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractUnconditional ε Q)
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
    (ε < dhContractUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractUnconditional.c₁) →
      r_Page < dhContractUnconditional.δ_abs → r_Page < r_DH) :=
  deuring_heilbronn_window_hemisphere_widening dhContractUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt
    hβ₁_zero hβ₁_page (unconditional_deuring_heilbronn_strip_hypothesis hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero)

-- ============================================================================
-- SECTION 3: `Q1-DH-OBS` (SIEGEL SELF-EXCLUSION & `M = 3` ONE-SIDED TURÁN BARRIER)
-- ============================================================================

private lemma one_add_two_cos_neg_of_mem_Ioo {θ : ℝ}
    (hlo : 2 * Real.pi / 3 < θ) (hhi : θ < 4 * Real.pi / 3) :
    1 + 2 * Real.cos θ < 0 := by
  have hcos23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hlt : Real.cos θ < -1 / 2 := by
    rw [← hcos23]
    by_cases hpi : θ ≤ Real.pi
    · exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hpi hlo
    · have hcos_sym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [show 2 * Real.pi - θ = Real.pi - (θ - Real.pi) by ring, Real.cos_pi_sub,
          show θ - Real.pi = -(Real.pi - θ) by ring, Real.cos_neg, Real.cos_pi_sub]; ring
      rw [hcos_sym]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  linarith

public theorem q1_dh_obs_self_exclusion_and_power_sum_barrier :
    (∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ {q N₂ : ℕ} [NeZero q] [NeZero N₂], 2 ≤ q → 2 ≤ N₂ →
      ∀ {χ₁ : DirichletCharacter ℂ q} {χ₂ : DirichletCharacter ℂ N₂},
        χ₁.IsPrimitive → χ₂.IsPrimitive → χ₁ ^ 2 = 1 → (q = N₂ → ¬ HEq χ₁ χ₂) →
        ∀ {β₁ : ℝ}, β₁ < 1 → DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 →
          C * (q : ℝ) ^ (-ε) < 1 - β₁ ∧ (1 - β₁)⁻¹ < C⁻¹ * (q : ℝ) ^ ε ∧
          ∀ {ρ₂ : ℂ}, ρ₂.re < 1 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
            let L : ℝ := Real.log ((q * N₂ : ℝ) * (|ρ₂.im| + 3))
            min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L))) ≤
              1 - ρ₂.re) ∧
    (∀ m : ℕ, 11 ≤ m → ∀ ν ∈ Finset.Icc (m + 1) (m + 6),
      1 + 2 * Real.cos ((ν : ℝ) * (Real.pi / ((m : ℝ) + 2))) < 0) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ ν ∈ Finset.Icc (m + 1) (m + 3),
      1 + 2 * Real.cos ((ν : ℝ) * (Real.pi / ((m : ℝ) + 2))) < 0) := by
  refine ⟨fun ε hε => ?_, fun m hm ν hν => ?_, fun m hm ν hν => ?_⟩
  · obtain ⟨C, hC_pos, hSiegel⟩ := siegel_theorem_all_real_primitive_chars ε hε
    refine ⟨C, hC_pos, fun {q N₂} _ _ hq hN₂ {χ₁ χ₂} h₁p h₂p h₁2 hdist {β₁} hβ₁_lt hβ₁_zero => ?_⟩
    have hgap : C * (q : ℝ) ^ (-ε) < 1 - β₁ := by
      by_contra hle
      exact (hSiegel hq h₁p h₁2).2 β₁ (by linarith) hβ₁_lt hβ₁_zero
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hinv : (1 - β₁)⁻¹ < C⁻¹ * (q : ℝ) ^ ε := by
      have hCq_pos : 0 < C * (q : ℝ) ^ (-ε) := mul_pos hC_pos (Real.rpow_pos_of_pos hq_pos _)
      have heq : (C * (q : ℝ) ^ (-ε))⁻¹ = C⁻¹ * (q : ℝ) ^ ε := by
        rw [mul_inv, Real.rpow_neg hq_pos.le, inv_inv]
      rw [← heq]
      exact (inv_lt_inv₀ (sub_pos.mpr hβ₁_lt) hCq_pos).mpr hgap
    exact ⟨hgap, hinv, fun hρ₂_re hρ₂_zero =>
      unconditional_deuring_heilbronn_distinct_chars hq hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hρ₂_re hρ₂_zero⟩
  · have hmR : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hν1 : (m : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hν).1
    have hν6 : (ν : ℝ) ≤ (m : ℝ) + 6 := by exact_mod_cast (Finset.mem_Icc.mp hν).2
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    refine one_add_two_cos_neg_of_mem_Ioo ?_ ?_
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3)]
      have h1 : 2 < 3 * ((ν : ℝ) / ((m : ℝ) + 2)) := by rw [← mul_div_assoc, lt_div_iff₀ hm2]; linarith
      calc 2 * Real.pi < (3 * ((ν : ℝ) / ((m : ℝ) + 2))) * Real.pi := by gcongr
        _ = (ν : ℝ) * (Real.pi / ((m : ℝ) + 2)) * 3 := by ring
    · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3)]
      have h1 : 3 * ((ν : ℝ) / ((m : ℝ) + 2)) < 4 := by rw [← mul_div_assoc, div_lt_iff₀ hm2]; linarith
      calc (ν : ℝ) * (Real.pi / ((m : ℝ) + 2)) * 3 = (3 * ((ν : ℝ) / ((m : ℝ) + 2))) * Real.pi := by ring
        _ < 4 * Real.pi := by gcongr
  · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hν1 : (m : ℝ) + 1 ≤ (ν : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hν).1
    have hν3 : (ν : ℝ) ≤ (m : ℝ) + 3 := by exact_mod_cast (Finset.mem_Icc.mp hν).2
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    refine one_add_two_cos_neg_of_mem_Ioo ?_ ?_
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3)]
      have h1 : 2 < 3 * ((ν : ℝ) / ((m : ℝ) + 2)) := by rw [← mul_div_assoc, lt_div_iff₀ hm2]; linarith
      calc 2 * Real.pi < (3 * ((ν : ℝ) / ((m : ℝ) + 2))) * Real.pi := by gcongr
        _ = (ν : ℝ) * (Real.pi / ((m : ℝ) + 2)) * 3 := by ring
    · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3)]
      have h1 : 3 * ((ν : ℝ) / ((m : ℝ) + 2)) < 4 := by rw [← mul_div_assoc, div_lt_iff₀ hm2]; linarith
      calc (ν : ℝ) * (Real.pi / ((m : ℝ) + 2)) * 3 = (3 * ((ν : ℝ) / ((m : ℝ) + 2))) * Real.pi := by ring
        _ < 4 * Real.pi := by gcongr

end

end

#print axioms unconditional_deuring_heilbronn_distinct_chars
#print axioms unconditional_deuring_heilbronn_self_repulsion
#print axioms linnik_turan_repulsion_unconditional
#print axioms dhContractUnconditional_beats_bc10e
#print axioms unconditional_deuring_heilbronn_strip_hypothesis
#print axioms unconditional_deuring_heilbronn_window_hemisphere_widening
#print axioms q1_dh_obs_self_exclusion_and_power_sum_barrier

end ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
