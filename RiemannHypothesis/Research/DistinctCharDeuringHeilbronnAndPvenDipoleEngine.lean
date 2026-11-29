module

public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine
public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
public import RiemannHypothesis.Research.Q1UnconditionalDownstreamWiringBridge
public import RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnAndPvenDipoleEngine

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
  ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
  ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalHemisphereZeroFreeRegion
  ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
  ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
  ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
  ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
  ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  ExactFlickerTheorem.RiemannHypothesis.Research.Batch23MellinCollarAndTonelliPrelims
  ExactFlickerTheorem.RiemannHypothesis.Research.Batch23AllDepthMellinCollarAndDipoleEngine
  ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
  ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
  ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
  ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection

@[expose] public section

/-! # `GRH61a`: `C_self = 0` Distinct-Char DH, `#010`/`#013` Pven-Wheel Dipole, Hybrid `SD2`/`2^k` Crossover -/

noncomputable section

-- SECTION 1: `C_self = 0` DISTINCT-CHARACTER CORE (`unconditional_dh_distinct_core`)

private lemma distinct_cmp_le_false {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff : ℝ}
    (hX_gt1 : 1 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hX_b1_lb : 1 - 131 * ε ≤ X ^ (β₁ - 1)) (hε_lt : ε < (1 / 400 : ℝ))
    (hε_eff_lt : ε_eff < (1 / 400 : ℝ)) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40) (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ ε_eff / 40)
    (hS3_le : S₃_re ≤ S₃_norm) (hS3_nn : 0 ≤ S₃_norm)
    (h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃_re) (hcmp : β₁ ≤ ρ₂_re) : False := by
  have hX_pos : 0 < X := by linarith
  have hS3_re_le : X ^ (β₁ - 1) * S₃_re ≤ X ^ (ρ₂_re - 1) * S₃_norm :=
    (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)) hS3_nn)
  have hxb : (2 / 3 : ℝ) ≤ X ^ (β₁ - 1) := by linarith
  have h_lhs : (6 / 5 : ℝ) ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 :=
    calc (6 / 5 : ℝ) ≤ 2 * (2 / 3) * (9 / 10) := by norm_num
      _ ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 := by gcongr
  have h_mul := mul_le_mul_of_nonneg_left h_sum_lb (Real.rpow_nonneg hX_pos.le (β₁ - 1))
  linarith

private lemma distinct_cmp_lt_bound {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff L : ℝ}
    (hL_pos : 0 < L) (hX_gt100 : 100 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hβ₁_lt : β₁ < 1) (hρ₂_re : ρ₂_re < 1) (hε_eff_pos : 0 < ε_eff) (hε_le_eff : ε ≤ ε_eff)
    (h4_div_X : 4 / X ≤ ε_eff) (h_logX_bd : Real.log X ≤ 131 * L)
    (hX_b1_lb : 1 - 131 * ε ≤ X ^ (β₁ - 1)) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40)
    (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ ε_eff / 40) (hS3_le : S₃_re ≤ S₃_norm)
    (h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 ≤ X ^ (β₁ - 1) * S₂ + X ^ (ρ₂_re - 1) * S₃_re)
    (hε_eff_eq : ε_eff = max ε ((1 / 400 : ℝ) * Real.exp (-3 * L))) :
    min (1 / 44 : ℝ) ((1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε)) ≤ 1 - ρ₂_re := by
  have hX_pos : 0 < X := by linarith
  have hX_gt1 : 1 < X := by linarith
  have hS3_re_le := (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le (ρ₂_re - 1))).trans hS₃_scaled
  have h1_sub_xb : 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 ≤ 132 * ε_eff := by
    have hxb_le1 : X ^ (β₁ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_gt1.le (by linarith)
    have h1X_nn : 0 ≤ 1 / X := div_nonneg zero_le_one hX_pos.le
    have h1X_le1 : 1 / X ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hX_gt1.le
    have h4_bd : 1 - (1 - 1 / X) ^ 4 ≤ 4 / X := by
      have hpoly : 4 / X - (1 - (1 - 1 / X) ^ 4) = (1 / X) ^ 2 * (6 - 4 * (1 / X) + (1 / X) ^ 2) := by ring
      have hsq : 0 ≤ (1 / X) ^ 2 * (6 - 4 * (1 / X) + (1 / X) ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (1 / X - 2)])
      linarith
    have h4_nn : 0 ≤ 1 - (1 - 1 / X) ^ 4 := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    calc 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 = (1 - X ^ (β₁ - 1)) + X ^ (β₁ - 1) * (1 - (1 - 1 / X) ^ 4) := by ring
      _ ≤ 131 * ε + 1 * (4 / X) := by gcongr; linarith
      _ ≤ 132 * ε_eff := by linarith
  have hXr_bd : X ^ (ρ₂_re - 1) ≤ 400 * ε_eff := by
    have h1 : X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 ≤ 133 * ε_eff := by
      rw [show (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 = X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 + X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 by ring] at h_sum_lb; linarith
    have h2 : (9 / 10 : ℝ) * X ^ (ρ₂_re - 1) ≤ X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 := by rw [mul_comm (9 / 10 : ℝ)]; exact mul_le_mul_of_nonneg_left hX_four (Real.rpow_nonneg hX_pos.le _)
    linarith
  have h_eff_bound : (1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε_eff) ≤ 1 - ρ₂_re := by
    have hinv : (1 / 400 : ℝ) / ε_eff ≤ X ^ (1 - ρ₂_re) := by
      rw [div_le_iff₀ hε_eff_pos]
      calc (1 / 400 : ℝ) = (X ^ (1 - ρ₂_re) * X ^ (ρ₂_re - 1)) * (1 / 400 : ℝ) := by rw [← Real.rpow_add hX_pos, show 1 - ρ₂_re + (ρ₂_re - 1) = 0 by ring, Real.rpow_zero, one_mul]
        _ ≤ (X ^ (1 - ρ₂_re) * (400 * ε_eff)) * (1 / 400 : ℝ) := by gcongr
        _ = X ^ (1 - ρ₂_re) * ε_eff := by ring
    have hlog_bd : Real.log ((1 / 400 : ℝ) / ε_eff) ≤ (1 - ρ₂_re) * Real.log X := (Real.log_le_log (by positivity) hinv).trans_eq (Real.log_rpow hX_pos _)
    calc (1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε_eff) ≤ (1 / 131 : ℝ) / L * ((1 - ρ₂_re) * Real.log X) := by gcongr
      _ ≤ (1 / 131 : ℝ) / L * ((1 - ρ₂_re) * (131 * L)) := by gcongr
      _ = 1 - ρ₂_re := by field_simp [hL_pos.ne']
  by_cases heff_eq : ε ≤ (1 / 400 : ℝ) * Real.exp (-3 * L)
  · rw [hε_eff_eq, max_eq_right heff_eq, div_mul_eq_div_div, div_self (by norm_num), Real.log_div one_pos.ne' (Real.exp_pos _).ne', Real.log_one, zero_sub, Real.log_exp, show -(-3 * L) = 3 * L by ring] at h_eff_bound
    have h3 : (1 / 44 : ℝ) ≤ (1 / 131 : ℝ) / L * (3 * L) := by rw [show (1 / 131 : ℝ) / L * (3 * L) = 3 / 131 * (L / L) by ring, div_self hL_pos.ne']; norm_num
    exact (min_le_left _ _).trans (h3.trans h_eff_bound)
  · rw [hε_eff_eq, max_eq_left (not_le.mp heff_eq).le] at h_eff_bound; exact (min_le_right _ _).trans h_eff_bound

/-- **`C_self = 0` Distinct-Character Deuring–Heilbronn Core (`GRH61a.1`):** -/
public theorem unconditional_dh_distinct_core {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 3 ≤ N₁) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁_ne1 : χ₁ ≠ 1) (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1)
    {L : ℝ} (hL_gt : 2 < L) (hN1_le_expL : (N₁ : ℝ) ≤ Real.exp L)
    (h_shift3 : ∀ {Z_nat : ℕ} {X : ℝ}, 1 ≤ Z_nat → 1 < X → 5 / 6 ≤ ρ₂.re →
      let S₃ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)
      ‖S₃‖ ≤ 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) :
    min (1 / 44 : ℝ) ((1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re := by
  by_cases h44 : 1 / 44 ≤ 1 - ρ₂.re
  · exact (min_le_left _ _).trans h44
  have hρ₂_lo : 5 / 6 ≤ ρ₂.re := by linarith
  set ε : ℝ := (1 - β₁) * L
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hβ₁_lt) hL_pos
  by_cases hε_ge : (1 / 400 : ℝ) ≤ ε
  · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.log_nonpos (by positivity) ((div_le_one hε_pos).mpr hε_ge))).trans (sub_pos.mpr hρ₂_re).le)
  have hε_lt : ε < (1 / 400 : ℝ) := not_le.mp hε_ge
  have hβ₁_lo_44 : 43 / 44 ≤ β₁ := by
    have h1 : 1 - β₁ < (1 / 400 : ℝ) / L := (lt_div_iff₀ hL_pos).mpr hε_lt
    have h2 : (1 / 400 : ℝ) / L ≤ 1 / 44 := by rw [div_le_iff₀ hL_pos]; linarith
    linarith
  have hβ₁_lo : 5 / 6 ≤ β₁ := by linarith
  set ε_eff : ℝ := max ε ((1 / 400 : ℝ) * Real.exp (-3 * L))
  have hε_eff_pos : 0 < ε_eff := lt_of_lt_of_le hε_pos (le_max_left _ _)
  have hε_le_eff : ε ≤ ε_eff := le_max_left _ _
  have hε_eff_lt : ε_eff < (1 / 400 : ℝ) := max_lt hε_lt (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by linarith)))
  set Z : ℝ := (4000 * (N₁ : ℝ) ^ 2 / ε_eff) ^ (44 / 21 : ℝ)
  have hN1_ge3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hZ_gt : (10 : ℝ) < Z := by
    have hb : (10 : ℝ) < 4000 * (N₁ : ℝ) ^ 2 / ε_eff := by rw [lt_div_iff₀ hε_eff_pos]; nlinarith
    exact hb.trans_le ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)))
  have hZ_gt1 : 1 < Z := by linarith
  have hZ_pos : 0 < Z := zero_lt_one.trans hZ_gt1
  set Z_nat : ℕ := ⌊Z⌋₊
  have hZ_nat_ge1 : 1 ≤ Z_nat := Nat.le_floor (by push_cast; linarith)
  have hZ_nat_le : (Z_nat : ℝ) ≤ Z := Nat.floor_le hZ_pos.le
  set X : ℝ := (32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff) ^ (2 : ℕ)
  have hX_base_gt : 32000 / ε_eff ≤ 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff := by
    have h1 := Real.one_le_exp (by linarith : 0 ≤ 2 * L)
    have h2 : 1 ≤ Z ^ 2 := by nlinarith
    have h12 : 1 ≤ Real.exp (2 * L) * Z ^ 2 := (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1 h2 zero_le_one (by positivity))
    exact div_le_div_of_nonneg_right (by calc 32000 = 32000 * 1 := (mul_one _).symm
      _ ≤ 32000 * (Real.exp (2 * L) * Z ^ 2) := by gcongr
      _ = 32000 * Real.exp (2 * L) * Z ^ 2 := by ring) hε_eff_pos.le
  have hX_gt100 : 100 < X := by
    have h1 := Real.one_le_exp (by linarith : 0 ≤ 2 * L)
    have h2 : 1 ≤ Z ^ 2 := by nlinarith
    have hb : 32000 < 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff := by
      rw [lt_div_iff₀ hε_eff_pos]
      have h12 : 1 ≤ Real.exp (2 * L) * Z ^ 2 := (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1 h2 zero_le_one (by positivity))
      calc 32000 * ε_eff < 32000 * 1 := by gcongr; linarith
        _ ≤ 32000 * (Real.exp (2 * L) * Z ^ 2) := by gcongr
        _ = 32000 * Real.exp (2 * L) * Z ^ 2 := by ring
    have hsq := pow_lt_pow_left₀ hb (by positivity) (by norm_num : 2 ≠ 0)
    dsimp only [X]; linarith
  have hX_gt1 : 1 < X := by linarith
  have hX_pos : 0 < X := zero_lt_one.trans hX_gt1
  have h4_div_X : 4 / X ≤ ε_eff := by
    rw [div_le_iff₀ hX_pos]
    have hb2 : (32000 / ε_eff) ^ 2 ≤ X := pow_le_pow_left₀ (by positivity) hX_base_gt 2
    have h32 : 4 ≤ (32000 / ε_eff) ^ 2 * ε_eff := by rw [show (32000 / ε_eff) ^ 2 * ε_eff = 32000 ^ 2 / ε_eff by field_simp [hε_eff_pos.ne'], le_div_iff₀ hε_eff_pos]; linarith
    exact h32.trans ((mul_le_mul_of_nonneg_right hb2 hε_eff_pos.le).trans_eq (mul_comm _ _))
  have h_logX_bd : Real.log X ≤ 131 * L := by
    obtain ⟨_, hl4k, hl32k⟩ := log_constants_upper
    have hl400 : Real.log 400 < 63 / 10 := by
      have := log_two_lt_seven_tenths; have h4 := Real.log_lt_log (by norm_num : (0 : ℝ) < 400) (by norm_num : (400 : ℝ) < (2 : ℝ) ^ 9); rw [Real.log_pow] at h4; push_cast at h4; linarith
    have hlog_N1 : Real.log (N₁ : ℝ) ≤ L := (Real.log_le_log (by positivity) hN1_le_expL).trans_eq (Real.log_exp L)
    have hlog_inv_eps : Real.log ε_eff⁻¹ ≤ (123 / 20 : ℝ) * L := by
      have hle : ε_eff⁻¹ ≤ 400 * Real.exp (3 * L) := by
        rw [inv_eq_one_div, div_le_iff₀ hε_eff_pos]
        have hexp : Real.exp (-3 * L) * Real.exp (3 * L) = 1 := by rw [← Real.exp_add, show -3 * L + 3 * L = 0 by ring, Real.exp_zero]
        calc 1 = ((1 / 400 : ℝ) * Real.exp (-3 * L)) * (400 * Real.exp (3 * L)) := by rw [show ((1 / 400 : ℝ) * Real.exp (-3 * L)) * (400 * Real.exp (3 * L)) = ((1 / 400 : ℝ) * 400) * (Real.exp (-3 * L) * Real.exp (3 * L)) by ring, hexp]; norm_num
          _ ≤ 400 * Real.exp (3 * L) * ε_eff := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (mul_comm _ _)
      calc Real.log ε_eff⁻¹ ≤ Real.log (400 * Real.exp (3 * L)) := Real.log_le_log (inv_pos.mpr hε_eff_pos) hle
        _ = Real.log 400 + 3 * L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ (123 / 20 : ℝ) * L := by linarith
    have hlog_Z : Real.log Z ≤ (2717 / 105 : ℝ) * L := by
      dsimp only [Z]; rw [Real.log_rpow (by positivity), show 4000 * (N₁ : ℝ) ^ 2 / ε_eff = (4000 * (N₁ : ℝ) ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
        Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; linarith
    dsimp only [X]; rw [Real.log_pow, show 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff = (32000 * Real.exp (2 * L) * Z ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
      Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne', Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]; push_cast; linarith
  have hZ_pow_bd : 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ ε_eff / 20 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hZ_gt1.le (by linarith : 1 / 2 - β₁ ≤ -21 / 44)
    have h2 : Z ^ (-21 / 44 : ℝ) = ε_eff / (4000 * (N₁ : ℝ) ^ 2) := by
      dsimp only [Z]; rw [← Real.rpow_mul (by positivity), show (44 / 21 : ℝ) * (-21 / 44 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
    rw [h2] at h1; calc 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ 200 * (N₁ : ℝ) ^ 2 * (ε_eff / (4000 * (N₁ : ℝ) ^ 2)) := by gcongr
      _ = ε_eff / 20 := by field_simp [show (N₁ : ℝ) ≠ 0 by positivity]; ring
  have hX_half_inv : X ^ (-1 / 2 : ℝ) = ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2) := by
    dsimp only [X]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; rw [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
  obtain ⟨_, _, hsh1_R1⟩ := shift1_fStar_residue_bound hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hZ_gt1
  set R₁ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hselS_ge1 : 1 ≤ selbergS Z_nat N₁ χ₁ := selbergS_ge_one hZ_nat_ge1 χ₁ h₁2
  set A₀ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re * (selbergS Z_nat N₁ χ₁)⁻¹ * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hA₀_ub : A₀ ≤ 1 + ε_eff / 20 := by
    rw [show A₀ = R₁ * (selbergS Z_nat N₁ χ₁)⁻¹ by dsimp only [A₀, R₁]; ring, mul_inv_le_iff₀ (by linarith)]
    have hm := le_mul_of_one_le_right (by positivity : 0 ≤ ε_eff / 20) hselS_ge1; linarith
  have herr_exp : 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ ε_eff / 40 := by
    have hZ_sq : (Z_nat : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_nat_le 2
    calc 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ 800 * Real.exp (2 * L) * Z ^ 2 * (ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2)) := by rw [← hX_half_inv]; gcongr
      _ = ε_eff / 40 := by field_simp [(Real.exp_pos (2 * L)).ne', hZ_pos.ne']; ring
  set S₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)
  have hsh2 := shift2_selbergH_upper_bound hZ_nat_ge1 hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hX_gt1
  have hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40 := by
    have hN_sq : (N₁ : ℝ) ^ 2 ≤ Real.exp (2 * L) := by rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp]; exact pow_le_pow_left₀ (by positivity) hN1_le_expL 2
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hsh2).2 (Real.rpow_nonneg hX_pos.le (β₁ - 1))
    have hXc1 : X ^ (β₁ - 1) * X ^ (1 - β₁) = 1 := by rw [← Real.rpow_add hX_pos, show β₁ - 1 + (1 - β₁) = 0 by ring, Real.rpow_zero]
    have hXc2 : X ^ (β₁ - 1) * X ^ (1 / 2 - β₁) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hS2_le : X ^ (β₁ - 1) * S₂ - A₀ ≤ 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by
      calc X ^ (β₁ - 1) * S₂ - A₀ = X ^ (β₁ - 1) * (S₂ - A₀ * X ^ (1 - β₁)) := by rw [mul_sub, ← mul_assoc, mul_comm (X ^ (β₁ - 1)) A₀, mul_assoc, hXc1, mul_one]
        _ ≤ X ^ (β₁ - 1) * (800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - β₁)) := hmul
        _ = 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by rw [← hXc2]; ring
    linarith only [hS2_le, herr_exp, (by gcongr : 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ))]
  set S₃ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)
  have hsh3 := h_shift3 hZ_nat_ge1 hX_gt1 hρ₂_lo
  have hS₃_scaled : X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ ε_eff / 40 := by
    have hXc2 : X ^ (ρ₂.re - 1) * X ^ (1 / 2 - ρ₂.re) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ X ^ (ρ₂.re - 1) * (800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) := by gcongr
      _ = 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by rw [← hXc2]; ring
      _ ≤ ε_eff / 40 := herr_exp
  have h_riesz_1 : riesz4 ((1 : ℝ) / X) = (1 - 1 / X) ^ 4 := by unfold riesz4; split_ifs with h <;> [rfl; exact False.elim (h ⟨div_pos one_pos hX_pos, (div_lt_one hX_pos).mpr hX_gt1⟩)]
  have h_riesz_nn : ∀ n : ℕ, 0 ≤ riesz4 ((n : ℝ) / X) := fun n => by unfold riesz4; split_ifs with h <;> [exact pow_nonneg (by linarith [h.2]) 4; exact le_rfl]
  have hX_1 : 1 ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hX_gt1.le)⟩
  have hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4 := (by norm_num : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) (by have : 1 / X ≤ 1 / 100 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith); linarith) 4)
  have hX_b1_lb : 1 - 131 * ε ≤ X ^ (β₁ - 1) := by
    rw [show X ^ (β₁ - 1) = Real.exp (-((1 - β₁) * Real.log X)) by rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring]
    have h2 : 1 - (1 - β₁) * Real.log X ≤ Real.exp (-((1 - β₁) * Real.log X)) := by linarith only [Real.add_one_le_exp (-((1 - β₁) * Real.log X))]
    have h3 : (1 - β₁) * Real.log X ≤ 131 * ε := (mul_le_mul_of_nonneg_left h_logX_bd (by linarith only [hβ₁_lt])).trans_eq (by dsimp only [ε]; ring)
    linarith only [h2, h3]
  let f₂ : ℕ → ℝ := fun n => selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)
  let f₃ : ℕ → ℝ := fun n => (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re
  have hterm_re : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, -(selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤ f₃ n := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnorm : ‖χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (selbergH_nonneg χ₁ h₁2 n),
        Real.norm_of_nonneg (h_riesz_nn n), ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hχ2 : ‖χ₂ (n : ZMod N₂)‖ ≤ 1 := χ₂.norm_le_one (n : ZMod N₂)
      have hsel_nn : 0 ≤ selbergH Z_nat N₁ χ₁ n := selbergH_nonneg χ₁ h₁2 n
      have hr_nn : 0 ≤ riesz4 ((n : ℝ) / X) := h_riesz_nn n
      have hp_nn : 0 ≤ (n : ℝ) ^ (-ρ₂.re) := Real.rpow_nonneg hn_pos.le (-ρ₂.re)
      calc ‖χ₂ (n : ZMod N₂)‖ * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) ≤ 1 * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by gcongr
        _ = _ := by ring
    linarith only [(Complex.abs_re_le_norm _).trans hnorm, neg_le_abs (f₃ n)]
  have hf3_1 : f₃ 1 = (1 - 1 / X) ^ 4 := by
    dsimp only [f₃]; rw [selbergH_one hZ_nat_ge1 χ₁ h₁2]
    simp only [Nat.cast_one, map_one, one_mul, Complex.one_cpow, Complex.ofReal_one, mul_one, h_riesz_1, Complex.ofReal_re]
  have hf2_1 : f₂ 1 = (1 - 1 / X) ^ 4 := by
    dsimp only [f₂]; rw [selbergH_one hZ_nat_ge1 χ₁ h₁2, Nat.cast_one, Real.one_rpow, one_mul, one_mul, h_riesz_1]
  by_cases hcmp : β₁ ≤ ρ₂.re
  · exfalso
    have h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃.re := by
      rw [show S₂ + S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (f₂ n + f₃ n) by dsimp only [S₂, S₃, f₂, f₃]; rw [Complex.re_sum, Finset.sum_add_distrib]]
      have h_nn1 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ f₂ n + f₃ n := fun n hn => by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        exact (neg_le_iff_add_nonneg'.mp (hterm_re n hn)).trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hcmp])) (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)) le_rfl)
      exact (by rw [hf2_1, hf3_1]; ring : 2 * (1 - 1 / X) ^ 4 = f₂ 1 + f₃ 1).trans_le (Finset.single_le_sum h_nn1 hX_1)
    exact distinct_cmp_le_false hX_gt1 hX_four hX_b1_lb hε_lt hε_eff_lt hA₀_ub hS₂_scaled hS₃_scaled (Complex.re_le_norm S₃) (norm_nonneg S₃) h_sum_lb hcmp
  · have hcmp' : ρ₂.re < β₁ := not_le.mp hcmp
    have h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 ≤ X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re := by
      rw [show X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (X ^ (β₁ - 1) * f₂ n + X ^ (ρ₂.re - 1) * f₃ n) by
        dsimp only [S₂, S₃, f₂, f₃]; rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]]
      have h_nn2 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ X ^ (β₁ - 1) * f₂ n + X ^ (ρ₂.re - 1) * f₃ n := fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hn_le_X : (n : ℝ) ≤ X := (Nat.floor_le hX_pos.le).trans' (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
        have hpow_cmp : X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re) ≤ X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hn_pos).mpr hn_le_X) hcmp'.le
          have h2 : ∀ r : ℝ, X ^ (r - 1) * (n : ℝ) ^ (-r) = X ^ (-1 : ℝ) * (X / (n : ℝ)) ^ r := fun r => by
            rw [Real.div_rpow hX_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, sub_eq_add_neg, Real.rpow_add hX_pos, mul_comm (X ^ r), Real.rpow_neg_one, ← Real.rpow_neg_one]; ring
          rw [h2 ρ₂.re, h2 β₁]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
        have hmul_le : X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤ X ^ (β₁ - 1) * f₂ n := by
          dsimp only [f₂]; rw [show X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) = selbergH Z_nat N₁ χ₁ n * (X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re)) * riesz4 ((n : ℝ) / X) by ring,
            show X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) = selbergH Z_nat N₁ χ₁ n * (X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁)) * riesz4 ((n : ℝ) / X) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)
        exact (mul_nonneg (Real.rpow_nonneg hX_pos.le _) (neg_le_iff_add_nonneg'.mp (hterm_re n hn))).trans_eq (mul_add _ _ _) |>.trans (add_le_add hmul_le le_rfl)
      exact (by rw [hf2_1, hf3_1]; ring : (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 = X ^ (β₁ - 1) * f₂ 1 + X ^ (ρ₂.re - 1) * f₃ 1).trans_le (Finset.single_le_sum h_nn2 hX_1)
    exact distinct_cmp_lt_bound hL_pos hX_gt100 hX_four hβ₁_lt hρ₂_re hε_eff_pos hε_le_eff h4_div_X h_logX_bd hX_b1_lb hA₀_ub hS₂_scaled hS₃_scaled (Complex.re_le_norm S₃) h_sum_lb rfl

-- SECTION 2: TIGHT DISTINCT-CHAR CONTRACT, `#085` WIDENING & DOWNSTREAM WIRING

/-- **Tight Unconditional Distinct-Character Deuring–Heilbronn Repulsion (`GRH61a.2a`):** -/
public theorem unconditional_deuring_heilbronn_distinct_chars_tight {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 44 : ℝ) ((1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re := by
  intro L
  have hN1_3 : 3 ≤ N₁ := three_le_of_primitive_two_le hN₁ h₁p
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hL_gt : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3))) by dsimp only [L]; ring]
    exact log_two_le_gt_two hN1_3 (by nlinarith [abs_nonneg ρ₂.im])
  have hN1_exp : (N₁ : ℝ) ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]; have : (1 : ℝ) ≤ (N₂ : ℝ) * (|ρ₂.im| + 3) := by nlinarith [abs_nonneg ρ₂.im]
    calc (N₁ : ℝ) = (N₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) := by gcongr
      _ = _ := by ring
  refine unconditional_dh_distinct_core (χ₂ := χ₂) hN1_3 (ne_one_of_isPrimitive_two_le hN₁ h₁p) h₁2 hβ₁_lt hβ₁_zero hρ₂_re hL_gt hN1_exp fun {Z_nat X} _ hX hρ₂_lo => ?_
  have hsh := shift3_distinct_char_bound (Z := Z_nat) hN₁ hN₂ h₁p h₂p h₁2 hdist hρ₂_lo hρ₂_re hρ₂_zero hX
  have hexp2L : (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 = Real.exp (2 * L) := by
    rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp, Real.exp_log (by positivity)]; ring
  rw [← hexp2L]; exact hsh.trans_eq (by ring)

public noncomputable def dhContractDistinctUnconditional : DeuringHeilbronnStripContract where
  c₁ := 1 / 262
  c₂ := 1 / 800
  δ_abs := 1 / 45
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

public theorem dhContractDistinctUnconditional_beats_unconditional :
    dhContractUnconditional.c₁ < dhContractDistinctUnconditional.c₁ ∧
    dhContractDistinctUnconditional.c₂ = (25 * 10 ^ 12 : ℝ) * dhContractUnconditional.c₂ ∧
    dhContractUnconditional.c₂ < dhContractDistinctUnconditional.c₂ ∧
    dhContractDistinctUnconditional.δ_abs = dhContractUnconditional.δ_abs ∧
    (∀ Q : ℕ, 2 ≤ Q → ∀ ε : ℝ, 0 < ε → ε < dhContractDistinctUnconditional.c₂ →
      dhWidth dhContractUnconditional ε Q ≤ dhWidth dhContractDistinctUnconditional ε Q) := by
  refine ⟨by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num,
    by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num,
    by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num,
    by unfold dhContractUnconditional dhContractDistinctUnconditional; rfl, fun Q hQ ε hε_pos hε_lt => ?_⟩
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlog_new_pos : 0 < Real.log (dhContractDistinctUnconditional.c₂ / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt)
  have hlog_le : Real.log (dhContractUnconditional.c₂ / ε) ≤ Real.log (dhContractDistinctUnconditional.c₂ / ε) :=
    Real.log_le_log (div_pos dhContractUnconditional.hc₂_pos hε_pos) (div_le_div_of_nonneg_right (by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num) hε_pos.le)
  have hdiv_le : (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε)) / Real.log (4 * (Q : ℝ)) ≤
      (dhContractDistinctUnconditional.c₁ * Real.log (dhContractDistinctUnconditional.c₂ / ε)) / Real.log (4 * (Q : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hlog4Q_pos.le
    by_cases hneg : Real.log (dhContractUnconditional.c₂ / ε) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos dhContractUnconditional.hc₁_pos.le hneg).trans (mul_nonneg dhContractDistinctUnconditional.hc₁_pos.le hlog_new_pos.le)
    · exact mul_le_mul (by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num) hlog_le (not_le.mp hneg).le dhContractDistinctUnconditional.hc₁_pos.le
  unfold dhWidth; exact min_le_min (by unfold dhContractUnconditional dhContractDistinctUnconditional; norm_num) hdiv_le

/-- Unconditional `DeuringHeilbronnStripHypothesis` for `dhContractDistinctUnconditional`. -/
public theorem unconditional_distinct_dh_strip_hypothesis {Q N₁ : ℕ} [NeZero N₁]
    (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁}
    (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) :
    DeuringHeilbronnStripHypothesis dhContractDistinctUnconditional Q χ₁ β₁ := by
  intro N₂ hNe₂ hN₂ hN₂Q χ₂ h₂p hdist s hs_lo hs_lt him hs_zero
  set LQ : ℝ := Real.log (4 * (Q : ℝ)); set L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|s.im| + 3))
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hLQ_pos : 0 < LQ := Real.log_pos (by linarith)
  have hL_gt2 : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|s.im| + 3))) by dsimp only [L]; ring]
    exact log_two_le_gt_two (three_le_of_primitive_two_le hN₁ h₁p) (by nlinarith [abs_nonneg s.im])
  have hL_lt : L < 2 * LQ := by
    have hq1 : (N₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₁Q
    have hq2 : (N₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₂Q
    have h1 : (N₁ * N₂ : ℝ) * (|s.im| + 3) < (4 * (Q : ℝ)) ^ 2 := by
      have hQQ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul hq1 hq2 (Nat.cast_nonneg N₂) (by linarith)
      have h4Q : 4 * ((Q : ℝ) * (Q : ℝ)) < (4 * (Q : ℝ)) ^ 2 := by nlinarith [hQR]
      have hi : |s.im| + 3 ≤ 4 := by linarith
      calc (N₁ * N₂ : ℝ) * (|s.im| + 3) ≤ ((N₁ : ℝ) * (N₂ : ℝ)) * 4 := by gcongr
        _ ≤ 4 * ((Q : ℝ) * (Q : ℝ)) := by linarith
        _ < (4 * (Q : ℝ)) ^ 2 := h4Q
    calc L < Real.log ((4 * (Q : ℝ)) ^ 2) := Real.log_lt_log (by positivity) h1
      _ = 2 * LQ := by rw [Real.log_pow]; push_cast; rfl
  have hDH := unconditional_deuring_heilbronn_distinct_chars_tight hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hs_lt hs_zero
  by_cases hneg : Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ)) ≤ 0
  · have h_w_le0 : dhWidth dhContractDistinctUnconditional ((1 - β₁) * LQ) Q ≤ 0 := by
      unfold dhWidth dhContractDistinctUnconditional; dsimp only
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) hLQ_pos.le)
    linarith [sub_pos.mpr hs_lt]
  · have hlog_pos : 0 < Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ)) := not_le.mp hneg
    have h_arg_le : (1 / 800 : ℝ) / ((1 - β₁) * LQ) ≤ (1 / 400 : ℝ) / ((1 - β₁) * L) := by
      rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos) (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))]; nlinarith [sub_pos.mpr hβ₁_lt]
    have hlog_le := Real.log_le_log (div_pos (by norm_num) (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos)) h_arg_le
    have hpref_lt : (1 / 262 : ℝ) / LQ < (1 / 131 : ℝ) / L := by rw [div_lt_div_iff₀ hLQ_pos (by linarith)]; linarith
    have h_arm_lt : ((1 / 262 : ℝ) * Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ))) / LQ <
        (1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L)) := by
      rw [mul_div_right_comm]; exact (mul_lt_mul_of_pos_right hpref_lt hlog_pos).trans_le (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hwidth_lt : dhWidth dhContractDistinctUnconditional ((1 - β₁) * LQ) Q <
        min (1 / 44 : ℝ) ((1 / 131 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) := by
      unfold dhWidth dhContractDistinctUnconditional; dsimp only
      exact lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt h_arm_lt)
    linarith [hs_lo, hDH, hwidth_lt]

/-- Unconditional `#085` Hemisphere Widening for `dhContractDistinctUnconditional`. -/
public theorem unconditional_distinct_dh_window_hemisphere_widening
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractDistinctUnconditional ε Q)
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
    (ε < dhContractDistinctUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinctUnconditional.c₁) →
      r_Page < dhContractDistinctUnconditional.δ_abs → r_Page < r_DH) :=
  deuring_heilbronn_window_hemisphere_widening dhContractDistinctUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt
    hβ₁_zero hβ₁_page (unconditional_distinct_dh_strip_hypothesis hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero)

/-- **Tight Distinct-Char Downstream Wiring into `GRH38` Twin Gate 4 + `GRH43b` Circle Switch (`GRH61a.2b`):** -/
public theorem unconditional_distinct_dh_twin_gate4_and_circleSwitch_upgrade
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁)
    {D step b₁ b₂ L m : ℕ} {χT : ℕ → ℤ} (Q_sel Q₂ : Finset ℕ)
    (hχT : IsPrimeQuadChar D χT) (hD7 : 7 ≤ D) (hD34 : χT (D - 1) = -1)
    (hb : b₁ ≤ b₂) (hcop_sD : Nat.Coprime step D) (hgap_D : ¬ (D ∣ (b₂ - b₁)))
    (hdisj : Disjoint Q_sel Q₂) (hD_sel : D ∉ Q_sel) (hD_Q₂ : D ∉ Q₂)
    (hQsel : ∀ q ∈ Q_sel, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)))
    (hQ₂ : ∀ q ∈ Q₂, Nat.Prime q ∧ 5 ≤ q ∧ Nat.Coprime step q ∧ ¬ (q ∣ (b₂ - b₁)) ∧
      ∀ d ∈ Finset.Ico 1 L, twinAutocorrForbiddenCount step (b₂ - b₁) q d = 4) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ)); let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractDistinctUnconditional ε Q)
    let P₁ := D * ∏ q ∈ Q_sel, q; let P₂ := ∏ q ∈ Q₂, q; let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χT Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r =>
      (if χT (step * r + b₁) = -1 ∧ χT (step * r + b₂) = -1 then 1 else 0) * harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a =>
      slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    (((∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
        ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
      (ε < dhContractDistinctUnconditional.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinctUnconditional.c₁) →
        r_Page < dhContractDistinctUnconditional.δ_abs → r_Page < r_DH)) ∧
      (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
        (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card)))) ∧
    ((∀ {k t_wave r_slot : ℕ}, 1 ≤ k → 1 ≤ t_wave →
        Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
        mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
          (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ)))) ∧
      (∀ {t_wave r_slot : ℕ}, 1 ≤ t_wave → (mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)).re = 1 / 2)) := by
  have hdh := unconditional_distinct_dh_strip_hypothesis hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero
  exact ⟨deuringHeilbronn_twin_gate4_siegel_character_dichotomy dhContractDistinctUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh Q_sel Q₂ hχT hD7 hD34 hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂,
    (allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge dhContractDistinctUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh).1,
    (allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge dhContractDistinctUnconditional hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh).2.1⟩

-- SECTION 3: `#010`/`#013` ODD PVEN-WHEEL MULTIPLICATIVE DIPOLE & CHIRAL SPLIT

private lemma nat_dvd_natAbs_iff (d : ℕ) (n : ℤ) : d ∣ n.natAbs ↔ (d : ℤ) ∣ n := by
  rcases Int.natAbs_eq n with h | h
  · conv_rhs => rw [h]
    exact Int.natCast_dvd_natCast.symm
  · conv_rhs => rw [h, dvd_neg]
    exact Int.natCast_dvd_natCast.symm

private lemma sum_range_mul_eq (D m : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range (m * D), f r = ∑ q ∈ Finset.range m, ∑ s ∈ Finset.range D, f (q * D + s) := by
  induction m with | zero => simp | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma moebius_mask_int {W : ℕ} (hW : 1 ≤ W) (n : ℤ) :
    (if Nat.gcd n.natAbs W = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ W.divisors, if (d : ℤ) ∣ n then (ArithmeticFunction.moebius d : ℤ) else 0 := by
  have hgcd_ne : Nat.gcd n.natAbs W ≠ 0 := fun h0 => by have := Nat.gcd_eq_zero_iff.mp h0; lia
  have hmob : (∑ d ∈ (Nat.gcd n.natAbs W).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd n.natAbs W = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd n.natAbs W)) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h; exact h
  have hdiv_eq : (Nat.gcd n.natAbs W).divisors = W.divisors.filter (fun (d : ℕ) => (d : ℤ) ∣ n) := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ← nat_dvd_natAbs_iff]
    exact ⟨fun ⟨⟨hdn, hdW⟩, _⟩ => ⟨⟨hdW, by lia⟩, hdn⟩, fun ⟨⟨hdW, _⟩, hdn⟩ => ⟨⟨hdn, hdW⟩, hgcd_ne⟩⟩
  rw [← hmob, hdiv_eq, Finset.sum_filter]

private lemma prod_one_sub_eq_moebius_sum {W : ℕ} (hsq : Squarefree W)
    (χZ : ℤ → ℤ) (h1 : χZ 1 = 1) (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) :
    ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) = ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      ∑ d ∈ (∏ p ∈ S, p).divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) = ∏ p ∈ S, (1 - χZ (p : ℤ)) := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp [h1]
    | @insert p T hpT ih =>
      have hp := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp (hT q hq)).mpr (fun heq => hpT (heq ▸ hq))
      have hm_ne : (∏ q ∈ T, q) ≠ 0 := (Finset.prod_pos fun q hq => (hT q hq).pos).ne'
      have hsplit_div : ∑ d ∈ (p * ∏ q ∈ T, q).divisors, (ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ) =
          (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) * ∑ b ∈ (∏ q ∈ T, q).divisors, (ArithmeticFunction.moebius b : ℤ) * χZ (b : ℤ) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine (Finset.sum_bij (fun (ab : ℕ × ℕ) _ => ab.1 * ab.2)
          (fun ab hab => Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).1) (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).2), mul_ne_zero hp.ne_zero hm_ne⟩)
          (fun a₁ h₁ a₂ h₂ heq => by
            simp only [Finset.mem_product, Nat.mem_divisors] at h₁ h₂
            have ha := Nat.dvd_antisymm ((hcop.coprime_dvd_left h₁.1.1).coprime_dvd_right h₂.2.1 |>.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right _ _))
              ((hcop.coprime_dvd_left h₂.1.1).coprime_dvd_right h₁.2.1 |>.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right _ _))
            exact Prod.ext ha (Nat.mul_left_cancel (Nat.pos_of_ne_zero fun h0 => hp.ne_zero (zero_dvd_iff.mp (h0 ▸ h₁.1.1))) (ha ▸ heq)))
          (fun d hd => by obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
                          exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hp.ne_zero⟩, Nat.mem_divisors.mpr ⟨hb, hm_ne⟩⟩, rfl⟩)
          (fun ab hab => by
            have hcop_ab := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).1)).coprime_dvd_right (Nat.dvd_of_mem_divisors (Finset.mem_product.mp hab).2)
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab, Nat.cast_mul, hmul]; ring)).symm
      have hpdiv : p.divisors = {1, p} := by
        ext a; simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨ha, _⟩ => (Nat.dvd_prime hp).mp ha, fun h => h.elim (fun h => by subst h; exact ⟨one_dvd p, hp.ne_zero⟩) (fun h => by subst h; exact ⟨dvd_rfl, hp.ne_zero⟩)⟩
      have hp_sum : (∑ a ∈ p.divisors, (ArithmeticFunction.moebius a : ℤ) * χZ (a : ℤ)) = 1 - χZ (p : ℤ) := by
        rw [hpdiv, Finset.sum_pair hp.ne_one.symm, ArithmeticFunction.isMultiplicative_moebius.map_one, ArithmeticFunction.moebius_apply_prime hp]; simp [h1]; ring
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT, hsplit_div, hp_sum, ih hT]
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  exact hgen W.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma divisor_descent_stats {D g : ℕ} (hD : 1 ≤ D) (hg_pos : 1 ≤ g) (hgD : g ∣ D)
    (χZ : ℤ → ℤ) (h_D : ℤ) (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x) (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0) (hdip : (∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D)
    (hg_ne0 : χZ (g : ℤ) ≠ 0) :
    let D' := D / g; 1 ≤ D' ∧ (∀ x : ℤ, χZ (x + (D' : ℤ)) = χZ x) ∧
    (∑ s ∈ Finset.range D', χZ (s : ℤ)) = 0 ∧ (∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ)) = -(D' : ℤ) * h_D := by
  set D' := D / g; have hgD'_eq : g * D' = D := Nat.mul_div_cancel' hgD; have hD'_pos : 1 ≤ D' := Nat.div_pos (Nat.le_of_dvd hD hgD) hg_pos
  have hper' : ∀ x : ℤ, χZ (x + (D' : ℤ)) = χZ x := fun x => mul_left_cancel₀ hg_ne0 <| by
    rw [← hmul, show (g : ℤ) * (x + (D' : ℤ)) = (g : ℤ) * x + (D : ℤ) by rw [mul_add, ← Nat.cast_mul, hgD'_eq], hper, hmul]
  have hzero' : ∑ s ∈ Finset.range D', χZ (s : ℤ) = 0 := by
    have hsum_g : ∑ r ∈ Finset.range (g * D'), χZ (r : ℤ) = (g : ℤ) * ∑ s ∈ Finset.range D', χZ (s : ℤ) := by
      rw [sum_range_mul_eq, Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl fun s _ => by
        rw [show ((q * D' + s : ℕ) : ℤ) = (s : ℤ) + (q : ℤ) * (D' : ℤ) by push_cast; ring, periodic_add_mul_int D' χZ hper'] :
        ∀ q ∈ Finset.range g, ∑ s ∈ Finset.range D', χZ ((q * D' + s : ℕ) : ℤ) = ∑ s ∈ Finset.range D', χZ (s : ℤ)),
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hgD'_eq, hzero] at hsum_g; exact (mul_eq_zero.mp hsum_g.symm).resolve_left (by positivity)
  have hdip' : ∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ) = -(D' : ℤ) * h_D := by
    have h23 := anchored_waveBlock_dipole_conservation_010_013.1 D' D hD'_pos hD χZ hper' hzero' 0
    rw [Nat.lcm_eq_right ⟨g, by rw [mul_comm, hgD'_eq]⟩, show D / D' = g by rw [← hgD'_eq, Nat.mul_div_cancel g hD'_pos], zero_mul] at h23
    simp only [zero_add] at h23
    apply mul_left_cancel₀ (by positivity : (g : ℤ) ≠ 0)
    have hDZ : (D : ℤ) = (g : ℤ) * (D' : ℤ) := by exact_mod_cast hgD'_eq.symm
    calc (g : ℤ) * ∑ s ∈ Finset.range D', (s : ℤ) * χZ (s : ℤ) = -(D : ℤ) * h_D := by rw [← h23, hdip]
      _ = (g : ℤ) * (-(D' : ℤ) * h_D) := by rw [hDZ]; ring
  exact ⟨hD'_pos, hper', hzero', hdip'⟩

private lemma slice_dvd_wave_int {A d : ℕ} (hdA : d ∣ A) (hd_pos : 0 < d) (t : ℤ) (g : ℤ → ℤ) :
    ∑ r ∈ Finset.range A, (if (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ) then g (t * (A : ℤ) + (r : ℤ)) else 0) =
      ∑ s ∈ Finset.range (A / d), g ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) := by
  have hAd : A = d * (A / d) := (Nat.mul_div_cancel' hdA).symm
  have hd_iff : ∀ r : ℕ, ((d : ℤ) ∣ t * (A : ℤ) + (r : ℤ)) ↔ d ∣ r := fun r => by
    rw [Int.dvd_add_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdA) t), Int.natCast_dvd_natCast]
  have hfil : (Finset.range A).filter (fun (r : ℕ) => (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ)) = (Finset.range (A / d)).image (fun (s : ℕ) => d * s) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hd_iff]
    exact ⟨fun ⟨hr, k, hk⟩ => ⟨k, (Nat.lt_div_iff_mul_lt' hdA _).mpr (by rw [← hk]; exact hr), hk.symm⟩,
      fun ⟨s, hs, hs_eq⟩ => ⟨by rw [← hs_eq, hAd]; exact Nat.mul_lt_mul_of_pos_left hs hd_pos, s, hs_eq.symm⟩⟩
  rw [← Finset.sum_filter, hfil, Finset.sum_image (fun x _ y _ h => Nat.mul_left_cancel hd_pos h)]
  exact Finset.sum_congr rfl fun s _ => by congr 1; calc t * (A : ℤ) + ((d * s : ℕ) : ℤ) = t * ((d * (A / d) : ℕ) : ℤ) + ((d * s : ℕ) : ℤ) := by rw [← hAd]
    _ = _ := by push_cast; ring

private lemma odd_sum_zero_of_periodic_zero_dipole {A : ℕ} (hA : 1 ≤ A) (g : ℤ → ℤ)
    (hper : ∀ x : ℤ, g (x + (A : ℤ)) = g x) (hmul : ∀ a b : ℤ, g (a * b) = g a * g b)
    (hzero : ∑ r ∈ Finset.range A, g (r : ℤ) = 0) (hdip : ∑ r ∈ Finset.range A, (r : ℤ) * g (r : ℤ) = 0)
    (hodd : (∀ x : ℤ, g (-x) = -g x) ∨ g 2 = 0) :
    (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), g (r : ℤ)) = 0 ∧
    (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ)) = 0 := by
  have hclose : (∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0) →
      (∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), (r : ℤ) * g (r : ℤ) = 0) →
      (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), g (r : ℤ)) = 0 ∧
      (∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ)) = 0 := fun hse hde =>
    ⟨by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => g (r : ℤ))],
     by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * g (r : ℤ))]⟩
  by_cases hg2 : g 2 = 0
  · have he0 : ∀ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0 := fun r hr => by
      have hr0 : r % 2 = 0 := by have := (Finset.mem_filter.mp hr).2; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp_all
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hr0; rw [hk, Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul, hg2, zero_mul]
    exact hclose (Finset.sum_eq_zero he0) (Finset.sum_eq_zero fun r hr => by rw [he0 r hr, mul_zero])
  have hneg : ∀ x : ℤ, g (-x) = -g x := hodd.resolve_right hg2
  have hg0 : g 0 = 0 := by have := hneg 0; rw [neg_zero] at this; linarith
  by_cases h2A : 2 ∣ A
  · set B := A / 2; have h2B : 2 * B = A := Nat.mul_div_cancel' h2A
    have hperB : ∀ x : ℤ, g (x + (B : ℤ)) = g x := fun x => mul_left_cancel₀ hg2 <| by
      rw [← hmul, show (2 : ℤ) * (x + (B : ℤ)) = 2 * x + (A : ℤ) by rw [mul_add, ← h2B]; push_cast; ring, hper, hmul]
    have hsum_2B : ∀ f : ℕ → ℤ, ∑ r ∈ Finset.range (2 * B), f r = ∑ s ∈ Finset.range B, f s + ∑ s ∈ Finset.range B, f (B + s) := fun f => by
      rw [sum_range_mul_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => by congr 1; ring
    have hzeroB : ∑ s ∈ Finset.range B, g (s : ℤ) = 0 := by
      have h1 := hzero; rw [← h2B, hsum_2B] at h1
      rw [Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_add, add_comm, hperB] : ∀ s ∈ Finset.range B, g ((B + s : ℕ) : ℤ) = g (s : ℤ))] at h1; linarith
    have hdipB : ∑ s ∈ Finset.range B, (s : ℤ) * g (s : ℤ) = 0 := by
      have h1 := hdip; rw [← h2B, hsum_2B] at h1
      have h2 : ∑ s ∈ Finset.range B, ((B + s : ℕ) : ℤ) * g ((B + s : ℕ) : ℤ) = ∑ s ∈ Finset.range B, (s : ℤ) * g (s : ℤ) := by
        rw [Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_add, show g ((B : ℤ) + (s : ℤ)) = g (s : ℤ) by rw [add_comm]; exact hperB _]; ring :
          ∀ s ∈ Finset.range B, ((B + s : ℕ) : ℤ) * g ((B + s : ℕ) : ℤ) = (B : ℤ) * g (s : ℤ) + (s : ℤ) * g (s : ℤ)), Finset.sum_add_distrib, ← Finset.mul_sum, hzeroB, mul_zero, zero_add]
      linarith
    have hev : (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range B).image (fun s => 2 * s) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; exact ⟨fun ⟨hr, hn⟩ => ⟨r / 2, by lia, by lia⟩, fun ⟨s, hs, hs_eq⟩ => ⟨by lia, by lia⟩⟩
    refine hclose (by rw [hev, Finset.sum_image (fun _ _ _ _ h => by lia)]; simp_rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul, ← Finset.mul_sum, hzeroB, mul_zero])
      (by rw [hev, Finset.sum_image (fun _ _ _ _ h => by lia), Finset.sum_congr rfl (fun s _ => by rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]; ring :
        ∀ s ∈ Finset.range B, ((2 * s : ℕ) : ℤ) * g ((2 * s : ℕ) : ℤ) = 2 * g 2 * ((s : ℤ) * g (s : ℤ))), ← Finset.mul_sum, hdipB, mul_zero])
  · set B := (A - 1) / 2
    have hA_eq : A = 2 * B + 1 := by lia
    set S_half := ∑ k ∈ Finset.Icc 1 B, g (k : ℤ)
    have hsp_B : Finset.range A = Finset.range (B + 1) ∪ Finset.Ico (B + 1) A := by ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; lia
    have hdj_B : Disjoint (Finset.range (B + 1)) (Finset.Ico (B + 1) A) := by rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; lia
    have h0B : Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) := by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    have hev_set : (Finset.range A).filter (fun s => ¬ s % 2 = 1) = (Finset.range (B + 1)).image (fun r => 2 * r) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; exact ⟨fun ⟨hs, hn⟩ => ⟨s / 2, by lia, by lia⟩, fun ⟨r, hr, hr_eq⟩ => ⟨by lia, by lia⟩⟩
    have hShalf_zero : S_half = 0 := by
      have hod_set : (Finset.range A).filter (fun s => s % 2 = 1) = (Finset.Ico (B + 1) A).image (fun r => 2 * r - A) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]; exact ⟨fun ⟨hs, hs2⟩ => ⟨(s + A) / 2, ⟨by lia, by lia⟩, by lia⟩, fun ⟨r, ⟨hr1, hr2⟩, hr_eq⟩ => ⟨by lia, by lia⟩⟩
      have htot := (Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun s => s % 2 = 1) (fun s => (s : ℤ) * g (s : ℤ))).symm
      rw [hod_set, hev_set, Finset.sum_image (fun x hx y hy h => by simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy; lia), Finset.sum_image (fun _ _ _ _ h => by lia)] at htot
      have h1 : ∑ r ∈ Finset.range (B + 1), ((2 * r : ℕ) : ℤ) * g ((2 * r : ℕ) : ℤ) = 2 * g 2 * ∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]; ring
      have h2 : ∑ r ∈ Finset.Ico (B + 1) A, ((2 * r - A : ℕ) : ℤ) * g ((2 * r - A : ℕ) : ℤ) =
          2 * g 2 * ∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ) - (A : ℤ) * g 2 * ∑ r ∈ Finset.Ico (B + 1) A, g (r : ℤ) := by
        rw [Finset.sum_congr rfl (fun r hr => by
          have hr1 := (Finset.mem_Ico.mp hr).1
          have hg2r : g ((2 * r - A : ℕ) : ℤ) = g 2 * g (r : ℤ) := by rw [Nat.cast_sub (by lia), Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, show 2 * (r : ℤ) - (A : ℤ) = 2 * (r : ℤ) + (-1 : ℤ) * (A : ℤ) by ring, periodic_add_mul_int A g hper, hmul]
          rw [hg2r, Nat.cast_sub (by lia)]; push_cast; ring : ∀ r ∈ Finset.Ico (B + 1) A, ((2 * r - A : ℕ) : ℤ) * g ((2 * r - A : ℕ) : ℤ) = 2 * g 2 * ((r : ℤ) * g (r : ℤ)) - (A : ℤ) * g 2 * g (r : ℤ)),
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hico_sum : ∑ r ∈ Finset.Ico (B + 1) A, g (r : ℤ) = -S_half := by
        have hz := hzero; rw [hsp_B, Finset.sum_union hdj_B, h0B, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), Nat.cast_zero, hg0, zero_add] at hz; linarith
      have hsp_dip := hdip; rw [hsp_B, Finset.sum_union hdj_B] at hsp_dip
      have hmul_zero : ((A : ℤ) * g 2) * S_half = 0 := by
        rw [hdip, h1, h2, hico_sum] at htot
        have hfac : 2 * g 2 * (∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ)) + 2 * g 2 * (∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ)) =
            2 * g 2 * (∑ r ∈ Finset.range (B + 1), (r : ℤ) * g (r : ℤ) + ∑ r ∈ Finset.Ico (B + 1) A, (r : ℤ) * g (r : ℤ)) := by ring
        rw [hsp_dip, mul_zero] at hfac
        linarith [show (A : ℤ) * g 2 * (-S_half) = -(((A : ℤ) * g 2) * S_half) by ring]
      exact (mul_eq_zero.mp hmul_zero).resolve_left (mul_ne_zero (by positivity) hg2)
    have hse : ∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), g (r : ℤ) = 0 := by
      rw [hev_set, Finset.sum_image (fun _ _ _ _ h => by lia)]
      simp_rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul]
      rw [← Finset.mul_sum, h0B, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), Nat.cast_zero, hg0, zero_add,
        show (∑ x ∈ Finset.Icc 1 B, g (x : ℤ)) = S_half from rfl, hShalf_zero, mul_zero]
    have hodd_pair : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 1), (r : ℤ) * g (r : ℤ) = ∑ r ∈ (Finset.range A).filter (fun r => ¬ r % 2 = 1), (r : ℤ) * g (r : ℤ) := by
      have hod_bij : (Finset.range A).filter (fun s => s % 2 = 1) = (Finset.Icc 1 B).image (fun k => A - 2 * k) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Icc]; exact ⟨fun ⟨hs, hs2⟩ => ⟨(A - s) / 2, ⟨by lia, by lia⟩, by lia⟩, fun ⟨k, ⟨hk1, hkB⟩, hk_eq⟩ => ⟨by lia, by lia⟩⟩
      have hev_bij : (Finset.range A).filter (fun s => ¬ s % 2 = 1) = insert 0 ((Finset.Icc 1 B).image (fun k => 2 * k)) := by rw [hev_set, h0B, Finset.image_insert, mul_zero]
      rw [hod_bij, hev_bij, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨k, ⟨hk1, _⟩, hk0⟩; lia), Nat.cast_zero, hg0, mul_zero, zero_add,
        Finset.sum_image (fun x hx y hy h => by simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; lia), Finset.sum_image (fun _ _ _ _ h => by lia),
        Finset.sum_congr rfl (fun k hk => by
          have hkB := (Finset.mem_Icc.mp hk).2
          have hgk : g ((A - 2 * k : ℕ) : ℤ) = -(g 2 * g (k : ℤ)) := by rw [Nat.cast_sub (by lia), show (A : ℤ) - ((2 * k : ℕ) : ℤ) = -(2 * k : ℤ) + 1 * (A : ℤ) by push_cast; ring, periodic_add_mul_int A g hper, hneg, hmul (2 : ℤ) (k : ℤ)]
          rw [hgk, Nat.cast_sub (by lia), Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by norm_num, hmul (2 : ℤ) (k : ℤ)]; ring :
          ∀ k ∈ Finset.Icc 1 B, ((A - 2 * k : ℕ) : ℤ) * g ((A - 2 * k : ℕ) : ℤ) = -(A : ℤ) * g 2 * g (k : ℤ) + ((2 * k : ℕ) : ℤ) * g ((2 * k : ℕ) : ℤ)),
        Finset.sum_add_distrib, ← Finset.mul_sum, show (∑ x ∈ Finset.Icc 1 B, g (x : ℤ)) = S_half from rfl, hShalf_zero, mul_zero, zero_add]
    exact hclose hse (by linarith [Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * g (r : ℤ))])

/-- **`#010`/`#013` Odd Pven-Wheel Multiplicative Dipole Identity & Chiral Antipodal Split (`GRH61a.3`):** -/
public theorem pvenWheel_dipole_multiplicative_identity_and_chiral_antipodal
    {D W : ℕ} (hD : 1 ≤ D) (hW : 1 ≤ W) (_hW2 : Nat.Coprime W 2) (hsq : Squarefree W)
    (χZ : ℤ → ℤ) (h_D : ℤ) (hper : ∀ x : ℤ, χZ (x + (D : ℤ)) = χZ x)
    (hmul : ∀ a b : ℤ, χZ (a * b) = χZ a * χZ b) (h1 : χZ 1 = 1)
    (hzero : (∑ r ∈ Finset.range D, χZ (r : ℤ)) = 0)
    (hdip : (∑ r ∈ Finset.range D, (r : ℤ) * χZ (r : ℤ)) = -(D : ℤ) * h_D) :
    let χZ_W : ℤ → ℤ := fun n => if Nat.gcd n.natAbs W = 1 then χZ n else 0; let A := Nat.lcm D W
    (∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -(A : ℤ) * h_D * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ))) ∧
    ((∃ p ∈ W.primeFactors, χZ (p : ℤ) = 1) → ∀ t : ℤ,
      let D_W_plus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
      let D_W_minus := ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (((∀ x : ℤ, χZ (-x) = -χZ x) ∨ χZ 2 = 0) → D_W_plus + D_W_minus = 0 ∧ D_W_plus = -D_W_minus)) := by
  intro χZ_W A; have hA_pos : 1 ≤ A := Nat.succ_le_of_lt (Nat.lcm_pos hD hW)
  have hslice_all : ∀ (f : ℤ → ℤ) (t : ℤ), ∑ r ∈ Finset.range A, f (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) =
      ∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) *
        ∑ s ∈ Finset.range (A / d), f ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) := fun f t => by
    have h1_sum : ∑ r ∈ Finset.range A, f (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) =
        ∑ r ∈ Finset.range A, ∑ d ∈ W.divisors, (if (d : ℤ) ∣ t * (A : ℤ) + (r : ℤ) then
          (ArithmeticFunction.moebius d : ℤ) * (f (t * (A : ℤ) + (r : ℤ)) * χZ (t * (A : ℤ) + (r : ℤ))) else 0) :=
      Finset.sum_congr rfl fun r _ => by
        dsimp only [χZ_W]; rw [show (if Nat.gcd (t * (A : ℤ) + (r : ℤ)).natAbs W = 1 then χZ (t * (A : ℤ) + (r : ℤ)) else 0) =
          (if Nat.gcd (t * (A : ℤ) + (r : ℤ)).natAbs W = 1 then (1 : ℤ) else 0) * χZ (t * (A : ℤ) + (r : ℤ)) by split_ifs <;> ring,
          moebius_mask_int hW, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [← slice_dvd_wave_int (dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.dvd_lcm_right D W)) (Nat.pos_of_mem_divisors hd) t (fun z => f z * χZ z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  have hd_step : ∀ {d : ℕ}, d ∈ W.divisors → ∀ t : ℤ,
      (∑ s ∈ Finset.range (A / d), χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = 0) ∧
      (∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -((A : ℤ) * h_D) * χZ (d : ℤ)) := fun {d} hd t => by
    have hd_pos := Nat.pos_of_mem_divisors hd; have hdW := Nat.dvd_of_mem_divisors hd; have hdA : d ∣ A := dvd_trans hdW (Nat.dvd_lcm_right D W)
    set g := Nat.gcd D d; have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d hD
    by_cases hg0 : χZ (g : ℤ) = 0
    · obtain ⟨k, hk⟩ := Nat.gcd_dvd_right D d; have hd0 : χZ (d : ℤ) = 0 := by rw [hk, Nat.cast_mul, hmul, hg0, zero_mul]
      exact ⟨Finset.sum_eq_zero fun s _ => by rw [hmul, hd0, zero_mul], by rw [Finset.sum_eq_zero fun s _ => by rw [hmul, hd0, zero_mul, mul_zero], hd0, mul_zero]⟩
    · obtain ⟨hD'_pos, hper', hzero', hdip'⟩ := divisor_descent_stats hD hg_pos (Nat.gcd_dvd_left D d) χZ h_D hper hmul hzero hdip hg0
      set D' := D / g
      have hD'_dvd_m : D' ∣ A / d := by
        have hlcm_dvd : Nat.lcm D d ∣ A := Nat.lcm_dvd (Nat.dvd_lcm_left D W) (hdW.trans (Nat.dvd_lcm_right D W))
        have h1 : D' * d = Nat.lcm D d := Nat.eq_of_mul_eq_mul_right hg_pos <| by rw [Nat.lcm_mul_gcd D d, show (D' * d) * g = (D / g * g) * d by ring, Nat.div_mul_cancel (Nat.gcd_dvd_left D d)]
        rw [← h1] at hlcm_dvd; rcases hlcm_dvd with ⟨q, hq⟩
        exact ⟨q, Nat.eq_of_mul_eq_mul_left hd_pos (by rw [Nat.mul_div_cancel' hdA, hq]; ring)⟩
      rcases hD'_dvd_m with ⟨q, hq⟩; have hm_pos : 1 ≤ A / d := Nat.div_pos (Nat.le_of_dvd hA_pos hdA) hd_pos
      have hz_inner : ∑ s ∈ Finset.range (A / d), χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = 0 := by
        simp_rw [hmul (d : ℤ) _, ← Finset.mul_sum, hq, show (D' * q : ℕ) = q * D' by ring, sum_range_mul_eq]
        rw [Finset.sum_eq_zero (fun j _ => by
          rw [Finset.sum_congr rfl (fun s _ => by rw [show t * ((q * D' : ℕ) : ℤ) + ((j * D' + s : ℕ) : ℤ) = (s : ℤ) + (t * (q : ℤ) + (j : ℤ)) * (D' : ℤ) by push_cast; ring, periodic_add_mul_int D' χZ hper'] :
            ∀ s ∈ Finset.range D', χZ (t * ((q * D' : ℕ) : ℤ) + ((j * D' + s : ℕ) : ℤ)) = χZ (s : ℤ)), hzero']), mul_zero]
      have hW0_D' : ∑ s ∈ Finset.Ico 1 D', (s : ℤ) * χZ (s : ℤ) = -(D' : ℤ) * h_D := by
        rw [show Finset.range D' = insert 0 (Finset.Ico 1 D') by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; lia, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_add] at hdip'; exact hdip'
      have h23 := anchored_waveBlock_dipole_conservation_010_013.2.1 D' (A / d) hD'_pos hm_pos χZ h_D hper' hzero' hW0_D' t
      rw [Nat.lcm_eq_right ⟨q, hq⟩] at h23
      have hdiv' : ((A / d / D' : ℕ) : ℤ) * (D' : ℤ) = ((A / d : ℕ) : ℤ) := by exact_mod_cast Nat.div_mul_cancel ⟨q, hq⟩
      have hdAZ : (d : ℤ) * ((A / d : ℕ) : ℤ) = (A : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hdA
      have hdip_inner : ∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -((A : ℤ) * h_D) * χZ (d : ℤ) := by
        have hfac : ∑ s ∈ Finset.range (A / d), ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) =
            (d : ℤ) * χZ (d : ℤ) * ∑ s ∈ Finset.range (A / d), (t * ((A / d : ℕ) : ℤ) + (s : ℤ)) * χZ (t * ((A / d : ℕ) : ℤ) + (s : ℤ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hmul (d : ℤ) _]; ring
        rw [hfac, h23, show -((A / d / D' : ℕ) : ℤ) * (D' : ℤ) * h_D = -(((A / d / D' : ℕ) : ℤ) * (D' : ℤ)) * h_D by ring, hdiv']
        calc (d : ℤ) * χZ (d : ℤ) * (-((A / d : ℕ) : ℤ) * h_D) = -(((d : ℤ) * ((A / d : ℕ) : ℤ)) * h_D) * χZ (d : ℤ) := by ring
          _ = -((A : ℤ) * h_D) * χZ (d : ℤ) := by rw [hdAZ]
      exact ⟨hz_inner, hdip_inner⟩
  have hpart1 : ∀ t : ℤ, (∑ r ∈ Finset.range A, χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 ∧
      (∑ r ∈ Finset.range A, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = -(A : ℤ) * h_D * ∏ p ∈ W.primeFactors, (1 - χZ (p : ℤ)) := fun t =>
    ⟨by have h := hslice_all (fun _ => 1) t; simp only [one_mul] at h; rw [h]; exact Finset.sum_eq_zero fun d hd => by rw [(hd_step hd t).1, mul_zero],
     by rw [hslice_all (fun z => z) t, Finset.sum_congr rfl (fun d hd => by rw [(hd_step hd t).2]; ring :
          ∀ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℤ) * ∑ s ∈ Finset.range (A / d),
            ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) * χZ ((d : ℤ) * (t * ((A / d : ℕ) : ℤ) + (s : ℤ))) = -(A : ℤ) * h_D * ((ArithmeticFunction.moebius d : ℤ) * χZ (d : ℤ))),
          ← Finset.mul_sum, prod_one_sub_eq_moebius_sum hsq χZ h1 hmul]⟩
  refine ⟨hpart1, ?_⟩; rintro ⟨p, hpW, hp1⟩ t
  refine ⟨by rw [(hpart1 t).2, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero], fun hodd => ?_⟩
  have hper_W : ∀ x : ℤ, χZ_W (x + (A : ℤ)) = χZ_W x := fun x => by
    dsimp only [χZ_W]
    have hperA : χZ (x + (A : ℤ)) = χZ x := by
      rcases Nat.dvd_lcm_left D W with ⟨k, hk⟩
      have hAk : A = k * D := by rw [mul_comm]; exact hk
      rw [show x + (A : ℤ) = x + (k : ℤ) * (D : ℤ) by rw [hAk]; push_cast; ring, periodic_add_mul_int D χZ hper]
    have hgcd_eq : Nat.gcd (x + (A : ℤ)).natAbs W = Nat.gcd x.natAbs W := Nat.dvd_antisymm
      (Nat.dvd_gcd ((nat_dvd_natAbs_iff _ _).mpr ((Int.dvd_add_left (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right D W)))).mp ((nat_dvd_natAbs_iff _ _).mp (Nat.gcd_dvd_left _ _)))) (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((nat_dvd_natAbs_iff _ _).mpr (dvd_add ((nat_dvd_natAbs_iff _ _).mp (Nat.gcd_dvd_left _ _)) (Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right D W))))) (Nat.gcd_dvd_right _ _))
    simp only [hgcd_eq, hperA]
  have hmul_W : ∀ a b : ℤ, χZ_W (a * b) = χZ_W a * χZ_W b := fun a b => by dsimp only [χZ_W]; rw [Int.natAbs_mul]; simp only [← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left]; split_ifs <;> simp_all
  have hodd_W : (∀ x : ℤ, χZ_W (-x) = -χZ_W x) ∨ χZ_W 2 = 0 := hodd.elim
    (fun hn => Or.inl fun x => by dsimp only [χZ_W]; rw [Int.natAbs_neg]; split_ifs with h <;> [exact hn x; ring]) (fun h2z => Or.inr (by dsimp only [χZ_W]; split_ifs <;> [exact h2z; rfl]))
  have hzero0 := (hpart1 0).1; simp only [zero_mul, zero_add] at hzero0
  have hdip0 : ∑ r ∈ Finset.range A, (r : ℤ) * χZ_W (r : ℤ) = 0 := by have h0 := (hpart1 0).2; simp only [zero_mul, zero_add] at h0; rw [h0, Finset.prod_eq_zero hpW (by rw [hp1, sub_self]), mul_zero]
  obtain ⟨hS_odd, hD_odd⟩ := odd_sum_zero_of_periodic_zero_dipole hA_pos χZ_W hper_W hmul_W hzero0 hdip0 hodd_W
  have hS_even : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 0), χZ_W (r : ℤ) = 0 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => χZ_W (r : ℤ))
    rw [show (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) by
      ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h], hS_odd, zero_add] at hsp; linarith
  have hD_even : ∑ r ∈ (Finset.range A).filter (fun r => r % 2 = 0), (r : ℤ) * χZ_W (r : ℤ) = 0 := by
    have hsp := Finset.sum_filter_add_sum_filter_not (Finset.range A) (fun r => r % 2 = 1) (fun r => (r : ℤ) * χZ_W (r : ℤ))
    rw [show (Finset.range A).filter (fun r => ¬ r % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) by
      ext r; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h], hD_odd, zero_add] at hsp; linarith
  have hmod4_disj : Disjoint ((Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1)) ((Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3)) := by
    rw [Finset.disjoint_left]; intro r h1c h3c; simp only [Finset.mem_filter] at h1c h3c; linarith
  have hmod4_union : (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1) ∪ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3) =
      (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter]
    have h2_of_4 : ∀ z : ℤ, z % 2 = (z % 4) % 2 := fun z => by conv_lhs => rw [← Int.emod_add_mul_ediv z 4, show z % 4 + 4 * (z / 4) = z % 4 + 2 * (2 * (z / 4)) by ring, Int.add_mul_emod_self_left]
    have := Int.emod_nonneg (t * (A : ℤ) + (r : ℤ)) (by norm_num : (4 : ℤ) ≠ 0); have := Int.emod_lt_of_pos (t * (A : ℤ) + (r : ℤ)) (by norm_num : (0 : ℤ) < 4)
    refine ⟨fun h => h.elim (fun ⟨hr, hc⟩ => ⟨hr, by rw [h2_of_4, hc]; norm_num⟩) (fun ⟨hr, hc⟩ => ⟨hr, by rw [h2_of_4, hc]; norm_num⟩), fun ⟨hr, h2c⟩ => ?_⟩
    rcases (by lia : (t * (A : ℤ) + (r : ℤ)) % 4 = 0 ∨ (t * (A : ℤ) + (r : ℤ)) % 4 = 1 ∨ (t * (A : ℤ) + (r : ℤ)) % 4 = 2 ∨ (t * (A : ℤ) + (r : ℤ)) % 4 = 3) with h | h | h | h
    · exact False.elim (by have := h2_of_4 (t * (A : ℤ) + (r : ℤ)); rw [h, h2c] at this; norm_num at this)
    · exact Or.inl ⟨hr, h⟩
    · exact False.elim (by have := h2_of_4 (t * (A : ℤ) + (r : ℤ)); rw [h, h2c] at this; norm_num at this)
    · exact Or.inr ⟨hr, h⟩
  have hsum_split : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ r ∈ (Finset.range A).filter P, χZ_W (r : ℤ) = 0) → (∑ r ∈ (Finset.range A).filter P, (r : ℤ) * χZ_W (r : ℤ) = 0) →
      ∑ r ∈ (Finset.range A).filter P, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = 0 := fun P _ hS hD_f => by
    rw [Finset.sum_congr rfl (fun r _ => by rw [add_comm (t * (A : ℤ)), periodic_add_mul_int A χZ_W hper_W]; ring :
      ∀ r ∈ (Finset.range A).filter P, (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = t * (A : ℤ) * χZ_W (r : ℤ) + (r : ℤ) * χZ_W (r : ℤ)),
      Finset.sum_add_distrib, ← Finset.mul_sum, hS, hD_f, mul_zero, zero_add]
  have hsum_odd_t : ∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ)) = 0 := by
    have := Int.emod_nonneg (t * (A : ℤ)) (by norm_num : (2 : ℤ) ≠ 0); have := Int.emod_lt_of_pos (t * (A : ℤ)) (by norm_num : (0 : ℤ) < 2)
    have hadd_mod : ∀ (a : ℤ) (r : ℕ), (a + (r : ℤ)) % 2 = (a % 2 + ((r % 2 : ℕ) : ℤ)) % 2 := fun a r => by
      have hda := Int.emod_add_mul_ediv a 2; have hdr : (r : ℤ) = ((r % 2 : ℕ) : ℤ) + 2 * (r / 2 : ℕ) := by exact_mod_cast (Nat.mod_add_div r 2).symm
      conv_lhs => rw [← hda, hdr, show a % 2 + 2 * (a / 2) + (((r % 2 : ℕ) : ℤ) + 2 * (r / 2 : ℕ)) = (a % 2 + ((r % 2 : ℕ) : ℤ)) + (a / 2 + (r / 2 : ℕ)) * 2 by ring, Int.add_mul_emod_self_right]
    rcases (by lia : (t * (A : ℤ)) % 2 = 0 ∨ (t * (A : ℤ)) % 2 = 1) with ht0 | ht1
    · rw [show (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 1) from
        Finset.filter_congr fun r _ => by rw [hadd_mod, ht0, zero_add]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]]
      exact hsum_split _ hS_odd hD_odd
    · rw [show (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 2 = 1) = (Finset.range A).filter (fun r => r % 2 = 0) from
        Finset.filter_congr fun r _ => by rw [hadd_mod, ht1]; rcases Nat.mod_two_eq_zero_or_one r with h | h <;> simp [h]]
      exact hsum_split _ hS_even hD_even
  have hsum_pm : (∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 1), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) +
      (∑ r ∈ (Finset.range A).filter (fun (r : ℕ) => (t * (A : ℤ) + (r : ℤ)) % 4 = 3), (t * (A : ℤ) + (r : ℤ)) * χZ_W (t * (A : ℤ) + (r : ℤ))) = 0 := by rw [← Finset.sum_union hmod4_disj, hmod4_union]; exact hsum_odd_t
  exact ⟨hsum_pm, eq_neg_of_add_eq_zero_left hsum_pm⟩

-- SECTION 4: HYBRID `SD2` / `2^k` COLLAR DOMINANCE & EXACT `D_*` CROSSOVER
private lemma four_pow_lt_iff_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ (4 : ℕ) < y ^ (4 : ℕ) ↔ x < y :=
  ⟨fun hpow => by
    by_contra! hle
    have h2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    have h4 : (y ^ 2) ^ 2 ≤ (x ^ 2) ^ 2 := by nlinarith [sq_nonneg y]
    linarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring],
   fun hxy => by
    have h2 : x ^ 2 < y ^ 2 := by nlinarith [sq_nonneg x]
    have h4 : (x ^ 2) ^ 2 < (y ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    linarith [show x ^ (4 : ℕ) = (x ^ 2) ^ 2 by ring, show y ^ (4 : ℕ) = (y ^ 2) ^ 2 by ring]⟩

/-- **Hybrid `SD2` / `2^k` Collar Dominance & Exact `D_*` Crossover (`GRH61a.4`):** -/
public theorem hybrid_sd2_2k_collar_dominance_and_crossover :
    (∀ k_SD2 k_2k : ℕ, min k_SD2 k_2k ≤ k_SD2 ∧ min k_SD2 k_2k ≤ k_2k) ∧
    (∀ {A_2k M_2k A_SD2 M_SD2 L D : ℝ}, 0 < A_2k → 0 < M_2k → 0 < A_SD2 → 0 < M_SD2 → 0 < L → 0 < D →
      let K_2k := A_2k * D ^ (1 / 4 : ℝ) / L; let K_SD2 := A_SD2 * D ^ (3 / 4 : ℝ) / L
      let R_2k := M_2k * K_2k; let R_SD2 := M_SD2 * K_SD2
      let D_star := ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ)
      (R_SD2 < R_2k ^ 2 ↔ D < D_star) ∧ (R_2k ^ 2 < R_SD2 ↔ D_star < D) ∧ (R_SD2 = R_2k ^ 2 ↔ D = D_star) ∧
      (∀ k_2k : ℕ, D < D_star → R_2k < (2 : ℝ) ^ k_2k → R_SD2 < (4 : ℝ) ^ k_2k) ∧
      (∀ k_SD2 : ℕ, D_star < D → R_SD2 < (4 : ℝ) ^ k_SD2 → R_2k < (2 : ℝ) ^ k_SD2)) := by
  refine ⟨fun k_SD2 k_2k => ⟨Nat.min_le_left k_SD2 k_2k, Nat.min_le_right k_SD2 k_2k⟩, fun {A_2k M_2k A_SD2 M_SD2 L D} hA2k hM2k hASD hMSD hL hD => ?_⟩
  dsimp only; have hD14_pos : 0 < D ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hD _
  have hD12_sq : (D ^ (1 / 4 : ℝ)) ^ 2 = D ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
  have hD14_4 : (D ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = D := by rw [← Real.rpow_natCast, ← Real.rpow_mul hD.le]; norm_num
  have hD34_eq : D ^ (3 / 4 : ℝ) = D ^ (1 / 2 : ℝ) * D ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hD]; norm_num
  have hLHS_eq : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) = (A_SD2 * M_SD2 * L * D ^ (1 / 4 : ℝ)) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by rw [hD34_eq]; field_simp [hL.ne']
  have hRHS_eq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 = ((A_2k * M_2k) ^ 2) * (D ^ (1 / 2 : ℝ) / L ^ 2) := by rw [mul_pow, div_pow, mul_pow, hD12_sq]; ring
  have hfac_pos : 0 < D ^ (1 / 2 : ℝ) / L ^ 2 := by positivity
  have hden_pos : 0 < A_SD2 * M_SD2 * L := by positivity
  have hmul_fac : ∀ a b : ℝ, a * (D ^ (1 / 2 : ℝ) / L ^ 2) < b * (D ^ (1 / 2 : ℝ) / L ^ 2) ↔ a < b := fun a b =>
    ⟨fun h => lt_of_mul_lt_mul_right h hfac_pos.le, fun h => mul_lt_mul_of_pos_right h hfac_pos⟩
  have hlt : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) < (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔ D < ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) := by
    rw [hLHS_eq, hRHS_eq, hmul_fac, mul_comm (A_SD2 * M_SD2 * L), ← lt_div_iff₀ hden_pos, ← four_pow_lt_iff_nonneg hD14_pos.le (by positivity), hD14_4]
  have hgt : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) ↔ ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) < D := by
    rw [hLHS_eq, hRHS_eq, hmul_fac, mul_comm (A_SD2 * M_SD2 * L), ← div_lt_iff₀ hden_pos, ← four_pow_lt_iff_nonneg (by positivity) hD14_pos.le, hD14_4]
  have heq : M_SD2 * (A_SD2 * D ^ (3 / 4 : ℝ) / L) = (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 ↔ D = ((A_2k * M_2k) ^ 2 / (A_SD2 * M_SD2 * L)) ^ (4 : ℕ) :=
    ⟨fun h => by linarith [hlt.not.mp (by linarith), hgt.not.mp (by linarith)], fun h => by linarith [hlt.mp.mt (by linarith), hgt.mp.mt (by linarith)]⟩
  refine ⟨hlt, hgt, heq, fun k_2k hltD hR2k => ?_, fun k_SD2 hgtD hRSD => ?_⟩
  · have h4eq : ((2 : ℝ) ^ k_2k) ^ 2 = (4 : ℝ) ^ k_2k := by rw [← pow_mul, mul_comm k_2k 2, pow_mul]; norm_num
    have hsq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < ((2 : ℝ) ^ k_2k) ^ 2 := pow_lt_pow_left₀ hR2k (by positivity) (by norm_num : 2 ≠ 0)
    linarith [hlt.mpr hltD, h4eq]
  · have h4eq : ((2 : ℝ) ^ k_SD2) ^ 2 = (4 : ℝ) ^ k_SD2 := by rw [← pow_mul, mul_comm k_SD2 2, pow_mul]; norm_num
    have hsq : (M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L)) ^ 2 < ((2 : ℝ) ^ k_SD2) ^ 2 := by linarith [hgt.mpr hgtD, h4eq]
    nlinarith [show 0 ≤ M_2k * (A_2k * D ^ (1 / 4 : ℝ) / L) by positivity, show (0 : ℝ) < (2 : ℝ) ^ k_SD2 by positivity]

end

end

#print axioms unconditional_dh_distinct_core
#print axioms unconditional_deuring_heilbronn_distinct_chars_tight
#print axioms dhContractDistinctUnconditional_beats_unconditional
#print axioms unconditional_distinct_dh_strip_hypothesis
#print axioms unconditional_distinct_dh_window_hemisphere_widening
#print axioms unconditional_distinct_dh_twin_gate4_and_circleSwitch_upgrade
#print axioms pvenWheel_dipole_multiplicative_identity_and_chiral_antipodal
#print axioms hybrid_sd2_2k_collar_dominance_and_crossover

end ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnAndPvenDipoleEngine
