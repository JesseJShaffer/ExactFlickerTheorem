module

public import RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
public import RiemannHypothesis.Research.Q1UnconditionalDownstreamWiringBridge
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnDischargeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnToTwinGate4Bridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.TwinPrimes.Research.Gate4CharacterFTDMOriginWeld
open ExactFlickerTheorem.TwinPrimes.Research.Gate3FTDMChannelBankSelection

@[expose] public section

/-!
# Distinct-Character Tight Unconditional Deuring–Heilbronn Engine (`GRH61a`)

Exploits `R_self = 0` (`C_self = 0`) in `shift3_distinct_char_bound` to tighten the
unconditional distinct-character Deuring–Heilbronn repulsion contract from
`dhContractUnconditional = (1/1040, 1/(2·10^16), 1/45)` to
`dhContractDistinct = (1/258, 1/800, 1/43)`, and proves positive strip exclusion
inside the coupled Siegel pocket `(D, D₀) = (77683, 3)` (`Q = 233049`).
-/

noncomputable section

private lemma one_sub_one_sub_div_four_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ 4 ≤ 4 * u := by
  have hpoly : 1 - (1 - u) ^ 4 = u * (4 - u * (6 - 4 * u + u ^ 2)) := by ring
  have hinner : 0 ≤ u * (6 - 4 * u + u ^ 2) := mul_nonneg hu0 (by nlinarith [sq_nonneg (u - 2)])
  nlinarith

private lemma log_four_hundred_lt_six : Real.log 400 < 6 := by
  have hexp_gt : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (400 : ℝ) < (Real.exp 1) ^ 6 :=
    (by norm_num : (400 : ℝ) < (2718 / 1000 : ℝ) ^ 6).trans
      (pow_lt_pow_left₀ hexp_gt (by norm_num) (by norm_num))
  rw [← Real.exp_natCast_mul, mul_one] at hpow
  have hlog := Real.log_lt_log (by norm_num) hpow
  rw [Real.log_exp] at hlog; norm_num at hlog; exact hlog

private lemma core_cmp_le_false {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff : ℝ}
    (hX_gt1 : 1 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hX_b1_lb : 1 - 129 * ε ≤ X ^ (β₁ - 1)) (hε_lt : ε < 1 / 400)
    (hε_eff_lt : ε_eff < 1 / 400) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40)
    (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ ε_eff / 40)
    (hS3_le : S₃_re ≤ S₃_norm) (hS3_nn : 0 ≤ S₃_norm)
    (h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃_re) (hcmp : β₁ ≤ ρ₂_re) : False := by
  have hX_pos : 0 < X := by linarith
  have hS3_re_le : X ^ (β₁ - 1) * S₃_re ≤ X ^ (ρ₂_re - 1) * S₃_norm :=
    (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)) hS3_nn)
  have hxb : (271 / 400 : ℝ) ≤ X ^ (β₁ - 1) := by linarith
  have h_lhs : (12195 / 10000 : ℝ) ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 := by
    calc (12195 / 10000 : ℝ) ≤ 2 * (271 / 400) * (9 / 10) := by norm_num
      _ ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 := by gcongr
  have h_rhs : X ^ (β₁ - 1) * S₂ + X ^ (β₁ - 1) * S₃_re ≤ 4001 / 4000 := by linarith
  have h_mul := mul_le_mul_of_nonneg_left h_sum_lb (Real.rpow_nonneg hX_pos.le (β₁ - 1))
  linarith

private lemma core_cmp_lt_bound {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff L : ℝ}
    (hL_pos : 0 < L) (hX_gt100 : 100 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hβ₁_lt : β₁ < 1) (hρ₂_lt : ρ₂_re < 1) (hε_eff_pos : 0 < ε_eff) (hε_le_eff : ε ≤ ε_eff)
    (h4_div_X : 4 / X ≤ ε_eff) (h_logX_bd : Real.log X ≤ 129 * L)
    (hX_b1_lb : 1 - 129 * ε ≤ X ^ (β₁ - 1)) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40)
    (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ ε_eff / 40) (hS3_le : S₃_re ≤ S₃_norm)
    (h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 ≤ X ^ (β₁ - 1) * S₂ + X ^ (ρ₂_re - 1) * S₃_re)
    (hε_eff_eq : ε_eff = max ε ((1 / 400 : ℝ) * Real.exp (-(33 / 10) * L))) :
    min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε)) ≤ 1 - ρ₂_re := by
  have hX_pos : 0 < X := by linarith
  have hX_gt1 : 1 < X := by linarith
  have hS3_re_le : X ^ (ρ₂_re - 1) * S₃_re ≤ ε_eff / 40 :=
    (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le _)).trans hS₃_scaled
  have h1_sub_xb : 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 ≤ 130 * ε_eff := by
    have hxb_le1 : X ^ (β₁ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_gt1.le (by linarith)
    have h4_bd := one_sub_one_sub_div_four_pow_le (div_nonneg zero_le_one hX_pos.le)
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hX_gt1.le)
    simp only [← mul_div_assoc, mul_one] at h4_bd
    have h1X_nn : 0 ≤ 1 / X := div_nonneg zero_le_one hX_pos.le
    have h1X_le1 : 1 / X ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hX_gt1.le
    have h4_nn : 0 ≤ 1 - (1 - 1 / X) ^ 4 :=
      sub_nonneg.mpr (pow_le_one₀ (by linarith only [h1X_le1]) (by linarith only [h1X_nn]))
    calc 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4
        = (1 - X ^ (β₁ - 1)) + X ^ (β₁ - 1) * (1 - (1 - 1 / X) ^ 4) := by ring
      _ ≤ 129 * ε + 1 * (4 / X) := by gcongr; linarith
      _ ≤ 130 * ε_eff := by linarith
  have hXr_bd : X ^ (ρ₂_re - 1) ≤ 400 * ε_eff := by
    have h_dist : (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 =
        X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 + X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 := by ring
    have h1 : X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 ≤ (1301 / 10 : ℝ) * ε_eff := by linarith
    have h2 : (9 / 10 : ℝ) * X ^ (ρ₂_re - 1) ≤ X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 := by
      rw [mul_comm (9 / 10 : ℝ)]; exact mul_le_mul_of_nonneg_left hX_four (Real.rpow_nonneg hX_pos.le _)
    linarith
  have h_eff_bound : (1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε_eff) ≤ 1 - ρ₂_re := by
    have hinv : (1 / 400 : ℝ) / ε_eff ≤ X ^ (1 - ρ₂_re) := by
      rw [div_le_iff₀ hε_eff_pos]
      calc (1 / 400 : ℝ) = (X ^ (1 - ρ₂_re) * X ^ (ρ₂_re - 1)) * (1 / 400) := by
            rw [← Real.rpow_add hX_pos, show 1 - ρ₂_re + (ρ₂_re - 1) = 0 by ring, Real.rpow_zero, one_mul]
        _ ≤ (X ^ (1 - ρ₂_re) * (400 * ε_eff)) * (1 / 400) := by gcongr
        _ = X ^ (1 - ρ₂_re) * ε_eff := by ring
    have hlog_bd : Real.log ((1 / 400 : ℝ) / ε_eff) ≤ (1 - ρ₂_re) * Real.log X :=
      (Real.log_le_log (by positivity) hinv).trans_eq (Real.log_rpow hX_pos _)
    have hρ_nn : 0 ≤ 1 - ρ₂_re := by linarith only [hρ₂_lt]
    calc (1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ε_eff)
        ≤ (1 / 129 : ℝ) / L * ((1 - ρ₂_re) * Real.log X) := by gcongr
      _ ≤ (1 / 129 : ℝ) / L * ((1 - ρ₂_re) * (129 * L)) := by gcongr
      _ = 1 - ρ₂_re := by field_simp [hL_pos.ne']
  by_cases heff_eq : ε ≤ (1 / 400 : ℝ) * Real.exp (-(33 / 10) * L)
  · rw [hε_eff_eq, max_eq_right heff_eq, div_mul_eq_div_div, div_self (by norm_num),
      Real.log_div one_pos.ne' (Real.exp_pos _).ne', Real.log_one, zero_sub,
      Real.log_exp, show -(-(33 / 10) * L) = (33 / 10) * L by ring] at h_eff_bound
    have h33 : (1 / 42 : ℝ) ≤ (1 / 129 : ℝ) / L * ((33 / 10) * L) := by
      rw [show (1 / 129 : ℝ) / L * ((33 / 10) * L) = 33 / 1290 * (L / L) by ring, div_self hL_pos.ne']; norm_num
    exact (min_le_left _ _).trans (h33.trans h_eff_bound)
  · rw [hε_eff_eq, max_eq_left (not_le.mp heff_eq).le] at h_eff_bound
    exact (min_le_right _ _).trans h_eff_bound

public theorem unconditional_dh_distinct_tight_core {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 3 ≤ N₁) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁_ne1 : χ₁ ≠ 1) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) {L : ℝ} (hL_gt : 2 < L)
    (hN1_le_expL : (N₁ : ℝ) ≤ Real.exp L)
    (h_shift3 : ∀ {Z_nat : ℕ} {X : ℝ}, 1 ≤ Z_nat → 1 < X → 5 / 6 ≤ ρ₂.re →
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) :
    min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re := by
  by_cases h42 : 1 / 42 ≤ 1 - ρ₂.re
  · exact (min_le_left _ _).trans h42
  have hρ₂_lo : 5 / 6 ≤ ρ₂.re := by linarith
  set ε : ℝ := (1 - β₁) * L
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hβ₁_lt) hL_pos
  by_cases hε_ge : (1 / 400 : ℝ) ≤ ε
  · have hlog_le : Real.log ((1 / 400 : ℝ) / ε) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hε_pos).mpr hε_ge)
    exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le).trans (sub_pos.mpr hρ₂_re).le)
  have hε_lt : ε < 1 / 400 := not_le.mp hε_ge
  have hβ₁_lo_800 : 799 / 800 ≤ β₁ := by
    have h1 : 1 - β₁ < (1 / 400 : ℝ) / L := (lt_div_iff₀ hL_pos).mpr hε_lt
    have h2 : (1 / 400 : ℝ) / L ≤ 1 / 800 := by rw [div_le_iff₀ hL_pos]; linarith
    linarith
  have hβ₁_lo : 5 / 6 ≤ β₁ := by linarith
  set ε_eff : ℝ := max ε ((1 / 400 : ℝ) * Real.exp (-(33 / 10) * L))
  have hε_eff_pos : 0 < ε_eff := lt_of_lt_of_le hε_pos (le_max_left _ _)
  have hε_le_eff : ε ≤ ε_eff := le_max_left _ _
  have hε_eff_lt : ε_eff < 1 / 400 := max_lt hε_lt
    (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by linarith)))
  set Z : ℝ := (4000 * (N₁ : ℝ) ^ 2 / ε_eff) ^ (800 / 399 : ℝ)
  have hN1_ge3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hZ_gt : (10 : ℝ) ^ 7 < Z := by
    have hb : (10 : ℝ) ^ 7 < 4000 * (N₁ : ℝ) ^ 2 / ε_eff := by
      rw [lt_div_iff₀ hε_eff_pos]
      have h1 : (400 : ℝ) * ε_eff < 1 := by linarith
      have hN1_sq : (9 : ℝ) ≤ (N₁ : ℝ) ^ 2 := by nlinarith
      linarith
    exact hb.trans_le ((Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 7 by norm_num]) (by norm_num)))
  have hZ_gt1 : 1 < Z := by linarith [show (1 : ℝ) < (10 : ℝ) ^ 7 by norm_num]
  have hZ_pos : 0 < Z := by linarith
  set Z_nat : ℕ := ⌊Z⌋₊
  have hZ_nat_ge10 : 10 ≤ Z_nat := Nat.le_floor (by norm_num at hZ_gt ⊢; linarith)
  have hZ_nat_ge1 : 1 ≤ Z_nat := Nat.le_trans (by norm_num) hZ_nat_ge10
  have hZ_nat_le : (Z_nat : ℝ) ≤ Z := Nat.floor_le hZ_pos.le
  set X : ℝ := (32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff) ^ (2 : ℕ)
  have h1_exp2L : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
  have h1_Zsq : 1 ≤ Z ^ 2 := by nlinarith
  have hX_base_gt : 32000 / ε_eff ≤ 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff :=
    div_le_div_of_nonneg_right (by nlinarith) hε_eff_pos.le
  have hX_gt100 : 100 < X := by
    have hb : 32000 < 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff := by
      rw [lt_div_iff₀ hε_eff_pos]
      have h12 : 1 ≤ Real.exp (2 * L) * Z ^ 2 := (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1_exp2L h1_Zsq zero_le_one (by positivity))
      calc 32000 * ε_eff < 32000 * 1 := by gcongr; linarith
        _ ≤ 32000 * (Real.exp (2 * L) * Z ^ 2) := by gcongr
        _ = 32000 * Real.exp (2 * L) * Z ^ 2 := by ring
    have hsq := pow_lt_pow_left₀ hb (by positivity) (by norm_num : 2 ≠ 0)
    dsimp only [X]; linarith
  have hX_gt1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have h4_div_X : 4 / X ≤ ε_eff := by
    rw [div_le_iff₀ hX_pos]
    have hb2 : (32000 / ε_eff) ^ 2 ≤ X := pow_le_pow_left₀ (by positivity) hX_base_gt 2
    have h32 : 4 ≤ (32000 / ε_eff) ^ 2 * ε_eff := by
      rw [show (32000 / ε_eff) ^ 2 * ε_eff = 32000 ^ 2 / ε_eff by field_simp [hε_eff_pos.ne'], le_div_iff₀ hε_eff_pos]; linarith
    exact h32.trans ((mul_le_mul_of_nonneg_right hb2 hε_eff_pos.le).trans_eq (mul_comm _ _))
  have h_logX_bd : Real.log X ≤ 129 * L := by
    obtain ⟨_, hl4k, hl32k⟩ := log_constants_upper
    have hl400 := log_four_hundred_lt_six
    have hlog_N1 : Real.log (N₁ : ℝ) ≤ L := (Real.log_le_log (by positivity) hN1_le_expL).trans_eq (Real.log_exp L)
    have hlog_inv_eps : Real.log ε_eff⁻¹ ≤ (63 / 10 : ℝ) * L := by
      have hle : ε_eff⁻¹ ≤ 400 * Real.exp ((33 / 10) * L) := by
        rw [inv_eq_one_div, div_le_iff₀ hε_eff_pos]
        have hexp : Real.exp (-(33 / 10) * L) * Real.exp ((33 / 10) * L) = 1 := by
          rw [← Real.exp_add, show -(33 / 10) * L + (33 / 10) * L = 0 by ring, Real.exp_zero]
        calc 1 = ((1 / 400 : ℝ) * 400) * (Real.exp (-(33 / 10) * L) * Real.exp ((33 / 10) * L)) := by rw [hexp, mul_one]; norm_num
          _ = ((1 / 400 : ℝ) * Real.exp (-(33 / 10) * L)) * (400 * Real.exp ((33 / 10) * L)) := by ring
          _ ≤ 400 * Real.exp ((33 / 10) * L) * ε_eff :=
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans_eq (mul_comm _ _)
      calc Real.log ε_eff⁻¹ ≤ Real.log (400 * Real.exp ((33 / 10) * L)) := Real.log_le_log (inv_pos.mpr hε_eff_pos) hle
        _ = Real.log 400 + (33 / 10) * L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ (63 / 10 : ℝ) * L := by linarith
    have hlog_Z : Real.log Z ≤ (10000 / 399 : ℝ) * L := by
      dsimp only [Z]
      rw [Real.log_rpow (by positivity), show 4000 * (N₁ : ℝ) ^ 2 / ε_eff = (4000 * (N₁ : ℝ) ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
        Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith
    dsimp only [X]
    rw [Real.log_pow, show 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff = (32000 * Real.exp (2 * L) * Z ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
      Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast; linarith
  have hZ_pow_bd : 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ ε_eff / 20 := by
    have h1 : Z ^ (1 / 2 - β₁) ≤ Z ^ (-399 / 800 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_gt1.le (by linarith)
    have h2 : Z ^ (-399 / 800 : ℝ) = ε_eff / (4000 * (N₁ : ℝ) ^ 2) := by
      dsimp only [Z]; rw [← Real.rpow_mul (by positivity), show (800 / 399 : ℝ) * (-399 / 800 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
    rw [h2] at h1
    calc 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ 200 * (N₁ : ℝ) ^ 2 * (ε_eff / (4000 * (N₁ : ℝ) ^ 2)) := by gcongr
      _ = ε_eff / 20 := by field_simp [show (N₁ : ℝ) ≠ 0 by positivity]; ring
  have hX_half_inv : X ^ (-1 / 2 : ℝ) = ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2) := by
    dsimp only [X]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast
    rw [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
  obtain ⟨_, _, hsh1_R1⟩ := shift1_fStar_residue_bound hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hZ_gt1
  set R₁ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hselS_ge1 : 1 ≤ selbergS Z_nat N₁ χ₁ := selbergS_ge_one hZ_nat_ge1 χ₁ h₁2
  set A₀ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) * (DirichletCharacter.LFunction χ₁ 1).re * (selbergS Z_nat N₁ χ₁)⁻¹ *
    (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hA₀_ub : A₀ ≤ 1 + ε_eff / 20 := by
    rw [show A₀ = R₁ * (selbergS Z_nat N₁ χ₁)⁻¹ by dsimp only [A₀, R₁]; ring, mul_inv_le_iff₀ (by linarith)]
    have hm : ε_eff / 20 ≤ (ε_eff / 20) * selbergS Z_nat N₁ χ₁ := le_mul_of_one_le_right (by positivity) hselS_ge1
    linarith
  have herr_exp : 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ ε_eff / 40 := by
    have hZ_sq : (Z_nat : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_nat_le 2
    calc 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ)
        ≤ 800 * Real.exp (2 * L) * Z ^ 2 * (ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2)) := by rw [← hX_half_inv]; gcongr
      _ = ε_eff / 40 := by field_simp [(Real.exp_pos (2 * L)).ne', hZ_pos.ne']; ring
  set S₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)
  have hsh2 := shift2_selbergH_upper_bound hZ_nat_ge1 hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hX_gt1
  have hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40 := by
    have hN_sq : (N₁ : ℝ) ^ 2 ≤ Real.exp (2 * L) := by
      rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp]; exact pow_le_pow_left₀ (by positivity) hN1_le_expL 2
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hsh2).2 (Real.rpow_nonneg hX_pos.le (β₁ - 1))
    have hXc1 : X ^ (β₁ - 1) * X ^ (1 - β₁) = 1 := by rw [← Real.rpow_add hX_pos, show β₁ - 1 + (1 - β₁) = 0 by ring, Real.rpow_zero]
    have hXc2 : X ^ (β₁ - 1) * X ^ (1 / 2 - β₁) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hS2_le : X ^ (β₁ - 1) * S₂ - A₀ ≤ 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by
      calc X ^ (β₁ - 1) * S₂ - A₀ = X ^ (β₁ - 1) * (S₂ - A₀ * X ^ (1 - β₁)) := by rw [mul_sub, ← mul_assoc, mul_comm (X ^ (β₁ - 1)) A₀, mul_assoc, hXc1, mul_one]
        _ ≤ X ^ (β₁ - 1) * (800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - β₁)) := hmul
        _ = 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by rw [← hXc2]; ring
    have h1 : 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by gcongr
    linarith only [hS2_le, herr_exp, h1]
  set S₃ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)
  have hsh3 := h_shift3 hZ_nat_ge1 hX_gt1 hρ₂_lo
  have hS₃_scaled : X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ ε_eff / 40 := by
    have hXc2 : X ^ (ρ₂.re - 1) * X ^ (1 / 2 - ρ₂.re) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ X ^ (ρ₂.re - 1) * (800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) := by gcongr
      _ = 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by rw [← hXc2]; ring
      _ ≤ ε_eff / 40 := herr_exp
  have h_riesz_1 : riesz4 ((1 : ℝ) / X) = (1 - 1 / X) ^ 4 := by
    unfold riesz4; split_ifs with h <;> [rfl; exact False.elim (h ⟨div_pos one_pos hX_pos, (div_lt_one hX_pos).mpr hX_gt1⟩)]
  have h_riesz_nn : ∀ n : ℕ, 0 ≤ riesz4 ((n : ℝ) / X) := fun n => by
    unfold riesz4; split_ifs with h <;> [exact pow_nonneg (by linarith [h.2]) 4; exact le_rfl]
  have hX_1 : 1 ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hX_gt1.le)⟩
  have hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4 := by
    have h1 : (99 / 100 : ℝ) ≤ 1 - 1 / X := by
      have hX100 : 1 / X ≤ 1 / 100 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 100) hX_gt100.le
      linarith only [hX100]
    exact (by norm_num : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) h1 4)
  have hX_b1_lb : 1 - 129 * ε ≤ X ^ (β₁ - 1) := by
    rw [show X ^ (β₁ - 1) = Real.exp (-((1 - β₁) * Real.log X)) by rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring]
    have h2 : 1 - (1 - β₁) * Real.log X ≤ Real.exp (-((1 - β₁) * Real.log X)) := by linarith only [Real.add_one_le_exp (-((1 - β₁) * Real.log X))]
    have h3 : (1 - β₁) * Real.log X ≤ 129 * ε := (mul_le_mul_of_nonneg_left h_logX_bd (by linarith only [hβ₁_lt])).trans_eq (by dsimp only [ε]; ring)
    linarith only [h2, h3]
  have hterm_re : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, -(selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤
      (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnorm : ‖χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (selbergH_nonneg χ₁ h₁2 n), Real.norm_of_nonneg (h_riesz_nn n),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hχ2 := χ₂.norm_le_one (n : ZMod N₂); have hsel_nn : 0 ≤ selbergH Z_nat N₁ χ₁ n := selbergH_nonneg χ₁ h₁2 n; have hr_nn := h_riesz_nn n
      have hp_nn : 0 ≤ (n : ℝ) ^ (-ρ₂.re) := Real.rpow_nonneg hn_pos.le _
      have h1 : ‖χ₂ (n : ZMod N₂)‖ * selbergH Z_nat N₁ χ₁ n ≤ 1 * selbergH Z_nat N₁ χ₁ n :=
        mul_le_mul_of_nonneg_right hχ2 hsel_nn
      have h2 : ‖χ₂ (n : ZMod N₂)‖ * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) ≤
          1 * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) :=
        mul_le_mul_of_nonneg_right h1 hp_nn
      have h3 : ‖χ₂ (n : ZMod N₂)‖ * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) ≤
          1 * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) :=
        mul_le_mul_of_nonneg_right h2 hr_nn
      simpa only [one_mul] using h3
    linarith only [(Complex.abs_re_le_norm _).trans hnorm, neg_le_abs ((χ₂ (n : ZMod N₂) *
      (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)]
  have hre_1 : (χ₂ ((1 : ℕ) : ZMod N₂) * (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) *
      ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re = (1 - 1 / X) ^ 4 := by
    rw [selbergH_one hZ_nat_ge1 χ₁ h₁2, h_riesz_1]; simp only [Nat.cast_one, map_one, one_mul, Complex.one_cpow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  by_cases hcmp : β₁ ≤ ρ₂.re
  · exfalso
    have h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃.re := by
      rw [show S₂ + S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) +
          (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re) by
          dsimp only [S₂, S₃]; rw [Complex.re_sum, Finset.sum_add_distrib]]
      have h1_val : selbergH Z_nat N₁ χ₁ 1 * (1 : ℝ) ^ (-β₁) * riesz4 ((1 : ℝ) / X) + (χ₂ ((1 : ℕ) : ZMod N₂) *
          (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) * ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re = 2 * (1 - 1 / X) ^ 4 := by
        rw [hre_1, selbergH_one hZ_nat_ge1 χ₁ h₁2, Real.one_rpow, one_mul, one_mul, h_riesz_1]; ring
      rw [← h1_val]
      simpa only [Nat.cast_one] using Finset.single_le_sum (f := fun n : ℕ => selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) +
          (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)
        (fun n hn => (neg_le_iff_add_nonneg'.mp (hterm_re n hn)).trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hn).1) (show -ρ₂.re ≤ -β₁ by linarith only [hcmp]))
          (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)) le_rfl)) hX_1
    exact core_cmp_le_false hX_gt1 hX_four hX_b1_lb hε_lt hε_eff_lt hA₀_ub hS₂_scaled hS₃_scaled
      (Complex.re_le_norm S₃) (norm_nonneg S₃) h_sum_lb hcmp
  · have hcmp' : ρ₂.re < β₁ := not_le.mp hcmp
    have h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 ≤ X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re := by
      rw [show X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) + X ^ (ρ₂.re - 1) *
            (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re) by
          dsimp only [S₂, S₃]; rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]]
      have h1_val : X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ 1 * (1 : ℝ) ^ (-β₁) * riesz4 ((1 : ℝ) / X)) + X ^ (ρ₂.re - 1) *
          (χ₂ ((1 : ℕ) : ZMod N₂) * (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) * ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re =
          (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 := by
        rw [hre_1, selbergH_one hZ_nat_ge1 χ₁ h₁2, Real.one_rpow, one_mul, one_mul, h_riesz_1]; ring
      have hterm_nn2 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊, 0 ≤ X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) +
          X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hn_le_X : (n : ℝ) ≤ X := (Nat.floor_le hX_pos.le).trans' (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
        have hpow_cmp : X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re) ≤ X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hn_pos).mpr hn_le_X) hcmp'.le
          have h2 : ∀ r : ℝ, X ^ (r - 1) * (n : ℝ) ^ (-r) = X ^ (-1 : ℝ) * (X / (n : ℝ)) ^ r := fun r => by
            rw [Real.div_rpow hX_pos.le hn_pos.le, Real.rpow_neg hn_pos.le, sub_eq_add_neg, Real.rpow_add hX_pos, mul_comm (X ^ r), Real.rpow_neg_one, ← Real.rpow_neg_one]; ring
          rw [h2 ρ₂.re, h2 β₁]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
        have hmul_le : X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤
            X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) := by
          rw [show X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) = selbergH Z_nat N₁ χ₁ n * (X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re)) * riesz4 ((n : ℝ) / X) by ring,
            show X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) = selbergH Z_nat N₁ χ₁ n * (X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁)) * riesz4 ((n : ℝ) / X) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)
        have h1 : 0 ≤ X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) +
            X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := by
          rw [← mul_add]; exact mul_nonneg (Real.rpow_nonneg hX_pos.le _) (neg_le_iff_add_nonneg'.mp (hterm_re n hn))
        exact h1.trans (add_le_add hmul_le le_rfl)
      rw [← h1_val]
      simpa only [Nat.cast_one] using Finset.single_le_sum (f := fun n : ℕ => X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) +
          X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)
        hterm_nn2 hX_1
    exact core_cmp_lt_bound hL_pos hX_gt100 hX_four hβ₁_lt hρ₂_re hε_eff_pos hε_le_eff h4_div_X h_logX_bd
      hX_b1_lb hA₀_ub hS₂_scaled hS₃_scaled (Complex.re_le_norm S₃) h_sum_lb rfl

private theorem distinct_chars_tight_42 {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re := by
  intro L
  have hN1_3 : 3 ≤ N₁ := three_le_of_primitive_two_le hN₁ h₁p
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hL_gt : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3))) by dsimp only [L]; congr 1; ring]
    exact log_two_le_gt_two hN1_3 (by nlinarith [abs_nonneg ρ₂.im])
  have hN1_exp : (N₁ : ℝ) ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]
    have h2 : (1 : ℝ) ≤ (N₂ : ℝ) * (|ρ₂.im| + 3) := by nlinarith [abs_nonneg ρ₂.im]
    calc (N₁ : ℝ) = (N₁ : ℝ) * 1 := (mul_one _).symm
      _ ≤ (N₁ : ℝ) * ((N₂ : ℝ) * (|ρ₂.im| + 3)) := by gcongr
      _ = (N₁ * N₂ : ℝ) * (|ρ₂.im| + 3) := by ring
  refine unconditional_dh_distinct_tight_core (χ₂ := χ₂) hN1_3 (ne_one_of_isPrimitive_two_le hN₁ h₁p) h₁2 hβ₁_lt hβ₁_zero hρ₂_re hL_gt hN1_exp ?_
  intro Z_nat X _ hX hρ₂_lo
  have hsh := shift3_distinct_char_bound (Z := Z_nat) hN₁ hN₂ h₁p h₂p h₁2 hdist hρ₂_lo hρ₂_re hρ₂_zero hX
  have hexp2L : (N₁ * N₂ : ℝ) ^ 2 * (|ρ₂.im| + 3) ^ 2 = Real.exp (2 * L) := by
    rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp, Real.exp_log (by positivity)]; ring
  rw [← hexp2L]; exact hsh.trans_eq (by ring)

public theorem unconditional_deuring_heilbronn_distinct_chars_tight {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (h₁p : χ₁.IsPrimitive) (h₂p : χ₂.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) (hdist : N₁ = N₂ → ¬ HEq χ₁ χ₂)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) (hρ₂_zero : DirichletCharacter.LFunction χ₂ ρ₂ = 0) :
    let L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|ρ₂.im| + 3))
    min (1 / 43 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) ≤ 1 - ρ₂.re :=
  (min_le_min (by norm_num) le_rfl).trans (distinct_chars_tight_42 hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hρ₂_re hρ₂_zero)

public noncomputable def dhContractDistinct : DeuringHeilbronnStripContract where
  c₁ := 1 / 258
  c₂ := 1 / 800
  δ_abs := 1 / 43
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hδ_pos := by norm_num
  hδ_le := by norm_num

public theorem dhContractDistinct_beats_unconditional :
    dhContractUnconditional.c₁ < dhContractDistinct.c₁ ∧
    dhContractDistinct.c₂ = (25 * 10 ^ 12 : ℝ) * dhContractUnconditional.c₂ ∧
    dhContractUnconditional.c₂ < dhContractDistinct.c₂ ∧
    dhContractUnconditional.δ_abs < dhContractDistinct.δ_abs ∧
    (∀ Q : ℕ, 2 ≤ Q → ∀ ε : ℝ, 0 < ε → ε < dhContractDistinct.c₂ →
      dhWidth dhContractUnconditional ε Q ≤ dhWidth dhContractDistinct ε Q) := by
  refine ⟨by unfold dhContractUnconditional dhContractDistinct; norm_num,
    by unfold dhContractUnconditional dhContractDistinct; norm_num,
    by unfold dhContractUnconditional dhContractDistinct; norm_num,
    by unfold dhContractUnconditional dhContractDistinct; norm_num,
    fun Q hQ ε hε_pos hε_lt => ?_⟩
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog4Q_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
  have hlog_new_pos : 0 < Real.log (dhContractDistinct.c₂ / ε) :=
    Real.log_pos ((one_lt_div hε_pos).mpr hε_lt)
  have hlog_le : Real.log (dhContractUnconditional.c₂ / ε) ≤ Real.log (dhContractDistinct.c₂ / ε) :=
    Real.log_le_log (div_pos dhContractUnconditional.hc₂_pos hε_pos)
      (div_le_div_of_nonneg_right (by unfold dhContractUnconditional dhContractDistinct; norm_num) hε_pos.le)
  have hdiv_le : (dhContractUnconditional.c₁ * Real.log (dhContractUnconditional.c₂ / ε)) /
        Real.log (4 * (Q : ℝ)) ≤
      (dhContractDistinct.c₁ * Real.log (dhContractDistinct.c₂ / ε)) /
        Real.log (4 * (Q : ℝ)) := by
    refine div_le_div_of_nonneg_right ?_ hlog4Q_pos.le
    by_cases hneg : Real.log (dhContractUnconditional.c₂ / ε) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos dhContractUnconditional.hc₁_pos.le hneg).trans
        (mul_nonneg dhContractDistinct.hc₁_pos.le hlog_new_pos.le)
    · exact mul_le_mul (by unfold dhContractUnconditional dhContractDistinct; norm_num)
        hlog_le (not_le.mp hneg).le dhContractDistinct.hc₁_pos.le
  unfold dhWidth
  exact min_le_min (by unfold dhContractUnconditional dhContractDistinct; norm_num) hdiv_le

public theorem dhContractDistinct_strip_hypothesis_distinct_chars {Q N₁ : ℕ} [NeZero N₁]
    (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q) {χ₁ : DirichletCharacter ℂ N₁}
    (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1) {β₁ : ℝ} (hβ₁_lt : β₁ < 1)
    (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0) :
    DeuringHeilbronnStripHypothesis dhContractDistinct Q χ₁ β₁ := by
  intro N₂ hNe₂ hN₂ hN₂Q χ₂ h₂p hdist s hs_lo hs_lt him hs_zero
  set LQ : ℝ := Real.log (4 * (Q : ℝ)); set L : ℝ := Real.log ((N₁ * N₂ : ℝ) * (|s.im| + 3))
  have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hN2R : (2 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂
  have hLQ_pos : 0 < LQ := Real.log_pos (by linarith)
  have hL_gt2 : 2 < L := by
    rw [show L = Real.log ((N₁ : ℝ) * ((N₂ : ℝ) * (|s.im| + 3))) by dsimp only [L]; congr 1; ring]
    exact log_two_le_gt_two (three_le_of_primitive_two_le hN₁ h₁p) (by nlinarith [abs_nonneg s.im])
  have hL_lt : L < 2 * LQ := by
    have h1 : (N₁ * N₂ : ℝ) * (|s.im| + 3) < (4 * (Q : ℝ)) ^ 2 := by
      have hq1 : (N₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₁Q
      have hq2 : (N₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hN₂Q
      have hQQ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul hq1 hq2 (Nat.cast_nonneg N₂) (by linarith)
      have h4Q : 4 * ((Q : ℝ) * (Q : ℝ)) < (4 * (Q : ℝ)) ^ 2 := by nlinarith [hQR]
      calc (N₁ * N₂ : ℝ) * (|s.im| + 3) ≤ ((N₁ : ℝ) * (N₂ : ℝ)) * 4 := by gcongr; linarith
        _ < (4 * (Q : ℝ)) ^ 2 := by linarith
    calc L < Real.log ((4 * (Q : ℝ)) ^ 2) := Real.log_lt_log (by positivity) h1
      _ = 2 * LQ := by rw [Real.log_pow]; push_cast; rfl
  have hDH := distinct_chars_tight_42 hN₁ hN₂ h₁p h₂p h₁2 hdist hβ₁_lt hβ₁_zero hs_lt hs_zero
  by_cases hneg : Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ)) ≤ 0
  · have h_w_le0 : dhWidth dhContractDistinct ((1 - β₁) * LQ) Q ≤ 0 := by
      unfold dhWidth dhContractDistinct; dsimp only
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg) hLQ_pos.le)
    linarith [sub_pos.mpr hs_lt]
  · have hlog_pos : 0 < Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ)) := not_le.mp hneg
    have h_arg_le : (1 / 800 : ℝ) / ((1 - β₁) * LQ) ≤ (1 / 400 : ℝ) / ((1 - β₁) * L) := by
      rw [div_le_div_iff₀ (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos) (mul_pos (sub_pos.mpr hβ₁_lt) (by linarith))]
      calc (1 / 800 : ℝ) * ((1 - β₁) * L) ≤ (1 / 800 : ℝ) * ((1 - β₁) * (2 * LQ)) := by gcongr
        _ = (1 / 400 : ℝ) * ((1 - β₁) * LQ) := by ring
    have hlog_le : Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ)) ≤ Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L)) :=
      Real.log_le_log (div_pos (by norm_num) (mul_pos (sub_pos.mpr hβ₁_lt) hLQ_pos)) h_arg_le
    have hpref_lt : (1 / 258 : ℝ) / LQ < (1 / 129 : ℝ) / L := by rw [div_lt_div_iff₀ hLQ_pos (by linarith)]; linarith
    have h_arm_lt : ((1 / 258 : ℝ) * Real.log ((1 / 800 : ℝ) / ((1 - β₁) * LQ))) / LQ <
        (1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L)) := by
      rw [mul_div_right_comm]
      exact (mul_lt_mul_of_pos_right hpref_lt hlog_pos).trans_le (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hwidth_lt : dhWidth dhContractDistinct ((1 - β₁) * LQ) Q <
        min (1 / 42 : ℝ) ((1 / 129 : ℝ) / L * Real.log ((1 / 400 : ℝ) / ((1 - β₁) * L))) := by
      unfold dhWidth dhContractDistinct; dsimp only
      exact lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt h_arm_lt)
    linarith [hs_lo, hDH, hwidth_lt]

public theorem dhContractDistinct_coupled_siegel_pocket_exclusion :
    let Q : ℕ := 77683 * 3
    (∀ ε : ℝ, (1 : ℝ) / (2 * 10 ^ 16) ≤ ε → ε < 1 / 800 →
      dhWidth dhContractUnconditional ε Q ≤ 0 ∧ 0 < dhWidth dhContractDistinct ε Q) ∧
    (dhWidth dhContractUnconditional (1 / 10000 : ℝ) Q ≤ 0 ∧ 0 < dhWidth dhContractDistinct (1 / 10000 : ℝ) Q) := by
  intro Q
  have hLQ_pos : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by dsimp only [Q]; norm_num)
  have hmain : ∀ ε : ℝ, (1 : ℝ) / (2 * 10 ^ 16) ≤ ε → ε < 1 / 800 →
      dhWidth dhContractUnconditional ε Q ≤ 0 ∧ 0 < dhWidth dhContractDistinct ε Q := fun ε hε_lo hε_hi => by
    have hε_pos : 0 < ε := lt_of_lt_of_le (by norm_num) hε_lo
    have hlog_uncond : Real.log (dhContractUnconditional.c₂ / ε) ≤ 0 := by
      unfold dhContractUnconditional; dsimp only; exact Real.log_nonpos (by positivity) ((div_le_one hε_pos).mpr hε_lo)
    have hlog_dist : 0 < Real.log (dhContractDistinct.c₂ / ε) := by
      unfold dhContractDistinct; dsimp only; exact Real.log_pos ((one_lt_div hε_pos).mpr hε_hi)
    exact ⟨by unfold dhWidth; exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos dhContractUnconditional.hc₁_pos.le hlog_uncond) hLQ_pos.le),
      by unfold dhWidth; exact lt_min dhContractDistinct.hδ_pos (div_pos (mul_pos dhContractDistinct.hc₁_pos hlog_dist) hLQ_pos)⟩
  exact ⟨hmain, hmain (1 / 10000 : ℝ) (by norm_num) (by norm_num)⟩

/-- Unconditional `#085` Hemisphere Widening for `dhContractDistinct`. -/
public theorem dhContractDistinct_window_hemisphere_widening
    {Q N₁ : ℕ} [NeZero N₁] (hQ : 2 ≤ Q) (hN₁ : 2 ≤ N₁) (hN₁Q : N₁ ≤ Q)
    {χ₁ : DirichletCharacter ℂ N₁} (h₁p : χ₁.IsPrimitive) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    (hβ₁_page : 1 - (1 / 383 : ℝ) / Real.log ((Q : ℝ) ^ 2) ≤ β₁) :
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractDistinct ε Q)
    (∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
      ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
    (ε < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) →
      r_Page < dhContractDistinct.δ_abs → r_Page < r_DH) :=
  deuring_heilbronn_window_hemisphere_widening dhContractDistinct hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt
    hβ₁_zero hβ₁_page
    (dhContractDistinct_strip_hypothesis_distinct_chars hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero)

/-- **Tight Distinct-Char Downstream Wiring into `GRH38` Twin Gate 4 + `GRH43b` Circle Switch:** -/
public theorem dhContractDistinct_twin_gate4_and_circleSwitch_upgrade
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
    let ε : ℝ := (1 - β₁) * Real.log (4 * (Q : ℝ))
    let r_Page : ℝ := 1 / (18732 * Real.log (4 * (Q : ℝ)))
    let r_DH : ℝ := max r_Page (dhWidth dhContractDistinct ε Q)
    let P₁ := D * ∏ q ∈ Q_sel, q
    let P₂ := ∏ q ∈ Q₂, q
    let Tw₂ := ∏ q ∈ Q₂, (q - 2)
    let S_live := charFTDMLiveChannels D χT Q_sel step b₁ b₂
    let f₁ : ℕ → ℕ := fun r =>
      (if χT (step * r + b₁) = -1 ∧ χT (step * r + b₂) = -1 then 1 else 0) *
        harmonicBothOpenInd Q_sel step b₁ b₂ r
    let S_zero := (Finset.range (P₁ * P₂)).filter (fun a =>
      slidingWindowCount (P₁ * P₂) L (fun j => f₁ j * harmonicBothOpenInd Q₂ step b₁ b₂ j) a = 0)
    (((∀ (N : ℕ) [NeZero N], 2 ≤ N → N ≤ Q → ∀ (χ : DirichletCharacter ℂ N),
        χ.IsPrimitive → (N = N₁ → ¬ HEq χ χ₁) →
        ∀ u ∈ Metric.ball (0 : ℂ) r_DH, generalCharUnitDiskH N χ u ≠ 0) ∧
      (ε < dhContractDistinct.c₂ * Real.exp (-(1 / 18732 : ℝ) / dhContractDistinct.c₁) →
        r_Page < dhContractDistinct.δ_abs → r_Page < r_DH)) ∧
      (4 * (S_live.card : ℤ) = ((D : ℤ) - 3) * ((∏ q ∈ Q_sel, (q - 2) : ℕ) : ℤ) ∧
        (L = m * P₁ → P₂ ^ (m * S_live.card) * S_zero.card ≤ P₁ * P₂ * (P₂ - Tw₂) ^ (m * S_live.card)))) ∧
    ((∀ {k t_wave r_slot : ℕ}, 1 ≤ k → 1 ≤ t_wave →
        Complex.normSq (kRootTowerGridLift k t_wave r_slot - ((k : ℂ) - 1)) = (k : ℝ) ^ 2 ∧
        mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
          (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ)))) ∧
      (∀ {t_wave r_slot : ℕ}, 1 ≤ t_wave →
        (mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)).re = 1 / 2)) := by
  have hdh := dhContractDistinct_strip_hypothesis_distinct_chars hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero
  exact ⟨deuringHeilbronn_twin_gate4_siegel_character_dichotomy dhContractDistinct hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh Q_sel Q₂ hχT hD7 hD34 hb hcop_sD hgap_D hdisj hD_sel hD_Q₂ hQsel hQ₂,
    (allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge dhContractDistinct hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh).1,
    (allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge dhContractDistinct hQ hN₁ hN₁Q h₁p h₁2 hβ₁_lt hβ₁_zero hβ₁_page hdh).2.1⟩

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
