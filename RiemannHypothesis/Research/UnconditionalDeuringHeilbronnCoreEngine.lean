module

public import RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
public import RiemannHypothesis.Research.RieszPerronContourShiftEngine
public import RiemannHypothesis.Research.SelbergSieveSumUpperBoundEngine
public import RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
public import RiemannHypothesis.Research.RieszPerronShift1LowerBoundEngine
public import RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine

open Complex Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.SelbergQuadraticSieveWeightsEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronContourShiftEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronSelbergSieveSumEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RieszPerronDeuringHeilbronnShiftsEngine

@[expose] public section

/-!
# Unconditional Deuring–Heilbronn Core Kernel (`GRH57b`)

Proves the unified `(Z, X)` Riesz-4 cancellation core `unconditional_dh_core` used by both
distinct-character repulsion (`unconditional_deuring_heilbronn_distinct_chars`) and
same-character self-repulsion (`unconditional_deuring_heilbronn_self_repulsion`).
-/

noncomputable section

public theorem log_constants_upper :
    Real.log 10 < 14 / 5 ∧ Real.log 4000 < 42 / 5 ∧ Real.log 32000 < 21 / 2 := by
  have h2 := log_two_lt_seven_tenths
  have h10 : Real.log 10 < Real.log ((2 : ℝ) ^ 4) := Real.log_lt_log (by norm_num) (by norm_num)
  have h4000 : Real.log 4000 < Real.log ((2 : ℝ) ^ 12) := Real.log_lt_log (by norm_num) (by norm_num)
  have h32000 : Real.log 32000 < Real.log ((2 : ℝ) ^ 15) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h10 h4000 h32000; push_cast at h10 h4000 h32000
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma one_sub_one_sub_div_four_pow_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - (1 - u) ^ 4 ≤ 4 * u := by
  have hpoly : 1 - (1 - u) ^ 4 = u * (4 - u * (6 - 4 * u + u ^ 2)) := by ring
  have hinner : 0 ≤ u * (6 - 4 * u + u ^ 2) := mul_nonneg hu0 (by nlinarith [sq_nonneg (u - 2)])
  nlinarith

public theorem three_le_of_primitive_two_le {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) : 3 ≤ N := by
  by_contra hlt
  have hN2 : N = 2 := by lia
  subst hN2; exact ne_one_of_isPrimitive_two_le hN hp (dirichlet_char_mod_two_eq_one χ)

public theorem log_two_le_gt_two {N₁ : ℕ} (hN1 : 3 ≤ N₁) {M : ℝ} (hM : 3 ≤ M) :
    2 < Real.log ((N₁ : ℝ) * M) := by
  have h1 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN1
  have h9 : (9 : ℝ) ≤ (N₁ : ℝ) * M := by nlinarith
  have hlog9 : 2 < Real.log 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [one_lt_log_three]
  exact hlog9.trans_le (Real.log_le_log (by norm_num) h9)

private lemma core_cmp_le_false {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff : ℝ}
    (hX_gt1 : 1 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hX_b1_lb : 1 - 520 * ε ≤ X ^ (β₁ - 1)) (hε_lt : ε < (10 : ℝ) ^ (-16 : ℤ))
    (hε_eff_lt : ε_eff < (10 : ℝ) ^ (-16 : ℤ)) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40)
    (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40)
    (hS3_le : S₃_re ≤ S₃_norm) (hS3_nn : 0 ≤ S₃_norm)
    (h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃_re) (hcmp : β₁ ≤ ρ₂_re) : False := by
  have hX_pos : 0 < X := by linarith
  have hS3_re_le : X ^ (β₁ - 1) * S₃_re ≤ X ^ (ρ₂_re - 1) * S₃_norm :=
    (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith)) hS3_nn)
  have h520 : 520 * ε ≤ 1 / 10 := by
    have hε16 : ε ≤ 1 / 10000 := hε_lt.le.trans (by norm_num)
    linarith
  have hxb : (9 / 10 : ℝ) ≤ X ^ (β₁ - 1) := by linarith
  have h_lhs : (8 / 5 : ℝ) ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 := by
    calc (8 / 5 : ℝ) ≤ 2 * (9 / 10) * (9 / 10) := by norm_num
      _ ≤ 2 * X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 := by gcongr
  have he10 : ε_eff ≤ 1 / 10 ^ 10 := hε_eff_lt.le.trans (by norm_num)
  have herr : (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40 + ε_eff / 20 + ε_eff / 40 ≤ 1 / 10 := by linarith
  have h_rhs : X ^ (β₁ - 1) * S₂ + X ^ (β₁ - 1) * S₃_re ≤ 11 / 10 := by linarith
  have h_mul := mul_le_mul_of_nonneg_left h_sum_lb (Real.rpow_nonneg hX_pos.le (β₁ - 1))
  linarith

private lemma core_cmp_lt_bound {X β₁ ρ₂_re S₂ S₃_re S₃_norm A₀ ε ε_eff L : ℝ}
    (hL_pos : 0 < L) (hX_gt100 : 100 < X) (hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4)
    (hβ₁_lt : β₁ < 1) (hρ₂_re : ρ₂_re < 1)
    (hε_eff_pos : 0 < ε_eff) (hε_le_eff : ε ≤ ε_eff)
    (h4_div_X : 4 / X ≤ ε_eff) (h_logX_bd : Real.log X ≤ 520 * L)
    (hX_b1_lb : 1 - 520 * ε ≤ X ^ (β₁ - 1)) (hA₀_ub : A₀ ≤ 1 + ε_eff / 20)
    (hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40)
    (hS₃_scaled : X ^ (ρ₂_re - 1) * S₃_norm ≤ (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40)
    (hS3_le : S₃_re ≤ S₃_norm)
    (h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 ≤ X ^ (β₁ - 1) * S₂ + X ^ (ρ₂_re - 1) * S₃_re)
    (hε_eff_eq : ε_eff = max ε ((10 : ℝ) ^ (-16 : ℤ) * Real.exp (-12 * L))) :
    min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ε)) ≤ 1 - ρ₂_re := by
  have hX_pos : 0 < X := by linarith
  have hX_gt1 : 1 < X := by linarith
  have hS3_re_le : X ^ (ρ₂_re - 1) * S₃_re ≤ (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40 :=
    (mul_le_mul_of_nonneg_left hS3_le (Real.rpow_nonneg hX_pos.le _)).trans hS₃_scaled
  have h1_sub_xb : 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 ≤ 521 * ε_eff := by
    have hxb_le1 : X ^ (β₁ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_gt1.le (by linarith)
    have h1X_nn : 0 ≤ 1 / X := div_nonneg zero_le_one hX_pos.le
    have h1X_le1 : 1 / X ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hX_gt1.le
    have h4_bd : 1 - (1 - 1 / X) ^ 4 ≤ 4 / X := by
      simpa only [← mul_div_assoc, mul_one] using one_sub_one_sub_div_four_pow_le h1X_nn h1X_le1
    have h4_nn : 0 ≤ 1 - (1 - 1 / X) ^ 4 := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    calc 1 - X ^ (β₁ - 1) * (1 - 1 / X) ^ 4
        = (1 - X ^ (β₁ - 1)) + X ^ (β₁ - 1) * (1 - (1 - 1 / X) ^ 4) := by ring
      _ ≤ 520 * ε + 1 * (4 / X) := by gcongr; linarith
      _ ≤ 520 * ε_eff + ε_eff := by linarith
      _ = 521 * ε_eff := by ring
  have hXr_bd : X ^ (ρ₂_re - 1) ≤ (10 : ℝ) ^ 16 * ε_eff := by
    have h_dist : (X ^ (β₁ - 1) + X ^ (ρ₂_re - 1)) * (1 - 1 / X) ^ 4 =
        X ^ (β₁ - 1) * (1 - 1 / X) ^ 4 + X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 := by ring
    have h1 : X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 ≤ 200000 * ε_eff := by linarith
    have h2 : (9 / 10 : ℝ) * X ^ (ρ₂_re - 1) ≤ X ^ (ρ₂_re - 1) * (1 - 1 / X) ^ 4 := by
      rw [mul_comm (9 / 10 : ℝ)]; exact mul_le_mul_of_nonneg_left hX_four (Real.rpow_nonneg hX_pos.le _)
    have hbig : 200000 * ε_eff ≤ (9 / 10 : ℝ) * ((10 : ℝ) ^ 16 * ε_eff) := by
      have : (200000 : ℝ) ≤ (9 / 10 : ℝ) * (10 : ℝ) ^ 16 := by norm_num
      nlinarith
    linarith
  have h_eff_bound : (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ε_eff) ≤ 1 - ρ₂_re := by
    have hinv : (10 : ℝ) ^ (-16 : ℤ) / ε_eff ≤ X ^ (1 - ρ₂_re) := by
      rw [div_le_iff₀ hε_eff_pos]
      have h10 : (10 : ℝ) ^ 16 * (10 : ℝ) ^ (-16 : ℤ) = 1 := by norm_num
      calc (10 : ℝ) ^ (-16 : ℤ) = (X ^ (1 - ρ₂_re) * X ^ (ρ₂_re - 1)) * (10 : ℝ) ^ (-16 : ℤ) := by
            rw [← Real.rpow_add hX_pos, show 1 - ρ₂_re + (ρ₂_re - 1) = 0 by ring, Real.rpow_zero, one_mul]
        _ ≤ (X ^ (1 - ρ₂_re) * ((10 : ℝ) ^ 16 * ε_eff)) * (10 : ℝ) ^ (-16 : ℤ) := by gcongr
        _ = X ^ (1 - ρ₂_re) * ε_eff * ((10 : ℝ) ^ 16 * (10 : ℝ) ^ (-16 : ℤ)) := by ring
        _ = X ^ (1 - ρ₂_re) * ε_eff := by rw [h10, mul_one]
    have hlog_bd : Real.log ((10 : ℝ) ^ (-16 : ℤ) / ε_eff) ≤ (1 - ρ₂_re) * Real.log X :=
      (Real.log_le_log (by positivity) hinv).trans_eq (Real.log_rpow hX_pos _)
    calc (1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ε_eff)
        ≤ (1 / 520 : ℝ) / L * ((1 - ρ₂_re) * Real.log X) := by gcongr
      _ ≤ (1 / 520 : ℝ) / L * ((1 - ρ₂_re) * (520 * L)) := by gcongr
      _ = 1 - ρ₂_re := by field_simp [hL_pos.ne']
  by_cases heff_eq : ε ≤ (10 : ℝ) ^ (-16 : ℤ) * Real.exp (-12 * L)
  · rw [hε_eff_eq, max_eq_right heff_eq, div_mul_eq_div_div, div_self (by norm_num),
      Real.log_div one_pos.ne' (Real.exp_pos _).ne', Real.log_one, zero_sub,
      Real.log_exp, show -(-12 * L) = 12 * L by ring] at h_eff_bound
    have h12 : (1 / 44 : ℝ) ≤ (1 / 520 : ℝ) / L * (12 * L) := by
      rw [show (1 / 520 : ℝ) / L * (12 * L) = 12 / 520 * (L / L) by ring, div_self hL_pos.ne']
      norm_num
    exact (min_le_left _ _).trans (h12.trans h_eff_bound)
  · rw [hε_eff_eq, max_eq_left (not_le.mp heff_eq).le] at h_eff_bound
    exact (min_le_right _ _).trans h_eff_bound

public theorem unconditional_dh_core {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hN₁ : 3 ≤ N₁) {χ₁ : DirichletCharacter ℂ N₁} {χ₂ : DirichletCharacter ℂ N₂}
    (hχ₁_ne1 : χ₁ ≠ 1) (h₁2 : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ₁_lt : β₁ < 1) (hβ₁_zero : DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0)
    {ρ₂ : ℂ} (hρ₂_re : ρ₂.re < 1) {L C_self : ℝ} (hL_gt : 2 < L)
    (hN1_le_expL : (N₁ : ℝ) ≤ Real.exp L) (hC_self_nn : 0 ≤ C_self)
    (hC_self_bd : (1 - β₁) * L < (10 : ℝ) ^ (-16 : ℤ) → C_self ≤ 100000 * ((1 - β₁) * L))
    (h_shift3 : ∀ {Z_nat : ℕ} {X : ℝ}, 1 ≤ Z_nat → 1 < X → 5 / 6 ≤ ρ₂.re →
      let A₀ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) *
        (DirichletCharacter.LFunction χ₁ 1).re * (selbergS Z_nat N₁ χ₁)⁻¹ *
        (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
      let S₃ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) *
        (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)
      ∃ R_self : ℂ,
        ‖S₃ - R_self‖ ≤ 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re) ∧
        (43 / 44 ≤ β₁ → (1 - β₁) * L < (10 : ℝ) ^ (-16 : ℤ) →
          0 ≤ (DirichletCharacter.LFunction χ₁ 1).re → ‖R_self‖ ≤ A₀ * C_self * X ^ (1 - ρ₂.re))) :
    min (1 / 44 : ℝ) ((1 / 520 : ℝ) / L * Real.log ((10 : ℝ) ^ (-16 : ℤ) / ((1 - β₁) * L))) ≤
      1 - ρ₂.re := by
  by_cases h44 : 1 / 44 ≤ 1 - ρ₂.re
  · exact (min_le_left _ _).trans h44
  have hρ₂_lo : 5 / 6 ≤ ρ₂.re := by linarith
  set ε : ℝ := (1 - β₁) * L
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hβ₁_lt) hL_pos
  by_cases hε_ge : (10 : ℝ) ^ (-16 : ℤ) ≤ ε
  · have hlog_le : Real.log ((10 : ℝ) ^ (-16 : ℤ) / ε) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hε_pos).mpr hε_ge)
    exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_le).trans (sub_pos.mpr hρ₂_re).le)
  have hε_lt : ε < (10 : ℝ) ^ (-16 : ℤ) := not_le.mp hε_ge
  have hβ₁_lo_44 : 43 / 44 ≤ β₁ := by
    have h1 : 1 - β₁ < (10 : ℝ) ^ (-16 : ℤ) / L := (lt_div_iff₀ hL_pos).mpr hε_lt
    have h2 : (10 : ℝ) ^ (-16 : ℤ) / L ≤ 1 / 44 := by
      rw [div_le_iff₀ hL_pos]; linarith [show (10 : ℝ) ^ (-16 : ℤ) < 1 / 22 by norm_num]
    linarith
  have hβ₁_lo : 5 / 6 ≤ β₁ := by linarith
  set ε_eff : ℝ := max ε ((10 : ℝ) ^ (-16 : ℤ) * Real.exp (-12 * L))
  have hε_eff_pos : 0 < ε_eff := lt_of_lt_of_le hε_pos (le_max_left _ _)
  have hε_le_eff : ε ≤ ε_eff := le_max_left _ _
  have hε_eff_lt : ε_eff < (10 : ℝ) ^ (-16 : ℤ) := max_lt hε_lt
    (mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.mpr (by linarith)))
  have hC_self_eff : C_self ≤ 100000 * ε_eff := (hC_self_bd hε_lt).trans (by gcongr)
  set Z : ℝ := (4000 * (N₁ : ℝ) ^ 2 / ε_eff) ^ (44 / 21 : ℝ)
  have hN1_ge3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
  have hZ_gt : (10 : ℝ) ^ 16 < Z := by
    have hb : (10 : ℝ) ^ 16 < 4000 * (N₁ : ℝ) ^ 2 / ε_eff := by
      rw [lt_div_iff₀ hε_eff_pos]
      have h1 : (10 : ℝ) ^ 16 * ε_eff < 1 := by
        calc (10 : ℝ) ^ 16 * ε_eff < (10 : ℝ) ^ 16 * (10 : ℝ) ^ (-16 : ℤ) := by gcongr
          _ = 1 := by norm_num
      nlinarith
    calc (10 : ℝ) ^ 16 < 4000 * (N₁ : ℝ) ^ 2 / ε_eff := hb
      _ = (4000 * (N₁ : ℝ) ^ 2 / ε_eff) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Z := Real.rpow_le_rpow_of_exponent_le (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num]) (by norm_num)
  have hZ_gt1 : 1 < Z := by linarith [show (1 : ℝ) < (10 : ℝ) ^ 16 by norm_num]
  have hZ_pos : 0 < Z := by linarith
  set Z_nat : ℕ := ⌊Z⌋₊
  have hZ_nat_ge10 : 10 ≤ Z_nat := Nat.le_floor (by norm_num at hZ_gt ⊢; linarith)
  have hZ_nat_ge1 : 1 ≤ Z_nat := by lia
  have hZ_nat_le : (Z_nat : ℝ) ≤ Z := Nat.floor_le hZ_pos.le
  set X : ℝ := (32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff) ^ (2 : ℕ)
  have hX_base_gt : 32000 / ε_eff ≤ 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff := by
    have h1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ Z ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (by nlinarith) hε_eff_pos.le
  have hX_gt100 : 100 < X := by
    have he1 : ε_eff < 1 := lt_trans hε_eff_lt (by norm_num)
    have h1 : 1 ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
    have h2 : 1 ≤ Z ^ 2 := by nlinarith
    have hb : 32000 < 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff := by
      rw [lt_div_iff₀ hε_eff_pos]
      have h12 : 1 ≤ Real.exp (2 * L) * Z ^ 2 := (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul h1 h2 zero_le_one (by positivity))
      calc 32000 * ε_eff < 32000 * 1 := by gcongr
        _ ≤ 32000 * (Real.exp (2 * L) * Z ^ 2) := by gcongr
        _ = 32000 * Real.exp (2 * L) * Z ^ 2 := by ring
    have h100 : (100 : ℝ) < 32000 ^ 2 := by norm_num
    have hsq := pow_lt_pow_left₀ hb (by positivity) (by norm_num : 2 ≠ 0)
    dsimp only [X]; linarith
  have hX_gt1 : 1 < X := by linarith
  have hX_pos : 0 < X := by linarith
  have h4_div_X : 4 / X ≤ ε_eff := by
    rw [div_le_iff₀ hX_pos]
    have hb2 : (32000 / ε_eff) ^ 2 ≤ X := pow_le_pow_left₀ (by positivity) hX_base_gt 2
    have he1 : ε_eff ≤ 1 := by linarith [show (10 : ℝ) ^ (-16 : ℤ) ≤ 1 by norm_num]
    have h32 : 4 ≤ (32000 / ε_eff) ^ 2 * ε_eff := by
      have heq : (32000 / ε_eff) ^ 2 * ε_eff = 32000 ^ 2 / ε_eff := by
        field_simp [hε_eff_pos.ne']
      rw [heq, le_div_iff₀ hε_eff_pos]; linarith
    calc 4 ≤ (32000 / ε_eff) ^ 2 * ε_eff := h32
      _ ≤ X * ε_eff := mul_le_mul_of_nonneg_right hb2 hε_eff_pos.le
      _ = ε_eff * X := mul_comm _ _
  have h_logX_bd : Real.log X ≤ 520 * L := by
    obtain ⟨hl10, hl4k, hl32k⟩ := log_constants_upper
    have hlog_N1 : Real.log (N₁ : ℝ) ≤ L := (Real.log_le_log (by positivity) hN1_le_expL).trans_eq (Real.log_exp L)
    have hlog_inv_eps : Real.log ε_eff⁻¹ ≤ 35 * L := by
      have hle : ε_eff⁻¹ ≤ (10 : ℝ) ^ 16 * Real.exp (12 * L) := by
        rw [inv_eq_one_div, div_le_iff₀ hε_eff_pos]
        have hexp : Real.exp (-12 * L) * Real.exp (12 * L) = 1 := by
          rw [← Real.exp_add, show -12 * L + 12 * L = 0 by ring, Real.exp_zero]
        calc 1 = ((10 : ℝ) ^ (-16 : ℤ) * (10 : ℝ) ^ 16) * (Real.exp (-12 * L) * Real.exp (12 * L)) := by
              rw [hexp, mul_one]; norm_num
          _ = ((10 : ℝ) ^ (-16 : ℤ) * Real.exp (-12 * L)) * ((10 : ℝ) ^ 16 * Real.exp (12 * L)) := by ring
          _ ≤ ε_eff * ((10 : ℝ) ^ 16 * Real.exp (12 * L)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          _ = (10 : ℝ) ^ 16 * Real.exp (12 * L) * ε_eff := mul_comm _ _
      calc Real.log ε_eff⁻¹ ≤ Real.log ((10 : ℝ) ^ 16 * Real.exp (12 * L)) := Real.log_le_log (inv_pos.mpr hε_eff_pos) hle
        _ = 16 * Real.log 10 + 12 * L := by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; ring
        _ ≤ 16 * (14 / 5) + 12 * L := by gcongr
        _ ≤ 35 * L := by linarith
    have hlog_Z : Real.log Z ≤ 87 * L := by
      dsimp only [Z]
      rw [Real.log_rpow (by positivity),
        show 4000 * (N₁ : ℝ) ^ 2 / ε_eff = (4000 * (N₁ : ℝ) ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
        Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne',
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; linarith
    dsimp only [X]
    rw [Real.log_pow,
      show 32000 * Real.exp (2 * L) * Z ^ 2 / ε_eff = (32000 * Real.exp (2 * L) * Z ^ 2) * ε_eff⁻¹ from div_eq_mul_inv _ _,
      Real.log_mul (by positivity) (inv_pos.mpr hε_eff_pos).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp, Real.log_pow]
    push_cast; linarith
  have hZ_pow_bd : 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ ε_eff / 20 := by
    have h1 : Z ^ (1 / 2 - β₁) ≤ Z ^ (-21 / 44 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ_gt1.le (by linarith)
    have h2 : Z ^ (-21 / 44 : ℝ) = ε_eff / (4000 * (N₁ : ℝ) ^ 2) := by
      dsimp only [Z]
      rw [← Real.rpow_mul (by positivity), show (44 / 21 : ℝ) * (-21 / 44 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
    rw [h2] at h1
    calc 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) ≤ 200 * (N₁ : ℝ) ^ 2 * (ε_eff / (4000 * (N₁ : ℝ) ^ 2)) := by gcongr
      _ = ε_eff / 20 := by field_simp [show (N₁ : ℝ) ≠ 0 by positivity]; ring
  have hX_half_inv : X ^ (-1 / 2 : ℝ) = ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [show (2 : ℝ) * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one, inv_div]
  obtain ⟨_, hsh1_lb, hsh1_R1⟩ := shift1_fStar_residue_bound hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hZ_gt1
  set R₁ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) *
    (DirichletCharacter.LFunction χ₁ 1).re * (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hZ_four : (1 / 2 : ℝ) ≤ (1 - 1 / Z) ^ 4 := by
    have h1 : (9 / 10 : ℝ) ≤ 1 - 1 / Z := by
      have : 1 / Z ≤ 1 / 10 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    exact (by norm_num : (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) h1 4)
  have hR₁_pos : 0 < R₁ := pos_of_mul_pos_left
    (by linarith [show (10 : ℝ) ^ (-16 : ℤ) < 1 by norm_num] : 0 < R₁ * Z ^ (1 - β₁)) (Real.rpow_pos_of_pos hZ_pos _).le
  have hE_prod_pos : 0 < ∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_pos fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    linarith
  have hL1_re_pos : 0 < (DirichletCharacter.LFunction χ₁ 1).re :=
    pos_of_mul_pos_right (pos_of_mul_pos_left hR₁_pos (riesz4Mellin_real_pole_lower_bound hβ₁_lo_44 hβ₁_lt).2.le) hE_prod_pos.le
  have hselS_ge1 : 1 ≤ selbergS Z_nat N₁ χ₁ := selbergS_ge_one hZ_nat_ge1 χ₁ h₁2
  set A₀ : ℝ := (∏ p ∈ N₁.primeFactors, (1 - (p : ℝ)⁻¹)) *
    (DirichletCharacter.LFunction χ₁ 1).re * (selbergS Z_nat N₁ χ₁)⁻¹ *
    (riesz4Mellin ((1 - β₁ : ℝ) : ℂ)).re
  have hA₀_eq : A₀ = R₁ * (selbergS Z_nat N₁ χ₁)⁻¹ := by dsimp only [A₀, R₁]; ring
  have hA₀_ub : A₀ ≤ 1 + ε_eff / 20 := by
    rw [hA₀_eq, mul_inv_le_iff₀ (by linarith)]
    have hm : ε_eff / 20 ≤ (ε_eff / 20) * selbergS Z_nat N₁ χ₁ :=
      le_mul_of_one_le_right (by positivity) hselS_ge1
    calc R₁ ≤ selbergS Z_nat N₁ χ₁ + 200 * (N₁ : ℝ) ^ 2 * Z ^ (1 / 2 - β₁) := hsh1_R1
      _ ≤ selbergS Z_nat N₁ χ₁ + ε_eff / 20 := by linarith
      _ ≤ selbergS Z_nat N₁ χ₁ + (ε_eff / 20) * selbergS Z_nat N₁ χ₁ := by linarith
      _ = (1 + ε_eff / 20) * selbergS Z_nat N₁ χ₁ := by ring
  have herr_exp : 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ ε_eff / 40 := by
    have hZ_sq : (Z_nat : ℝ) ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZ_nat_le 2
    calc 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ)
        ≤ 800 * Real.exp (2 * L) * Z ^ 2 * (ε_eff / (32000 * Real.exp (2 * L) * Z ^ 2)) := by rw [← hX_half_inv]; gcongr
      _ = ε_eff / 40 := by field_simp [(Real.exp_pos (2 * L)).ne', hZ_pos.ne']; ring
  set S₂ : ℝ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)
  have hsh2 := shift2_selbergH_upper_bound hZ_nat_ge1 hχ₁_ne1 h₁2 hβ₁_lo hβ₁_lt hβ₁_zero hX_gt1
  have hS₂_scaled : X ^ (β₁ - 1) * S₂ ≤ A₀ + ε_eff / 40 := by
    have hN_sq : (N₁ : ℝ) ^ 2 ≤ Real.exp (2 * L) := by
      rw [show Real.exp (2 * L) = (Real.exp L) ^ 2 by rw [← Real.exp_natCast_mul]; simp]
      exact pow_le_pow_left₀ (by positivity) hN1_le_expL 2
    have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hsh2).2 (Real.rpow_nonneg hX_pos.le (β₁ - 1))
    have hXc1 : X ^ (β₁ - 1) * X ^ (1 - β₁) = 1 := by
      rw [← Real.rpow_add hX_pos, show β₁ - 1 + (1 - β₁) = 0 by ring, Real.rpow_zero]
    have hXc2 : X ^ (β₁ - 1) * X ^ (1 / 2 - β₁) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hS2_le : X ^ (β₁ - 1) * S₂ - A₀ ≤ 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by
      calc X ^ (β₁ - 1) * S₂ - A₀ = X ^ (β₁ - 1) * (S₂ - A₀ * X ^ (1 - β₁)) := by
              rw [mul_sub, ← mul_assoc, mul_comm (X ^ (β₁ - 1)) A₀, mul_assoc, hXc1, mul_one]
        _ ≤ X ^ (β₁ - 1) * (800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - β₁)) := hmul
        _ = 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by rw [← hXc2]; ring
    have h1 : 800 * (N₁ : ℝ) ^ 2 * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) ≤ 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) := by
      gcongr
    linarith only [hS2_le, herr_exp, h1]
  set S₃ : ℂ := ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) *
    (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)
  obtain ⟨R_self, hsh3_err, hsh3_R⟩ := h_shift3 hZ_nat_ge1 hX_gt1 hρ₂_lo
  have hS₃_scaled : X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40 := by
    have hXc1 : X ^ (ρ₂.re - 1) * X ^ (1 - ρ₂.re) = 1 := by
      rw [← Real.rpow_add hX_pos, show ρ₂.re - 1 + (1 - ρ₂.re) = 0 by ring, Real.rpow_zero]
    have hXc2 : X ^ (ρ₂.re - 1) * X ^ (1 / 2 - ρ₂.re) = X ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hA_bd : A₀ ≤ 21 / 20 := by
      linarith only [hA₀_ub, show ε_eff ≤ 1 from hε_eff_lt.le.trans (by norm_num)]
    have hR_bd : ‖R_self‖ ≤ (21 / 20 : ℝ) * (100000 * ε_eff) * X ^ (1 - ρ₂.re) :=
      (hsh3_R hβ₁_lo_44 hε_lt hL1_re_pos.le).trans (by gcongr)
    have hnorm : ‖S₃‖ ≤ ‖S₃ - R_self‖ + ‖R_self‖ := by simpa only [sub_add_cancel] using norm_add_le (S₃ - R_self) R_self
    calc X ^ (ρ₂.re - 1) * ‖S₃‖ ≤ X ^ (ρ₂.re - 1) * (‖S₃ - R_self‖ + ‖R_self‖) := by gcongr
      _ = X ^ (ρ₂.re - 1) * ‖S₃ - R_self‖ + X ^ (ρ₂.re - 1) * ‖R_self‖ := by ring
      _ ≤ X ^ (ρ₂.re - 1) * (800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (1 / 2 - ρ₂.re)) +
            X ^ (ρ₂.re - 1) * ((21 / 20 : ℝ) * (100000 * ε_eff) * X ^ (1 - ρ₂.re)) := by gcongr
      _ = 800 * Real.exp (2 * L) * (Z_nat : ℝ) ^ 2 * X ^ (-1 / 2 : ℝ) +
            (21 / 20 : ℝ) * (100000 * ε_eff) * (X ^ (ρ₂.re - 1) * X ^ (1 - ρ₂.re)) := by rw [← hXc2]; ring
      _ ≤ ε_eff / 40 + (21 / 20 : ℝ) * (100000 * ε_eff) * 1 := by rw [hXc1]; gcongr
      _ = (21 / 20 : ℝ) * (100000 * ε_eff) + ε_eff / 40 := by ring
  have h_riesz_1 : riesz4 ((1 : ℝ) / X) = (1 - 1 / X) ^ 4 := by
    unfold riesz4; split_ifs with h <;>
      [rfl; exact False.elim (h ⟨div_pos one_pos hX_pos, (div_lt_one hX_pos).mpr hX_gt1⟩)]
  have h_riesz_nn : ∀ n : ℕ, 0 ≤ riesz4 ((n : ℝ) / X) := fun n => by
    unfold riesz4; split_ifs with h <;> [exact pow_nonneg (by linarith [h.2]) 4; exact le_rfl]
  have hX_1 : 1 ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hX_gt1.le)⟩
  have hX_four : (9 / 10 : ℝ) ≤ (1 - 1 / X) ^ 4 := by
    have h1 : (99 / 100 : ℝ) ≤ 1 - 1 / X := by
      have : 1 / X ≤ 1 / 100 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hX_gt100])
      linarith only [this]
    exact (by norm_num : (9 / 10 : ℝ) ≤ (99 / 100 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) h1 4)
  have hX_b1_lb : 1 - 520 * ε ≤ X ^ (β₁ - 1) := by
    rw [show X ^ (β₁ - 1) = Real.exp (-((1 - β₁) * Real.log X)) by rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring]
    have h2 : 1 - (1 - β₁) * Real.log X ≤ Real.exp (-((1 - β₁) * Real.log X)) := by
      linarith only [Real.add_one_le_exp (-((1 - β₁) * Real.log X))]
    have h3 : (1 - β₁) * Real.log X ≤ 520 * ε :=
      (mul_le_mul_of_nonneg_left h_logX_bd (by linarith only [hβ₁_lt])).trans_eq (by dsimp only [ε]; ring)
    linarith only [h2, h3]
  have hterm_re : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      -(selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤
        (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
          ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := fun n hn => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnorm : ‖χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
          ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (selbergH_nonneg χ₁ h₁2 n), Real.norm_of_nonneg (h_riesz_nn n),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hχ2 : ‖χ₂ (n : ZMod N₂)‖ ≤ 1 := χ₂.norm_le_one _
      have hsel_nn : 0 ≤ selbergH Z_nat N₁ χ₁ n := selbergH_nonneg χ₁ h₁2 n
      have hr_nn : 0 ≤ riesz4 ((n : ℝ) / X) := h_riesz_nn n
      have hp_nn : 0 ≤ (n : ℝ) ^ (-ρ₂.re) := Real.rpow_nonneg hn_pos.le _
      calc ‖χ₂ (n : ZMod N₂)‖ * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)
          ≤ 1 * selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by gcongr
        _ = selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) := by ring
    linarith only [(Complex.abs_re_le_norm _).trans hnorm, neg_le_abs ((χ₂ (n : ZMod N₂) *
      (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) * ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)]
  have hre_1 : (χ₂ ((1 : ℕ) : ZMod N₂) * (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) *
      ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re = (1 - 1 / X) ^ 4 := by
    rw [selbergH_one hZ_nat_ge1 χ₁ h₁2, h_riesz_1]
    simp only [Nat.cast_one, map_one, one_mul, Complex.one_cpow, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  by_cases hcmp : β₁ ≤ ρ₂.re
  · exfalso
    have h_sum_lb : 2 * (1 - 1 / X) ^ 4 ≤ S₂ + S₃.re := by
      rw [show S₂ + S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) +
            (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
              ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re) by dsimp only [S₂, S₃]; rw [Complex.re_sum, Finset.sum_add_distrib]]
      have h1_val : selbergH Z_nat N₁ χ₁ 1 * (1 : ℝ) ^ (-β₁) * riesz4 ((1 : ℝ) / X) +
            (χ₂ ((1 : ℕ) : ZMod N₂) * (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) *
              ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re = 2 * (1 - 1 / X) ^ 4 := by
        rw [hre_1, selbergH_one hZ_nat_ge1 χ₁ h₁2, Real.one_rpow, one_mul, one_mul, h_riesz_1]; ring
      have hterm_nn1 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
          0 ≤ selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) +
            (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
              ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := fun n hn => by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hmul_le : selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X) ≤
            selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hcmp]))
            (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)
        exact (neg_le_iff_add_nonneg'.mp (hterm_re n hn)).trans (add_le_add hmul_le le_rfl)
      rw [← h1_val]
      simpa only [Nat.cast_one] using Finset.single_le_sum
        (f := fun n : ℕ => selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X) +
          (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
            ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)
        hterm_nn1 hX_1
    exact core_cmp_le_false hX_gt1 hX_four hX_b1_lb hε_lt hε_eff_lt hA₀_ub hS₂_scaled hS₃_scaled
      (Complex.re_le_norm S₃) (norm_nonneg S₃) h_sum_lb hcmp
  · have hcmp' : ρ₂.re < β₁ := not_le.mp hcmp
    have h_sum_lb : (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 ≤
        X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re := by
      rw [show X ^ (β₁ - 1) * S₂ + X ^ (ρ₂.re - 1) * S₃.re = ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) +
            X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
              ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re) by
          dsimp only [S₂, S₃]; rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]]
      have h1_val : X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ 1 * (1 : ℝ) ^ (-β₁) * riesz4 ((1 : ℝ) / X)) +
            X ^ (ρ₂.re - 1) * (χ₂ ((1 : ℕ) : ZMod N₂) * (selbergH Z_nat N₁ χ₁ 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-ρ₂) *
              ((riesz4 ((1 : ℝ) / X) : ℝ) : ℂ)).re = (X ^ (β₁ - 1) + X ^ (ρ₂.re - 1)) * (1 - 1 / X) ^ 4 := by
        rw [hre_1, selbergH_one hZ_nat_ge1 χ₁ h₁2, Real.one_rpow, one_mul, one_mul, h_riesz_1]; ring
      have hterm_nn2 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
          0 ≤ X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) +
            X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
              ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := fun n hn => by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hn_le_X : (n : ℝ) ≤ X := (Nat.floor_le hX_pos.le).trans' (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
        have hpow_cmp : X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re) ≤ X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le ((one_le_div hn_pos).mpr hn_le_X) hcmp'.le
          have h2 : ∀ r : ℝ, X ^ (r - 1) * (n : ℝ) ^ (-r) = X ^ (-1 : ℝ) * (X / (n : ℝ)) ^ r := fun r => by
            rw [Real.div_rpow hX_pos.le hn_pos.le, Real.rpow_neg hn_pos.le,
              sub_eq_add_neg, Real.rpow_add hX_pos, mul_comm (X ^ r), Real.rpow_neg_one, ← Real.rpow_neg_one]; ring
          rw [h2 ρ₂.re, h2 β₁]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX_pos.le _)
        have hmul_le : X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) ≤
            X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) := by
          rw [show X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) =
              selbergH Z_nat N₁ χ₁ n * (X ^ (ρ₂.re - 1) * (n : ℝ) ^ (-ρ₂.re)) * riesz4 ((n : ℝ) / X) by ring,
            show X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) =
              selbergH Z_nat N₁ χ₁ n * (X ^ (β₁ - 1) * (n : ℝ) ^ (-β₁)) * riesz4 ((n : ℝ) / X) by ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp (selbergH_nonneg χ₁ h₁2 n)) (h_riesz_nn n)
        have h1 : 0 ≤ X ^ (ρ₂.re - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-ρ₂.re) * riesz4 ((n : ℝ) / X)) +
            X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
              ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re := by
          rw [← mul_add]; exact mul_nonneg (Real.rpow_nonneg hX_pos.le _) (neg_le_iff_add_nonneg'.mp (hterm_re n hn))
        exact h1.trans (add_le_add hmul_le le_rfl)
      rw [← h1_val]
      simpa only [Nat.cast_one] using Finset.single_le_sum
        (f := fun n : ℕ => X ^ (β₁ - 1) * (selbergH Z_nat N₁ χ₁ n * (n : ℝ) ^ (-β₁) * riesz4 ((n : ℝ) / X)) +
          X ^ (ρ₂.re - 1) * (χ₂ (n : ZMod N₂) * (selbergH Z_nat N₁ χ₁ n : ℂ) * (n : ℂ) ^ (-ρ₂) *
            ((riesz4 ((n : ℝ) / X) : ℝ) : ℂ)).re)
        hterm_nn2 hX_1
    exact core_cmp_lt_bound hL_pos hX_gt100 hX_four hβ₁_lt hρ₂_re hε_eff_pos hε_le_eff h4_div_X h_logX_bd
      hX_b1_lb hA₀_ub hS₂_scaled hS₃_scaled (Complex.re_le_norm S₃) h_sum_lb rfl

end

end

#print axioms log_constants_upper
#print axioms three_le_of_primitive_two_le
#print axioms log_two_le_gt_two
#print axioms unconditional_dh_core

end ExactFlickerTheorem.RiemannHypothesis.Research.UnconditionalDeuringHeilbronnCoreEngine
