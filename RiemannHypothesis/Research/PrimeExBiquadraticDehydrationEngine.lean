module

public import RiemannHypothesis.Research.PrimeExBiquadraticProfileEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticDehydrationEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators LSeries.notation ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.EstermannTaylorAndHeckeEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticProfileEngine

@[expose] public section

/-!
# Estermann Biquadratic & PrimeEX (`R = 11/8`) Cauchy Shrinkage Engine (`GRH57a` Module 2B-1)

Built on `PrimeExBiquadraticProfileEngine`:
1. `estermann_biquadratic_lower_bound`: `R = 3/2`, `B₁₂ = 28000 * q₁ * q₂`.
2. `estermann_primeEx_biquadratic_lower_bound`: `R = 11/8`, `λ₁₂^{PX} = (6 / π²) * λ₁₂`,
   `B₁₂^{PX} = 135596 * (q₁ * q₂)^{3/4}`.
3. `primeEx_cauchy_envelope_shrinkage`: `550 ≤ q₁ * q₂ → B₁₂^{PX} < B₁₂`.
-/

private lemma log_three_mul_rpow_quarter_le {X : ℝ} (hX : 3 ≤ X) :
    Real.log (3 * X) ≤ (63 / 13 : ℝ) * X ^ (1 / 4 : ℝ) := by
  have hlog3 : Real.log 3 < 11 / 10 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 3001 / 1000)).trans
      log_three_point_zero_zero_one_lt
  have hlogX : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (by positivity : 0 ≤ X) (by norm_num : (0 : ℝ) < 1 / 4)
    linarith [show X ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * X ^ (1 / 4 : ℝ) by ring]
  have hrpow_lo : (13 / 10 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
    have h1 : ((13 / 10 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ X ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [show (13 / 10 : ℝ) ^ 4 ≤ 3 by norm_num])
        (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma log_three_mul_prod_triple_le {q₁ q₂ : ℕ} (hq₁ : 3 ≤ q₁) (hq₂ : 3 ≤ q₂) :
    Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) ≤
      (63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) ∧
    (17 / 10 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) ∧
    (3 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := by
  have hq₁R : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq₂R : (3 : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq₂
  have hq₁₂R : (9 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by nlinarith
  have hlog3 : Real.log 3 < 11 / 10 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (3 : ℝ) < 3001 / 1000)).trans
      log_three_point_zero_zero_one_lt
  have h17_10 : (17 / 10 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : ((17 / 10 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [show (17 / 10 : ℝ) ^ 4 ≤ 9 by norm_num])
        (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have h3_half : (3 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlog_prod : Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) ≤
      (79 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) := by
    have hlogY := Real.log_le_rpow_div (by positivity : 0 ≤ (q₁ : ℝ) * (q₂ : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 4)
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [show ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) =
      4 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) by ring]
  have h1 := log_three_mul_rpow_quarter_le hq₁R
  have h2 := log_three_mul_rpow_quarter_le hq₂R
  have hnn1 : 0 ≤ Real.log (3 * (q₁ : ℝ)) := Real.log_nonneg (by linarith)
  have hnn2 : 0 ≤ Real.log (3 * (q₂ : ℝ)) := Real.log_nonneg (by linarith)
  have hnn3 : 0 ≤ Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := Real.log_nonneg (by linarith)
  have hmul_le : Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) *
      Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) ≤
      ((63 / 13 : ℝ) * (q₁ : ℝ) ^ (1 / 4 : ℝ)) * ((63 / 13 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ)) *
        ((79 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) := by
    gcongr
  have hpow_eq : ((q₁ : ℝ) ^ (1 / 4 : ℝ)) * ((q₂ : ℝ) ^ (1 / 4 : ℝ)) *
      (((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) = ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_add (by positivity : 0 < (q₁ : ℝ) * (q₂ : ℝ))]
    norm_num
  refine ⟨?_, h17_10, h3_half⟩
  calc Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) * Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ)))
      ≤ ((63 / 13 : ℝ) * (q₁ : ℝ) ^ (1 / 4 : ℝ)) * ((63 / 13 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ)) *
          ((79 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) := hmul_le
    _ = (63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) *
          ((q₁ : ℝ) ^ (1 / 4 : ℝ) * (q₂ : ℝ) ^ (1 / 4 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) := by
        ring
    _ = (63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := by rw [hpow_eq]

private lemma biquadratic_aux_props {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hψ : DirichletCharacter.mul χ₁ χ₂ ≠ 1)
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let lam₁₂ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re *
      (DirichletCharacter.LFunction χ₂ 1).re * (DirichletCharacter.LFunction ψ 1).re
    3 ≤ q₁ ∧ 3 ≤ q₂ ∧ NeZero (Nat.lcm q₁ q₂) ∧ ψ ^ 2 = 1 ∧ 0 < lam₁₂ ∧
    (lam₁₂ : ℂ) = DirichletCharacter.LFunction χ₁ 1 *
      DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction ψ 1 ∧
    lam₁₂ ≤ Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) *
      Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
  intro ψ lam₁₂
  have hq₁3 : 3 ≤ q₁ := (three_le_of_char_ne_one hχ₁).1
  have hq₂3 : 3 ≤ q₂ := (three_le_of_char_ne_one hχ₂).1
  have hNe : NeZero (Nat.lcm q₁ q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hψ2 : ψ ^ 2 = 1 := by
    dsimp only [ψ, DirichletCharacter.mul]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁2, hχ₂2, map_one, map_one, one_mul]
  have h1_pos := LFunction_apply_one_re_pos hχ₁ hχ₁2
  have h2_pos := LFunction_apply_one_re_pos hχ₂ hχ₂2
  have h3_pos := LFunction_apply_one_re_pos hψ hψ2
  have hlam_pos : 0 < lam₁₂ := by dsimp only [lam₁₂]; positivity
  have hlam_C : (lam₁₂ : ℂ) = DirichletCharacter.LFunction χ₁ 1 *
      DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction ψ 1 := by
    have hc1 : ((DirichletCharacter.LFunction χ₁ 1).re : ℂ) = DirichletCharacter.LFunction χ₁ 1 :=
      Complex.ext rfl (by simpa using (LFunction_im_eq_zero_of_real hχ₁ hχ₁2 1).symm)
    have hc2 : ((DirichletCharacter.LFunction χ₂ 1).re : ℂ) = DirichletCharacter.LFunction χ₂ 1 :=
      Complex.ext rfl (by simpa using (LFunction_im_eq_zero_of_real hχ₂ hχ₂2 1).symm)
    have hc3 : ((DirichletCharacter.LFunction ψ 1).re : ℂ) = DirichletCharacter.LFunction ψ 1 :=
      Complex.ext rfl (by simpa using (LFunction_im_eq_zero_of_real hψ hψ2 1).symm)
    dsimp only [lam₁₂]; push_cast; rw [hc1, hc2, hc3]
  have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂))
      (Nat.lcm_dvd (Nat.dvd_mul_right q₁ q₂) (Nat.dvd_mul_left q₂ q₁))
  have hlcm_pos : (0 : ℝ) < (Nat.lcm q₁ q₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hlogψ : (DirichletCharacter.LFunction ψ 1).re ≤ Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) :=
    (LFunction_norm_le_log_at_one hψ).2.trans (Real.log_le_log (by positivity) (by linarith))
  have hlam_le : lam₁₂ ≤ Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) *
      Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
    dsimp only [lam₁₂]
    have hle1 := (LFunction_norm_le_log_at_one hχ₁).2
    have hle2 := (LFunction_norm_le_log_at_one hχ₂).2
    have hq₁R : (1 : ℝ) ≤ 3 * (q₁ : ℝ) := by exact_mod_cast (by linarith : 1 ≤ 3 * q₁)
    have hq₂R : (1 : ℝ) ≤ 3 * (q₂ : ℝ) := by exact_mod_cast (by linarith : 1 ≤ 3 * q₂)
    have hlog1 : 0 ≤ Real.log (3 * (q₁ : ℝ)) := Real.log_nonneg hq₁R
    have hlog2 : 0 ≤ Real.log (3 * (q₂ : ℝ)) := Real.log_nonneg hq₂R
    exact mul_le_mul (mul_le_mul hle1 hle2 h2_pos.le hlog1) hlogψ h3_pos.le (mul_nonneg hlog1 hlog2)
  exact ⟨hq₁3, hq₂3, hNe, hψ2, hlam_pos, hlam_C, hlam_le⟩

public theorem estermann_biquadratic_lower_bound
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hψ : DirichletCharacter.mul χ₁ χ₂ ≠ 1)
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1) {s : ℝ} (hs_lo : (7 / 8 : ℝ) ≤ s) (hs_lt : s < 1) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let lam₁₂ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re *
      (DirichletCharacter.LFunction χ₂ 1).re * (DirichletCharacter.LFunction ψ 1).re
    let B₁₂ : ℝ := 28000 * (q₁ : ℝ) * (q₂ : ℝ)
    let M₁₂ : ℕ := max 1 (Nat.ceil (Real.log (8 * B₁₂) / Real.log (4 / 3)))
    1 / 2 - lam₁₂ * (2 - s) ^ M₁₂ / (1 - s) ≤
      (riemannZeta (s : ℂ) * DirichletCharacter.LFunction χ₁ (s : ℂ) *
        DirichletCharacter.LFunction χ₂ (s : ℂ) * DirichletCharacter.LFunction ψ (s : ℂ)).re := by
  intro ψ lam₁₂ B₁₂ M₁₂
  obtain ⟨hq₁3, hq₂3, hNe, _, hlam_pos, hlam_C, hlam_le⟩ :=
    biquadratic_aux_props hχ₁ hχ₂ hψ hχ₁2 hχ₂2
  obtain ⟨_, ha1, ha_nn, habs, hL⟩ := biquadratic_dirichlet_coeff_nonneg hχ₁2 hχ₂2
  set a₁₂ := χ₁.zetaMul * toAF χ₂ * toAF ψ
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₂)
  have hB₁₂_pos : 0 < B₁₂ := by dsimp only [B₁₂]; positivity
  let P : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction ψ z
  let F₁₂ : ℂ → ℂ := fun z => riemannZeta z * P z
  let g₁₂ : ℂ → ℂ := fun z => dslope P 1 z + riemannZeta₀ z * P z
  have hP_diff : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hχ₁).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hψ)
  have hg₁₂_diff : DiffContOnCl ℂ g₁₂ (Metric.ball 2 (3 / 2)) := by
    have hd_dslope : Differentiable ℂ (dslope P 1) := by
      rw [← differentiableOn_univ, differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)),
        differentiableOn_univ]
      exact hP_diff
    exact (hd_dslope.add (differentiable_riemannZeta₀.mul hP_diff)).diffContOnCl
  have hFg₁₂ : ∀ z ∈ Metric.ball (2 : ℂ) (3 / 2), z ≠ 1 →
      g₁₂ z = F₁₂ z - (lam₁₂ : ℂ) / (z - 1) := fun z _ hz1 => by
    dsimp only [g₁₂, F₁₂]
    rw [dslope_of_ne _ hz1, slope_def_field, riemannZeta_eq_inv_sub_add hz1]
    change (P z - P 1) / (z - 1) + riemannZeta₀ z * P z =
      ((z - 1)⁻¹ + riemannZeta₀ z) * P z - (lam₁₂ : ℂ) / (z - 1)
    rw [show P 1 = (lam₁₂ : ℂ) from hlam_C.symm]
    field_simp [sub_ne_zero.mpr hz1]; ring
  have hFL₁₂ : ∀ z : ℂ, 1 < z.re → F₁₂ z = LSeries ↗a₁₂ z := fun z hz => by
    dsimp only [F₁₂, P]; rw [(hL hz).2]; ring
  have hBd₁₂ : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2), ‖g₁₂ z‖ ≤ B₁₂ := fun z hz => by
    have hzn : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num, hzn] at h
      linarith [(abs_le.mp h).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 7 / 2 := by rw [hzn, show ‖(2 : ℂ)‖ = 2 by norm_num]; norm_num
    have hzm1_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri := norm_sub_norm_le (z - 2) (-1 : ℂ)
      rw [show (z - 2) - (-1 : ℂ) = z - 1 by ring, hzn, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hzm1_ge; linarith
    have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂))
        (Nat.lcm_dvd (Nat.dvd_mul_right q₁ q₂) (Nat.dvd_mul_left q₂ q₁))
    have hL1_bd : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 14 * Real.sqrt (q₁ : ℝ) :=
      (LFunction_norm_le_four_sqrt_of_half_le_re hχ₁ hzre).trans (by
        calc 4 * ‖z‖ * Real.sqrt (q₁ : ℝ) ≤ 4 * (7 / 2) * Real.sqrt (q₁ : ℝ) := by gcongr
          _ = 14 * Real.sqrt (q₁ : ℝ) := by ring)
    have hL2_bd : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ 14 * Real.sqrt (q₂ : ℝ) :=
      (LFunction_norm_le_four_sqrt_of_half_le_re hχ₂ hzre).trans (by
        calc 4 * ‖z‖ * Real.sqrt (q₂ : ℝ) ≤ 4 * (7 / 2) * Real.sqrt (q₂ : ℝ) := by gcongr
          _ = 14 * Real.sqrt (q₂ : ℝ) := by ring)
    have hLψ_bd : ‖DirichletCharacter.LFunction ψ z‖ ≤ 14 * Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ)) :=
      (LFunction_norm_le_four_sqrt_of_half_le_re hψ hzre).trans (by
        calc 4 * ‖z‖ * Real.sqrt (Nat.lcm q₁ q₂ : ℝ)
            ≤ 4 * (7 / 2) * Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ)) := by gcongr
          _ = 14 * Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ)) := by ring)
    have hP_bd : ‖P z‖ ≤ 2744 * ((q₁ : ℝ) * (q₂ : ℝ)) := by
      have hsq_prod : Real.sqrt (q₁ : ℝ) * Real.sqrt (q₂ : ℝ) * Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ)) =
          (q₁ : ℝ) * (q₂ : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg q₁), Real.mul_self_sqrt (by positivity)]
      calc ‖P z‖ = ‖DirichletCharacter.LFunction χ₁ z‖ *
              ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction ψ z‖ := by
            dsimp only [P]; rw [norm_mul, norm_mul]
        _ ≤ (14 * Real.sqrt (q₁ : ℝ)) * (14 * Real.sqrt (q₂ : ℝ)) *
              (14 * Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ))) := by gcongr
        _ = 2744 * (Real.sqrt (q₁ : ℝ) * Real.sqrt (q₂ : ℝ) *
              Real.sqrt ((q₁ : ℝ) * (q₂ : ℝ))) := by ring
        _ = 2744 * ((q₁ : ℝ) * (q₂ : ℝ)) := by rw [hsq_prod]
    have hP1_bd : ‖P 1‖ ≤ Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) *
        Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
      rw [show P 1 = (lam₁₂ : ℂ) from hlam_C.symm, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
      exact hlam_le
    obtain ⟨hlog_tr, _, h3_half⟩ := log_three_mul_prod_triple_le hq₁3 hq₂3
    have hres_bd : 2 * ‖P 1‖ ≤ 560 * ((q₁ : ℝ) * (q₂ : ℝ)) := by
      have hpow_le : ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 / 3 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
        have h1 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) * 3 ≤
            ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
        rw [← Real.rpow_add (by positivity : 0 < (q₁ : ℝ) * (q₂ : ℝ)),
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at h1
        linarith
      have hC : 2 * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ)) * (1 / 3 : ℝ) ≤ 560 := by norm_num
      have hnn_log : 0 ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
      calc 2 * ‖P 1‖ ≤ 2 * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) *
              ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ)) := by linarith [hP1_bd.trans hlog_tr]
        _ ≤ 2 * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) * ((1 / 3 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)))) := by
            gcongr
        _ = (2 * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ)) * (1 / 3 : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
        _ ≤ 560 * ((q₁ : ℝ) * (q₂ : ℝ)) := by gcongr
    have hdslope_bd : ‖dslope P 1 z‖ ≤ 5488 * ((q₁ : ℝ) * (q₂ : ℝ)) + 2 * ‖P 1‖ := by
      rw [dslope_of_ne _ hz1, slope_def_field, norm_div]
      calc ‖P z - P 1‖ / ‖z - 1‖
          ≤ (‖P z‖ + ‖P 1‖) / (1 / 2) := div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hzm1_ge
        _ = 2 * ‖P z‖ + 2 * ‖P 1‖ := by ring
        _ ≤ 5488 * ((q₁ : ℝ) * (q₂ : ℝ)) + 2 * ‖P 1‖ := by linarith
    have hzeta0_bd : ‖riemannZeta₀ z‖ ≤ 8 := by
      have hzm1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      rw [show riemannZeta₀ z = (riemannZeta₁ z - 1) / (z - 1) by
        rw [riemannZeta₁, add_sub_cancel_left, mul_div_cancel_left₀ _ hzm1_ne], norm_div]
      calc ‖riemannZeta₁ z - 1‖ / ‖z - 1‖
          ≤ (‖z - 1‖ * (1 + ‖z‖ / z.re)) / ‖z - 1‖ :=
            div_le_div_of_nonneg_right (riemannZeta₁_sub_one_norm_le_of_re_pos (by linarith)) (norm_nonneg _)
        _ = 1 + ‖z‖ / z.re := mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hzm1_ne)
        _ ≤ 1 + (7 / 2) / (1 / 2) := by gcongr
        _ = 8 := by norm_num
    calc ‖g₁₂ z‖ ≤ ‖dslope P 1 z‖ + ‖riemannZeta₀ z‖ * ‖P z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (5488 * ((q₁ : ℝ) * (q₂ : ℝ)) + 560 * ((q₁ : ℝ) * (q₂ : ℝ))) +
            8 * (2744 * ((q₁ : ℝ) * (q₂ : ℝ))) := by gcongr; linarith
      _ = 28000 * (q₁ : ℝ) * (q₂ : ℝ) := by ring
  have hres := estermann_taylor_half_lower_bound (↗a₁₂) ha_nn ha1 habs F₁₂ g₁₂
    hlam_pos.le hB₁₂_pos hg₁₂_diff hFg₁₂ hFL₁₂ hBd₁₂ hs_lo hs_lt
  simpa only [F₁₂, P, ψ, lam₁₂, B₁₂, M₁₂, mul_assoc] using hres

public theorem estermann_primeEx_biquadratic_lower_bound
    {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (hψ : DirichletCharacter.mul χ₁ χ₂ ≠ 1)
    (hχ₁2 : χ₁ ^ 2 = 1) (hχ₂2 : χ₂ ^ 2 = 1)
    {s : ℝ} (hs_lo : (5 / 8 : ℝ) < s) (hs_lt : s < 1) {M : ℕ} (hM : 1 ≤ M) :
    let ψ := DirichletCharacter.mul χ₁ χ₂
    let lam₁₂ : ℝ := (DirichletCharacter.LFunction χ₁ 1).re *
      (DirichletCharacter.LFunction χ₂ 1).re * (DirichletCharacter.LFunction ψ 1).re
    let lam₁₂_PX : ℝ := (6 / Real.pi ^ 2) * lam₁₂
    let B₁₂_PX : ℝ := 135596 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ)
    1 - lam₁₂_PX * (2 - s) ^ M / (1 - s) -
        B₁₂_PX * ((2 - s) / (11 / 8 : ℝ)) ^ M / (1 - (2 - s) / (11 / 8 : ℝ)) ≤
      ((riemannZeta (2 * (s : ℂ)))⁻¹ * (riemannZeta (s : ℂ) *
        DirichletCharacter.LFunction χ₁ (s : ℂ) * DirichletCharacter.LFunction χ₂ (s : ℂ) *
        DirichletCharacter.LFunction ψ (s : ℂ))).re := by
  intro ψ lam₁₂ lam₁₂_PX B₁₂_PX
  obtain ⟨hq₁3, hq₂3, hNe, _, _, hlam_C, hlam_le⟩ :=
    biquadratic_aux_props hχ₁ hχ₂ hψ hχ₁2 hχ₂2
  obtain ⟨_, ha_px_1, _, _, hann_px, habs_px, hL_px⟩ :=
    primeEx_biquadratic_five_profile_nonneg hχ₁2 hχ₂2
  set a₁₂_PX := sqMoebiusAF * (χ₁.zetaMul * toAF χ₂ * toAF ψ)
  have ha_px_nn : ∀ n : ℕ, 0 ≤ a₁₂_PX n := fun n => (hann_px n).1
  have hlam_px_nn : 0 ≤ lam₁₂_PX := by dsimp only [lam₁₂_PX]; positivity
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₁)
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr (NeZero.pos q₂)
  have hB_px_pos : 0 < B₁₂_PX := by dsimp only [B₁₂_PX]; positivity
  let P : ℂ → ℂ := fun z => DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction ψ z
  let F₁₂ : ℂ → ℂ := fun z => riemannZeta z * P z
  let g₁₂ : ℂ → ℂ := fun z => dslope P 1 z + riemannZeta₀ z * P z
  let h_inv : ℂ → ℂ := fun z => (riemannZeta (2 * z))⁻¹
  let F_px : ℂ → ℂ := fun z => h_inv z * F₁₂ z
  let g_px : ℂ → ℂ := fun z => h_inv z * g₁₂ z + (lam₁₂ : ℂ) * dslope h_inv 1 z
  have hP_diff : Differentiable ℂ P :=
    ((DirichletCharacter.differentiable_LFunction hχ₁).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hψ)
  have hg₁₂_diff : Differentiable ℂ g₁₂ := by
    have hd_dslope : Differentiable ℂ (dslope P 1) := by
      rw [← differentiableOn_univ, differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : ℂ)),
        differentiableOn_univ]
      exact hP_diff
    exact hd_dslope.add (differentiable_riemannZeta₀.mul hP_diff)
  let U : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h1U : (1 : ℂ) ∈ U := by simp [U]; norm_num
  have hcb_U : Metric.closedBall (2 : ℂ) (11 / 8) ⊆ U := fun w hw => by
    have hcb : ‖w - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hwre : |w.re - 2| ≤ 11 / 8 := by
      have h := Complex.abs_re_le_norm (w - 2)
      rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num] at h
      exact h.trans hcb
    change (1 / 2 : ℝ) < w.re
    linarith [(abs_le.mp hwre).1]
  have hh_inv_diff : DifferentiableOn ℂ h_inv U := fun w hw => by
    have hw2re : 1 < (2 * w).re := by
      have : (1 / 2 : ℝ) < w.re := hw
      simp; linarith
    have hw2_ne1 : 2 * w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw2re; exact lt_irrefl 1 hw2re
    have hzeta_ne : riemannZeta (2 * w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw2re
    exact (((differentiableAt_riemannZeta hw2_ne1).comp w
      ((differentiableAt_id).const_mul 2)).inv hzeta_ne).differentiableWithinAt
  have hdslope_h_diff : DifferentiableOn ℂ (dslope h_inv 1) U :=
    (differentiableOn_dslope (hU_open.mem_nhds h1U)).mpr hh_inv_diff
  have hg_px_diffU : DifferentiableOn ℂ g_px U :=
    (hh_inv_diff.mul hg₁₂_diff.differentiableOn).add (hdslope_h_diff.const_mul (lam₁₂ : ℂ))
  have hg_px_diff : DiffContOnCl ℂ g_px (Metric.ball 2 (11 / 8)) :=
    ⟨hg_px_diffU.mono (Metric.ball_subset_closedBall.trans hcb_U),
      (hg_px_diffU.mono (Metric.closure_ball_subset_closedBall.trans hcb_U)).continuousOn⟩
  have hFg_px : ∀ z ∈ Metric.ball (2 : ℂ) (11 / 8), z ≠ 1 →
      g_px z = F_px z - (lam₁₂_PX : ℂ) / (z - 1) := fun z _ hz1 => by
    have hlam_px_C : (lam₁₂_PX : ℂ) = h_inv 1 * (lam₁₂ : ℂ) := by
      dsimp only [lam₁₂_PX, h_inv]
      rw [mul_one, riemannZeta_two]
      push_cast; ring
    have hg₁₂_eq : g₁₂ z = F₁₂ z - (lam₁₂ : ℂ) / (z - 1) := by
      dsimp only [g₁₂, F₁₂]
      rw [dslope_of_ne _ hz1, slope_def_field, riemannZeta_eq_inv_sub_add hz1,
        show P 1 = (lam₁₂ : ℂ) from hlam_C.symm]
      field_simp [sub_ne_zero.mpr hz1]; ring
    dsimp only [g_px, F_px]
    rw [dslope_of_ne _ hz1, slope_def_field, hg₁₂_eq, hlam_px_C]
    field_simp [sub_ne_zero.mpr hz1]; ring
  have hFL_px : ∀ z : ℂ, 1 < z.re → F_px z = LSeries ↗a₁₂_PX z := fun z hz => by
    dsimp only [F_px, h_inv, F₁₂, P]; rw [(hL_px hz).2]; ring
  have hBd_px : ∀ z ∈ Metric.sphere (2 : ℂ) (11 / 8), ‖g_px z‖ ≤ B₁₂_PX := fun z hz => by
    have hzn : ‖z - 2‖ = 11 / 8 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (5 / 8 : ℝ) ≤ z.re := by
      have h := Complex.abs_re_le_norm (z - 2)
      rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num, hzn] at h
      linarith [(abs_le.mp h).1]
    have hznorm : ‖z‖ ≤ 27 / 8 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 27 / 8 := by rw [hzn, show ‖(2 : ℂ)‖ = 2 by norm_num]; norm_num
    have hzm1_ge : (3 / 8 : ℝ) ≤ ‖z - 1‖ := by
      have htri := norm_sub_norm_le (z - 2) (-1 : ℂ)
      rw [show (z - 2) - (-1 : ℂ) = z - 1 by ring, hzn, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hzm1_ge; linarith
    have hFg_sphere : g_px z = F_px z - (lam₁₂_PX : ℂ) / (z - 1) := by
      have hlam_px_C : (lam₁₂_PX : ℂ) = h_inv 1 * (lam₁₂ : ℂ) := by
        dsimp only [lam₁₂_PX, h_inv]; rw [mul_one, riemannZeta_two]; push_cast; ring
      have hg₁₂_eq : g₁₂ z = F₁₂ z - (lam₁₂ : ℂ) / (z - 1) := by
        dsimp only [g₁₂, F₁₂]
        rw [dslope_of_ne _ hz1, slope_def_field, riemannZeta_eq_inv_sub_add hz1,
          show P 1 = (lam₁₂ : ℂ) from hlam_C.symm]
        field_simp [sub_ne_zero.mpr hz1]; ring
      dsimp only [g_px, F_px]
      rw [dslope_of_ne _ hz1, slope_def_field, hg₁₂_eq, hlam_px_C]
      field_simp [sub_ne_zero.mpr hz1]; ring
    have h2z_re : (5 / 4 : ℝ) ≤ (2 * z).re := by simp; linarith
    have hinv_z2_bd : ‖h_inv z‖ ≤ 5 := by
      have hge := riemannZeta_norm_ge_of_one_lt_re (by linarith : 1 < (2 * z).re)
      have h15 : (1 / 5 : ℝ) ≤ ((2 * z).re - 1) / (2 * z).re := by
        rw [le_div_iff₀ (by linarith)]; linarith
      dsimp only [h_inv]
      rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr
        (riemannZeta_ne_zero_of_one_lt_re (by linarith)))]
      linarith [h15.trans hge]
    have hzeta_bd : ‖riemannZeta z‖ ≤ 136 / 15 := by
      have hzb := riemannZeta_norm_le_of_re_pos_ne_one (by linarith : 0 < z.re) hz1
      calc ‖riemannZeta z‖ ≤ 1 / ‖z - 1‖ + 1 + ‖z‖ / z.re := hzb
        _ ≤ 1 / (3 / 8) + 1 + (27 / 8) / (5 / 8) := by gcongr
        _ = 136 / 15 := by norm_num
    have hL1_bd : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ (72 / 5 : ℝ) * (q₁ : ℝ) ^ (3 / 8 : ℝ) :=
      LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8 hχ₁ hzn.le
    have hL2_bd : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ (72 / 5 : ℝ) * (q₂ : ℝ) ^ (3 / 8 : ℝ) :=
      LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8 hχ₂ hzn.le
    have hlcm_le : (Nat.lcm q₁ q₂ : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂))
        (Nat.lcm_dvd (Nat.dvd_mul_right q₁ q₂) (Nat.dvd_mul_left q₂ q₁))
    have hLψ_bd : ‖DirichletCharacter.LFunction ψ z‖ ≤
        (72 / 5 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 8 : ℝ) :=
      (LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8 hψ hzn.le).trans (by
        have : (Nat.lcm q₁ q₂ : ℝ) ^ (3 / 8 : ℝ) ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 8 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hlcm_le (by norm_num)
        gcongr)
    have hpow34 : (q₁ : ℝ) ^ (3 / 8 : ℝ) * (q₂ : ℝ) ^ (3 / 8 : ℝ) *
        ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 8 : ℝ) = ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [← Real.mul_rpow (Nat.cast_nonneg q₁) (Nat.cast_nonneg q₂),
        ← Real.rpow_add (by positivity : 0 < (q₁ : ℝ) * (q₂ : ℝ))]
      norm_num
    have hF_bd : ‖F_px z‖ ≤ (16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by
      dsimp only [F_px, F₁₂, P]
      rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖h_inv z‖ * (‖riemannZeta z‖ *
              (‖DirichletCharacter.LFunction χ₁ z‖ * ‖DirichletCharacter.LFunction χ₂ z‖ *
                ‖DirichletCharacter.LFunction ψ z‖))
          ≤ 5 * ((136 / 15 : ℝ) * (((72 / 5 : ℝ) * (q₁ : ℝ) ^ (3 / 8 : ℝ)) *
              ((72 / 5 : ℝ) * (q₂ : ℝ) ^ (3 / 8 : ℝ)) *
              ((72 / 5 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 8 : ℝ)))) := by gcongr
        _ = (16920576 / 125 : ℝ) * ((q₁ : ℝ) ^ (3 / 8 : ℝ) * (q₂ : ℝ) ^ (3 / 8 : ℝ) *
              ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 8 : ℝ)) := by ring
        _ = (16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by rw [hpow34]
    have h6pi_le : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    obtain ⟨hlog_tr, h17_10, _⟩ := log_three_mul_prod_triple_le hq₁3 hq₂3
    have hres_bd : ‖(lam₁₂_PX : ℂ) / (z - 1)‖ ≤
        (135596 - 16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam_px_nn]
      have hlam_px_bd : lam₁₂_PX ≤ Real.log (3 * (q₁ : ℝ)) * Real.log (3 * (q₂ : ℝ)) *
          Real.log (3 * ((q₁ : ℝ) * (q₂ : ℝ))) := by
        dsimp only [lam₁₂_PX]
        calc (6 / Real.pi ^ 2) * lam₁₂ ≤ 1 * lam₁₂ := by gcongr
          _ ≤ _ := by rw [one_mul]; exact hlam_le
      have hpow_12_34 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) ≤
          (10 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by
        have h1 : ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) * (17 / 10 : ℝ) ≤
            ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) := by gcongr
        rw [← Real.rpow_add (by positivity : 0 < (q₁ : ℝ) * (q₂ : ℝ)),
          show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num] at h1
        linarith
      have hC : (8 / 3 : ℝ) * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ)) * (10 / 17 : ℝ) ≤
          135596 - 16920576 / 125 := by norm_num
      have hnn34 : 0 ≤ ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
      calc lam₁₂_PX / ‖z - 1‖
          ≤ lam₁₂_PX / (3 / 8 : ℝ) := div_le_div_of_nonneg_left hlam_px_nn (by norm_num) hzm1_ge
        _ = (8 / 3 : ℝ) * lam₁₂_PX := by ring
        _ ≤ (8 / 3 : ℝ) * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) *
              ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 2 : ℝ)) := by gcongr; exact hlam_px_bd.trans hlog_tr
        _ ≤ (8 / 3 : ℝ) * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ) *
              ((10 / 17 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ))) := by gcongr
        _ = ((8 / 3 : ℝ) * ((63 / 13 : ℝ) ^ 2 * (79 / 17 : ℝ)) * (10 / 17 : ℝ)) *
              ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by ring
        _ ≤ (135596 - 16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by gcongr
    rw [hFg_sphere]
    calc ‖F_px z - (lam₁₂_PX : ℂ) / (z - 1)‖
        ≤ ‖F_px z‖ + ‖(lam₁₂_PX : ℂ) / (z - 1)‖ := norm_sub_le _ _
      _ ≤ (16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) +
            (135596 - 16920576 / 125 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := by gcongr
      _ = B₁₂_PX := by dsimp only [B₁₂_PX]; ring
  have hres := estermann_taylor_lower_bound_of_LSeries_nonneg (↗a₁₂_PX) ha_px_nn ha_px_1 habs_px
    F_px g_px hlam_px_nn (by norm_num : (1 : ℝ) < 11 / 8) hB_px_pos hg_px_diff hFg_px hFL_px
    hBd_px (by linarith) hs_lt hM
  simpa only [F_px, h_inv, F₁₂, P, mul_assoc] using hres

public theorem primeEx_cauchy_envelope_shrinkage {q₁ q₂ : ℕ} (h : 550 ≤ q₁ * q₂) :
    135596 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) < 28000 * (q₁ : ℝ) * (q₂ : ℝ) := by
  have hX : (550 : ℝ) ≤ (q₁ : ℝ) * (q₂ : ℝ) := by exact_mod_cast h
  have hX_pos : (0 : ℝ) < (q₁ : ℝ) * (q₂ : ℝ) := by linarith
  have hpow4 : (135596 / 28000 : ℝ) < ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) := by
    have h4 : (135596 / 28000 : ℝ) ^ 4 < (((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 := by
      have h1 : (135596 / 28000 : ℝ) ^ 4 < 550 := by norm_num
      have h2 : (((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = (q₁ : ℝ) * (q₂ : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le,
          show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
      linarith
    by_contra hle
    have hle4 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) (not_lt.mp hle) 4
    linarith
  have hmul : 135596 < 28000 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) := by linarith
  have h34_pos : 0 < ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  have hstep := mul_lt_mul_of_pos_right hmul h34_pos
  have hadd : ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) =
      (q₁ : ℝ) * (q₂ : ℝ) := by
    rw [← Real.rpow_add hX_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  linarith [show 28000 * ((q₁ : ℝ) * (q₂ : ℝ)) ^ (1 / 4 : ℝ) *
    ((q₁ : ℝ) * (q₂ : ℝ)) ^ (3 / 4 : ℝ) = 28000 * (q₁ : ℝ) * (q₂ : ℝ) by rw [mul_assoc, hadd]; ring]

end

#print axioms estermann_biquadratic_lower_bound
#print axioms estermann_primeEx_biquadratic_lower_bound
#print axioms primeEx_cauchy_envelope_shrinkage

end ExactFlickerTheorem.RiemannHypothesis.Research.PrimeExBiquadraticDehydrationEngine