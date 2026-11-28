module

public import RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere
public import Mathlib.Analysis.Complex.Liouville

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletZeroFreeStripAndSiegel
open ExactFlickerTheorem.RiemannHypothesis.Research.UniversalPageTheoremAndDeuringHeilbronnHemisphere

@[expose] public section

/-!
# Estermann Split-Abel Engine & Strip Cauchy Derivative Bound (`GRH57a` Module 2A-1)

Provides the elementary character/zeta lemmas and Split-Abel at `X = q` bounds:
1. `three_le_of_char_ne_one`, `LFunction_im_eq_zero_of_real`,
   `riemannZeta_neg_on_Ioo_zero_one`, `LFunction_apply_one_re_pos`.
2. Split-Abel at `X = q`: `LFunction_norm_le_of_re_pos_split`, `LFunction_norm_le_log_at_one`,
   `LFunction_norm_le_rpow_of_re_pos`, `LFunction_norm_le_four_sqrt_of_half_le_re`,
   `LFunction_norm_le_64_div_15_rpow_of_five_eighths_le_re`,
   `LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8`.
3. Cauchy strip derivative bound: `LFunction_deriv_norm_le_log_sq_on_strip`.
-/

-- ============================================================================
-- SECTION 1: ELEMENTARY & CHARACTER PRELIMINARIES
-- ============================================================================

theorem three_le_of_char_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : 3 ≤ q ∧ 2 < Real.log (3 * (q : ℝ)) := by
  have hq3 : 3 ≤ q := Nat.lt_of_le_of_ne (two_le_of_char_ne_one hχ)
    (Ne.symm (by rintro rfl; exact hχ (dirichlet_char_mod_two_eq_one χ)))
  have hexp2 : Real.exp 2 < 9 := by
    have hsq : (Real.exp 1) ^ 2 < 3 ^ 2 :=
      pow_lt_pow_left₀ (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Real.exp_pos 1).le (by norm_num)
    rw [← Real.exp_natCast_mul, Nat.cast_two, mul_one] at hsq
    linarith
  have hlog9 : 2 < Real.log 9 := by
    have h := Real.log_lt_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at h
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  exact ⟨hq3, lt_of_lt_of_le hlog9 (Real.log_le_log (by norm_num) (by linarith))⟩

theorem LFunction_im_eq_zero_of_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) (σ : ℝ) :
    (DirichletCharacter.LFunction χ (σ : ℂ)).im = 0 := by
  have hconj := LFunction_conj_of_sq_eq_one hχ hχ2 (σ : ℂ)
  rw [Complex.conj_ofReal] at hconj
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

theorem riemannZeta_neg_on_Ioo_zero_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta (σ : ℂ)).im = 0 ∧ (riemannZeta (σ : ℂ)).re < 0 := by
  have hσ1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta_eq_abel_integral_of_re_pos (by simpa using h0) hσ1]
  have hcongr : ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_mul]
  set J : ℝ := ∫ t in Set.Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1))
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hval : ((σ : ℂ) - 1)⁻¹ + 1 - (σ : ℂ) *
      ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      (((σ - 1)⁻¹ + 1 - σ * J : ℝ) : ℂ) := by
    rw [hcongr.trans integral_ofReal]; push_cast; rfl
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  have hle : (σ - 1)⁻¹ + 1 - σ * J ≤ (σ - 1)⁻¹ + 1 := by nlinarith
  have heq : (σ - 1)⁻¹ + 1 = σ / (σ - 1) := by
    field_simp [show σ - 1 ≠ 0 by linarith]; ring
  exact ⟨rfl, lt_of_le_of_lt hle (heq ▸ div_neg_of_pos_of_neg h0 (by linarith))⟩

open scoped ComplexOrder in
theorem LFunction_apply_one_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) : 0 < (DirichletCharacter.LFunction χ 1).re := by
  have h_gt1 : ∀ x : ℝ, 1 < x → 0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := fun x hx => by
    have hx_re : 1 < (x : ℂ).re := by simpa using hx
    have hprod_eq : riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ) =
        LSeries (χ.zetaMul ·) (x : ℂ) := by
      rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
      · simp only [DirichletCharacter.LFunction_eq_LSeries χ hx_re]
        congr 1
        · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hx_re,
            ← ArithmeticFunction.natCoe_apply]
        · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply _
      · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hx_re
      · exact (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
          DirichletCharacter.LSeriesSummable_of_one_lt_re χ hx_re
    have habs : LSeries.abscissaOfAbsConv (χ.zetaMul ·) ≤ 1 :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ h => χ.LSeriesSummable_zetaMul h
    have hpos_C : (0 : ℂ) < LSeries (χ.zetaMul ·) (x : ℂ) :=
      ArithmeticFunction.LSeries_positive (DirichletCharacter.zetaMul_nonneg hχ2)
        (by rw [χ.isMultiplicative_zetaMul.map_one]; exact zero_lt_one)
        (lt_of_le_of_lt habs (by exact_mod_cast hx))
    have hprod_pos : 0 < (riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ)).re := by
      rw [hprod_eq]; exact (Complex.pos_iff.mp hpos_C).1
    rw [Complex.mul_re, riemannZeta_im_eq_zero_of_one_lt hx,
      LFunction_im_eq_zero_of_real hχ hχ2 x, mul_zero, sub_zero] at hprod_pos
    exact (mul_pos_iff_of_pos_left (riemannZeta_re_pos_of_one_lt hx)).mp hprod_pos
  have hc : ContinuousAt (fun x : ℝ => (DirichletCharacter.LFunction χ (x : ℂ)).re) (1 : ℝ) :=
    Complex.continuous_re.continuousAt.comp
      (((DirichletCharacter.differentiable_LFunction hχ ((1 : ℝ) : ℂ)).continuousAt).comp
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))))
  have hnonneg : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
    have h1 : (DirichletCharacter.LFunction χ ((1 : ℝ) : ℂ)).re =
        (DirichletCharacter.LFunction χ 1).re := by simp
    rw [← h1]
    exact ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ))))
      (eventually_nhdsWithin_of_forall fun x hx => (h_gt1 x (Set.mem_Ioi.mp hx)).le)
  have him1 : (DirichletCharacter.LFunction χ 1).im = 0 := by
    simpa using LFunction_im_eq_zero_of_real hχ hχ2 1
  have hre_ne : (DirichletCharacter.LFunction χ 1).re ≠ 0 := fun h0 =>
    DirichletCharacter.LFunction_apply_one_ne_zero hχ (Complex.ext (by simpa using h0) (by simpa using him1))
  exact lt_of_le_of_ne hnonneg hre_ne.symm

-- ============================================================================
-- SECTION 2: SPLIT-ABEL AT `X = q` & CAUCHY STRIP DERIVATIVE BOUND
-- ============================================================================

private lemma integrableOn_rpow_Ioc_one {q : ℕ} (hq : 1 ≤ q) (p : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ p) (Set.Ioc (1 : ℝ) (q : ℝ)) := by
  have _ : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact (ContinuousOn.integrableOn_Icc (fun t ht =>
    ((continuousAt_id (x := t)).rpow_const (Or.inl (show t ≠ 0 by linarith [ht.1]))).continuousWithinAt)).mono_set
    Ioc_subset_Icc_self

private lemma LFunction_abel_split_integral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      ‖z‖ * ((∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re)) +
        (q : ℝ) ^ (1 - z.re) / z.re) := by
  have hq3 : 3 ≤ q := (three_le_of_char_ne_one hχ).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by linarith : 1 ≤ q)
  let A : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)
  let f : ℝ → ℂ := fun t => A t * (t : ℂ) ^ (-(z + 1))
  have hf_int : IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    have hA_m : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ((measurable_from_top : Measurable fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)).comp
        Nat.measurable_floor).aestronglyMeasurable
    have hcp_m : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1)))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt)
        measurableSet_Ioi
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) zero_lt_one).const_mul (q : ℝ)).mono'
      (hA_m.mul hcp_m) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.neg_re,
      Complex.add_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (dirichlet_partial_sum_norm_le hχ ⌊t⌋₊)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have hf_Ioc : IntegrableOn f (Set.Ioc (1 : ℝ) (q : ℝ)) := hf_int.mono_set Ioc_subset_Ioi_self
  have hf_Ioi : IntegrableOn f (Set.Ioi (q : ℝ)) := hf_int.mono_set (Ioi_subset_Ioi h1q)
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), f t =
      (∫ t in Set.Ioc (1 : ℝ) (q : ℝ), f t) + ∫ t in Set.Ioi (q : ℝ), f t := by
    rw [← Ioc_union_Ioi_eq_Ioi h1q, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hf_Ioc hf_Ioi]
  have h_piece1 : ‖∫ t in Set.Ioc (1 : ℝ) (q : ℝ), f t‖ ≤
      ∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re) := by
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hf_Ioc.norm
      (integrableOn_rpow_Ioc_one (by linarith) _) measurableSet_Ioc fun t ht => ?_)
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hA_t : ‖A t‖ ≤ t := by
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)‖
          ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖χ (k : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => χ.norm_le_one _
        _ = (⌊t⌋₊ : ℝ) := by simp [Nat.card_Icc]
        _ ≤ t := Nat.floor_le ht_pos.le
    calc ‖A t * (t : ℂ) ^ (-(z + 1))‖
        = ‖A t‖ * t ^ (-(z.re + 1)) := by
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re,
              Complex.add_re, Complex.one_re]
      _ ≤ t * t ^ (-(z.re + 1)) := mul_le_mul_of_nonneg_right hA_t (Real.rpow_nonneg ht_pos.le _)
      _ = t ^ (-z.re) := by
            conv_lhs => arg 1; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht_pos]; congr 1; ring
  have h_piece2 : ‖∫ t in Set.Ioi (q : ℝ), f t‖ ≤ (q : ℝ) ^ (1 - z.re) / z.re := by
    have hr_int : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(z.re + 1))) (Set.Ioi (q : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) hq_pos).const_mul (q : ℝ)
    calc ‖∫ t in Set.Ioi (q : ℝ), f t‖
        ≤ ∫ t in Set.Ioi (q : ℝ), ‖f t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (q : ℝ), (q : ℝ) * t ^ (-(z.re + 1)) :=
            setIntegral_mono_on hf_Ioi.norm hr_int measurableSet_Ioi fun t ht => by
              rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq_pos.trans ht), Complex.neg_re,
                Complex.add_re, Complex.one_re]
              exact mul_le_mul_of_nonneg_right (dirichlet_partial_sum_norm_le hχ ⌊t⌋₊)
                (Real.rpow_nonneg (hq_pos.trans ht).le _)
      _ = (q : ℝ) * ∫ t in Set.Ioi (q : ℝ), t ^ (-(z.re + 1)) := integral_const_mul (q : ℝ) _
      _ = (q : ℝ) * (-(q : ℝ) ^ (-z.re) / -z.re) := by
            rw [integral_Ioi_rpow_of_lt (by linarith) hq_pos, show -(z.re + 1) + 1 = -z.re by ring]
      _ = (q : ℝ) ^ (1 - z.re) / z.re := by
            have hadd : (q : ℝ) * (q : ℝ) ^ (-z.re) = (q : ℝ) ^ (1 - z.re) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (q : ℝ)]
              rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
            calc (q : ℝ) * (-(q : ℝ) ^ (-z.re) / -z.re)
                = ((q : ℝ) * (q : ℝ) ^ (-z.re)) / z.re := by field_simp [hz.ne']
              _ = (q : ℝ) ^ (1 - z.re) / z.re := by rw [hadd]
  rw [LFunction_eq_abel_integral_of_re_pos hχ hz, norm_mul]
  change ‖z‖ * ‖∫ t in Set.Ioi (1 : ℝ), f t‖ ≤ _
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h_piece1 h_piece2))
    (norm_nonneg z)

theorem LFunction_norm_le_of_re_pos_split {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {z : ℂ} (hz : 0 < z.re) {α : ℝ} (hα : 0 ≤ α)
    (hstrip : 1 - α / Real.log (3 * (q : ℝ)) ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      ‖z‖ * Real.exp α * (Real.log (q : ℝ) + 1 / z.re) := by
  obtain ⟨hq3, hL2⟩ := three_le_of_char_ne_one hχ
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by linarith : 1 ≤ q)
  have hL_pos : 0 < Real.log (3 * (q : ℝ)) := by linarith
  set σm : ℝ := min z.re 1
  have hσm_lo : 1 - α / Real.log (3 * (q : ℝ)) ≤ σm :=
    le_min hstrip (by linarith [div_nonneg hα hL_pos.le])
  have hq_pow_le : (q : ℝ) ^ (1 - σm) ≤ Real.exp α := by
    rw [Real.rpow_def_of_pos hq_pos, Real.exp_le_exp]
    calc Real.log (q : ℝ) * (1 - σm)
        ≤ Real.log (3 * (q : ℝ)) * (α / Real.log (3 * (q : ℝ))) :=
          mul_le_mul (Real.log_le_log hq_pos (by linarith)) (by linarith)
            (by linarith [min_le_right z.re 1]) hL_pos.le
      _ = α := by field_simp [hL_pos.ne']
  have hq_tail : (q : ℝ) ^ (1 - z.re) ≤ Real.exp α :=
    (Real.rpow_le_rpow_of_exponent_le h1q (by linarith [min_le_left z.re 1])).trans hq_pow_le
  have hint_inv : IntegrableOn (fun t : ℝ => Real.exp α * t⁻¹) (Set.Ioc (1 : ℝ) (q : ℝ)) :=
    (ContinuousOn.integrableOn_Icc (f := fun t : ℝ => Real.exp α * t⁻¹) (fun t ht =>
      (continuousAt_const.mul ((continuousAt_id (x := t)).inv₀
        (show t ≠ 0 by linarith [ht.1]))).continuousWithinAt)).mono_set
      Ioc_subset_Icc_self
  have h_Ioc_le : ∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re) ≤ Real.exp α * Real.log (q : ℝ) := by
    refine (setIntegral_mono_on (integrableOn_rpow_Ioc_one (by linarith) _) hint_inv
      measurableSet_Ioc fun t ht => ?_).trans_eq ?_
    · have ht_pos : 0 < t := by linarith [ht.1]
      calc t ^ (-z.re) ≤ t ^ (-σm) :=
            Real.rpow_le_rpow_of_exponent_le ht.1.le (neg_le_neg (min_le_left _ _))
        _ = t ^ (1 - σm) * t⁻¹ := by rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 1; ring
        _ ≤ (q : ℝ) ^ (1 - σm) * t⁻¹ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow ht_pos.le ht.2 (by linarith [min_le_right z.re 1])) (inv_nonneg.mpr ht_pos.le)
        _ ≤ Real.exp α * t⁻¹ := mul_le_mul_of_nonneg_right hq_pow_le (inv_nonneg.mpr ht_pos.le)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le h1q]
      simp_rw [← one_div]
      rw [integral_one_div_of_pos zero_lt_one hq_pos, div_one]
  have h_sum : (∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re)) + (q : ℝ) ^ (1 - z.re) / z.re ≤
      Real.exp α * (Real.log (q : ℝ) + 1 / z.re) := by
    have h2 : (q : ℝ) ^ (1 - z.re) / z.re ≤ Real.exp α * (1 / z.re) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hq_tail hz.le
    linarith
  exact (LFunction_abel_split_integral hχ hz).trans
    ((mul_le_mul_of_nonneg_left h_sum (norm_nonneg z)).trans_eq (by ring))

theorem LFunction_norm_le_log_at_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ Real.log (3 * (q : ℝ)) ∧
    (DirichletCharacter.LFunction χ 1).re ≤ Real.log (3 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsplit := LFunction_norm_le_of_re_pos_split hχ (z := 1) (by simp) (α := 0) le_rfl (by simp)
  rw [norm_one, one_mul, Real.exp_zero, one_mul, Complex.one_re, div_one] at hsplit
  have hlog_eq : Real.log (3 * (q : ℝ)) = Real.log 3 + Real.log (q : ℝ) :=
    Real.log_mul (by norm_num) hq_pos.ne'
  have hnorm_le : ‖DirichletCharacter.LFunction χ 1‖ ≤ Real.log (3 * (q : ℝ)) := by
    linarith [one_lt_log_three, hlog_eq]
  exact ⟨hnorm_le, (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hnorm_le)⟩

private lemma LFunction_norm_le_split_rpow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {z : ℂ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1) (hz : σ₀ ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      ‖z‖ * (1 / (1 - σ₀) + 1 / σ₀) * (q : ℝ) ^ (1 - σ₀) := by
  have hq3 : 3 ≤ q := (three_le_of_char_ne_one hχ).1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by linarith : 1 ≤ q)
  have h_Ioc_le : ∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re) ≤
      (q : ℝ) ^ (1 - σ₀) / (1 - σ₀) := by
    refine (setIntegral_mono_on (integrableOn_rpow_Ioc_one (by linarith) _)
      (integrableOn_rpow_Ioc_one (by linarith) _) measurableSet_Ioc fun t ht =>
        Real.rpow_le_rpow_of_exponent_le ht.1.le (neg_le_neg hz)).trans ?_
    rw [← intervalIntegral.integral_of_le h1q, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    rw [show -σ₀ + 1 = 1 - σ₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h_Ioi_le : (q : ℝ) ^ (1 - z.re) / z.re ≤ (q : ℝ) ^ (1 - σ₀) / σ₀ :=
    div_le_div₀ (Real.rpow_nonneg hq_pos.le _)
      (Real.rpow_le_rpow_of_exponent_le h1q (by linarith)) hσ₀ hz
  have hsum : (∫ t in Set.Ioc (1 : ℝ) (q : ℝ), t ^ (-z.re)) + (q : ℝ) ^ (1 - z.re) / z.re ≤
      (1 / (1 - σ₀) + 1 / σ₀) * (q : ℝ) ^ (1 - σ₀) := by
    have : (q : ℝ) ^ (1 - σ₀) / (1 - σ₀) + (q : ℝ) ^ (1 - σ₀) / σ₀ =
        (1 / (1 - σ₀) + 1 / σ₀) * (q : ℝ) ^ (1 - σ₀) := by ring
    linarith
  exact (LFunction_abel_split_integral hχ (lt_of_lt_of_le hσ₀ hz)).trans
    ((mul_le_mul_of_nonneg_left hsum (norm_nonneg z)).trans_eq (by ring))

theorem LFunction_norm_le_rpow_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      ‖z‖ * (1 / (1 - z.re) + 1 / z.re) * (q : ℝ) ^ (1 - z.re) :=
  LFunction_norm_le_split_rpow hχ hz0 hz1 le_rfl

theorem LFunction_norm_le_four_sqrt_of_half_le_re {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {z : ℂ} (hz : (1 / 2 : ℝ) ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 4 * ‖z‖ * Real.sqrt (q : ℝ) := by
  have h := LFunction_norm_le_split_rpow hχ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hz
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  linarith [show ‖z‖ * (1 / (1 / 2 : ℝ) + 1 / (1 / 2 : ℝ)) * Real.sqrt (q : ℝ) =
    4 * ‖z‖ * Real.sqrt (q : ℝ) by ring]

theorem LFunction_norm_le_64_div_15_rpow_of_five_eighths_le_re {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {z : ℂ} (hz : (5 / 8 : ℝ) ≤ z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤
      ‖z‖ * (64 / 15 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by
  have h := LFunction_norm_le_split_rpow hχ (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num) hz
  rwa [show (1 : ℝ) - 5 / 8 = 3 / 8 by norm_num,
    show 1 / (3 / 8 : ℝ) + 1 / (5 / 8 : ℝ) = 64 / 15 by norm_num] at h

theorem LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {z : ℂ} (hz : ‖z - 2‖ ≤ (11 / 8 : ℝ)) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ (72 / 5 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by
  have hzre : (5 / 8 : ℝ) ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - 2)
    rw [Complex.sub_re, show (2 : ℂ).re = 2 by norm_num] at h
    linarith [abs_le.mp (h.trans hz)]
  have hznorm : ‖z‖ ≤ (27 / 8 : ℝ) := by
    calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
      _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 27 / 8 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have h := LFunction_norm_le_64_div_15_rpow_of_five_eighths_le_re hχ hzre
  have hq_nn : 0 ≤ (q : ℝ) ^ (3 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
  calc ‖DirichletCharacter.LFunction χ z‖
      ≤ ‖z‖ * (64 / 15 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := h
    _ ≤ (27 / 8 : ℝ) * (64 / 15 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by gcongr
    _ = (72 / 5 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) := by ring

theorem exp_three_halves_lt_nine_halves : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
  have hexp1 : Real.exp 1 < (271829 / 100000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (3 / 2 : ℝ)) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
    rw [show (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; norm_num]
    exact lt_trans (pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)) (by norm_num)
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

theorem LFunction_deriv_norm_le_log_sq_on_strip {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {σ : ℝ}
    (hlo : 1 - 1 / Real.log (3 * (q : ℝ)) ≤ σ) (hhi : σ ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖ ≤
      29 * (Real.log (3 * (q : ℝ))) ^ 2 := by
  obtain ⟨_, hL2⟩ := three_le_of_char_ne_one hχ
  set L : ℝ := Real.log (3 * (q : ℝ))
  have hL_pos : 0 < L := by linarith
  set r : ℝ := 1 / (2 * L)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / 4 := by dsimp only [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hSphere : ∀ z ∈ Metric.sphere (σ : ℂ) r,
      ‖DirichletCharacter.LFunction χ z‖ ≤ (225 / 16 : ℝ) * L := fun z hz => by
    have hzn : ‖z - (σ : ℂ)‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre_diff : |z.re - σ| ≤ r := by
      rw [← hzn]; simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (σ : ℂ))
    have hzre_lo : 1 - (3 / 2 : ℝ) / L ≤ z.re := by
      have h1 := (abs_le.mp hzre_diff).1
      dsimp only [r] at h1
      linarith [show 1 / (2 * L) + 1 / L = (3 / 2 : ℝ) / L by field_simp [hL_pos.ne']; ring]
    have hzre_gt : (1 / 4 : ℝ) < z.re := by
      have : (3 / 2 : ℝ) / L < 3 / 4 := by rw [div_lt_div_iff₀ hL_pos (by norm_num)]; linarith
      linarith
    have hznorm : ‖z‖ ≤ 5 / 4 := by
      have h1L : 1 / L < 1 / 2 := by rw [div_lt_div_iff₀ hL_pos (by norm_num)]; linarith
      have hσ_norm : ‖(σ : ℂ)‖ = σ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc ‖z‖ = ‖(z - (σ : ℂ)) + (σ : ℂ)‖ := by ring_nf
        _ ≤ ‖z - (σ : ℂ)‖ + ‖(σ : ℂ)‖ := norm_add_le _ _
        _ ≤ 5 / 4 := by rw [hzn, hσ_norm]; linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hlog_q : Real.log (q : ℝ) < L - 1 := by
      rw [show L = Real.log 3 + Real.log (q : ℝ) from Real.log_mul (by norm_num) hq_pos.ne']
      linarith [one_lt_log_three]
    have hinv_re : 1 / z.re < 4 := by rw [div_lt_iff₀ (by linarith)]; linarith
    calc ‖DirichletCharacter.LFunction χ z‖
        ≤ ‖z‖ * Real.exp (3 / 2 : ℝ) * (Real.log (q : ℝ) + 1 / z.re) :=
          LFunction_norm_le_of_re_pos_split hχ (by linarith) (α := 3 / 2) (by linarith) hzre_lo
      _ ≤ (5 / 4 : ℝ) * (9 / 2 : ℝ) * ((5 / 2 : ℝ) * L) := by
          gcongr
          · exact exp_three_halves_lt_nine_halves.le
          · linarith
      _ = (225 / 16 : ℝ) * L := by ring
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
    (DirichletCharacter.differentiable_LFunction hχ).diffContOnCl hSphere
  calc ‖deriv (DirichletCharacter.LFunction χ) (σ : ℂ)‖
      ≤ (225 / 16 : ℝ) * L / r := hcauchy
    _ = (225 / 8 : ℝ) * L ^ 2 := by dsimp only [r]; field_simp [hL_pos.ne']; ring
    _ ≤ 29 * L ^ 2 := by nlinarith [sq_nonneg L]

end

#print axioms three_le_of_char_ne_one
#print axioms LFunction_im_eq_zero_of_real
#print axioms riemannZeta_neg_on_Ioo_zero_one
#print axioms LFunction_apply_one_re_pos
#print axioms LFunction_norm_le_of_re_pos_split
#print axioms LFunction_norm_le_log_at_one
#print axioms LFunction_norm_le_rpow_of_re_pos
#print axioms LFunction_norm_le_four_sqrt_of_half_le_re
#print axioms LFunction_norm_le_64_div_15_rpow_of_five_eighths_le_re
#print axioms LFunction_norm_le_72_div_5_rpow_of_ball_two_11_8
#print axioms exp_three_halves_lt_nine_halves
#print axioms LFunction_deriv_norm_le_log_sq_on_strip

end ExactFlickerTheorem.RiemannHypothesis.Research.EstermannSplitAbelEngine
