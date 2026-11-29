module

public import RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge
public import RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
public import RiemannHypothesis.Research.BorelDensityAndCauchyDerivativeEngine
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilStripBoundsAndZeroCountBridge

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge GuinandWeilFiniteRectContourBridge
  GuinandWeilContourMellinExplicitBridge AbelSummationGrowthEngine ZetaZeroFreeStrip
  DirichletZeroFreeStripAndSiegel BorelLocalZeroDensityEngine BorelDensityAndCauchyDerivativeEngine

@[expose] public section

-- SECTION 1: GAUSSIAN STRIP DECAY & EXPONENTIAL/LOG-GAUSSIAN INTEGRABILITY

theorem gaussianToeplitzWeilKernel_strip_norm_le {ι : Type*} (S : Finset ι)
    {α B : ℝ} (hα : 0 < α) (hB : 0 ≤ B) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) :
    ∃ C_strip > 0, ∀ z : ℂ, |z.re| ≤ B →
      ‖gaussianToeplitzWeilKernel S α t₀ x c z‖ ≤ C_strip * Real.exp (-((z.im - t₀) ^ 2) / (2 * α)) := by
  set M_toep : ℝ := ∑ j ∈ S, ∑ k ∈ S, ‖c j‖ * ‖c k‖ * Real.exp (B * |x j - x k|)
  have hM_nn : 0 ≤ M_toep := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set C_strip : ℝ := (Real.pi / α) * Real.exp (B ^ 2 / (2 * α)) * M_toep + 1
  refine ⟨C_strip, by positivity, fun z hz => ?_⟩
  have hzre_sq : z.re ^ 2 ≤ B ^ 2 := by rw [← sq_abs z.re]; nlinarith [abs_nonneg z.re]
  have hre_quad : ((z - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ))).re = (z.re ^ 2 - (z.im - t₀) ^ 2) / (2 * α) := by
    have hd : (z - Complex.I * (t₀ : ℂ)) ^ 2 = ((z.re ^ 2 - (z.im - t₀) ^ 2 : ℝ) : ℂ) + ((2 * z.re * (z.im - t₀) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq] <;> ring
    rw [hd, show (2 : ℂ) * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  have hexp_le : ‖Complex.exp ((z - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ)))‖ ≤ Real.exp (B ^ 2 / (2 * α)) * Real.exp (-((z.im - t₀) ^ 2) / (2 * α)) := by
    rw [Complex.norm_exp, hre_quad, ← Real.exp_add]
    exact Real.exp_le_exp.mpr ((show B ^ 2 / (2 * α) + -((z.im - t₀) ^ 2) / (2 * α) = (B ^ 2 - (z.im - t₀) ^ 2) / (2 * α) by ring) ▸ div_le_div_of_nonneg_right (by linarith) (by linarith))
  have htoep_le : ‖expToeplitzQuadForm S z x c‖ ≤ M_toep := by
    unfold expToeplitzQuadForm M_toep
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp, show (z * ((x j - x k : ℝ) : ℂ)).re = z.re * (x j - x k) by simp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)))) (by positivity)
  unfold gaussianToeplitzWeilKernel; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hα)]
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (div_pos Real.pi_pos hα).le) htoep_le (norm_nonneg _) (by positivity)
  dsimp only [C_strip]; nlinarith [Real.exp_pos (-((z.im - t₀) ^ 2) / (2 * α))]

theorem integrable_exp_mul_abs_sub_sq {α : ℝ} (hα : 0 < α) (c t₀ : ℝ) (_hc : 0 ≤ c) :
    Integrable (fun t : ℝ => Real.exp (c * |t| - (t - t₀) ^ 2 / (2 * α))) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * α))).const_mul (Real.exp (2 * α * c ^ 2 + t₀ ^ 2 / (2 * α)))).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq1 : 0 ≤ (t - 2 * t₀) ^ 2 := sq_nonneg _; have hsq2 : 0 ≤ (|t| - 4 * α * c) ^ 2 := sq_nonneg _
  have hmulA : (8 * α) * (c * |t|) ≤ t ^ 2 + 16 * α ^ 2 * c ^ 2 := by nlinarith [hsq2, sq_abs t]
  have hA : c * |t| ≤ t ^ 2 / (8 * α) + 2 * α * c ^ 2 := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 8 * α)]; field_simp [hα.ne']; nlinarith [hmulA]
  have hmulB : (2 * α) * (-(t - t₀) ^ 2 / (2 * α)) ≤ (2 * α) * (-(t ^ 2) / (4 * α) + t₀ ^ 2 / (2 * α)) := by
    field_simp [hα.ne']; nlinarith [hsq1]
  have hB : -(t - t₀) ^ 2 / (2 * α) ≤ -(t ^ 2) / (4 * α) + t₀ ^ 2 / (2 * α) := (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * α)).mp hmulB
  calc c * |t| - (t - t₀) ^ 2 / (2 * α) = c * |t| + -(t - t₀) ^ 2 / (2 * α) := by ring
    _ ≤ (t ^ 2 / (8 * α) + 2 * α * c ^ 2) + (-(t ^ 2) / (4 * α) + t₀ ^ 2 / (2 * α)) := add_le_add hA hB
    _ = 2 * α * c ^ 2 + t₀ ^ 2 / (2 * α) + -(1 / (8 * α)) * t ^ 2 := by field_simp [hα.ne']; ring

theorem log_abs_add_four_pow_le_exp (k : ℕ) (t : ℝ) :
    (Real.log (|t| + 4)) ^ k ≤ ((max (k : ℝ) 1) ^ k * Real.exp 4) * Real.exp |t| := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Nat.cast_zero, max_eq_right zero_le_one]; simp only [pow_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (Real.one_le_exp (abs_nonneg t))
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    rw [max_eq_left hk1]; set x : ℝ := |t| + 4; have hx_pos : 0 < x := by dsimp only [x]; linarith [abs_nonneg t]
    have hexp_ge : x / (k : ℝ) ≤ Real.exp (x / (k : ℝ)) := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp (x / (k : ℝ)))
    have hpow_le : (x / (k : ℝ)) ^ k ≤ Real.exp x :=
      (pow_le_pow_left₀ (div_nonneg hx_pos.le (Nat.cast_nonneg k)) hexp_ge k).trans_eq (by rw [← Real.exp_natCast_mul, mul_div_cancel₀ x (by positivity : (k : ℝ) ≠ 0)])
    calc (Real.log x) ^ k ≤ x ^ k := pow_le_pow_left₀ (Real.log_nonneg (by dsimp only [x]; linarith [abs_nonneg t])) ((Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)) k
      _ = (k : ℝ) ^ k * (x / (k : ℝ)) ^ k := by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k (by linarith))]
      _ ≤ (k : ℝ) ^ k * Real.exp x := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((k : ℝ) ^ k * Real.exp 4) * Real.exp |t| := by dsimp only [x]; rw [Real.exp_add]; ring

theorem integrable_log_pow_mul_gauss {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ => (Real.log (|t| + 4)) ^ k * Real.exp (-((t - t₀) ^ 2) / (2 * α))) := by
  have hcont : Continuous (fun t : ℝ => (Real.log (|t| + 4)) ^ k * Real.exp (-((t - t₀) ^ 2) / (2 * α))) :=
    ((Continuous.log (continuous_abs.add continuous_const) fun t => by change |t| + 4 ≠ 0; linarith [abs_nonneg t]).pow k).mul (by fun_prop)
  refine ((integrable_exp_mul_abs_sub_sq hα 1 t₀ zero_le_one).const_mul ((max (k : ℝ) 1) ^ k * Real.exp 4)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) k) (Real.exp_pos _).le), one_mul]
  exact (mul_le_mul_of_nonneg_right (log_abs_add_four_pow_le_exp k t) (Real.exp_pos _).le).trans_eq (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

-- SECTION 2: NO-STIRLING `digamma` & `gammaFactor` STRIP BOUND + INTEGRABILITY

private lemma norm_Gamma_le_of_re_mem_Icc {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) {s : ℂ} (hre₀ : s₀ ≤ s.re) (hre₁ : s.re ≤ s₁) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s₀ + Real.Gamma s₁ := by
  have hs_pos : 0 < s.re := lt_of_lt_of_le hs₀ hre₀; have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hs₀ hs₁
  rw [Complex.Gamma_eq_integral hs_pos, Complex.GammaIntegral]
  have hadd := integral_add (Real.GammaIntegral_convergent hs₀) (Real.GammaIntegral_convergent hs₁_pos)
  rw [← Real.Gamma_eq_integral hs₀, ← Real.Gamma_eq_integral hs₁_pos] at hadd
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (Complex.GammaIntegral_convergent hs_pos).norm
    ((Real.GammaIntegral_convergent hs₀).add (Real.GammaIntegral_convergent hs₁_pos)) measurableSet_Ioi fun x hx => ?_).trans_eq hadd)
  have hx_pos : (0 : ℝ) < x := hx; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-x)).le, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re]
  have hxp : x ^ (s.re - 1) ≤ x ^ (s₀ - 1) + x ^ (s₁ - 1) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · linarith [Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith : s₀ - 1 ≤ s.re - 1), Real.rpow_nonneg hx_pos.le (s₁ - 1)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : s.re - 1 ≤ s₁ - 1), Real.rpow_nonneg hx_pos.le (s₀ - 1)]
  exact (mul_le_mul_of_nonneg_left hxp (Real.exp_pos (-x)).le).trans_eq (mul_add _ _ _)

private lemma norm_sin_pi_mul_le (u : ℂ) : ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.exp (Real.pi * |u.im|) := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h1 : ‖Complex.exp (-((Real.pi : ℂ) * u) * Complex.I)‖ = Real.exp (Real.pi * u.im) := by rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp ((Real.pi : ℂ) * u * Complex.I)‖ = Real.exp (-(Real.pi * u.im)) := by rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hsub : ‖Complex.exp (-((Real.pi : ℂ) * u) * Complex.I) - Complex.exp ((Real.pi : ℂ) * u * Complex.I)‖ ≤ Real.exp (Real.pi * u.im) + Real.exp (-(Real.pi * u.im)) :=
    (norm_sub_le _ _).trans_eq (by rw [h1, h2])
  have he1 : Real.exp (Real.pi * u.im) ≤ Real.exp (Real.pi * |u.im|) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self u.im) Real.pi_pos.le)
  have he2 : Real.exp (-(Real.pi * u.im)) ≤ Real.exp (Real.pi * |u.im|) :=
    Real.exp_le_exp.mpr (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs u.im) Real.pi_pos.le)
  linarith [hsub, he1, he2]

private lemma differentiableAt_gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Complex.Gammaℝ z := by
  rw [show Complex.Gammaℝ = fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) from funext Complex.Gammaℝ_def]
  exact (((differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).mul
    ((Complex.differentiableAt_Gamma _ fun m h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp z (differentiableAt_id.div_const 2)))

private lemma digamma_strip_bound_sub2 {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) (hb₀ : b₀ < 2) :
    ∃ C > 0, ∀ z : ℂ, a₀ ≤ z.re → z.re ≤ b₀ → ‖Complex.digamma z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  have hGam_an : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (Complex.differentiableAt_Gamma z fun m h => by
      have := congrArg Complex.re h; simp at this; have : 0 < z.re := hz; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Set.Icc a₀ b₀ ×ℂ Set.Icc (-1) 1)).exists_bound_of_continuousOn (fun z hz => by
    have hz_pos : 0 < z.re := lt_of_lt_of_le ha₀ hz.1.1; change ContinuousWithinAt (fun w => deriv Complex.Gamma w / Complex.Gamma w) _ z
    exact ((hGam_an z hz_pos).deriv.continuousAt.div (hGam_an z hz_pos).continuousAt (Complex.Gamma_ne_zero_of_re_pos hz_pos)).continuousWithinAt)
  set r : ℝ := a₀ / 2; have hr : 0 < r := by positivity
  set M_der : ℝ := (Real.Gamma (a₀ / 2) + Real.Gamma (b₀ + a₀ / 2)) / r; set M_ref : ℝ := Real.Gamma (2 - b₀) + Real.Gamma (2 - a₀)
  have hM_ref_pos : 0 < M_ref := add_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  set C : ℝ := max (max C₀ 1) (M_der * M_ref / Real.pi + 1)
  refine ⟨C, lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _), fun z hz_lo hz_hi => ?_⟩
  by_cases him : |z.im| ≤ 1
  · rw [Complex.digamma_def, logDeriv_apply]
    have h1 := (hC₀ z ⟨⟨hz_lo, hz_hi⟩, abs_le.mp him⟩).trans ((le_max_left C₀ 1).trans (le_max_left (max C₀ 1) (M_der * M_ref / Real.pi + 1)))
    have hC_pos : 0 ≤ C := (lt_of_lt_of_le (lt_max_of_lt_right zero_lt_one) (le_max_left _ _)).le
    exact h1.trans (le_mul_of_one_le_right hC_pos (Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg z.im))))
  · have him1 : 1 < |z.im| := not_le.mp him
    have hre_bnd : ∀ w : ℂ, ‖w - z‖ ≤ r → a₀ / 2 ≤ w.re ∧ w.re ≤ b₀ + a₀ / 2 := fun w hw => by
      have h := abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans hw)
      rw [Complex.sub_re] at h; dsimp only [r] at *; constructor <;> linarith
    have hder : ‖deriv Complex.Gamma z‖ ≤ M_der := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (by have hcb : DifferentiableOn ℂ Complex.Gamma (Metric.closedBall z r) := fun w hw => by
            have := (hre_bnd w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)).1
            exact (Complex.differentiableAt_Gamma w fun m hm => by have := congrArg Complex.re hm; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt
          exact ⟨hcb.mono Metric.ball_subset_closedBall, by rw [closure_ball z hr.ne']; exact hcb.continuousOn⟩)
      fun w hw =>
        have hwre := hre_bnd w (by simpa [Metric.mem_sphere, dist_eq_norm] using hw : ‖w - z‖ = r).le
        norm_Gamma_le_of_re_mem_Icc hr (by dsimp only [r]; linarith) (by dsimp only [r]; exact hwre.1) hwre.2
    have h1mz_ne0 : 1 - z ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at him1; linarith
    have hsin_ne0 : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := Complex.sin_ne_zero_iff.mpr fun k hk => by
      have := congrArg Complex.im hk; simp at this; rw [this, abs_zero] at him1; linarith
    have href_eq : Complex.Gamma z * Complex.Gamma (2 - z) = (1 - z) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
      rw [show (2 : ℂ) - z = (1 - z) + 1 by ring, Complex.Gamma_add_one (1 - z) h1mz_ne0, mul_left_comm, Complex.Gamma_mul_Gamma_one_sub z]
    have h2mz_le : ‖Complex.Gamma (2 - z)‖ ≤ M_ref := norm_Gamma_le_of_re_mem_Icc (by linarith) (by linarith) (by simp; linarith) (by simp; linarith)
    have h1mz_ge : 1 ≤ ‖1 - z‖ := by have := Complex.abs_im_le_norm (1 - z); simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this; linarith
    have hprod_lb : Real.pi / Real.exp (Real.pi * |z.im|) ≤ ‖Complex.Gamma z‖ * M_ref := by
      have hrhs : Real.pi / Real.exp (Real.pi * |z.im|) ≤ ‖(1 - z) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z))‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        exact (one_mul _).symm.trans_le (mul_le_mul h1mz_ge (div_le_div_of_nonneg_left Real.pi_pos.le (norm_pos_iff.mpr hsin_ne0) (norm_sin_pi_mul_le z)) (by positivity) (by positivity))
      rw [← href_eq, norm_mul] at hrhs; exact hrhs.trans (mul_le_mul_of_nonneg_left h2mz_le (norm_nonneg _))
    have hGam_pos : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (lt_of_lt_of_le ha₀ hz_lo))
    have hinv_le : (‖Complex.Gamma z‖)⁻¹ ≤ (M_ref / Real.pi) * Real.exp (Real.pi * |z.im|) := by
      rw [inv_eq_one_div, div_le_iff₀ hGam_pos]; have hmul := mul_le_mul_of_nonneg_right hprod_lb (Real.exp_pos (Real.pi * |z.im|)).le; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
      exact (div_self Real.pi_pos.ne').symm.trans_le ((div_le_div_of_nonneg_right hmul Real.pi_pos.le).trans_eq (by ring))
    rw [Complex.digamma_def, logDeriv_apply, norm_div, div_eq_mul_inv]
    have hM_der_nn : 0 ≤ M_der := div_nonneg (add_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith))).le hr.le
    have h1 := mul_le_mul hder hinv_le (inv_nonneg.mpr hGam_pos.le) hM_der_nn
    have hC_ge : M_der * M_ref / Real.pi ≤ C := (by linarith : M_der * M_ref / Real.pi ≤ M_der * M_ref / Real.pi + 1).trans (le_max_right _ _)
    exact h1.trans ((by ring : M_der * (M_ref / Real.pi * Real.exp (Real.pi * |z.im|)) = (M_der * M_ref / Real.pi) * Real.exp (Real.pi * |z.im|)).le.trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le))

theorem digamma_strip_bound {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.digamma z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := digamma_strip_bound_sub2 (lt_min ha (by norm_num)) (le_trans (min_le_right _ _) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)) (by norm_num : (3 / 2 : ℝ) < 2)
  set C : ℝ := C₀ + 2 * ((Nat.floor b : ℝ) + 1); refine ⟨C, by positivity, fun z hz_lo hz_hi => ?_⟩
  by_cases hz32 : z.re ≤ 3 / 2
  · have hC_ge : C₀ ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor b)]
    exact (hC₀ z (le_trans (min_le_left _ _) hz_lo) hz32).trans (mul_le_mul_of_nonneg_right hC_ge (Real.exp_pos _).le)
  · have hz_gt : 3 / 2 < z.re := not_le.mp hz32; set k : ℕ := Nat.floor (z.re - 1 / 2)
    have hk_le : (k : ℝ) ≤ z.re - 1 / 2 := Nat.floor_le (by linarith); have hlt_k : z.re - 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_le_b : (k : ℝ) ≤ Nat.floor b := by exact_mod_cast Nat.floor_mono (by linarith : z.re - 1 / 2 ≤ b)
    set u : ℂ := z - (k : ℂ)
    have hadd := Complex.digamma_apply_add_nat (s := u) (fun m h => by have := congrArg Complex.re h; simp [u] at this; linarith [Nat.cast_nonneg (α := ℝ) m]) k
    rw [show u + (k : ℂ) = z by dsimp only [u]; ring] at hadd
    have hsum_term : ∀ j ∈ Finset.range k, ‖(u + (j : ℂ))⁻¹‖ ≤ (2 : ℝ) := fun j _ => by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr fun h => by have := congrArg Complex.re h; simp [u] at this; linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)]
      have hre := Complex.abs_re_le_norm (u + (j : ℂ)); simp [u] at hre
      linarith [le_abs_self (z.re - (k : ℝ) + (j : ℝ)), Nat.cast_nonneg (α := ℝ) j]
    have hsum_le : ‖∑ j ∈ Finset.range k, (u + (j : ℂ))⁻¹‖ ≤ 2 * (k : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hsum_term).trans_eq (by simp [mul_comm]))
    have hu_bd := hC₀ u (le_trans (min_le_right _ _) (by simp [u]; linarith)) (by simp [u]; linarith); rw [show u.im = z.im by simp [u]] at hu_bd
    have h2 : ‖Complex.digamma z‖ ≤ ‖Complex.digamma u‖ + ‖∑ j ∈ Finset.range k, (u + (j : ℂ))⁻¹‖ := by rw [hadd]; exact norm_add_le _ _
    have h1e : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _)); dsimp only [C]; nlinarith

theorem logDeriv_gammaℝ_strip_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖logDeriv Complex.Gammaℝ z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := digamma_strip_bound (a := a / 2) (b := b / 2) (by linarith) (by linarith)
  set C : ℝ := ‖Complex.log (Real.pi : ℂ) / 2‖ + C₀ / 2 + 1; refine ⟨C, by positivity, fun z hz_lo hz_hi => ?_⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let f1 : ℂ → ℂ := fun w => (Real.pi : ℂ) ^ (-w / 2)
  let f2 : ℂ → ℂ := fun w => Complex.Gamma (w / 2)
  have hpow_d : HasDerivAt f1 ((Real.pi : ℂ) ^ (-z / 2) * (Complex.log (Real.pi : ℂ) * (-1 / 2))) z :=
    (((hasDerivAt_id' z).neg.div_const 2).const_cpow (Or.inl hpi_ne)).congr_deriv (by change (Real.pi : ℂ) ^ (-z / 2) * Complex.log (Real.pi : ℂ) * (-1 / 2) = _; ring)
  have hdiv_d : HasDerivAt (fun w : ℂ => w / 2) (1 / 2 : ℂ) z := ((hasDerivAt_id' z).div_const 2).congr_deriv (by simp)
  have hf2_d : DifferentiableAt ℂ f2 z :=
    (Complex.differentiableAt_Gamma (z / 2) fun m h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]).comp z hdiv_d.differentiableAt
  have hld : logDeriv Complex.Gammaℝ z = -Complex.log (Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (z / 2) := by
    rw [show Complex.Gammaℝ = fun w : ℂ => f1 w * f2 w from funext Complex.Gammaℝ_def,
      logDeriv_fun_mul (f := f1) (g := f2) z (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)) (Complex.Gamma_ne_zero_of_re_pos (by rw [show (z / 2).re = z.re / 2 by simp]; linarith)) hpow_d.differentiableAt hf2_d,
      logDeriv_apply, hpow_d.deriv, show f1 z = (Real.pi : ℂ) ^ (-z / 2) by rfl, mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi_ne)),
      show logDeriv f2 z = logDeriv (fun w => Complex.Gamma (w / 2)) z by rfl,
      hdiv_d.logDeriv_Gamma (fun m h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])]; ring
  rw [hld]; have him_le : |(z / 2).im| ≤ |z.im| := by simp [abs_div]
  have hexp1 : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  have hd_bd := (hC₀ (z / 2) (by simp; linarith) (by simp; linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_le Real.pi_pos.le)) hC₀_pos.le)
  have htri : ‖-Complex.log (Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (z / 2)‖ ≤ ‖Complex.log (Real.pi : ℂ) / 2‖ + (1 / 2 : ℝ) * ‖Complex.digamma (z / 2)‖ :=
    (norm_add_le _ _).trans (by rw [neg_div, norm_neg, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num])
  dsimp only [C]; nlinarith [Real.exp_pos (Real.pi * |z.im|), norm_nonneg (Complex.log (Real.pi : ℂ) / 2)]

theorem logDeriv_gammaFactor_strip_bound {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖logDeriv ψ.gammaFactor z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C, hC_pos, hC⟩ := logDeriv_gammaℝ_strip_bound ha (by linarith : a ≤ b + 1); refine ⟨C, hC_pos, fun z hz_lo hz_hi => ?_⟩
  rcases ψ.even_or_odd with he | ho
  · rw [show ψ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]; exact hC z hz_lo (by linarith)
  · rw [show ψ.gammaFactor = fun w => Complex.Gammaℝ (w + 1) from funext ho.gammaFactor_def]
    have hcomp : logDeriv (fun w => Complex.Gammaℝ (w + 1)) z = logDeriv Complex.Gammaℝ (z + 1) := by
      change logDeriv (Complex.Gammaℝ ∘ fun w => w + 1) z = _
      rw [logDeriv_comp (differentiableAt_gammaℝ_of_re_pos (by simp; linarith)) ((hasDerivAt_id' z).add_const 1).differentiableAt, ((hasDerivAt_id' z).add_const 1).deriv, mul_one]
    rw [hcomp]; simpa using hC (z + 1) (by simp; linarith) (by simp; linarith)

theorem vertical_gamma_and_L_integrable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) (f : ℕ → ℂ) :
    let Φ := primeLogGaussianWeilKernel N_cut α t₀ f
    let Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    let Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    Integrable (fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) ∧
    Integrable (fun t : ℝ => logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) ∧
    Integrable (fun t : ℝ => logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) ∧
    Integrable (fun t : ℝ => (logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t) ∧
    Integrable (fun t : ℝ => logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) ∧
    Integrable (fun t : ℝ => logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) := by
  dsimp only; set Φ := primeLogGaussianWeilKernel N_cut α t₀ f
  set Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)); set Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
  have hΦ_int := gaussianToeplitzWeilKernel_vertical_fourier_inversion (Finset.range N_cut) hα t₀ (σ - 1 / 2) 0 (fun n : ℕ => Real.log (n : ℝ)) f
  have hΦ_cont : Continuous Φ := by unfold Φ primeLogGaussianWeilKernel gaussianToeplitzWeilKernel expToeplitzQuadForm; fun_prop
  have hΦ_fc : Continuous Φ_fwd := hΦ_cont.comp (by fun_prop); have hΦ_mc : Continuous Φ_mir := hΦ_cont.comp (by fun_prop)
  have hL_vert : ∀ (ψ : DirichletCharacter ℂ N) (Ψ : ℝ → ℂ), Continuous Ψ → Integrable Ψ → Integrable (fun t : ℝ => logDeriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ)) * Ψ t) := fun ψ Ψ hΨc hΨi => by
    set Cζ : ℝ := ‖(-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re‖
    have han := DifferentiableOn.analyticOnNhd (s := {w : ℂ | 1 < w.re}) (fun w hw => (DirichletCharacter.differentiableAt_LFunction ψ w (Or.inl fun h => by change 1 < w.re at hw; rw [h, Complex.one_re] at hw; linarith)).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re)
    have hcont_L : Continuous (fun t : ℝ => logDeriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ))) :=
      continuous_iff_continuousAt.mpr fun t => ((han _ (by simp [hσ])).deriv.continuousAt.div (han _ (by simp [hσ])).continuousAt
        (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr fun h => by have := congrArg Complex.re h; simp at this; linarith) (by simp [hσ.le]))).comp (by fun_prop : Continuous fun s : ℝ => (σ : ℂ) + Complex.I * (s : ℂ)).continuousAt
    refine (hΨi.norm.const_mul Cζ).mono' (hcont_L.mul hΨc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := neg_logDeriv_LFunction_norm_le ψ (by simp [hσ] : 1 < ((σ : ℂ) + Complex.I * (t : ℂ)).re)
    rw [show logDeriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ)) = -((-deriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ))) / DirichletCharacter.LFunction ψ ((σ : ℂ) + Complex.I * (t : ℂ))) by rw [logDeriv_apply]; ring, norm_neg, neg_div]
    simpa [Cζ] using h1.trans (le_abs_self _)
  obtain ⟨C_strip, _, hCs⟩ := gaussianToeplitzWeilKernel_strip_norm_le (Finset.range N_cut) hα (by linarith : 0 ≤ σ - 1 / 2) t₀ (fun n => Real.log (n : ℝ)) f
  have hΦ_fb : ∀ t : ℝ, ‖Φ_fwd t‖ ≤ C_strip * Real.exp (-((t - t₀) ^ 2) / (2 * α)) := fun t => by
    have hre : |(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)).re| ≤ σ - 1 / 2 := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, abs_of_pos (by linarith : 0 < σ - 1 / 2)]
    have him : (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)).im = t := by simp
    have hres := hCs (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) hre
    rw [him] at hres; exact hres
  have hΦ_mb : ∀ t : ℝ, ‖Φ_mir t‖ ≤ C_strip * Real.exp (-((t - (-t₀)) ^ 2) / (2 * α)) := fun t => by
    have hre : |(-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))).re| ≤ σ - 1 / 2 := by
      rw [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, abs_neg, abs_of_pos (by linarith : 0 < σ - 1 / 2)]
    have him : (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))).im = -t := by simp
    have hres := hCs (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) hre
    rw [him] at hres; rw [show (-t - t₀) ^ 2 = (t - -t₀) ^ 2 by ring] at hres; exact hres
  have hcont_G : ∀ r : ℝ, 0 < r → Continuous (fun t : ℝ => logDeriv Complex.Gammaℝ ((r : ℂ) + Complex.I * (t : ℂ))) := fun r hr => continuous_iff_continuousAt.mpr fun t =>
    have han := DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_gammaℝ_of_re_pos hw).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re)
    ((han _ (by simp [hr])).deriv.continuousAt.div (han _ (by simp [hr])).continuousAt (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [hr]))).comp (by fun_prop : Continuous fun s : ℝ => (r : ℂ) + Complex.I * (s : ℂ)).continuousAt
  have hGam_int : ∀ (g_re : ℝ → ℂ) (C_g : ℝ), Continuous g_re → (∀ t : ℝ, ‖g_re t‖ ≤ C_g * Real.exp (Real.pi * |t|)) → ∀ (t_sh : ℝ) (Ψ : ℝ → ℂ), Continuous Ψ → (∀ t : ℝ, ‖Ψ t‖ ≤ C_strip * Real.exp (-((t - t_sh) ^ 2) / (2 * α))) → Integrable (fun t : ℝ => g_re t * Ψ t) :=
    fun g_re C_g hgc hgb t_sh Ψ hΨc hΨb => ((integrable_exp_mul_abs_sub_sq hα Real.pi t_sh Real.pi_pos.le).const_mul (C_g * C_strip)).mono' (hgc.mul hΨc).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        calc ‖g_re t * Ψ t‖ = ‖g_re t‖ * ‖Ψ t‖ := norm_mul _ _
          _ ≤ (C_g * Real.exp (Real.pi * |t|)) * (C_strip * Real.exp (-((t - t_sh) ^ 2) / (2 * α))) := mul_le_mul (hgb t) (hΨb t) (norm_nonneg _) ((norm_nonneg _).trans (hgb t))
          _ = (C_g * C_strip) * Real.exp (Real.pi * |t| - (t - t_sh) ^ 2 / (2 * α)) := by rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring)
  obtain ⟨Cγ, _, hCγ⟩ := logDeriv_gammaFactor_strip_bound χ (by linarith : 0 < σ) le_rfl; obtain ⟨Cγi, _, hCγi⟩ := logDeriv_gammaFactor_strip_bound χ⁻¹ (by linarith : 0 < σ) le_rfl; obtain ⟨CΓ, _, hCΓ⟩ := logDeriv_gammaℝ_strip_bound (by linarith : 0 < σ) le_rfl
  have hcont_gf : ∀ ψ : DirichletCharacter ℂ N, Continuous (fun t : ℝ => logDeriv ψ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ))) := fun ψ => by
    rcases ψ.even_or_odd with he | ho
    · rw [show ψ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]; exact hcont_G σ (by linarith)
    · rw [show ψ.gammaFactor = fun w => Complex.Gammaℝ (w + 1) from funext ho.gammaFactor_def]; refine (hcont_G (σ + 1) (by linarith)).congr fun t => ?_; change _ = logDeriv (Complex.Gammaℝ ∘ fun w => w + 1) _
      rw [logDeriv_comp (differentiableAt_gammaℝ_of_re_pos (by simp; linarith)) ((hasDerivAt_id' _).add_const 1).differentiableAt, ((hasDerivAt_id' _).add_const 1).deriv, mul_one]; congr 1; push_cast; ring
  refine ⟨hL_vert χ Φ_fwd hΦ_fc hΦ_int.2.2.1, hL_vert χ⁻¹ Φ_mir hΦ_mc hΦ_int.2.2.2,
    hGam_int _ Cγ (hcont_gf χ) (fun t => by simpa using hCγ ((σ : ℂ) + Complex.I * (t : ℂ)) (by simp) (by simp)) t₀ Φ_fwd hΦ_fc hΦ_fb,
    hGam_int _ (Cγi + ‖Complex.log (N : ℂ)‖) ((hcont_gf χ⁻¹).add continuous_const) (fun t => by
      have hb := hCγi ((σ : ℂ) + Complex.I * (t : ℂ)) (by simp) (by simp); simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add] at hb
      exact (norm_add_le _ _).trans ((add_le_add hb (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))))).trans_eq (by ring))) (-t₀) Φ_mir hΦ_mc hΦ_mb,
    hGam_int _ CΓ (hcont_G σ (by linarith)) (fun t => by simpa using hCΓ ((σ : ℂ) + Complex.I * (t : ℂ)) (by simp) (by simp)) t₀ Φ_fwd hΦ_fc hΦ_fb,
    hGam_int _ CΓ (hcont_G σ (by linarith)) (fun t => by simpa using hCΓ ((σ : ℂ) + Complex.I * (t : ℂ)) (by simp) (by simp)) (-t₀) Φ_mir hΦ_mc hΦ_mb⟩

-- SECTION 3: GENERAL BLASCHKE-PEELED `logDeriv`, ZERO LAYERS & GOOD HEIGHTS

theorem general_blaschke_peeled_logDeriv_and_count {f : ℂ → ℂ} {s₀ : ℂ} {r₁ r₂ R R₁ M : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ < R) (hRR₁ : R < R₁)
    (hf : AnalyticOnNhd ℂ f (Metric.ball s₀ R₁)) (hf0 : f s₀ ≠ 0) (hM : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M) :
    ∃ Z_ball : Finset ℂ,
      (∀ ρ ∈ Z_ball, ρ ∈ Metric.closedBall s₀ r₂ ∧ f ρ = 0 ∧ 1 ≤ (analyticOrderAt f ρ).toNat) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r₂, f ρ = 0 → ρ ∈ Z_ball) ∧
      (∑ ρ ∈ Z_ball, ((analyticOrderAt f ρ).toNat : ℝ) ≤ Real.log (2 * M / ‖f s₀‖) / Real.log (R / r₂)) ∧
      ∀ z ∈ Metric.closedBall s₀ r₁, (∀ ρ ∈ Z_ball, z ≠ ρ) →
        ‖logDeriv f z - ∑ ρ ∈ Z_ball, ((analyticOrderAt f ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤
          (r₂ / ((R ^ 2 - r₂ * r₁) * Real.log (R / r₂)) + 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2) * Real.log (2 * M / ‖f s₀‖) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂; have hR : 0 < R := hr₂.trans hr₂R
  set R' : ℝ := (R + R₁) / 2; have hRR' : R < R' := (by dsimp only [R']; linarith)
  have hR'R₁ : R' < R₁ := (by dsimp only [R']; linarith)
  have hR' : 0 < R' := hR.trans hRR'; have hr₂R' : r₂ < R' := hr₂R.trans hRR'
  set g : ℂ → ℂ := fun z => f (s₀ + z)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R₁) := fun z hz => (hf (s₀ + z) (by simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hz)).comp (analyticAt_const.add analyticAt_id)
  have hg0 : g 0 ≠ 0 := (by simpa [g] using hf0); have hg_an_R' : AnalyticOnNhd ℂ g (Metric.ball 0 R') := hg_an.mono (Metric.ball_subset_ball hR'R₁.le)
  set D := MeromorphicOn.divisor g (Metric.ball 0 R')
  have hD_fin : D.support.Finite := (hg_an.mono (Metric.closedBall_subset_ball hR'R₁)).meromorphicOn.divisor_ball_support_finite
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_an_R' u
  have hord_ne_top : ∀ u : Metric.ball (0 : ℂ) R', meromorphicOrderAt g u ≠ ⊤ := fun ⟨u, hu⟩ => by
    rw [(hg_an_R' u hu).meromorphicOrderAt_eq]
    simpa using AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hg_an_R' (convex_ball 0 R').isPreconnected (Metric.mem_ball_self hR') hu
      (by rw [(hg_an_R' 0 (Metric.mem_ball_self hR')).analyticOrderAt_eq_zero.mpr hg0]; simp)
  obtain ⟨h_nz, h_nz_an, h_nz_ne, h_codis⟩ := hg_an_R'.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
  set S_fin : Finset ℂ := hD_fin.toFinset
  have h_finprod_eq : ∀ z : ℂ, (∏ᶠ u, (fun w => w - u) ^ D u) z = ∏ u ∈ S_fin, (z - u) ^ (D u).toNat := fun z => by
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun u hu => by rw [Function.FactorizedRational.mulSupport] at hu; exact hD_fin.mem_toFinset.mpr hu), Finset.prod_apply]
    exact Finset.prod_congr rfl fun u _ => (congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD_nn u)).symm).trans (zpow_natCast _ _)
  have h_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) R', g z = (∏ u ∈ S_fin, (z - u) ^ (D u).toNat) * h_nz z := fun z hz => by
    have h_rhs : ContinuousOn (fun w => (∏ u ∈ S_fin, (w - u) ^ (D u).toNat) * h_nz w) (Metric.ball 0 R') :=
      ((continuous_finsetProd _ fun _ _ => (continuous_id.sub continuous_const).pow _).continuousOn).mul h_nz_an.continuousOn
    exact tendsto_nhds_unique_of_eventuallyEq (((hg_an_R'.continuousOn z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
      (((h_rhs z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h_codis z hz, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hw hwm
          have hww : g w = (∏ᶠ u, (fun x => x - u) ^ D u) w * h_nz w := hw hwm; rwa [h_finprod_eq w] at hww)
  set Z₁ : Finset ℂ := S_fin.filter (fun u => ‖u‖ ≤ r₂); set Z₂ : Finset ℂ := S_fin.filter (fun u => r₂ < ‖u‖)
  set B : ℂ → ℂ → ℂ := fun u z => (R : ℂ) * (z - u) / ((R : ℂ) ^ 2 - starRingEnd ℂ u * z)
  set h : ℂ → ℂ := fun z => (∏ u ∈ Z₁, (((R : ℂ) ^ 2 - starRingEnd ℂ u * z) / (R : ℂ)) ^ (D u).toNat) * (∏ u ∈ Z₂, (z - u) ^ (D u).toNat) * h_nz z
  have hDen_ne0 : ∀ u ∈ Z₁, ∀ z ∈ Metric.closedBall (0 : ℂ) R, (R : ℂ) ^ 2 - starRingEnd ℂ u * z ≠ 0 := fun u hu z hz => sub_ne_zero.mpr fun heq => by
    have hnorm := congrArg norm heq; rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hnorm
    nlinarith [mul_le_mul (Finset.mem_filter.mp hu).2 (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R) (norm_nonneg z) hr₂.le]
  have hg_fac : ∀ z ∈ Metric.closedBall (0 : ℂ) R, g z = (∏ u ∈ Z₁, B u z ^ (D u).toNat) * h z := fun z hz => by
    have hdisj : Disjoint Z₁ Z₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2
    have hunion : Z₁ ∪ Z₂ = S_fin := by ext u; simp only [Z₁, Z₂, Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => h.elim (·.1) (·.1), fun hu => by rcases le_or_gt ‖u‖ r₂ with h | h <;> [exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩]⟩
    have hZ₁_eq : ∏ u ∈ Z₁, (z - u) ^ (D u).toNat = (∏ u ∈ Z₁, B u z ^ (D u).toNat) * (∏ u ∈ Z₁, (((R : ℂ) ^ 2 - starRingEnd ℂ u * z) / (R : ℂ)) ^ (D u).toNat) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun u hu => ?_; rw [← mul_pow]; congr 1; dsimp only [B]
      rw [div_mul_div_cancel₀ (hDen_ne0 u hu z hz), mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    rw [h_eq_ball z (Metric.closedBall_subset_ball hRR' hz), ← hunion, Finset.prod_union hdisj, hZ₁_eq]; dsimp only [h]; ring
  have hh_an : AnalyticOnNhd ℂ h (Metric.ball 0 R') :=
    ((DifferentiableOn.analyticOnNhd (by fun_prop : DifferentiableOn ℂ (fun z => ∏ u ∈ Z₁, (((R : ℂ) ^ 2 - starRingEnd ℂ u * z) / (R : ℂ)) ^ (D u).toNat) (Metric.ball 0 R')) Metric.isOpen_ball).mul
      (DifferentiableOn.analyticOnNhd (by fun_prop : DifferentiableOn ℂ (fun z => ∏ u ∈ Z₂, (z - u) ^ (D u).toNat) (Metric.ball 0 R')) Metric.isOpen_ball)).mul h_nz_an
  have hh_nz_r2 : ∀ z ∈ Metric.ball (0 : ℂ) r₂, h z ≠ 0 := fun z hz => mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (div_ne_zero (hDen_ne0 u hu z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hz))) (Complex.ofReal_ne_zero.mpr hR.ne')))
    (Finset.prod_ne_zero_iff.mpr fun u hu => pow_ne_zero _ (sub_ne_zero.mpr fun hzu => by have hur : r₂ < ‖u‖ := (Finset.mem_filter.mp hu).2; have hzr : ‖z‖ < r₂ := (by simpa [Metric.mem_ball, dist_zero_right] using hz); rw [hzu] at hzr; linarith)))
    (h_nz_ne ⟨z, Metric.ball_subset_ball hr₂R'.le hz⟩)
  have hh_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖h z‖ ≤ M := by
    have hfront : ∀ z ∈ frontier (Metric.ball (0 : ℂ) R), ‖h z‖ ≤ M := fun z hz => by
      rw [frontier_ball 0 hR.ne'] at hz; have hz_n : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hz_cb : z ∈ Metric.closedBall 0 R := Metric.sphere_subset_closedBall hz; have hg_le : ‖g z‖ ≤ M := hM (s₀ + z) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_cb)
      have hBprod : ‖∏ u ∈ Z₁, B u z ^ (D u).toNat‖ = 1 := by
        rw [norm_prod]; refine Finset.prod_eq_one fun u hu => ?_; rw [norm_pow]
        have hzz : z * starRingEnd ℂ z = (R : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_n]; push_cast; rfl
        have hmul_eq : ((R : ℂ) * (z - u)) * starRingEnd ℂ ((R : ℂ) * (z - u)) = ((R : ℂ) ^ 2 - starRingEnd ℂ u * z) * starRingEnd ℂ ((R : ℂ) ^ 2 - starRingEnd ℂ u * z) := by
          simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]
          linear_combination ((R : ℂ) ^ 2 - u * starRingEnd ℂ u) * hzz
        rw [Complex.mul_conj, Complex.mul_conj, Complex.ofReal_inj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hmul_eq
        have hnorm_eq : ‖(R : ℂ) * (z - u)‖ = ‖(R : ℂ) ^ 2 - starRingEnd ℂ u * z‖ := by nlinarith [norm_nonneg ((R : ℂ) * (z - u)), norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ u * z)]
        dsimp only [B]; rw [norm_div, hnorm_eq, div_self (norm_pos_iff.mpr (hDen_ne0 u hu z hz_cb)).ne', one_pow]
      rwa [hg_fac z hz_cb, norm_mul, hBprod, one_mul] at hg_le
    have h_diff_cb : DifferentiableOn ℂ h (Metric.closedBall 0 R) := (hh_an.mono (Metric.closedBall_subset_ball hRR')).differentiableOn
    exact fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ⟨h_diff_cb.mono Metric.ball_subset_closedBall, by rw [closure_ball 0 hR.ne']; exact h_diff_cb.continuousOn⟩ hfront (by rwa [closure_ball 0 hR.ne'])
  have hB0_le : ∀ u ∈ Z₁, ‖B u 0‖ ≤ r₂ / R := fun u hu => by
    rw [show B u 0 = -u / (R : ℂ) by dsimp only [B]; field_simp [Complex.ofReal_ne_zero.mpr hR.ne']; ring, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right (Finset.mem_filter.mp hu).2 hR.le
  obtain ⟨L, hL0, hL_deriv⟩ := (((hh_an.mono (Metric.ball_subset_ball hr₂R'.le)).differentiableOn.deriv Metric.isOpen_ball).div (hh_an.mono (Metric.ball_subset_ball hr₂R'.le)).differentiableOn hh_nz_r2).isExactOn_ball.with_val_at 0 0
  have hL_exp : ∀ z ∈ Metric.ball (0 : ℂ) r₂, h z = h 0 * Complex.exp (L z) := fun z hz => by
    have hderiv0 : ∀ w ∈ Metric.ball (0 : ℂ) r₂, deriv (fun y => h y * Complex.exp (-L y)) w = (0 : ℂ) := fun w hw => by
      have hd := (((hh_an w (Metric.ball_subset_ball hr₂R'.le hw)).differentiableAt.hasDerivAt).mul ((hL_deriv w hw).neg.cexp)).deriv
      change deriv (h * fun x => Complex.exp (-L x)) w = _ at hd
      rw [show (fun y => h y * Complex.exp (-L y)) = (h * fun x => Complex.exp (-L x)) from rfl, hd]
      simp only [Pi.div_apply]; field_simp [hh_nz_r2 w hw]; ring
    have h1 : h z * Complex.exp (-L z) = h 0 * Complex.exp (-L 0) :=
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (f := fun w => h w * Complex.exp (-L w)) (convex_ball 0 r₂).isPreconnected
        (fun w hw => ((hh_an w (Metric.ball_subset_ball hr₂R'.le hw)).differentiableAt.mul (hL_deriv w hw).differentiableAt.neg.cexp).differentiableWithinAt)
        hderiv0 hz (Metric.mem_ball_self hr₂)
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at h1
    calc h z = h z * Complex.exp (-L z) * Complex.exp (L z) := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h 0 * Complex.exp (L z) := by rw [h1]
  set M_bc : ℝ := Real.log (2 * M / ‖f s₀‖); have hf0_pos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hf0; have hf0_le_M : ‖f s₀‖ ≤ M := hM s₀ (Metric.mem_closedBall_self hR.le)
  have hM_bc_pos : 0 < M_bc := lt_of_lt_of_le (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by rw [le_div_iff₀ hf0_pos]; linarith))
  have hprod_le : ∀ (s : Finset ℂ) (f₁ f₂ : ℂ → ℝ), (∀ x ∈ s, 0 ≤ f₁ x) → (∀ x ∈ s, f₁ x ≤ f₂ x) →
      ∏ x ∈ s, f₁ x ≤ ∏ x ∈ s, f₂ x := by
    intro s; refine Finset.induction_on s (fun _ _ _ _ => by simp) fun a s ha ih f₁ f₂ h0 hle => ?_
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s)) (ih f₁ f₂ (fun x hx => h0 x (Finset.mem_insert_of_mem hx)) (fun x hx => hle x (Finset.mem_insert_of_mem hx))) (Finset.prod_nonneg fun x hx => h0 x (Finset.mem_insert_of_mem hx)) ((h0 a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))
  have hh0_ge : ‖f s₀‖ ≤ ‖h 0‖ := by
    have hp1 : ‖∏ u ∈ Z₁, B u 0 ^ (D u).toNat‖ ≤ 1 := by
      rw [norm_prod]
      exact (hprod_le Z₁ (fun u => ‖B u 0 ^ (D u).toNat‖) (fun _ => 1) (fun _ _ => norm_nonneg _) fun u hu => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hB0_le u hu).trans ((div_le_one hR).mpr hr₂R.le))).trans_eq (by simp)
    have hg0_eq : ‖g 0‖ = ‖f s₀‖ := by simp [g]
    rw [hg_fac 0 (Metric.mem_closedBall_self hR.le), norm_mul] at hg0_eq; nlinarith [norm_nonneg (h 0), norm_nonneg (∏ u ∈ Z₁, B u 0 ^ (D u).toNat)]
  have hBC_ball : ∀ z ∈ Metric.ball (0 : ℂ) r₂, ‖L z‖ ≤ 2 * M_bc * ‖z‖ / (r₂ - ‖z‖) := fun z hz =>
    Complex.borelCaratheodory_zero hM_bc_pos (fun w hw => (hL_deriv w hw).differentiableAt.differentiableWithinAt) (fun w hw => by
      change (L w).re ≤ M_bc; have hle := hh_bound w (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₂R.le hw)); rw [hL_exp w hw, norm_mul, Complex.norm_exp] at hle
      exact Real.exp_le_exp.mp ((by rw [le_div_iff₀ hf0_pos]; nlinarith [Real.exp_pos (L w).re] : Real.exp (L w).re ≤ 2 * M / ‖f s₀‖).trans_eq (Real.exp_log (div_pos (by linarith) hf0_pos)).symm)) hr₂ hz hL0
  set Z_ball : Finset ℂ := Z₁.image (fun u => s₀ + u)
  have hord_Z₁ : ∀ u ∈ Z₁, (D u).toNat = (analyticOrderAt f (s₀ + u)).toNat := fun u hu => by
    have huR' : u ∈ Metric.ball 0 R' := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [(Finset.mem_filter.mp hu).2])
    have hord_eq : analyticOrderAt g u = analyticOrderAt f (s₀ + u) := analyticOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := f) (analyticAt_const.add analyticAt_id)
      (by change deriv (fun x => s₀ + x) u ≠ 0; rw [((hasDerivAt_id' u).const_add s₀).deriv]; exact one_ne_zero)
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR', hord_eq]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa [(hg_an_R' u huR').meromorphicOrderAt_eq, hord_eq] using hord_ne_top ⟨u, huR'⟩); rw [← hm]; simp
  have hsum_eq_Z₁ : ∑ ρ ∈ Z_ball, (analyticOrderAt f ρ).toNat = ∑ u ∈ Z₁, (D u).toNat := by
    dsimp only [Z_ball]; rw [Finset.sum_image (fun a _ b _ hab => by linear_combination hab)]; exact Finset.sum_congr rfl fun u hu => (hord_Z₁ u hu).symm
  have hcount : ∑ ρ ∈ Z_ball, ((analyticOrderAt f ρ).toNat : ℝ) ≤ M_bc / Real.log (R / r₂) := by
    have hf0_prod : ‖f s₀‖ ≤ (r₂ / R) ^ (∑ u ∈ Z₁, (D u).toNat) * M := by
      have hle0 : ‖g 0‖ = ‖∏ u ∈ Z₁, B u 0 ^ (D u).toNat‖ * ‖h 0‖ := by rw [hg_fac 0 (Metric.mem_closedBall_self hR.le), norm_mul]
      rw [show ‖g 0‖ = ‖f s₀‖ by simp [g], norm_prod] at hle0
      have hp_le : ∏ u ∈ Z₁, ‖B u 0 ^ (D u).toNat‖ ≤ (r₂ / R) ^ (∑ u ∈ Z₁, (D u).toNat) := by
        rw [← Finset.prod_pow_eq_pow_sum]; exact hprod_le Z₁ (fun u => ‖B u 0 ^ (D u).toNat‖) (fun u => (r₂ / R) ^ (D u).toNat) (fun _ _ => norm_nonneg _) fun u hu => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hB0_le u hu) _
      rw [hle0]; exact mul_le_mul hp_le (hh_bound 0 (Metric.mem_closedBall_self hR.le)) (norm_nonneg _) (by positivity)
    have hpow_le : (R / r₂) ^ (∑ u ∈ Z₁, (D u).toNat) ≤ 2 * M / ‖f s₀‖ := by
      rw [show (R / r₂) ^ (∑ u ∈ Z₁, (D u).toNat) = ((r₂ / R) ^ (∑ u ∈ Z₁, (D u).toNat))⁻¹ by rw [← inv_pow, inv_div], inv_le_iff_one_le_mul₀ (pow_pos (div_pos hr₂ hR) _)]
      have hstep : ‖f s₀‖ ≤ (r₂ / R) ^ (∑ u ∈ Z₁, (D u).toNat) * (2 * M) := hf0_prod.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      exact (div_self hf0_pos.ne').symm.trans_le ((div_le_div_of_nonneg_right hstep hf0_pos.le).trans_eq (by ring))
    have hlog := Real.log_le_log (pow_pos (div_pos hR hr₂) _) hpow_le; rw [Real.log_pow] at hlog
    rw [le_div_iff₀ (Real.log_pos ((one_lt_div hr₂).mpr hr₂R)), ← Nat.cast_sum, hsum_eq_Z₁]; exact_mod_cast hlog
  refine ⟨Z_ball, fun ρ hρ => ?_, fun ρ hρ_cb hρ0 => ?_, hcount, fun z hz_cb hz_ne => ?_⟩
  · obtain ⟨u, huZ, rfl⟩ := Finset.mem_image.mp hρ; have hu_le : ‖u‖ ≤ r₂ := (Finset.mem_filter.mp huZ).2
    have huR' : u ∈ Metric.ball 0 R' := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hgu0 : g u = 0 := by_contra fun hne => (hD_fin.mem_toFinset.mp (Finset.mem_filter.mp huZ).1)
      (by rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR', (hg_an_R' u huR').analyticOrderAt_eq_zero.mpr hne]; simp)
    exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_le, hgu0, one_le_analyticOrderAt_toNat_of_zero (hR.trans hRR₁) hf hf0 (Metric.mem_ball.mpr (by rw [dist_eq_norm]; simpa using (by linarith : ‖u‖ < R₁))) hgu0⟩
  · set u : ℂ := ρ - s₀; have hu_le : ‖u‖ ≤ r₂ := by simpa [u, Metric.mem_closedBall, dist_eq_norm] using hρ_cb
    have huR' : u ∈ Metric.ball 0 R' := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hord_ge1 := one_le_analyticOrderAt_toNat_of_zero (hR.trans hRR₁) hg_an hg0 (Metric.ball_subset_ball hR'R₁.le huR') (by simpa [g, u] using hρ0)
    have hDu0 : D u ≠ 0 := fun h0 => by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_an_R' huR'] at h0
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa [(hg_an_R' u huR').meromorphicOrderAt_eq] using hord_ne_top ⟨u, huR'⟩)
      rw [← hm] at h0 hord_ge1; exact (Nat.one_le_iff_ne_zero.mp (by simpa using hord_ge1)) (by simpa using h0)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr hDu0, hu_le⟩, by dsimp only [u]; ring⟩
  · set w : ℂ := z - s₀; have hw_r1 : ‖w‖ ≤ r₁ := by simpa [w, Metric.mem_closedBall, dist_eq_norm] using hz_cb
    have hw_r2 : w ∈ Metric.ball 0 r₂ := Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith); have hw_R : w ∈ Metric.closedBall 0 R := Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith)
    have hw_ne_Z₁ : ∀ u ∈ Z₁, w ≠ u := fun u hu hwu => hz_ne (s₀ + u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩) (by dsimp only [w] at hwu; linear_combination hwu)
    have hB_ne0 : ∀ u ∈ Z₁, B u w ^ (D u).toNat ≠ 0 := fun u hu => pow_ne_zero _ (div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr (hw_ne_Z₁ u hu))) (hDen_ne0 u hu w hw_R))
    have hB_diff : ∀ u ∈ Z₁, DifferentiableAt ℂ (fun y => B u y ^ (D u).toNat) w := fun u hu =>
      DifferentiableAt.pow (((differentiableAt_id.sub_const u).const_mul (R : ℂ)).div ((differentiableAt_id.const_mul (starRingEnd ℂ u)).const_sub ((R : ℂ) ^ 2)) (hDen_ne0 u hu w hw_R)) _
    have hlogDeriv_g : logDeriv g w = (∑ u ∈ Z₁, ((D u).toNat : ℂ) * ((w - u)⁻¹ + starRingEnd ℂ u / ((R : ℂ) ^ 2 - starRingEnd ℂ u * w))) + deriv L w := by
      have hld_h : logDeriv h w = deriv L w := by
        rw [(logDeriv_congr_nhds (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_r2) hL_exp)).eq_of_nhds,
          logDeriv_const_mul w _ (hh_nz_r2 0 (Metric.mem_ball_self hr₂)), logDeriv_apply, ((hL_deriv w hw_r2).differentiableAt.hasDerivAt.cexp).deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
      have hg_ev : g =ᶠ[𝓝 w] fun y => (∏ u ∈ Z₁, B u y ^ (D u).toNat) * h y :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))) fun y hy => hg_fac y (Metric.ball_subset_closedBall hy)
      rw [(logDeriv_congr_nhds hg_ev).eq_of_nhds, logDeriv_fun_mul w (Finset.prod_ne_zero_iff.mpr hB_ne0) (hh_nz_r2 w hw_r2)
        (by convert DifferentiableAt.fun_finsetProd hB_diff using 1) (hh_an w (Metric.ball_subset_ball hr₂R'.le hw_r2)).differentiableAt, hld_h, logDeriv_fun_prod hB_ne0 hB_diff]
      congr 1; refine Finset.sum_congr rfl fun u hu => ?_
      have hB_diff_u : DifferentiableAt ℂ (fun y : ℂ => (R : ℂ) * (y - u) / ((R : ℂ) ^ 2 - starRingEnd ℂ u * y)) w :=
        ((differentiableAt_id.sub_const u).const_mul (R : ℂ)).div ((differentiableAt_id.const_mul (starRingEnd ℂ u)).const_sub ((R : ℂ) ^ 2)) (hDen_ne0 u hu w hw_R)
      dsimp only [B]; rw [logDeriv_fun_pow hB_diff_u (D u).toNat]
      have hN_d : HasDerivAt (fun y : ℂ => (R : ℂ) * (y - u)) (R : ℂ) w := ((hasDerivAt_id' w).sub_const u).const_mul (R : ℂ) |>.congr_deriv (by ring)
      have hD_d : HasDerivAt (fun y : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ u * y) (-starRingEnd ℂ u) w := ((hasDerivAt_id' w).const_mul (starRingEnd ℂ u)).const_sub ((R : ℂ) ^ 2) |>.congr_deriv (by ring)
      congr 1
      have hf_ne : (R : ℂ) * (w - u) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr (hw_ne_Z₁ u hu))
      rw [logDeriv_fun_div w hf_ne (hDen_ne0 u hu w hw_R) hN_d.differentiableAt hD_d.differentiableAt,
        logDeriv_apply, logDeriv_apply, hN_d.deriv, hD_d.deriv]
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne', sub_ne_zero.mpr (hw_ne_Z₁ u hu), hDen_ne0 u hu w hw_R]; ring
    have hlogDeriv_f : logDeriv f z = logDeriv g w := by
      have hlin : HasDerivAt (fun y : ℂ => s₀ + y) 1 w := ((hasDerivAt_id' w).const_add s₀).congr_deriv (by ring)
      have hfz_an : AnalyticAt ℂ f (s₀ + w) := by
        rw [show s₀ + w = z by dsimp only [w]; ring]
        exact hf z (Metric.mem_ball.mpr (by rw [dist_eq_norm]; change ‖w‖ < R₁; linarith))
      rw [show g = f ∘ (fun y => s₀ + y) from rfl, logDeriv_comp hfz_an.differentiableAt hlin.differentiableAt, hlin.deriv, mul_one, show s₀ + w = z by dsimp only [w]; ring]
    have hsum_cancel : ∑ ρ ∈ Z_ball, ((analyticOrderAt f ρ).toNat : ℂ) * (z - ρ)⁻¹ = ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (w - u)⁻¹ := by
      dsimp only [Z_ball]; rw [Finset.sum_image (fun a _ b _ hab => by linear_combination hab)]; exact Finset.sum_congr rfl fun u hu => by rw [hord_Z₁ u hu, show z - (s₀ + u) = w - u by dsimp only [w]; ring]
    rw [hlogDeriv_f, hlogDeriv_g, hsum_cancel, Finset.sum_congr rfl fun u _ => mul_add ((D u).toNat : ℂ) (w - u)⁻¹ _, Finset.sum_add_distrib]
    rw [show (∑ x ∈ Z₁, ((D x).toNat : ℂ) * (w - x)⁻¹) + (∑ x ∈ Z₁, ((D x).toNat : ℂ) * (starRingEnd ℂ x / ((R : ℂ) ^ 2 - starRingEnd ℂ x * w))) + deriv L w - ∑ u ∈ Z₁, ((D u).toNat : ℂ) * (w - u)⁻¹ = (∑ x ∈ Z₁, ((D x).toNat : ℂ) * (starRingEnd ℂ x / ((R : ℂ) ^ 2 - starRingEnd ℂ x * w))) + deriv L w by ring]
    set δ_rad : ℝ := (r₂ - r₁) / 2; have hδ_pos : 0 < δ_rad := by positivity
    have hcb_sub : ∀ y ∈ Metric.closedBall w δ_rad, y ∈ Metric.ball (0 : ℂ) r₂ := fun y hy => by
      have hyw : ‖y - w‖ ≤ δ_rad := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      have htri := norm_add_le (y - w) w; rw [sub_add_cancel] at htri
      exact Metric.mem_ball.mpr (by rw [dist_zero_right]; dsimp only [δ_rad] at hyw; linarith)
    have hL_diff_cb : DifferentiableOn ℂ L (Metric.closedBall w δ_rad) := fun y hy => (hL_deriv y (hcb_sub y hy)).differentiableAt.differentiableWithinAt
    have hL_sphere : ∀ y ∈ Metric.sphere w δ_rad, ‖L y‖ ≤ 2 * (r₁ + r₂) / (r₂ - r₁) * M_bc := fun y hy => by
      have h1 := norm_add_le (y - w) w; rw [sub_add_cancel] at h1
      have h2 : ‖y - w‖ = δ_rad := by simpa [Metric.mem_sphere, dist_eq_norm] using hy
      have hy_le : ‖y‖ ≤ (r₁ + r₂) / 2 := by dsimp only [δ_rad] at h2; linarith
      have hnum : 2 * M_bc * ‖y‖ ≤ 2 * M_bc * ((r₁ + r₂) / 2) := mul_le_mul_of_nonneg_left hy_le (by positivity)
      have hdiv1 : 2 * M_bc * ‖y‖ / (r₂ - ‖y‖) ≤ 2 * M_bc * ((r₁ + r₂) / 2) / (r₂ - ‖y‖) := div_le_div_of_nonneg_right hnum (by linarith)
      have hdiv2 : 2 * M_bc * ((r₁ + r₂) / 2) / (r₂ - ‖y‖) ≤ 2 * M_bc * ((r₁ + r₂) / 2) / (r₂ - (r₁ + r₂) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      exact (hBC_ball y (hcb_sub y (Metric.sphere_subset_closedBall hy))).trans ((hdiv1.trans hdiv2).trans_eq (by rw [show r₂ - (r₁ + r₂) / 2 = (r₂ - r₁) / 2 by ring]; field_simp [show r₂ - r₁ ≠ 0 by linarith]))
    have hderL_le : ‖deriv L w‖ ≤ 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2 * M_bc :=
      (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ_pos
        ⟨hL_diff_cb.mono Metric.ball_subset_closedBall, by rw [closure_ball w hδ_pos.ne']; exact hL_diff_cb.continuousOn⟩
        hL_sphere).trans_eq (by dsimp only [δ_rad]; field_simp [show r₂ - r₁ ≠ 0 by linarith]; ring)
    have hden_pos0 : 0 < R ^ 2 - r₂ * r₁ := by nlinarith [hr₂.le, hr₁.le, hr₂R.le]
    have hsum_term : ∀ u ∈ Z₁, ‖((D u).toNat : ℂ) * (starRingEnd ℂ u / ((R : ℂ) ^ 2 - starRingEnd ℂ u * w))‖ ≤ ((D u).toNat : ℝ) * (r₂ / (R ^ 2 - r₂ * r₁)) := fun u hu => by
      rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_conj]
      have htri := norm_sub_norm_le ((R : ℂ) ^ 2) (starRingEnd ℂ u * w); rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at htri
      have hden_le : R ^ 2 - r₂ * r₁ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ u * w‖ := by nlinarith [mul_le_mul (Finset.mem_filter.mp hu).2 hw_r1 (norm_nonneg w) hr₂.le]
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (norm_nonneg u) hden_pos0 hden_le).trans (div_le_div_of_nonneg_right (Finset.mem_filter.mp hu).2 hden_pos0.le)) (Nat.cast_nonneg _)
    have hsum_bd : ‖∑ u ∈ Z₁, ((D u).toNat : ℂ) * (starRingEnd ℂ u / ((R : ℂ) ^ 2 - starRingEnd ℂ u * w))‖ ≤ r₂ / ((R ^ 2 - r₂ * r₁) * Real.log (R / r₂)) * M_bc :=
      (norm_sum_le Z₁ _).trans ((Finset.sum_le_sum hsum_term).trans (by
        rw [← Finset.sum_mul, show ∑ u ∈ Z₁, ((D u).toNat : ℝ) = ∑ ρ ∈ Z_ball, ((analyticOrderAt f ρ).toNat : ℝ) from by exact_mod_cast hsum_eq_Z₁.symm]
        exact (mul_le_mul_of_nonneg_right hcount (div_nonneg hr₂.le hden_pos0.le)).trans_eq (by rw [div_mul_div_comm]; ring)))
    exact (norm_add_le _ _).trans ((add_le_add hsum_bd hderL_le).trans_eq (by ring))

private lemma rightHalfPlane_peeled_logDeriv_bound (N : ℕ) [NeZero N] {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F Set.univ)
    {σ A B c₀ : ℝ} (hσ : 1 < σ) (hA : 0 < A) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (p : ℕ)
    (hM : ∀ T : ℝ, ∀ z ∈ Metric.closedBall (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)) (σ + 3 / 4), ‖F z‖ ≤ A * ((N : ℝ) * (|T| + B)) ^ p)
    (hlow : ∀ T : ℝ, c₀ ≤ ‖F (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ))‖) :
    ∃ C_cnt > 0, ∃ C_ld > 0, ∀ T : ℝ,
      let s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)
      ∃ Z_ball : Finset ℂ,
        (∀ ρ ∈ Z_ball, ρ ∈ Metric.closedBall s₀ (σ + 5 / 8) ∧ F ρ = 0 ∧ 1 ≤ (analyticOrderAt F ρ).toNat) ∧
        (∀ ρ ∈ Metric.closedBall s₀ (σ + 5 / 8), F ρ = 0 → ρ ∈ Z_ball) ∧
        (∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℝ) ≤ C_cnt * Real.log ((N : ℝ) * (|T| + 4))) ∧
        ∀ z ∈ Metric.closedBall s₀ (σ + 1 / 2), (∀ ρ ∈ Z_ball, z ≠ ρ) →
          ‖logDeriv F z - ∑ ρ ∈ Z_ball, ((analyticOrderAt F ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ C_ld * Real.log ((N : ℝ) * (|T| + 4)) := by
  set r₁ : ℝ := σ + 1 / 2; set r₂ : ℝ := σ + 5 / 8; set R : ℝ := σ + 3 / 4; set R₁ : ℝ := σ + 7 / 8
  set K₀ : ℝ := (2 * A / c₀) * (1 + B / 4) ^ p; set C_log : ℝ := max 0 (Real.log K₀) + (p : ℝ) + 1
  set G_ld : ℝ := r₂ / ((R ^ 2 - r₂ * r₁) * Real.log (R / r₂)) + 4 * (r₁ + r₂) / (r₂ - r₁) ^ 2
  have hlog_R_pos : 0 < Real.log (R / r₂) := Real.log_pos ((one_lt_div (by positivity : 0 < r₂)).mpr (by dsimp only [r₂, R]; linarith))
  have hG_ld_pos : 0 < G_ld := by
    have : 0 < R ^ 2 - r₂ * r₁ := (by dsimp only [r₁, r₂, R]; nlinarith)
    positivity
  refine ⟨C_log / Real.log (R / r₂), by positivity, G_ld * C_log, by positivity, fun T => ?_⟩
  set s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ); set M : ℝ := A * ((N : ℝ) * (|T| + B)) ^ p
  have hf0 : F s₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc₀ (hlow T))
  obtain ⟨Z_ball, hZp, hZm, hcnt, hld⟩ := general_blaschke_peeled_logDeriv_and_count (f := F) (s₀ := s₀) (r₁ := r₁) (r₂ := r₂) (R := R) (R₁ := R₁) (M := M)
    (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₂]; linarith) (by dsimp only [r₂, R]; linarith) (by dsimp only [R, R₁]; linarith) (hF.mono (Set.subset_univ _)) hf0 (hM T)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hN4 : (4 : ℝ) ≤ (N : ℝ) * (|T| + 4) := by nlinarith [hN1, abs_nonneg T]
  have hlog_gt1 : 1 < Real.log ((N : ℝ) * (|T| + 4)) := lt_of_lt_of_le (by linarith [four_thirds_lt_log_four]) (Real.log_le_log (by norm_num) hN4)
  have hTB0 : |T| + B ≤ (1 + B / 4) * (|T| + 4) := by nlinarith [hB, abs_nonneg T]
  have hTB : (N : ℝ) * (|T| + B) ≤ (1 + B / 4) * ((N : ℝ) * (|T| + 4)) :=
    (mul_le_mul_of_nonneg_left hTB0 (by linarith [hN1])).trans_eq (by ring)
  have hrat : 2 * M / ‖F s₀‖ ≤ K₀ * ((N : ℝ) * (|T| + 4)) ^ p :=
    (div_le_div_of_nonneg_left (by dsimp only [M]; positivity) hc₀ (hlow T)).trans
      ((le_of_eq (by ring) : (2 * (A * ((N : ℝ) * (|T| + B)) ^ p)) / c₀ ≤ (2 * A / c₀) * ((N : ℝ) * (|T| + B)) ^ p).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTB p) (by positivity)).trans_eq (by rw [mul_pow]; dsimp only [K₀]; ring)))
  have hlog_le : Real.log (2 * M / ‖F s₀‖) ≤ C_log * Real.log ((N : ℝ) * (|T| + 4)) := by
    have hpos : 0 < 2 * M / ‖F s₀‖ := div_pos (by have := hM T s₀ (Metric.mem_closedBall_self (by dsimp only [R]; linarith)); linarith [norm_pos_iff.mpr hf0]) (norm_pos_iff.mpr hf0)
    have h1 := (Real.log_le_log hpos hrat).trans_eq (Real.log_mul (by positivity) (pow_ne_zero p (by nlinarith [abs_nonneg T]))); rw [Real.log_pow] at h1
    have h2 : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log ((N : ℝ) * (|T| + 4)) := (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hlog_gt1.le); dsimp only [C_log]; nlinarith
  exact ⟨Z_ball, hZp, hZm, hcnt.trans (by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hlog_le hlog_R_pos.le),
    fun z hz hzne => (hld z hz hzne).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_le hG_ld_pos.le)⟩

theorem dirichletL_ball_peeled {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C_cnt > 0, ∃ C_ld > 0, ∀ T : ℝ,
      let s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)
      ∃ Z_ball : Finset ℂ,
        (∀ ρ ∈ Z_ball, ρ ∈ Metric.closedBall s₀ (σ + 5 / 8) ∧ DirichletCharacter.LFunction ψ ρ = 0 ∧ 1 ≤ (analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat) ∧
        (∀ ρ ∈ Metric.closedBall s₀ (σ + 5 / 8), DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_ball) ∧
        (∑ ρ ∈ Z_ball, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℝ) ≤ C_cnt * Real.log ((N : ℝ) * (|T| + 4))) ∧
        ∀ z ∈ Metric.closedBall s₀ (σ + 1 / 2), (∀ ρ ∈ Z_ball, z ≠ ρ) →
          ‖logDeriv (DirichletCharacter.LFunction ψ) z - ∑ ρ ∈ Z_ball, ((analyticOrderAt (DirichletCharacter.LFunction ψ) ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ C_ld * Real.log ((N : ℝ) * (|T| + 4)) := by
  refine rightHalfPlane_peeled_logDeriv_bound N (LFunction_analyticOnNhd_univ hψ) hσ (by norm_num : (0 : ℝ) < 4) (by linarith : 0 ≤ 2 * σ + 2) (by positivity : 0 < σ / (σ + 1)) 1 (fun T z hz => ?_) (fun T => ?_)
  · have hcb : ‖z - (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ))‖ ≤ σ + 3 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm (z - (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)))).trans hcb); simp at hre
    have hs₀_n : ‖((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)‖ ≤ σ + 1 + |T| := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    have hz_n : ‖z‖ ≤ |T| + 2 * σ + 2 := by
      rw [← sub_add_cancel z (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ))]
      exact (norm_add_le _ _).trans (by linarith [hcb, hs₀_n])
    exact (LFunction_norm_le_of_re_pos hψ (by linarith)).trans ((div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_n (by positivity)) (by norm_num) (by linarith : (1 / 4 : ℝ) ≤ z.re)).trans_eq (by ring))
  · simpa using LFunction_norm_ge_of_one_lt_re ψ (by simp; linarith : 1 < (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)).re)

theorem zeta1_ball_peeled {σ : ℝ} (hσ : 1 < σ) :
    ∃ C_cnt > 0, ∃ C_ld > 0, ∀ T : ℝ,
      let s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)
      ∃ Z_ball : Finset ℂ,
        (∀ ρ ∈ Z_ball, ρ ∈ Metric.closedBall s₀ (σ + 5 / 8) ∧ riemannZeta₁ ρ = 0 ∧ 1 ≤ (analyticOrderAt riemannZeta₁ ρ).toNat) ∧
        (∀ ρ ∈ Metric.closedBall s₀ (σ + 5 / 8), riemannZeta₁ ρ = 0 → ρ ∈ Z_ball) ∧
        (∑ ρ ∈ Z_ball, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℝ) ≤ C_cnt * Real.log (|T| + 4)) ∧
        ∀ z ∈ Metric.closedBall s₀ (σ + 1 / 2), (∀ ρ ∈ Z_ball, z ≠ ρ) →
          ‖logDeriv riemannZeta₁ z - ∑ ρ ∈ Z_ball, ((analyticOrderAt riemannZeta₁ ρ).toNat : ℂ) * (z - ρ)⁻¹‖ ≤ C_ld * Real.log (|T| + 4) := by
  obtain ⟨C_cnt, hCc, C_ld, hCl, hB⟩ := rightHalfPlane_peeled_logDeriv_bound 1 riemannZeta₁_analyticOnNhd_univ hσ (by norm_num : (0 : ℝ) < 8) (by linarith : 0 ≤ 2 * σ + 4) (by positivity : 0 < σ ^ 2 / (σ + 1)) 2 (fun T z hz => by
    have hcb : ‖z - (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ))‖ ≤ σ + 3 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm (z - (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)))).trans hcb); simp at hre
    have hs₀_n : ‖((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)‖ ≤ σ + 1 + |T| := (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    have hz_n : ‖z‖ ≤ |T| + 2 * σ + 2 := by
      rw [← sub_add_cancel z (((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ))]
      exact (norm_add_le _ _).trans (by linarith [hcb, hs₀_n])
    have hz1_n : ‖z - 1‖ ≤ |T| + 2 * σ + 3 := (norm_sub_le z 1).trans (by rw [norm_one]; linarith)
    have hdiv_le : ‖z‖ / z.re ≤ (|T| + 2 * σ + 2) / (1 / 4 : ℝ) :=
      (div_le_div_of_nonneg_right hz_n (by linarith)).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have hstep1 : 1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ 1 + (|T| + 2 * σ + 3) * (1 + (|T| + 2 * σ + 2) / (1 / 4 : ℝ)) :=
      add_le_add (le_refl (1 : ℝ)) (mul_le_mul hz1_n (add_le_add (le_refl (1 : ℝ)) hdiv_le) (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (by linarith))) (by positivity))
    exact (riemannZeta₁_norm_le_of_re_pos (by linarith)).trans (hstep1.trans (by nlinarith [abs_nonneg T]))) (fun T => by
    set s₀ : ℂ := ((σ + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ); have hs₀_gt1 : 1 < s₀.re := by simp [s₀]; linarith
    have hs₀_ne1 : s₀ ≠ 1 := fun h => by rw [h, Complex.one_re] at hs₀_gt1; linarith
    have hm1 : σ ≤ ‖s₀ - 1‖ := by
      have hm1_re := Complex.abs_re_le_norm (s₀ - 1); rw [show (s₀ - 1).re = σ by simp [s₀]] at hm1_re; exact (le_abs_self σ).trans hm1_re
    have hge := riemannZeta_norm_ge_of_one_lt_re hs₀_gt1; have hs₀_re : s₀.re = σ + 1 := by simp [s₀]
    simp only [hs₀_re, add_sub_cancel_right] at hge
    have hmul : riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ := by rw [riemannZeta_eq_inv_sub_mul hs₀_ne1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀_ne1), one_mul]
    rw [hmul, norm_mul]
    exact (show σ ^ 2 / (σ + 1) = σ * (σ / (σ + 1)) by ring).trans_le (mul_le_mul hm1 hge (by positivity) (by linarith)))
  exact ⟨C_cnt, hCc, C_ld, hCl, fun T => by simpa using hB T⟩

theorem completedLFunction_zero_re_mem_Ioo {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {ρ : ℂ} (hρ : DirichletCharacter.completedLFunction χ ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hχ_ne1 : χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hge1 : ∀ (ψ : DirichletCharacter ℂ N), ψ ≠ 1 → ∀ w : ℂ, 1 ≤ w.re → DirichletCharacter.completedLFunction ψ w ≠ 0 := fun ψ hψ w hw h0 => by
    have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hw; rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr (by linarith)), h0, zero_div] at hL; exact hL rfl
  have hχi_ne1 : χ⁻¹ ≠ 1 := fun h => hχ_ne1 (by simpa using congrArg Inv.inv h)
  have hrt0 : χ.rootNumber ≠ 0 := fun hr0 => by
    have hfe2 := h_prim.inv.completedLFunction_one_sub (1 - (2 : ℂ)); rw [sub_sub_cancel, inv_inv, h_prim.completedLFunction_one_sub (2 : ℂ), hr0] at hfe2; simp only [mul_zero, zero_mul] at hfe2; exact hge1 χ⁻¹ hχi_ne1 2 (by norm_num) hfe2
  refine ⟨by_contra fun hle => (mul_eq_zero.mp (by have hfe := h_prim.completedLFunction_one_sub (1 - ρ); rwa [sub_sub_cancel, hρ, eq_comm] at hfe)).elim
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))) hrt0) (hge1 χ⁻¹ hχi_ne1 (1 - ρ) (by simp; linarith [not_lt.mp hle])),
    by_contra fun hle => hge1 χ hχ_ne1 ρ (not_lt.mp hle) hρ⟩

theorem xiZeta_zero_re_mem_Ioo {ρ : ℂ} (hρ : xiZeta ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hxi_one_sub : ∀ s : ℂ, xiZeta (1 - s) = xiZeta s := fun s => by unfold xiZeta; rw [show (1 - s) * (1 - (1 - s)) = s * (1 - s) by ring]
  have hge1 : ∀ w : ℂ, 1 ≤ w.re → xiZeta w ≠ 0 := fun w hw h0 => by
    by_cases hw1 : w = 1
    · rw [hw1, xiZeta_zero_and_one.2] at h0; exact one_ne_zero h0
    · have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
      have hz := riemannZeta_ne_zero_of_one_le_re hw; rw [riemannZeta_def_of_ne_zero hw0] at hz; rw [xiZeta_eq_mul_completedRiemannZeta hw0 hw1, mul_eq_zero, mul_eq_zero] at h0
      rcases h0 with (h | h) | h; exact hw0 h; exact sub_ne_zero.mpr hw1 h; rw [h, zero_div] at hz; exact hz rfl
  exact ⟨by_contra fun hle => hge1 (1 - ρ) (by simp; linarith [not_lt.mp hle]) (by rw [hxi_one_sub, hρ]), by_contra fun hle => hge1 ρ (not_lt.mp hle) hρ⟩

private lemma analyticOrderAt_completedLFunction_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {w : ℂ} (hw : 0 < w.re) :
    analyticOrderAt (DirichletCharacter.completedLFunction ψ) w = analyticOrderAt (DirichletCharacter.LFunction ψ) w := by
  have hgam_eq : ∀ z : ℂ, ψ.gammaFactor z = Complex.Gammaℝ (z + if ψ.Even then (0 : ℂ) else 1) := fun z => by rcases ψ.even_or_odd with he | ho <;> [simp [he.gammaFactor_def, he]; simp [ho.gammaFactor_def, ho.not_even]]
  have ha_re : 0 ≤ (if ψ.Even then (0 : ℂ) else 1).re := by split_ifs <;> norm_num
  have hgam_ne : ∀ z : ℂ, 0 < z.re → ψ.gammaFactor z ≠ 0 := fun z hz => by rw [hgam_eq z]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 w] fun z => DirichletCharacter.LFunction ψ z * ψ.gammaFactor z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz; rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inr (by linarith)), div_mul_cancel₀ _ (hgam_ne z hz)]
  have hgam_an : AnalyticAt ℂ ψ.gammaFactor w := by
    rw [show ψ.gammaFactor = fun z => Complex.Gammaℝ (z + if ψ.Even then (0 : ℂ) else 1) from funext hgam_eq]
    exact (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_gammaℝ_of_re_pos hz).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re) _ (by change 0 < (w + if ψ.Even then (0 : ℂ) else 1).re; rw [Complex.add_re]; linarith)).comp (analyticAt_id.add analyticAt_const)
  rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul (LFunction_analyticOnNhd_univ hψ w trivial) hgam_an, hgam_an.analyticOrderAt_eq_zero.mpr (hgam_ne w hw), add_zero]

theorem xiZeta_eq_mul_zeta1_of_re_pos {z : ℂ} (hz : 0 < z.re) : xiZeta z = z * Complex.Gammaℝ z * riemannZeta₁ z := by
  by_cases hz1 : z = 1
  · subst hz1; simp [xiZeta_zero_and_one.2, riemannZeta₁_one]
  · have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; linarith
    have hcrz : completedRiemannZeta z = Complex.Gammaℝ z * ((z - 1)⁻¹ * riemannZeta₁ z) := by
      rw [← riemannZeta_eq_inv_sub_mul hz1, riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz)]
    rw [xiZeta_eq_mul_completedRiemannZeta hz0 hz1, hcrz]; field_simp [sub_ne_zero.mpr hz1]

private lemma analyticOrderAt_xiZeta_eq_zeta1 {w : ℂ} (hw : 0 < w.re) : analyticOrderAt xiZeta w = analyticOrderAt riemannZeta₁ w := by
  have hev : xiZeta =ᶠ[𝓝 w] fun z => z * Complex.Gammaℝ z * riemannZeta₁ z := Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw) fun _ hz => xiZeta_eq_mul_zeta1_of_re_pos hz
  have hgam_an : AnalyticAt ℂ (fun z : ℂ => z * Complex.Gammaℝ z) w := analyticAt_id.mul (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_gammaℝ_of_re_pos hz).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re) w hw)
  rw [analyticOrderAt_congr hev, analyticOrderAt_fun_mul hgam_an (riemannZeta₁_analyticOnNhd_univ w trivial), hgam_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero (fun h => by rw [h, Complex.zero_re] at hw; linarith) (Complex.Gammaℝ_ne_zero_of_re_pos hw)), zero_add]

private lemma unitStrip_zeroLayer_of_pair (N : ℕ) [NeZero N] {Λa Λb Fa Fb : ℂ → ℂ}
    (hΛa_an : AnalyticOnNhd ℂ Λa Set.univ) (hΛa_nz : ∃ z₀, Λa z₀ ≠ 0)
    (href_zero : ∀ ρ, Λa ρ = 0 → Λb (1 - ρ) = 0) (hord_ref : ∀ ρ, analyticOrderAt Λa ρ = analyticOrderAt Λb (1 - ρ))
    (hFa_eq : ∀ ρ, 0 < ρ.re → (Λa ρ = 0 ↔ Fa ρ = 0) ∧ analyticOrderAt Λa ρ = analyticOrderAt Fa ρ)
    (hFb_eq : ∀ ρ, 0 < ρ.re → (Λb ρ = 0 ↔ Fb ρ = 0) ∧ analyticOrderAt Λb ρ = analyticOrderAt Fb ρ)
    {Ca Cb : ℝ} (hCa : 0 < Ca) (hCb : 0 < Cb)
    (hBa : ∀ T : ℝ, ∃ Z : Finset ℂ, (∀ ρ ∈ Metric.closedBall (((2 + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)) (2 + 5 / 8), Fa ρ = 0 → ρ ∈ Z) ∧
      (∑ ρ ∈ Z, ((analyticOrderAt Fa ρ).toNat : ℝ) ≤ Ca * Real.log ((N : ℝ) * (|T| + 4))))
    (hBb : ∀ T : ℝ, ∃ Z : Finset ℂ, (∀ ρ ∈ Metric.closedBall (((2 + 1 : ℝ) : ℂ) + Complex.I * (T : ℂ)) (2 + 5 / 8), Fb ρ = 0 → ρ ∈ Z) ∧
      (∑ ρ ∈ Z, ((analyticOrderAt Fb ρ).toNat : ℝ) ≤ Cb * Real.log ((N : ℝ) * (|T| + 4)))) :
    ∃ Z_layer : ℕ → Finset ℂ, ∃ C₁ > 0, ∀ n : ℕ,
      (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ Λa ρ = 0 ∧ 1 ≤ (analyticOrderAt Λa ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → Λa ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt Λa ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))) := by
  have hmem_ball : ∀ (ρ : ℂ) (n : ℕ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) → 1 / 2 ≤ ρ.re → ρ.re < 1 → (n : ℝ) ≤ sgn * ρ.im → sgn * ρ.im < (n : ℝ) + 1 →
      ρ ∈ Metric.closedBall (((2 + 1 : ℝ) : ℂ) + Complex.I * (((sgn * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))) (2 + 5 / 8) := fun ρ n sgn hsgn hrl hrh hil hih => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hns : ‖ρ - (((2 + 1 : ℝ) : ℂ) + Complex.I * (((sgn * ((n : ℝ) + 1 / 2) : ℝ) : ℂ)))‖ ^ 2 ≤ (2 + 5 / 8 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_sq : (ρ.im - sgn * ((n : ℝ) + 1 / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rcases hsgn with rfl | rfl <;> [rw [one_mul] at hil hih ⊢; rw [neg_one_mul] at hil hih ⊢] <;> nlinarith [sq_nonneg (ρ.im - ((n : ℝ) + 1 / 2)), sq_nonneg (ρ.im + ((n : ℝ) + 1 / 2))]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, one_mul]; nlinarith
    nlinarith [norm_nonneg (ρ - (((2 + 1 : ℝ) : ℂ) + Complex.I * (((sgn * ((n : ℝ) + 1 / 2) : ℝ) : ℂ))))]
  choose Za hZa_m hZa_c using hBa; choose Zb hZb_m hZb_c using hBb
  let Z_layer : ℕ → Finset ℂ := fun n =>
    (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2)) ∪ (Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).image (fun w => 1 - w)).filter
      (fun ρ => 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ Λa ρ = 0)
  refine ⟨Z_layer, 4 * (Ca + Cb), by positivity, fun n => ⟨fun ρ hρ => ?_, fun ρ hr0 hr1 hi0 hi1 hΛ0 => ?_, ?_⟩⟩
  · obtain ⟨_, h0, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hρ; obtain ⟨z₀, hz₀⟩ := hΛa_nz
    have hne_z₀ : analyticOrderAt Λa z₀ ≠ ⊤ := by rw [(hΛa_an z₀ (Set.mem_univ z₀)).analyticOrderAt_eq_zero.mpr hz₀]; simp
    have hne_ρ : analyticOrderAt Λa ρ ≠ ⊤ := hΛa_an.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z₀) (Set.mem_univ ρ) hne_z₀
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_ρ
    exact ⟨h0, h1, h2, h3, h4, by rw [← hm]; simpa using Nat.one_le_iff_ne_zero.mpr fun h => ((hΛa_an ρ (Set.mem_univ ρ)).analyticOrderAt_eq_zero.mp (by rw [← hm, h]; rfl)) h4⟩
  · refine Finset.mem_filter.mpr ⟨?_, hr0, hr1, hi0, hi1, hΛ0⟩
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with hhalf | hhalf
    · refine Finset.mem_union_left _ ?_; rcases le_or_gt 0 ρ.im with him | him
      · exact Finset.mem_union_left _ (hZa_m _ _ (by simpa using hmem_ball ρ n 1 (Or.inl rfl) hhalf hr1 (by simpa [abs_of_nonneg him] using hi0) (by simpa [abs_of_nonneg him] using hi1)) ((hFa_eq ρ hr0).1.mp hΛ0))
      · exact Finset.mem_union_right _ (hZa_m _ _ (by simpa using hmem_ball ρ n (-1) (Or.inr rfl) hhalf hr1 (by simpa [abs_of_neg him] using hi0) (by simpa [abs_of_neg him] using hi1)) ((hFa_eq ρ hr0).1.mp hΛ0))
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1 - ρ, ?_, by ring⟩)
      have h1r0 : 0 < (1 - ρ).re := by simp; linarith
      have h1r1 : (1 - ρ).re < 1 := by simp; linarith
      have hFb0 : Fb (1 - ρ) = 0 := (hFb_eq (1 - ρ) h1r0).1.mp (href_zero ρ hΛ0)
      have hi_abs : |(1 - ρ).im| = |ρ.im| := by simp [Complex.sub_im, Complex.one_im]
      rw [← hi_abs] at hi0 hi1
      rcases le_or_gt 0 (1 - ρ).im with him | him
      · rw [abs_of_nonneg him] at hi0 hi1
        exact Finset.mem_union_left _ (hZb_m _ _ (by simpa using hmem_ball (1 - ρ) n 1 (Or.inl rfl) (by simp; linarith) h1r1 (by simpa using hi0) (by simpa using hi1)) hFb0)
      · rw [abs_of_neg him] at hi0 hi1
        exact Finset.mem_union_right _ (hZb_m _ _ (by simpa using hmem_ball (1 - ρ) n (-1) (Or.inr rfl) (by simp; linarith) h1r1 (by simpa using hi0) (by simpa using hi1)) hFb0)
  · set F : ℂ → ℝ := fun ρ => ((analyticOrderAt Λa ρ).toNat : ℝ)
    have hsum_un : ∀ (A B : Finset ℂ) (g : ℂ → ℝ), (∀ x, 0 ≤ g x) → ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := fun A B g hg => by
      linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g), Finset.sum_nonneg (s := A ∩ B) fun x _ => hg x]
    have hZ_sub : Z_layer n ⊆ (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2))).filter (fun ρ => 0 < ρ.re) ∪
        ((Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).filter (fun w => 0 < w.re)).image (fun w => 1 - w) := fun ρ hρ => by
      obtain ⟨hm, hr0, hr1, _⟩ := Finset.mem_filter.mp hρ; rcases Finset.mem_union.mp hm with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hr0⟩)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, by simp at hr1; linarith⟩, rfl⟩)
    have hle1 := (Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun _ _ _ => Nat.cast_nonneg _).trans (hsum_un _ _ F fun _ => Nat.cast_nonneg _)
    have ha_cong : ∑ ρ ∈ (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2))).filter (fun ρ => 0 < ρ.re), F ρ =
        ∑ ρ ∈ (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2))).filter (fun ρ => 0 < ρ.re), ((analyticOrderAt Fa ρ).toNat : ℝ) :=
      Finset.sum_congr rfl fun ρ hρ => by dsimp only [F]; rw [(hFa_eq ρ (Finset.mem_filter.mp hρ).2).2]
    have ha_sub : ∑ ρ ∈ (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2))).filter (fun ρ => 0 < ρ.re), ((analyticOrderAt Fa ρ).toNat : ℝ) ≤
        ∑ ρ ∈ Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2)), ((analyticOrderAt Fa ρ).toNat : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have ha_sum : ∑ ρ ∈ (Za ((n : ℝ) + 1 / 2) ∪ Za (-((n : ℝ) + 1 / 2))).filter (fun ρ => 0 < ρ.re), F ρ ≤
        (∑ ρ ∈ Za ((n : ℝ) + 1 / 2), ((analyticOrderAt Fa ρ).toNat : ℝ)) + ∑ ρ ∈ Za (-((n : ℝ) + 1 / 2)), ((analyticOrderAt Fa ρ).toNat : ℝ) :=
      ha_cong.le.trans (ha_sub.trans (hsum_un (Za ((n : ℝ) + 1 / 2)) (Za (-((n : ℝ) + 1 / 2))) (fun ρ => ((analyticOrderAt Fa ρ).toNat : ℝ)) fun _ => Nat.cast_nonneg _))
    have hb_cong : ∑ ρ ∈ ((Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).filter (fun w => 0 < w.re)).image (fun w => 1 - w), F ρ =
        ∑ w ∈ (Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).filter (fun w => 0 < w.re), ((analyticOrderAt Fb w).toNat : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ hab => by linear_combination -hab)]
      exact Finset.sum_congr rfl fun w hw => by dsimp only [F]; rw [hord_ref (1 - w), sub_sub_cancel, (hFb_eq w (Finset.mem_filter.mp hw).2).2]
    have hb_sub : ∑ w ∈ (Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).filter (fun w => 0 < w.re), ((analyticOrderAt Fb w).toNat : ℝ) ≤
        ∑ w ∈ Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2)), ((analyticOrderAt Fb w).toNat : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hb_sum : ∑ ρ ∈ ((Zb ((n : ℝ) + 1 / 2) ∪ Zb (-((n : ℝ) + 1 / 2))).filter (fun w => 0 < w.re)).image (fun w => 1 - w), F ρ ≤
        (∑ w ∈ Zb ((n : ℝ) + 1 / 2), ((analyticOrderAt Fb w).toNat : ℝ)) + ∑ w ∈ Zb (-((n : ℝ) + 1 / 2)), ((analyticOrderAt Fb w).toNat : ℝ) :=
      hb_cong.le.trans (hb_sub.trans (hsum_un (Zb ((n : ℝ) + 1 / 2)) (Zb (-((n : ℝ) + 1 / 2))) (fun w => ((analyticOrderAt Fb w).toNat : ℝ)) fun _ => Nat.cast_nonneg _))
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
    have hlog_cmp : Real.log ((N : ℝ) * (|(n : ℝ) + 1 / 2| + 4)) ≤ 2 * Real.log ((N : ℝ) * ((n : ℝ) + 4)) := by
      rw [abs_of_nonneg (by positivity), show (2 : ℝ) * Real.log ((N : ℝ) * ((n : ℝ) + 4)) = Real.log (((N : ℝ) * ((n : ℝ) + 4)) ^ 2) by rw [Real.log_pow]; ring]
      exact Real.log_le_log (by positivity) ((mul_le_mul (by nlinarith : (N : ℝ) ≤ (N : ℝ) ^ 2) (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity] : (n : ℝ) + 1 / 2 + 4 ≤ ((n : ℝ) + 4) ^ 2) (by positivity) (by positivity)).trans_eq (mul_pow (N : ℝ) ((n : ℝ) + 4) 2).symm)
    have hca := hZa_c ((n : ℝ) + 1 / 2); have hca' := hZa_c (-((n : ℝ) + 1 / 2)); simp only [abs_neg] at hca'
    have hcb := hZb_c ((n : ℝ) + 1 / 2); have hcb' := hZb_c (-((n : ℝ) + 1 / 2)); simp only [abs_neg] at hcb'
    linarith [mul_le_mul_of_nonneg_left hlog_cmp hCa.le, mul_le_mul_of_nonneg_left hlog_cmp hCb.le]

theorem completedLFunction_unitStrip_zeroLayer {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    ∃ Z_layer : ℕ → Finset ℂ, ∃ C₁ > 0, ∀ n : ℕ,
      (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ DirichletCharacter.completedLFunction χ ρ = 0 ∧ 1 ≤ (analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → DirichletCharacter.completedLFunction χ ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ).toNat : ℝ) ≤ C₁ * Real.log ((N : ℝ) * ((n : ℝ) + 4))) := by
  have hχ_ne1 : χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith
  have hχi_ne1 : χ⁻¹ ≠ 1 := fun h => hχ_ne1 (by simpa using congrArg Inv.inv h)
  obtain ⟨Ca, hCa, _, _, hBa⟩ := dirichletL_ball_peeled hN2 hχ_ne1 (by norm_num : (1 : ℝ) < 2); obtain ⟨Cb, hCb, _, _, hBb⟩ := dirichletL_ball_peeled hN2 hχi_ne1 (by norm_num : (1 : ℝ) < 2)
  have hrt0 : χ.rootNumber ≠ 0 := fun hr0 => by
    have hfe2 := h_prim.inv.completedLFunction_one_sub (1 - (2 : ℂ)); rw [sub_sub_cancel, inv_inv, h_prim.completedLFunction_one_sub (2 : ℂ), hr0] at hfe2; simp only [mul_zero, zero_mul] at hfe2
    have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi_ne1) (by norm_num : (1 : ℝ) ≤ (2 : ℂ).re)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 2 (Or.inr (by linarith)), hfe2, zero_div] at hL; exact hL rfl
  have hnz1 : DirichletCharacter.completedLFunction χ 1 ≠ 0 := fun h0 => by
    have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by norm_num : (1 : ℝ) ≤ (1 : ℂ).re)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inr (by linarith)), h0, zero_div] at hL; exact hL rfl
  have hFeq : ∀ (ψ : DirichletCharacter ℂ N), ψ ≠ 1 → ∀ ρ : ℂ, 0 < ρ.re → (DirichletCharacter.completedLFunction ψ ρ = 0 ↔ DirichletCharacter.LFunction ψ ρ = 0) ∧ analyticOrderAt (DirichletCharacter.completedLFunction ψ) ρ = analyticOrderAt (DirichletCharacter.LFunction ψ) ρ := fun ψ hψ ρ hre => by
    have hgam_ne : ψ.gammaFactor ρ ≠ 0 := by
      rcases ψ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hre
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith)
    exact ⟨by rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ ρ (Or.inr (by linarith)), div_eq_zero_iff]; exact ⟨fun h => Or.inl h, fun h => h.resolve_right hgam_ne⟩, analyticOrderAt_completedLFunction_eq hN2 hψ hre⟩
  refine unitStrip_zeroLayer_of_pair N (DifferentiableOn.analyticOnNhd (fun z _ => (DirichletCharacter.differentiable_completedLFunction hχ_ne1 z).differentiableWithinAt) isOpen_univ)
    ⟨1, hnz1⟩ (fun ρ hρ => (mul_eq_zero.mp (by have hfe := h_prim.completedLFunction_one_sub (1 - ρ); rw [sub_sub_cancel, hρ] at hfe; exact hfe.symm)).resolve_left (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))) hrt0))
    (fun ρ => by
      have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := DirichletCharacter.completedLFunction χ) (g := fun w => 1 - w) (z₀ := 1 - ρ) (analyticAt_const.sub analyticAt_id) (by rw [((hasDerivAt_id' (1 - ρ)).const_sub 1).deriv]; exact neg_ne_zero.mpr one_ne_zero)
      have hpre_diff : Differentiable ℂ (fun w : ℂ => (N : ℂ) ^ (w - 1 / 2 : ℂ) * χ.rootNumber) := by fun_prop
      have hpre_an : AnalyticAt ℂ (fun w : ℂ => (N : ℂ) ^ (w - 1 / 2 : ℂ) * χ.rootNumber) (1 - ρ) := hpre_diff.analyticAt (1 - ρ)
      rw [show analyticOrderAt (DirichletCharacter.completedLFunction χ) ρ = analyticOrderAt (fun w => DirichletCharacter.completedLFunction χ (1 - w)) (1 - ρ) by simpa [Function.comp_def, sub_sub_cancel] using hcomp.symm,
        show (fun w => DirichletCharacter.completedLFunction χ (1 - w)) = fun w => ((N : ℂ) ^ (w - 1 / 2 : ℂ) * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ w from funext h_prim.completedLFunction_one_sub,
        analyticOrderAt_fun_mul hpre_an ((DirichletCharacter.differentiable_completedLFunction hχi_ne1).analyticAt (1 - ρ)), hpre_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne N)))) hrt0), zero_add])
    (hFeq χ hχ_ne1) (hFeq χ⁻¹ hχi_ne1) hCa hCb (fun T => let ⟨Z, _, hm, hc, _⟩ := hBa T; ⟨Z, hm, hc⟩) (fun T => let ⟨Z, _, hm, hc, _⟩ := hBb T; ⟨Z, hm, hc⟩)

theorem xiZeta_unitStrip_zeroLayer :
    ∃ Z_layer : ℕ → Finset ℂ, ∃ C₁ > 0, ∀ n : ℕ,
      (∀ ρ ∈ Z_layer n, 0 < ρ.re ∧ ρ.re < 1 ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| < (n : ℝ) + 1 ∧ xiZeta ρ = 0 ∧ 1 ≤ (analyticOrderAt xiZeta ρ).toNat) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → (n : ℝ) ≤ |ρ.im| → |ρ.im| < (n : ℝ) + 1 → xiZeta ρ = 0 → ρ ∈ Z_layer n) ∧
      (∑ ρ ∈ Z_layer n, ((analyticOrderAt xiZeta ρ).toNat : ℝ) ≤ C₁ * Real.log ((n : ℝ) + 4)) := by
  obtain ⟨C, hC, _, _, hB⟩ := zeta1_ball_peeled (by norm_num : (1 : ℝ) < 2)
  have hxi_one_sub : ∀ s : ℂ, xiZeta (1 - s) = xiZeta s := fun s => by unfold xiZeta; rw [show (1 - s) * (1 - (1 - s)) = s * (1 - s) by ring]
  have hFeq : ∀ ρ : ℂ, 0 < ρ.re → (xiZeta ρ = 0 ↔ riemannZeta₁ ρ = 0) ∧ analyticOrderAt xiZeta ρ = analyticOrderAt riemannZeta₁ ρ := fun ρ hre =>
    ⟨by rw [xiZeta_eq_mul_zeta1_of_re_pos hre, mul_eq_zero]; exact ⟨fun h => h.resolve_left (mul_ne_zero (fun h0 => by rw [h0, Complex.zero_re] at hre; linarith) (Complex.Gammaℝ_ne_zero_of_re_pos hre)), fun h => Or.inr h⟩, analyticOrderAt_xiZeta_eq_zeta1 hre⟩
  obtain ⟨Z_layer, C₁, hC₁, hL⟩ := unitStrip_zeroLayer_of_pair 1 (DifferentiableOn.analyticOnNhd (fun z _ => (differentiable_xiZeta z).differentiableWithinAt) isOpen_univ)
    ⟨0, by rw [xiZeta_zero_and_one.1]; exact one_ne_zero⟩ (fun ρ hρ => by rwa [hxi_one_sub])
    (fun ρ => by simpa [Function.comp_def, sub_sub_cancel, hxi_one_sub] using (analyticOrderAt_comp_of_deriv_ne_zero (𝕜 := ℂ) (f := xiZeta) (g := fun w => 1 - w) (z₀ := 1 - ρ)
      (analyticAt_const.sub analyticAt_id) (by rw [((hasDerivAt_id' (1 - ρ)).const_sub 1).deriv]; exact neg_ne_zero.mpr one_ne_zero)).symm)
    hFeq hFeq hC hC (fun T => let ⟨Z, _, hm, hc, _⟩ := hB T; ⟨Z, hm, by simpa using hc⟩) (fun T => let ⟨Z, _, hm, hc, _⟩ := hB T; ⟨Z, hm, by simpa using hc⟩)
  exact ⟨Z_layer, C₁, hC₁, fun n => by simpa using hL n⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilStripBoundsAndZeroCountBridge
