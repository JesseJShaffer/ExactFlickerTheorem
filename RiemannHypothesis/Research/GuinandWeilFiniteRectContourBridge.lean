module
public import RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge
@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge

/-! # Stage 10 Finite-Rectangle Contour Bridge (`D1` Part 1):
    `rectBoundaryIntegral_inv_sub` (`2πi`), `entire_logDeriv_mul_rectBoundaryIntegral`, `xiZeta`/`completedLFunction χ` splits. -/

-- SECTION 1: RECTANGULAR BOUNDARY INTEGRAL & SINGLE-POLE EVALUATION

/-- Rectangular boundary integral matching Mathlib's sign convention in
    `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) - (∫ x : ℝ in x₁..x₂, f ((x : ℂ) + (y₂ : ℂ) * Complex.I)) +
  Complex.I • (∫ y : ℝ in y₁..y₂, f ((x₂ : ℂ) + (y : ℂ) * Complex.I)) - Complex.I • (∫ y : ℝ in y₁..y₂, f ((x₁ : ℂ) + (y : ℂ) * Complex.I))

private def RectEdgeIntegrable (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₁ : ℂ) * Complex.I)) volume x₁ x₂ ∧
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (y₂ : ℂ) * Complex.I)) volume x₁ x₂ ∧
  IntervalIntegrable (fun y : ℝ => f ((x₂ : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂ ∧
  IntervalIntegrable (fun y : ℝ => f ((x₁ : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂

private lemma bdry_eq_of_mem_diff {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ}
    (hz : z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ \ (Set.Ioo x₁ x₂ ×ℂ Set.Ioo y₁ y₂)) :
    z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂ := by
  by_contra hnone; push Not at hnone
  exact hz.2 ⟨⟨lt_of_le_of_ne hz.1.1.1 hnone.1.symm, lt_of_le_of_ne hz.1.1.2 hnone.2.1⟩,
    ⟨lt_of_le_of_ne hz.1.2.1 hnone.2.2.1.symm, lt_of_le_of_ne hz.1.2.2 hnone.2.2.2⟩⟩

private lemma rectEdgeIntegrable_of_bdry {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hf : ContinuousOn f (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ \ (Set.Ioo x₁ x₂ ×ℂ Set.Ioo y₁ y₂))) :
    RectEdgeIntegrable f x₁ x₂ y₁ y₂ := ⟨
  (hf.comp (continuous_ofReal.add continuous_const).continuousOn fun _ hm =>
    ⟨⟨by rw [Set.uIcc_of_le hx.le] at hm; simpa using hm, by simpa using Set.left_mem_Icc.mpr hy.le⟩, fun h => by have := h.2.1; simp at this⟩).intervalIntegrable,
  (hf.comp (continuous_ofReal.add continuous_const).continuousOn fun _ hm =>
    ⟨⟨by rw [Set.uIcc_of_le hx.le] at hm; simpa using hm, by simpa using Set.right_mem_Icc.mpr hy.le⟩, fun h => by have := h.2.2; simp at this⟩).intervalIntegrable,
  (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun _ hm =>
    ⟨⟨by simpa using Set.right_mem_Icc.mpr hx.le, by rw [Set.uIcc_of_le hy.le] at hm; simpa using hm⟩, fun h => by have := h.1.2; simp at this⟩).intervalIntegrable,
  (hf.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn fun _ hm =>
    ⟨⟨by simpa using Set.left_mem_Icc.mpr hx.le, by rw [Set.uIcc_of_le hy.le] at hm; simpa using hm⟩, fun h => by have := h.1.1; simp at this⟩).intervalIntegrable⟩

private lemma rectEdgeIntegrable_of_continuousOn {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂)
    (hy : y₁ < y₂) (hc : ContinuousOn f (Set.uIcc x₁ x₂ ×ℂ Set.uIcc y₁ y₂)) : RectEdgeIntegrable f x₁ x₂ y₁ y₂ :=
  rectEdgeIntegrable_of_bdry hx hy (by rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le] at hc; exact hc.mono Set.sdiff_subset)

private lemma rectEdgeIntegrable_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hf : RectEdgeIntegrable f x₁ x₂ y₁ y₂)
    (hg : RectEdgeIntegrable g x₁ x₂ y₁ y₂) : RectEdgeIntegrable (fun z => f z + g z) x₁ x₂ y₁ y₂ :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩
private lemma rectEdgeIntegrable_const_mul {f : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (c : ℂ) (hf : RectEdgeIntegrable f x₁ x₂ y₁ y₂) :
    RectEdgeIntegrable (fun z => c * f z) x₁ x₂ y₁ y₂ := ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩
private lemma rectEdgeIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {x₁ x₂ y₁ y₂ : ℝ}
    (hf : ∀ i ∈ s, RectEdgeIntegrable (f i) x₁ x₂ y₁ y₂) : RectEdgeIntegrable (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ := by
  induction s using Finset.induction_on with
  | empty => simp [RectEdgeIntegrable]
  | @insert a t ha ih => simpa [Finset.sum_insert ha] using rectEdgeIntegrable_add (hf a (Finset.mem_insert_self a t)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma rectBoundaryIntegral_add {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hf : RectEdgeIntegrable f x₁ x₂ y₁ y₂) (hg : RectEdgeIntegrable g x₁ x₂ y₁ y₂) :
    rectBoundaryIntegral (fun z => f z + g z) x₁ x₂ y₁ y₂ = rectBoundaryIntegral f x₁ x₂ y₁ y₂ + rectBoundaryIntegral g x₁ x₂ y₁ y₂ := by
  unfold rectBoundaryIntegral; rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2, smul_add, smul_add]; ring
private lemma rectBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) :
    rectBoundaryIntegral (fun z => c * f z) x₁ x₂ y₁ y₂ = c * rectBoundaryIntegral f x₁ x₂ y₁ y₂ := by
  unfold rectBoundaryIntegral; simp_rw [intervalIntegral.integral_const_mul, smul_eq_mul]; ring
private lemma rectBoundaryIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {x₁ x₂ y₁ y₂ : ℝ} (hf : ∀ i ∈ s, RectEdgeIntegrable (f i) x₁ x₂ y₁ y₂) :
    rectBoundaryIntegral (fun z => ∑ i ∈ s, f i z) x₁ x₂ y₁ y₂ = ∑ i ∈ s, rectBoundaryIntegral (f i) x₁ x₂ y₁ y₂ := by
  induction s using Finset.induction_on with
  | empty => simp [rectBoundaryIntegral]
  | @insert a t ha ih => have hfs := fun i hi => hf i (Finset.mem_insert_of_mem hi); simp_rw [Finset.sum_insert ha]
                         rw [rectBoundaryIntegral_add (hf a (Finset.mem_insert_self a t)) (rectEdgeIntegrable_finset_sum t f hfs), ih hfs]

private lemma rectBoundaryIntegral_congr {f g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (h : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂, (z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂) → f z = g z) :
    rectBoundaryIntegral f x₁ x₂ y₁ y₂ = rectBoundaryIntegral g x₁ x₂ y₁ y₂ := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_congr (fun _ hm => h _ ⟨by rw [Set.uIcc_of_le hx] at hm; simpa using hm, by simpa using Set.left_mem_Icc.mpr hy⟩ (Or.inr (Or.inr (Or.inl (by simp))))),
    intervalIntegral.integral_congr (fun _ hm => h _ ⟨by rw [Set.uIcc_of_le hx] at hm; simpa using hm, by simpa using Set.right_mem_Icc.mpr hy⟩ (Or.inr (Or.inr (Or.inr (by simp))))),
    intervalIntegral.integral_congr (fun _ hm => h _ ⟨by simpa using Set.right_mem_Icc.mpr hx, by rw [Set.uIcc_of_le hy] at hm; simpa using hm⟩ (Or.inr (Or.inl (by simp)))),
    intervalIntegral.integral_congr (fun _ hm => h _ ⟨by simpa using Set.left_mem_Icc.mpr hx, by rw [Set.uIcc_of_le hy] at hm; simpa using hm⟩ (Or.inl (by simp)))]

private lemma inv_ofReal_add_ofReal_mul_I (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    ((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
      ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + ((-(b / (a ^ 2 + b ^ 2)) : ℝ) : ℂ) * Complex.I := by
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hab
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    ((a : ℂ) + (b : ℂ) * Complex.I) * (((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) + ((-(b / (a ^ 2 + b ^ 2)) : ℝ) : ℂ) * Complex.I)
      = ((a : ℂ) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
          push_cast; field_simp [hc]; ring
    _ = 1 := by rw [Complex.I_sq]; field_simp [hc]; ring

private lemma integral_shift_inv_ofReal_add_I (a b u₀ c sgn : ℝ) (hc : c ≠ 0) :
    (∫ t : ℝ in a..b, (((t - u₀) / ((t - u₀) ^ 2 + c ^ 2) : ℝ) : ℂ) + ((sgn * (c / ((t - u₀) ^ 2 + c ^ 2)) : ℝ) : ℂ) * Complex.I) =
      (((Real.log (c ^ 2 + (b - u₀) ^ 2) - Real.log (c ^ 2 + (a - u₀) ^ 2)) / 2 : ℝ) : ℂ) +
      ((sgn * (Real.arctan ((b - u₀) / c) - Real.arctan ((a - u₀) / c)) : ℝ) : ℂ) * Complex.I := by
  have hden : ∀ t : ℝ, (t - u₀) ^ 2 + c ^ 2 ≠ 0 := fun _ => ne_of_gt (by positivity)
  rw [intervalIntegral.integral_add
      (f := fun t : ℝ => (((t - u₀) / ((t - u₀) ^ 2 + c ^ 2) : ℝ) : ℂ))
      (g := fun t : ℝ => ((sgn * (c / ((t - u₀) ^ 2 + c ^ 2)) : ℝ) : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div (by fun_prop) hden)).intervalIntegrable _ _)
      (((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.div (by fun_prop) hden))).mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h1 : (∫ t : ℝ in a..b, (t - u₀) / ((t - u₀) ^ 2 + c ^ 2)) = (Real.log (c ^ 2 + (b - u₀) ^ 2) - Real.log (c ^ 2 + (a - u₀) ^ 2)) / 2 := by
    have hd1 : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => Real.log (c ^ 2 + (s - u₀) ^ 2) / 2) ((t - u₀) / ((t - u₀) ^ 2 + c ^ 2)) t := fun t _ => by
      have hpos : c ^ 2 + (t - u₀) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)).ne'
      have hg1 : HasDerivAt (fun s : ℝ => c ^ 2 + (s - u₀) ^ 2) (2 * (t - u₀)) t :=
        ((((hasDerivAt_id t).sub_const u₀).pow 2).const_add (c ^ 2)).congr_deriv (by simp)
      exact ((hg1.log hpos).div_const 2).congr_deriv (by field_simp [hpos, hden t]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (((continuous_id.sub continuous_const).div (by fun_prop) hden).intervalIntegrable _ _)]; ring
  have h2 : (∫ t : ℝ in a..b, sgn * (c / ((t - u₀) ^ 2 + c ^ 2))) = sgn * (Real.arctan ((b - u₀) / c) - Real.arctan ((a - u₀) / c)) := by
    rw [intervalIntegral.integral_const_mul]
    have hd2 : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => Real.arctan ((s - u₀) / c)) (c / ((t - u₀) ^ 2 + c ^ 2)) t := fun t _ => by
      have hg2 : HasDerivAt (fun s : ℝ => (s - u₀) / c) (1 / c) t := ((hasDerivAt_id t).sub_const u₀).div_const c
      exact hg2.arctan.congr_deriv (by rw [div_pow, one_add_div (pow_ne_zero 2 hc)]; field_simp [hc, hden t]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 ((continuous_const.div (by fun_prop) hden).intervalIntegrable _ _)]
  rw [h1, h2]

private lemma horiz_inv_sub_integral {x₁ x₂ x₀ y y₀ : ℝ} (hy : y ≠ y₀) :
    (∫ x : ℝ in x₁..x₂, ((x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      (((Real.log ((y - y₀) ^ 2 + (x₂ - x₀) ^ 2) - Real.log ((y - y₀) ^ 2 + (x₁ - x₀) ^ 2)) / 2 : ℝ) : ℂ) -
      ((Real.arctan ((x₂ - x₀) / (y - y₀)) - Real.arctan ((x₁ - x₀) / (y - y₀)) : ℝ) : ℂ) * Complex.I := by
  have hcongr : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹ =
      (((x - x₀) / ((x - x₀) ^ 2 + (y - y₀) ^ 2) : ℝ) : ℂ) + (((-1 : ℝ) * ((y - y₀) / ((x - x₀) ^ 2 + (y - y₀) ^ 2)) : ℝ) : ℂ) * Complex.I := fun x => by
    rw [show (x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) = ((x - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      inv_ofReal_add_ofReal_mul_I (x - x₀) (y - y₀) (ne_of_gt (by have := sub_ne_zero.mpr hy; positivity))]; push_cast; ring
  simp_rw [hcongr]; rw [integral_shift_inv_ofReal_add_I x₁ x₂ x₀ (y - y₀) (-1) (sub_ne_zero.mpr hy)]; push_cast; ring
private lemma vert_inv_sub_integral {x x₀ y₁ y₂ y₀ : ℝ} (hx : x ≠ x₀) :
    Complex.I • (∫ y : ℝ in y₁..y₂, ((x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) =
      (((Real.log ((x - x₀) ^ 2 + (y₂ - y₀) ^ 2) - Real.log ((x - x₀) ^ 2 + (y₁ - y₀) ^ 2)) / 2 : ℝ) : ℂ) +
      ((Real.arctan ((y₂ - y₀) / (x - x₀)) - Real.arctan ((y₁ - y₀) / (x - x₀)) : ℝ) : ℂ) * Complex.I := by
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  have hcongr : ∀ y : ℝ, Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹ =
      (((y - y₀) / ((y - y₀) ^ 2 + (x - x₀) ^ 2) : ℝ) : ℂ) + (((1 : ℝ) * ((x - x₀) / ((y - y₀) ^ 2 + (x - x₀) ^ 2)) : ℝ) : ℂ) * Complex.I := fun y => by
    rw [show (x : ℂ) + (y : ℂ) * Complex.I - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) = ((x - x₀ : ℝ) : ℂ) + ((y - y₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      inv_ofReal_add_ofReal_mul_I (x - x₀) (y - y₀) (ne_of_gt (by have := sub_ne_zero.mpr hx; positivity))]; apply Complex.ext <;> simp <;> ring
  simp_rw [hcongr]; rw [integral_shift_inv_ofReal_add_I y₁ y₂ y₀ (x - x₀) 1 (sub_ne_zero.mpr hx)]; simp
/-- **Single-Pole Rectangular Boundary Integral (`2πi` via 1D FTC & `arctan` Inversion):** -/
theorem rectBoundaryIntegral_inv_sub {x₁ x₂ y₁ y₂ x₀ y₀ : ℝ}
    (hx₁ : x₁ < x₀) (hx₂ : x₀ < x₂) (hy₁ : y₁ < y₀) (hy₂ : y₀ < y₂) :
    rectBoundaryIntegral (fun z => (z - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) x₁ x₂ y₁ y₂ =
      2 * (Real.pi : ℂ) * Complex.I := by
  unfold rectBoundaryIntegral
  rw [horiz_inv_sub_integral hy₁.ne, horiz_inv_sub_integral hy₂.ne', vert_inv_sub_integral hx₂.ne', vert_inv_sub_integral hx₁.ne]
  set a₁ := x₁ - x₀; set a₂ := x₂ - x₀; set b₁ := y₁ - y₀; set b₂ := y₂ - y₀
  have ha₁ : a₁ < 0 := sub_neg.mpr hx₁; have ha₂ : 0 < a₂ := sub_pos.mpr hx₂
  have hb₁ : b₁ < 0 := sub_neg.mpr hy₁; have hb₂ : 0 < b₂ := sub_pos.mpr hy₂
  rw [show 2 * (Real.pi : ℂ) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    rw [add_comm (b₁ ^ 2) (a₂ ^ 2), add_comm (b₁ ^ 2) (a₁ ^ 2), add_comm (b₂ ^ 2) (a₂ ^ 2), add_comm (b₂ ^ 2) (a₁ ^ 2)]; ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → Real.arctan (u / v) + Real.arctan (v / u) = Real.pi / 2 :=
      fun {u v} hu hv => by rw [show v / u = (u / v)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos hu hv)]; ring
    have hneg : ∀ {u v : ℝ}, u / v < 0 → Real.arctan (u / v) + Real.arctan (v / u) = -(Real.pi / 2) :=
      fun {u v} huv => by rw [show v / u = (u / v)⁻¹ by rw [inv_div], Real.arctan_inv_of_neg huv]; ring
    linarith [hpos ha₂ hb₂, hneg (div_neg_of_neg_of_pos ha₁ hb₂), hneg (div_neg_of_pos_of_neg ha₂ hb₁),
      show Real.arctan (a₁ / b₁) + Real.arctan (b₁ / a₁) = Real.pi / 2 by
        rw [show b₁ / a₁ = (a₁ / b₁)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha₁ hb₁)]; ring]

-- SECTION 2: ENTIRE ARGUMENT PRINCIPLE ON CLOSED RECTANGLES

private lemma rectEdgeIntegrable_inv_sub_of_mem_Ioo {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    {ρ : ℂ} (hρ : x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂) :
    RectEdgeIntegrable (fun z => (z - ρ)⁻¹) x₁ x₂ y₁ y₂ :=
  rectEdgeIntegrable_of_bdry hx hy <| (continuous_id.sub continuous_const).continuousOn.inv₀ fun z hz h0 => by
    have hzr := congrArg Complex.re (sub_eq_zero.mp h0); have hzi := congrArg Complex.im (sub_eq_zero.mp h0)
    dsimp only [id_eq] at hzr hzi
    rcases bdry_eq_of_mem_diff hz with h | h | h | h <;> linarith

/-- **Finite-Rectangle Argument Principle for Entire Functions:** -/
theorem entire_logDeriv_mul_rectBoundaryIntegral {Ξ Ψ : ℂ → ℂ}
    (hΞ : Differentiable ℂ Ξ) (hΨ : Differentiable ℂ Ψ) (hΞ_ne : ∃ z₀ : ℂ, Ξ z₀ ≠ 0)
    {x₁ x₂ y₁ y₂ : ℝ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hbdry : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂,
      (z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂) → Ξ z ≠ 0) :
    ∃ Z_rect : Finset ℂ,
      (∀ ρ ∈ Z_rect, x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂ ∧ Ξ ρ = 0 ∧ 1 ≤ (analyticOrderAt Ξ ρ).toNat) ∧
      (∀ ρ : ℂ, x₁ < ρ.re → ρ.re < x₂ → y₁ < ρ.im → ρ.im < y₂ → Ξ ρ = 0 → ρ ∈ Z_rect) ∧
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        rectBoundaryIntegral (fun z => deriv Ξ z / Ξ z * Ψ z) x₁ x₂ y₁ y₂ =
          ∑ ρ ∈ Z_rect, ((analyticOrderAt Ξ ρ).toNat : ℂ) * Ψ ρ := by
  obtain ⟨z₀, hz₀_ne⟩ := hΞ_ne
  set R : ℝ := max ‖z₀‖ (max |x₁| |x₂| + max |y₁| |y₂|) + 2
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    have := le_max_left ‖z₀‖ (max |x₁| |x₂| + max |y₁| |y₂|); dsimp only [R]; linarith
  have hrect_ball : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂, z ∈ Metric.ball (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    have hre : |z.re| ≤ max |x₁| |x₂| := abs_le.mpr ⟨by linarith [neg_le_abs x₁, le_max_left |x₁| |x₂|, hz.1.1], by linarith [le_abs_self x₂, le_max_right |x₁| |x₂|, hz.1.2]⟩
    have him : |z.im| ≤ max |y₁| |y₂| := abs_le.mpr ⟨by linarith [neg_le_abs y₁, le_max_left |y₁| |y₂|, hz.2.1], by linarith [le_abs_self y₂, le_max_right |y₁| |y₂|, hz.2.2]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z, le_max_right ‖z₀‖ (max |x₁| |x₂| + max |y₁| |y₂|)]
  have hΞ_anU := analyticOnNhd_univ_iff_differentiable.mpr hΞ; have hΞ_anR : AnalyticOnNhd ℂ Ξ (Metric.ball 0 R) := hΞ_anU.mono (Set.subset_univ _)
  set D := MeromorphicOn.divisor Ξ (Metric.ball 0 R)
  have hD_fin : D.support.Finite := (hΞ_anU.mono (Set.subset_univ _)).meromorphicOn.divisor_ball_support_finite
  have hD_nn : ∀ u : ℂ, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hΞ_anR u
  have hord_ne_top : ∀ u : Metric.ball (0 : ℂ) R, meromorphicOrderAt Ξ u ≠ ⊤ := fun ⟨u, hu⟩ => by
    have hord0 : analyticOrderAt Ξ z₀ ≠ ⊤ := by rw [(hΞ_anR z₀ hz₀_ball).analyticOrderAt_eq_zero.mpr hz₀_ne]; exact WithTop.coe_ne_top
    rw [(hΞ_anR u hu).meromorphicOrderAt_eq]; simpa using AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hΞ_anR (convex_ball 0 R).isPreconnected hz₀_ball hu hord0
  obtain ⟨h_nz, h_nz_an, h_nz_ne, h_codis⟩ := hΞ_anR.meromorphicOn.extract_zeros_poles hord_ne_top hD_fin
  set Z_all : Finset ℂ := hD_fin.toFinset
  have h_finprod_eq : ∀ z : ℂ, (∏ᶠ u, (fun w => w - u) ^ D u) z = ∏ u ∈ Z_all, (z - u) ^ (D u).toNat := fun z => by
    rw [finprod_eq_prod_of_mulSupport_subset _ (fun u hu => by rw [Function.FactorizedRational.mulSupport] at hu; exact hD_fin.mem_toFinset.mpr hu), Finset.prod_apply]
    exact Finset.prod_congr rfl fun u _ => (congrArg ((z - u) ^ ·) (Int.toNat_of_nonneg (hD_nn u)).symm).trans (zpow_natCast _ _)
  have h_eq_ball : ∀ z ∈ Metric.ball (0 : ℂ) R, Ξ z = (∏ u ∈ Z_all, (z - u) ^ (D u).toNat) * h_nz z := fun z hz => by
    have h_rhs : ContinuousOn (fun w => (∏ u ∈ Z_all, (w - u) ^ (D u).toNat) * h_nz w) (Metric.ball 0 R) :=
      ((continuous_finsetProd _ fun _ _ => (continuous_id.sub continuous_const).pow _).continuousOn).mul h_nz_an.continuousOn
    exact tendsto_nhds_unique_of_eventuallyEq
      (((hΞ_anR.continuousOn z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
      (((h_rhs z hz).continuousAt (Metric.isOpen_ball.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp h_codis z hz, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz)] with w hw hwm
          have hww : Ξ w = (∏ᶠ u, (fun x => x - u) ^ D u) w * h_nz w := hw hwm; rwa [h_finprod_eq w] at hww)
  have hord_ball : ∀ u ∈ Metric.ball (0 : ℂ) R, (D u).toNat = (analyticOrderAt Ξ u).toNat := fun u hu => by
    have hnt := hord_ne_top ⟨u, hu⟩; rw [(hΞ_anR u hu).meromorphicOrderAt_eq] at hnt
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt); rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hΞ_anR hu, ← hm]; simp
  have hZ_all_zero : ∀ u ∈ Z_all, Ξ u = 0 ∧ 1 ≤ (analyticOrderAt Ξ u).toNat := fun u hu => by
    have huR := D.supportWithinDomain (hD_fin.mem_toFinset.mp hu); have hDu_ne : D u ≠ 0 := hD_fin.mem_toFinset.mp hu
    refine ⟨by by_contra hne; exact hDu_ne (by rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hΞ_anR huR, (hΞ_anR u huR).analyticOrderAt_eq_zero.mpr hne]; simp), ?_⟩
    have hpos : 0 < (D u).toNat := by by_contra h0; have := Int.toNat_of_nonneg (hD_nn u); rw [Nat.eq_zero_of_not_pos h0] at this; exact hDu_ne this.symm
    rwa [← hord_ball u huR]
  set Z_rect := Z_all.filter (fun ρ => x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂)
  set Z_out := Z_all.filter (fun ρ => ¬(x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂))
  have hZ_out_not_rect : ∀ ρ ∈ Z_out, ρ ∉ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ := fun ρ hρ hm =>
    hbdry ρ hm (bdry_eq_of_mem_diff ⟨hm, fun h => (Finset.mem_filter.mp hρ).2 ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩)
      (hZ_all_zero ρ (Finset.mem_filter.mp hρ).1).1
  have hZ_rect_props : ∀ ρ ∈ Z_rect, x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂ ∧ Ξ ρ = 0 ∧ 1 ≤ (analyticOrderAt Ξ ρ).toNat :=
    fun ρ hρ => let hm := Finset.mem_filter.mp hρ; ⟨hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hZ_all_zero ρ hm.1⟩
  have hZ_rect_mem : ∀ ρ : ℂ, x₁ < ρ.re → ρ.re < x₂ → y₁ < ρ.im → ρ.im < y₂ → Ξ ρ = 0 → ρ ∈ Z_rect :=
    fun ρ hx1 hx2 hy1 hy2 hΞρ => Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr (by
      have hρR := hrect_ball ρ ⟨⟨hx1.le, hx2.le⟩, ⟨hy1.le, hy2.le⟩⟩; have hnt := hord_ne_top ⟨ρ, hρR⟩; rw [(hΞ_anR ρ hρR).meromorphicOrderAt_eq] at hnt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (by simpa using hnt)
      have hm0 : m ≠ 0 := fun h => ((hΞ_anR ρ hρR).analyticOrderAt_eq_zero.mp (by rw [← hm, h]; rfl)) hΞρ
      rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hΞ_anR hρR, ← hm]; simpa using hm0), hx1, hx2, hy1, hy2⟩
  set R_err : ℂ → ℂ := fun z => (∑ ρ ∈ Z_rect, ((D ρ).toNat : ℂ) * dslope Ψ ρ z) +
    (∑ ρ ∈ Z_out, ((D ρ).toNat : ℂ) * Ψ z * (z - ρ)⁻¹) + (deriv h_nz z / h_nz z) * Ψ z
  have hR_err_diff : DifferentiableOn ℂ R_err (Set.uIcc x₁ x₂ ×ℂ Set.uIcc y₁ y₂) := by
    rw [Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le]; intro z hz; have hzR := hrect_ball z hz
    exact ((((DifferentiableAt.fun_sum fun ρ _ => (differentiableAt_const _).mul
      (((differentiableOn_dslope Filter.univ_mem).mpr hΨ.differentiableOn z trivial).differentiableAt Filter.univ_mem)).add
      (DifferentiableAt.fun_sum fun ρ hρ => ((differentiableAt_const _).mul (hΨ z)).mul
        (((differentiableAt_id.sub (differentiableAt_const ρ) : DifferentiableAt ℂ (fun w => w - ρ) z).inv
          (sub_ne_zero.mpr fun h : z = ρ => hZ_out_not_rect ρ hρ (h ▸ hz)))))).add
      (((h_nz_an.deriv z hzR).differentiableAt.div (h_nz_an z hzR).differentiableAt (h_nz_ne ⟨z, hzR⟩)).mul (hΨ z)))).differentiableWithinAt
  have hR_err_zero : rectBoundaryIntegral R_err x₁ x₂ y₁ y₂ = 0 := by
    simpa [rectBoundaryIntegral] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      R_err ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) (by simpa using hR_err_diff)
  have hlogDeriv_split : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂, (z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂) →
      deriv Ξ z / Ξ z * Ψ z = (∑ ρ ∈ Z_rect, ((D ρ).toNat : ℂ) * Ψ ρ * (z - ρ)⁻¹) + R_err z := fun z hz hbd => by
    have hzR := hrect_ball z hz
    have hnot_rect : z ∉ Z_rect := fun hm => by have hp := (Finset.mem_filter.mp hm).2; rcases hbd with h|h|h|h <;> linarith
    have hnot_all : z ∉ Z_all := fun hm => if hc : x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂
      then hnot_rect (Finset.mem_filter.mpr ⟨hm, hc⟩) else hZ_out_not_rect z (Finset.mem_filter.mpr ⟨hm, hc⟩) hz
    have hfac_ne : ∀ u ∈ Z_all, (z - u) ^ (D u).toNat ≠ 0 := fun u hu => pow_ne_zero _ (sub_ne_zero.mpr fun h => hnot_all (h ▸ hu))
    have hfac_diff : ∀ u ∈ Z_all, DifferentiableAt ℂ (fun w => (w - u) ^ (D u).toNat) z := fun u _ => (differentiableAt_id.sub (differentiableAt_const u)).pow _
    have hld : deriv Ξ z / Ξ z = (∑ u ∈ Z_all, ((D u).toNat : ℂ) * (z - u)⁻¹) + deriv h_nz z / h_nz z := by
      have hprod_eq : (fun a : ℂ => ∏ u ∈ Z_all, (a - u) ^ (D u).toNat) = ∏ u ∈ Z_all, fun w => (w - u) ^ (D u).toNat :=
        funext fun a => by simp [Finset.prod_apply]
      change logDeriv Ξ z = _
      rw [(logDeriv_congr_nhds (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzR) h_eq_ball)).eq_of_nhds,
        logDeriv_fun_mul (f := fun a : ℂ => ∏ u ∈ Z_all, (a - u) ^ (D u).toNat) (g := h_nz) z
          (Finset.prod_ne_zero_iff.mpr hfac_ne) (h_nz_ne ⟨z, hzR⟩)
          (by rw [hprod_eq]; exact DifferentiableAt.finsetProd hfac_diff) (h_nz_an z hzR).differentiableAt,
        logDeriv_fun_prod (f := fun u (a : ℂ) => (a - u) ^ (D u).toNat) hfac_ne hfac_diff]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [logDeriv_fun_pow (show DifferentiableAt ℂ (fun a : ℂ => a - u) z by fun_prop) (D u).toNat,
        logDeriv_apply, ((hasDerivAt_id' z).sub_const u).deriv, one_div]
    have hunion : Z_rect ∪ Z_out = Z_all := by
      ext u; simp only [Z_rect, Z_out, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim (·.1) (·.1), fun hu => by by_cases hc : x₁ < u.re ∧ u.re < x₂ ∧ y₁ < u.im ∧ u.im < y₂ <;> [exact Or.inl ⟨hu, hc⟩; exact Or.inr ⟨hu, hc⟩]⟩
    have hrect_dslope : (∑ ρ ∈ Z_rect, ((D ρ).toNat : ℂ) * Ψ ρ * (z - ρ)⁻¹) + (∑ ρ ∈ Z_rect, ((D ρ).toNat : ℂ) * dslope Ψ ρ z) =
        ∑ ρ ∈ Z_rect, ((D ρ).toNat : ℂ) * Ψ z * (z - ρ)⁻¹ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hsl := sub_smul_dslope Ψ ρ z; rw [smul_eq_mul] at hsl
      have hzr : z - ρ ≠ 0 := sub_ne_zero.mpr fun heq => hnot_rect (heq ▸ hρ)
      calc ((D ρ).toNat : ℂ) * Ψ ρ * (z - ρ)⁻¹ + ((D ρ).toNat : ℂ) * dslope Ψ ρ z
          = ((D ρ).toNat : ℂ) * (Ψ ρ + (z - ρ) * dslope Ψ ρ z) * (z - ρ)⁻¹ := by
              field_simp [hzr]
        _ = ((D ρ).toNat : ℂ) * Ψ z * (z - ρ)⁻¹ := by
              rw [hsl]; ring
    rw [hld, add_mul, Finset.sum_mul, ← hunion, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    dsimp only [R_err]
    have hrw : ∀ s : Finset ℂ, (∑ ρ ∈ s, ((D ρ).toNat : ℂ) * (z - ρ)⁻¹ * Ψ z) = ∑ ρ ∈ s, ((D ρ).toNat : ℂ) * Ψ z * (z - ρ)⁻¹ :=
      fun s => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrw Z_rect, hrw Z_out, ← hrect_dslope]; ring
  have hterm_int : ∀ ρ ∈ Z_rect, RectEdgeIntegrable (fun z => ((D ρ).toNat : ℂ) * Ψ ρ * (z - ρ)⁻¹) x₁ x₂ y₁ y₂ :=
    fun ρ hρ => rectEdgeIntegrable_const_mul _ (rectEdgeIntegrable_inv_sub_of_mem_Ioo hx hy
      (let hp := hZ_rect_props ρ hρ; ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩))
  refine ⟨Z_rect, hZ_rect_props, hZ_rect_mem, ?_⟩
  rw [rectBoundaryIntegral_congr hx.le hy.le hlogDeriv_split,
    rectBoundaryIntegral_add (rectEdgeIntegrable_finset_sum Z_rect _ hterm_int) (rectEdgeIntegrable_of_continuousOn hx hy hR_err_diff.continuousOn),
    hR_err_zero, add_zero, rectBoundaryIntegral_finset_sum Z_rect _ hterm_int]
  have hpoles : ∀ ρ ∈ Z_rect, rectBoundaryIntegral (fun z => ((D ρ).toNat : ℂ) * Ψ ρ * (z - ρ)⁻¹) x₁ x₂ y₁ y₂ =
      ((analyticOrderAt Ξ ρ).toNat : ℂ) * Ψ ρ * (2 * (Real.pi : ℂ) * Complex.I) := fun ρ hρ => by
    have hp := hZ_rect_props ρ hρ
    rw [rectBoundaryIntegral_const_mul, hord_ball ρ (hrect_ball ρ ⟨⟨hp.1.le, hp.2.1.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.1.le⟩⟩)]
    conv_lhs => rhs; rw [show (fun z => (z - ρ)⁻¹) = fun z => (z - ((ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I))⁻¹ by funext z; rw [Complex.re_add_im]]
    rw [rectBoundaryIntegral_inv_sub hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1]
  rw [Finset.sum_congr rfl hpoles, ← Finset.sum_mul, mul_comm _ (2 * (Real.pi : ℂ) * Complex.I), ← mul_assoc,
    one_div_mul_cancel (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero), one_mul]

-- SECTION 3: SPECIALIZATION TO `ζ` (`xiZeta`) & PRIMITIVE `completedLFunction χ`

private lemma differentiableAt_gammaℝ_add {s a : ℂ} (hre : 0 < (s + a).re) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + a)) s := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnot_neg : ∀ m : ℕ, (s + a) / 2 ≠ -(m : ℂ) := fun m hm => by
    have h1 : (s.re + a.re) / 2 = -(m : ℝ) := by simpa [Complex.div_ofNat_re, Complex.add_re] using congrArg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m, show 0 < s.re + a.re by simpa [Complex.add_re] using hre]
  rw [show (fun z : ℂ => Complex.Gammaℝ (z + a)) = fun z => (Real.pi : ℂ) ^ (-(z + a) / 2) * Complex.Gamma ((z + a) / 2) from
    funext fun _ => Complex.Gammaℝ_def _]
  exact ((((differentiableAt_id.add (differentiableAt_const _)).neg.div_const 2).const_cpow (Or.inl hpi_ne)).mul
    ((Complex.differentiableAt_Gamma _ hnot_neg).comp s ((differentiableAt_id.add (differentiableAt_const _)).div_const 2)))

/-- Entire completed Riemann Xi function `Ξ_ζ(s) = 2 * completedXiAbsorber (s * (1 - s))`. -/
noncomputable def xiZeta (s : ℂ) : ℂ := 2 * completedXiAbsorber (s * (1 - s))
theorem differentiable_xiZeta : Differentiable ℂ xiZeta :=
  ((completedAbsorbers_entire (q := 1) le_rfl .even0 (χ := fun _ => (0 : ℤ)) rfl ⟨0, fun _ => by norm_num⟩).1.comp
    (differentiable_id.mul ((differentiable_const 1).sub differentiable_id))).const_mul 2
theorem xiZeta_zero_and_one : xiZeta 0 = 1 ∧ xiZeta 1 = 1 := by
  unfold xiZeta
  rw [show (0 : ℂ) * (1 - 0) = 0 * (1 - 0) from rfl, completedXiAbsorber_eq_completedRiemannZeta₀ 0,
    show (1 : ℂ) * (1 - 1) = 1 * (1 - 1) from rfl, completedXiAbsorber_eq_completedRiemannZeta₀ 1]
  constructor <;> ring
theorem xiZeta_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  unfold xiZeta; rw [completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]; ring

theorem logDeriv_xiZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hz : completedRiemannZeta s ≠ 0) :
    deriv xiZeta s / xiZeta s = 1 / s + 1 / (s - 1) + deriv completedRiemannZeta s / completedRiemannZeta s := by
  have hev : xiZeta =ᶠ[𝓝 s] fun z : ℂ => (z * (z - 1)) * completedRiemannZeta z := by
    filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hs0, hs1⟩] with z hz; exact xiZeta_eq_mul_completedRiemannZeta hz.1 hz.2
  have hs1_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hprod_ne : s * (s - 1) ≠ 0 := mul_ne_zero hs0 hs1_ne
  have hdm : deriv (fun z : ℂ => z - 1) s = 1 := by simp
  change logDeriv xiZeta s = _
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1)) (g := completedRiemannZeta) s hprod_ne hz
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))) (differentiableAt_completedZeta hs0 hs1),
    logDeriv_fun_mul (f := fun z : ℂ => z) (g := fun z : ℂ => z - 1) s hs0 hs1_ne
      differentiableAt_id (differentiableAt_id.sub (differentiableAt_const 1)),
    logDeriv_apply, deriv_id'', one_div, logDeriv_apply, hdm, one_div, logDeriv_apply]

theorem logDeriv_completedRiemannZeta_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (_hz : completedRiemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta (1 - s) = -logDeriv completedRiemannZeta s := by
  have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) s := ((hasDerivAt_id s).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hcomp : logDeriv (fun z : ℂ => completedRiemannZeta (1 - z)) s = -logDeriv completedRiemannZeta (1 - s) := by
    change logDeriv (completedRiemannZeta ∘ fun z => 1 - z) s = _
    rw [logDeriv_comp (differentiableAt_completedZeta (sub_ne_zero.mpr hs1.symm) (fun h => hs0 (by linear_combination -h))) hd.differentiableAt, hd.deriv]; ring
  have hLHS : logDeriv (fun z : ℂ => completedRiemannZeta (1 - z)) s = logDeriv completedRiemannZeta s :=
    (logDeriv_congr_nhds (Filter.Eventually.of_forall completedRiemannZeta_one_sub)).eq_of_nhds
  rw [hLHS] at hcomp; rw [hcomp]; ring

theorem logDeriv_completedRiemannZeta_eq_zeta_add_gamma {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv completedRiemannZeta s = logDeriv riemannZeta s + logDeriv Complex.Gammaℝ s := by
  have hev : completedRiemannZeta =ᶠ[𝓝 s] fun z : ℂ => riemannZeta z * Complex.Gammaℝ z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with z hz_re
    rw [riemannZeta_def_of_ne_zero (fun h => by rw [h, Complex.zero_re] at hz_re; linarith), div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hz_re)]
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_fun_mul s hz (Complex.Gammaℝ_ne_zero_of_re_pos hre) (differentiableAt_riemannZeta hs1)
      (by simpa using differentiableAt_gammaℝ_add (s := s) (a := 0) (by simpa using hre))]

/-- **Pole-Peeling for `completedRiemannZeta` on `[x₁, x₂] × [y₁, y₂]` (`x₁ < 0 < 1 < x₂`, `y₁ < 0 < y₂`):** -/
theorem zeta_logDeriv_rectBoundaryIntegral_pole_peel {Ψ : ℂ → ℂ} (hΨ : Differentiable ℂ Ψ)
    {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : x₁ < 0) (hx₂ : 1 < x₂) (hy₁ : y₁ < 0) (hy₂ : 0 < y₂)
    (hbdry : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂, (z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂) → xiZeta z ≠ 0) :
    ∃ Z_rect : Finset ℂ,
      (∀ ρ ∈ Z_rect, x₁ < ρ.re ∧ ρ.re < x₂ ∧ y₁ < ρ.im ∧ ρ.im < y₂ ∧ xiZeta ρ = 0 ∧ 1 ≤ (analyticOrderAt xiZeta ρ).toNat) ∧
      (∀ ρ : ℂ, x₁ < ρ.re → ρ.re < x₂ → y₁ < ρ.im → ρ.im < y₂ → xiZeta ρ = 0 → ρ ∈ Z_rect) ∧
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        rectBoundaryIntegral (fun z => deriv completedRiemannZeta z / completedRiemannZeta z * Ψ z) x₁ x₂ y₁ y₂ =
        (∑ ρ ∈ Z_rect, ((analyticOrderAt xiZeta ρ).toNat : ℂ) * Ψ ρ) - Ψ 0 - Ψ 1 := by
  have hx : x₁ < x₂ := by linarith
  have hy : y₁ < y₂ := by linarith
  obtain ⟨Z_rect, hZp, hZm, hZint⟩ := entire_logDeriv_mul_rectBoundaryIntegral differentiable_xiZeta hΨ
    ⟨0, by rw [xiZeta_zero_and_one.1]; exact one_ne_zero⟩ hx hy hbdry
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  set polePart : ℂ → ℂ := fun z => Ψ 0 * (z - 0)⁻¹ + Ψ 1 * (z - 1)⁻¹ + (dslope Ψ 0 z + dslope Ψ 1 z)
  have hbd_eq : ∀ z ∈ Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂, (z.re = x₁ ∨ z.re = x₂ ∨ z.im = y₁ ∨ z.im = y₂) →
      deriv xiZeta z / xiZeta z * Ψ z = polePart z + deriv completedRiemannZeta z / completedRiemannZeta z * Ψ z := fun z hzm hbd => by
    have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re, Complex.zero_im] at hbd; rcases hbd with h1|h1|h1|h1 <;> linarith
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re, Complex.one_im] at hbd; rcases hbd with h1|h1|h1|h1 <;> linarith
    rw [logDeriv_xiZeta_eq hz0 hz1 (fun hc => hbdry z hzm hbd (by rw [xiZeta_eq_mul_completedRiemannZeta hz0 hz1, hc, mul_zero]))]
    have hsl0 : (1 / z) * Ψ z = Ψ 0 * (z - 0)⁻¹ + dslope Ψ 0 z := by
      have h := sub_smul_dslope Ψ 0 z; simp only [sub_zero, smul_eq_mul] at h
      calc (1 / z) * Ψ z = (Ψ 0 + z * dslope Ψ 0 z) / z := by rw [show Ψ z = Ψ 0 + z * dslope Ψ 0 z by linear_combination -h]; ring
        _ = Ψ 0 * (z - 0)⁻¹ + dslope Ψ 0 z := by field_simp [hz0]; ring
    have hsl1 : (1 / (z - 1)) * Ψ z = Ψ 1 * (z - 1)⁻¹ + dslope Ψ 1 z := by
      have h := sub_smul_dslope Ψ 1 z; rw [smul_eq_mul] at h
      calc (1 / (z - 1)) * Ψ z = (Ψ 1 + (z - 1) * dslope Ψ 1 z) / (z - 1) := by
            rw [show Ψ z = Ψ 1 + (z - 1) * dslope Ψ 1 z by linear_combination -h]; ring
        _ = Ψ 1 * (z - 1)⁻¹ + dslope Ψ 1 z := by field_simp [sub_ne_zero.mpr hz1]
    dsimp only [polePart]; linear_combination hsl0 + hsl1
  have hdsl_diff : DifferentiableOn ℂ (fun z => dslope Ψ 0 z + dslope Ψ 1 z) (Set.uIcc x₁ x₂ ×ℂ Set.uIcc y₁ y₂) :=
    fun z _ => (((differentiableOn_dslope Filter.univ_mem).mpr hΨ.differentiableOn z trivial).differentiableAt Filter.univ_mem |>.add
      (((differentiableOn_dslope Filter.univ_mem).mpr hΨ.differentiableOn z trivial).differentiableAt Filter.univ_mem)).differentiableWithinAt
  have hdsl_zero : rectBoundaryIntegral (fun z => dslope Ψ 0 z + dslope Ψ 1 z) x₁ x₂ y₁ y₂ = 0 := by
    simpa [rectBoundaryIntegral] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => dslope Ψ 0 z + dslope Ψ 1 z) ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) (by simpa using hdsl_diff)
  have hp0_int := rectEdgeIntegrable_const_mul (Ψ 0) (rectEdgeIntegrable_inv_sub_of_mem_Ioo hx hy (ρ := 0) ⟨by simpa using hx₁, by simpa using (by linarith : (0 : ℝ) < x₂), by simpa using hy₁, by simpa using hy₂⟩)
  have hp1_int := rectEdgeIntegrable_const_mul (Ψ 1) (rectEdgeIntegrable_inv_sub_of_mem_Ioo hx hy (ρ := 1) ⟨by simpa using (by linarith : x₁ < 1), by simpa using hx₂, by simpa using hy₁, by simpa using hy₂⟩)
  have hdsl_c : ContinuousOn (fun z => dslope Ψ 0 z + dslope Ψ 1 z) (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂) := by
    have hc := hdsl_diff.continuousOn; rwa [Set.uIcc_of_le hx.le, Set.uIcc_of_le hy.le] at hc
  have hcz_int : RectEdgeIntegrable (fun z => deriv completedRiemannZeta z / completedRiemannZeta z * Ψ z) x₁ x₂ y₁ y₂ := by
    refine rectEdgeIntegrable_of_bdry hx hy ?_
    have hxi_c : ContinuousOn (fun z => deriv xiZeta z / xiZeta z * Ψ z) (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ \ (Set.Ioo x₁ x₂ ×ℂ Set.Ioo y₁ y₂)) := fun z hz =>
      ((((analyticOnNhd_univ_iff_differentiable.mpr differentiable_xiZeta).deriv.continuous.continuousAt.div
        differentiable_xiZeta.continuous.continuousAt (hbdry z hz.1 (bdry_eq_of_mem_diff hz))).mul (hΨ z).continuousAt).continuousWithinAt)
    have hpole_c : ContinuousOn polePart (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ \ (Set.Ioo x₁ x₂ ×ℂ Set.Ioo y₁ y₂)) := fun z hz => by
      have hbd := bdry_eq_of_mem_diff hz
      have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re, Complex.zero_im] at hbd; rcases hbd with h1|h1|h1|h1 <;> linarith
      have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re, Complex.one_im] at hbd; rcases hbd with h1|h1|h1|h1 <;> linarith
      exact (((continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz0))).continuousWithinAt.add
        (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hz1))).continuousWithinAt).add
        ((hdsl_c.mono Set.sdiff_subset) z hz))
    exact (hxi_c.sub hpole_c).congr fun z hz => by
      change deriv completedRiemannZeta z / completedRiemannZeta z * Ψ z = deriv xiZeta z / xiZeta z * Ψ z - polePart z
      rw [hbd_eq z hz.1 (bdry_eq_of_mem_diff hz)]; ring
  have hpole_val : rectBoundaryIntegral polePart x₁ x₂ y₁ y₂ = (Ψ 0 + Ψ 1) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp only [polePart]
    rw [rectBoundaryIntegral_add (rectEdgeIntegrable_add hp0_int hp1_int) (rectEdgeIntegrable_of_continuousOn hx hy hdsl_diff.continuousOn),
      hdsl_zero, add_zero, rectBoundaryIntegral_add hp0_int hp1_int, rectBoundaryIntegral_const_mul, rectBoundaryIntegral_const_mul]
    have hi0 := rectBoundaryIntegral_inv_sub (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (x₀ := 0) (y₀ := 0) hx₁ (by linarith) hy₁ hy₂
    have hi1 := rectBoundaryIntegral_inv_sub (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (x₀ := 1) (y₀ := 0) (by linarith) hx₂ hy₁ hy₂
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one] at hi0 hi1; rw [hi0, hi1]; ring
  rw [rectBoundaryIntegral_congr hx.le hy.le hbd_eq,
    rectBoundaryIntegral_add (rectEdgeIntegrable_add (rectEdgeIntegrable_add hp0_int hp1_int) (rectEdgeIntegrable_of_continuousOn hx hy hdsl_diff.continuousOn)) hcz_int,
    mul_add, hpole_val, mul_comm (Ψ 0 + Ψ 1) _, ← mul_assoc, one_div_mul_cancel hpi, one_mul] at hZint
  exact ⟨Z_rect, hZp, hZm, by linear_combination hZint⟩

private lemma primitive_char_ne_one {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    χ ≠ 1 := fun h => by rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim; linarith

private lemma primitive_rootNumber_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) :
    χ.rootNumber ≠ 0 := by
  have hL2 : DirichletCharacter.completedLFunction χ⁻¹ (2 : ℂ) ≠ 0 := by
    have hL := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by norm_num : (2 : ℂ) ≠ 1)) (by norm_num)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 2 (Or.inl (by norm_num))] at hL
    exact fun h0 => by rw [h0, zero_div] at hL; exact hL rfl
  have hfe2 := h_prim.inv.completedLFunction_one_sub (1 - (2 : ℂ))
  rw [sub_sub_cancel, inv_inv, h_prim.completedLFunction_one_sub (2 : ℂ)] at hfe2
  intro h0; simp [h0] at hfe2; exact hL2 hfe2

/-- **Primitive-Character Completed L-Function Reflection Law (`N ≥ 2`):** -/
theorem logDeriv_completedLFunction_one_sub {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {w : ℂ} (hw : DirichletCharacter.completedLFunction χ⁻¹ w ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction χ) (1 - w) =
      -(logDeriv (DirichletCharacter.completedLFunction χ⁻¹) w + Complex.log (N : ℂ)) := by
  have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hd_sub : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) w := ((hasDerivAt_id w).const_sub (1 : ℂ)).congr_deriv (by ring)
  have hLHS : logDeriv (fun z : ℂ => DirichletCharacter.completedLFunction χ (1 - z)) w = -logDeriv (DirichletCharacter.completedLFunction χ) (1 - w) := by
    change logDeriv (DirichletCharacter.completedLFunction χ ∘ fun z => 1 - z) w = _
    rw [logDeriv_comp (DirichletCharacter.differentiable_completedLFunction (primitive_char_ne_one hN2 h_prim) _) hd_sub.differentiableAt, hd_sub.deriv]; ring
  have hpow_ne0 : (N : ℂ) ^ (w - 1 / 2 : ℂ) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0
  have hpow_hd : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (z - 1 / 2 : ℂ)) ((N : ℂ) ^ (w - 1 / 2 : ℂ) * Complex.log (N : ℂ)) w := by
    simpa using ((hasDerivAt_id w).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hN_c0)
  have hpow_ld : logDeriv (fun z : ℂ => (N : ℂ) ^ (z - 1 / 2 : ℂ) * χ.rootNumber) w = Complex.log (N : ℂ) := by
    rw [logDeriv_mul_const w _ (primitive_rootNumber_ne_zero h_prim), logDeriv_apply, hpow_hd.deriv, mul_div_cancel_left₀ _ hpow_ne0]
  have hRHS := congrArg (fun f => logDeriv f w) (funext h_prim.completedLFunction_one_sub :
    (fun z : ℂ => DirichletCharacter.completedLFunction χ (1 - z)) =
      fun z : ℂ => ((N : ℂ) ^ (z - 1 / 2 : ℂ) * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ z)
  have hmul_ne : (N : ℂ) ^ (w - 1 / 2 : ℂ) * χ.rootNumber ≠ 0 := mul_ne_zero hpow_ne0 (primitive_rootNumber_ne_zero h_prim)
  rw [hLHS, logDeriv_fun_mul (f := fun z : ℂ => (N : ℂ) ^ (z - 1 / 2 : ℂ) * χ.rootNumber)
    (g := DirichletCharacter.completedLFunction χ⁻¹) w hmul_ne hw
    (hpow_hd.differentiableAt.mul (differentiableAt_const _))
    (DirichletCharacter.differentiable_completedLFunction (primitive_char_ne_one hN2 h_prim.inv) w), hpow_ld] at hRHS
  linear_combination -hRHS

/-- **Right-Half-Plane Split (`logDeriv Λ_ψ = L'/L + γ_ψ'/γ_ψ`):** -/
theorem logDeriv_completedLFunction_eq_LFunction_add_gammaFactor {N : ℕ} [NeZero N]
    {ψ : DirichletCharacter ℂ N} (hψ : ψ ≠ 1) {w : ℂ} (hw : 0 < w.re) (hLw : DirichletCharacter.LFunction ψ w ≠ 0) :
    logDeriv (DirichletCharacter.completedLFunction ψ) w = logDeriv (DirichletCharacter.LFunction ψ) w + logDeriv ψ.gammaFactor w := by
  have hgam_eq : ∀ z : ℂ, ψ.gammaFactor z = Complex.Gammaℝ (z + if ψ.Even then (0 : ℂ) else 1) := fun z => by
    rcases ψ.even_or_odd with he | ho <;> [simp [he.gammaFactor_def, he]; simp [ho.gammaFactor_def, ho.not_even]]
  have ha_re : 0 ≤ (if ψ.Even then (0 : ℂ) else 1).re := by split_ifs <;> norm_num
  have hgam_ne : ∀ z : ℂ, 0 < z.re → ψ.gammaFactor z ≠ 0 := fun z hz => by
    rw [hgam_eq z]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; linarith)
  have hev : DirichletCharacter.completedLFunction ψ =ᶠ[𝓝 w] fun z => DirichletCharacter.LFunction ψ z * ψ.gammaFactor z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with z hz
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ z (Or.inl fun h => by rw [h, Complex.zero_re] at hz; linarith), div_mul_cancel₀ _ (hgam_ne z hz)]
  rw [(logDeriv_congr_nhds hev).eq_of_nhds,
    logDeriv_fun_mul w hLw (hgam_ne w hw) (DirichletCharacter.differentiable_LFunction hψ w)
      (by rw [show ψ.gammaFactor = fun z => Complex.Gammaℝ (z + if ψ.Even then (0 : ℂ) else 1) from funext hgam_eq]
          exact differentiableAt_gammaℝ_add (by rw [Complex.add_re]; linarith))]

-- SECTION 4: FINITE-`T` CONTOUR SPLIT IDENTITY & SUMMARY (`1 < σ`, `0 < T`)
private lemma differentiable_gaussianToeplitzWeilKernel {ι : Type*} (S : Finset ι)
    (α t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) : Differentiable ℂ (gaussianToeplitzWeilKernel S α t₀ x c) := by
  unfold gaussianToeplitzWeilKernel expToeplitzQuadForm
  refine ((differentiable_const _).mul ((((differentiable_id.sub (differentiable_const _)).pow 2).div_const _).cexp)).mul ?_
  exact Differentiable.fun_sum fun _ _ => Differentiable.fun_sum fun _ _ =>
    (differentiable_const _).mul ((differentiable_id.mul (differentiable_const _)).cexp)
private lemma rectBoundaryIntegral_split_vert_horiz (g Φ : ℂ → ℂ) (σ T : ℝ) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * rectBoundaryIntegral (fun z => g z * Φ (z - (1 / 2 : ℂ))) (1 - σ) σ (-T) T =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, g ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, g (1 - ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) +
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ u : ℝ in (1 - σ)..σ, g ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
           (∫ u : ℝ in (1 - σ)..σ, g ((u : ℂ) + (T : ℂ) * Complex.I) * Φ ((u : ℂ) + (T : ℂ) * Complex.I - (1 / 2 : ℂ)))) := by
  have hfac : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
  have hR : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I • ∫ t : ℝ in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) * Φ ((σ : ℂ) + (t : ℂ) * Complex.I - (1 / 2 : ℂ))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-T)..T, g ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
    rw [smul_eq_mul, ← mul_assoc, hfac]; congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_comm (t : ℂ) Complex.I]; congr 2; push_cast; ring
  have hL : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (Complex.I • ∫ t : ℝ in (-T)..T, g (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Φ (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I - (1 / 2 : ℂ))) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ in (-T)..T, g (1 - ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) := by
    have hcn := (intervalIntegral.integral_comp_neg (fun t : ℝ => g (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Φ (((1 - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I - (1 / 2 : ℂ))) (a := -T) (b := T)).symm
    simp only [neg_neg] at hcn; rw [smul_eq_mul, ← mul_assoc, hfac, hcn]; congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = 1 - ((σ : ℂ) + Complex.I * (t : ℂ)) by push_cast; ring,
      show 1 - ((σ : ℂ) + Complex.I * (t : ℂ)) - (1 / 2 : ℂ) = -(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) by push_cast; ring]
  unfold rectBoundaryIntegral; have hb : ((1 - σ : ℝ) : ℂ) = 1 - (σ : ℂ) := by push_cast; ring
  rw [mul_sub, mul_add, mul_sub, ← hL, ← hR]; simp only [hb]; ring

/-- **Finite-`T` Contour Split Identity (Primitive `χ`, `N ≥ 2`):** -/
theorem finiteRectContour_split_identity {N : ℕ} [NeZero N] (hN2 : 2 ≤ N)
    {χ : DirichletCharacter ℂ N} (h_prim : χ.IsPrimitive) {ι : Type*} (S : Finset ι) (α t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T)
    (hbdry : ∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-T) T, (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -T ∨ z.im = T) → DirichletCharacter.completedLFunction χ z ≠ 0) :
    let Φ := gaussianToeplitzWeilKernel S α t₀ x c
    let Lχ := DirichletCharacter.completedLFunction χ
    let Lχi := DirichletCharacter.completedLFunction χ⁻¹
    let Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    let Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    let horizTerm : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ u : ℝ in (1 - σ)..σ, logDeriv Lχ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
       (∫ u : ℝ in (1 - σ)..σ, logDeriv Lχ ((u : ℂ) + (T : ℂ) * Complex.I) * Φ ((u : ℂ) + (T : ℂ) * Complex.I - (1 / 2 : ℂ))))
    ∃ Z_rect : Finset ℂ,
      (∀ ρ ∈ Z_rect, 1 - σ < ρ.re ∧ ρ.re < σ ∧ -T < ρ.im ∧ ρ.im < T ∧ Lχ ρ = 0 ∧ 1 ≤ (analyticOrderAt Lχ ρ).toNat) ∧
      (∀ ρ : ℂ, 1 - σ < ρ.re → ρ.re < σ → -T < ρ.im → ρ.im < T → Lχ ρ = 0 → ρ ∈ Z_rect) ∧
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, logDeriv Lχ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, (logDeriv Lχi ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t) +
        horizTerm = ∑ ρ ∈ Z_rect, ((analyticOrderAt Lχ ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ)) ∧
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) +
            logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) +
            logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ_mir t) +
        horizTerm = ∑ ρ ∈ Z_rect, ((analyticOrderAt Lχ ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ)) := by
  dsimp only; set Φ := gaussianToeplitzWeilKernel S α t₀ x c
  set Lχ := DirichletCharacter.completedLFunction χ; set Lχi := DirichletCharacter.completedLFunction χ⁻¹
  have hχ_ne1 := primitive_char_ne_one hN2 h_prim; have hχi_ne1 := primitive_char_ne_one hN2 h_prim.inv
  have hLχ_one : Lχ 1 ≠ 0 := by
    have hL1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) (by simp : (1 : ℝ) ≤ (1 : ℂ).re)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ 1 (Or.inl one_ne_zero)] at hL1
    exact fun h0 => by change DirichletCharacter.completedLFunction χ 1 = 0 at h0; rw [h0, zero_div] at hL1; exact hL1 rfl
  obtain ⟨Z_rect, hZp, hZm, hZint⟩ := entire_logDeriv_mul_rectBoundaryIntegral (Ψ := fun z : ℂ => Φ (z - (1 / 2 : ℂ)))
    (DirichletCharacter.differentiable_completedLFunction hχ_ne1)
    ((differentiable_gaussianToeplitzWeilKernel S α t₀ x c).comp (differentiable_id.sub (differentiable_const (1 / 2 : ℂ))) :
      Differentiable ℂ (fun z : ℂ => Φ (z - (1 / 2 : ℂ))))
    ⟨1, hLχ_one⟩ (by linarith : 1 - σ < σ) (by linarith : -T < T) hbdry
  have hsplit := rectBoundaryIntegral_split_vert_horiz (logDeriv Lχ) Φ σ T
  have href_int : (∫ t : ℝ in (-T)..T, logDeriv Lχ (1 - ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
      -(∫ t : ℝ in (-T)..T, (logDeriv Lχi ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ => ?_
    set w : ℂ := (σ : ℂ) + Complex.I * (t : ℂ); have hw_re : 1 < w.re := by simp [w, hσ]
    have hLw := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr fun h => by have := congrArg Complex.re h; simp [w] at this; linarith) hw_re.le
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ w (Or.inl fun h => by rw [h, Complex.zero_re] at hw_re; linarith)] at hLw
    rw [logDeriv_completedLFunction_one_sub hN2 h_prim (fun h0 => by rw [h0, zero_div] at hLw; exact hLw rfl)]; ring
  rw [href_int, mul_neg, sub_neg_eq_add] at hsplit
  have heq1 := hsplit.symm.trans (by simpa only [logDeriv_apply] using hZint)
  have hlog_pt : ∀ (ψ : DirichletCharacter ℂ N), ψ ≠ 1 → ∀ t : ℝ,
      logDeriv (DirichletCharacter.completedLFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ)) =
        logDeriv (DirichletCharacter.LFunction ψ) ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv ψ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) := fun ψ hψ t => by
    set w : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
    exact logDeriv_completedLFunction_eq_LFunction_add_gammaFactor hψ (by simp [w]; linarith)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr fun h => by have := congrArg Complex.re h; simp [w] at this; linarith) (by simp [w, hσ.le]))
  have heq2 := heq1; dsimp only [Lχ, Lχi] at heq2; simp_rw [hlog_pt χ hχ_ne1, hlog_pt χ⁻¹ hχi_ne1] at heq2
  exact ⟨Z_rect, hZp, hZm, heq1, heq2⟩

/-- **Finite-`T` Contour Split Identity for Riemann `ζ` (`1 < σ`, `0 < T`):** -/
theorem zeta_finiteRectContour_split_identity {ι : Type*} (S : Finset ι) (α t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    {σ T : ℝ} (hσ : 1 < σ) (hT : 0 < T)
    (hbdry : ∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-T) T, (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -T ∨ z.im = T) → xiZeta z ≠ 0) :
    let Φ := gaussianToeplitzWeilKernel S α t₀ x c
    let Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    let Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    let horizTerm : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ((∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
       (∫ u : ℝ in (1 - σ)..σ, logDeriv completedRiemannZeta ((u : ℂ) + (T : ℂ) * Complex.I) * Φ ((u : ℂ) + (T : ℂ) * Complex.I - (1 / 2 : ℂ))))
    ∃ Z_rect : Finset ℂ,
      (∀ ρ ∈ Z_rect, 1 - σ < ρ.re ∧ ρ.re < σ ∧ -T < ρ.im ∧ ρ.im < T ∧ xiZeta ρ = 0 ∧ 1 ≤ (analyticOrderAt xiZeta ρ).toNat) ∧
      (∀ ρ : ℂ, 1 - σ < ρ.re → ρ.re < σ → -T < ρ.im → ρ.im < T → xiZeta ρ = 0 → ρ ∈ Z_rect) ∧
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T,
          (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T,
          (logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) +
        horizTerm = (∑ ρ ∈ Z_rect, ((analyticOrderAt xiZeta ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ))) - Φ (-1 / 2 : ℂ) - Φ (1 / 2 : ℂ) := by
  dsimp only; set Φ := gaussianToeplitzWeilKernel S α t₀ x c
  obtain ⟨Z_rect, hZp, hZm, hZint⟩ := zeta_logDeriv_rectBoundaryIntegral_pole_peel (Ψ := fun z : ℂ => Φ (z - (1 / 2 : ℂ)))
    ((differentiable_gaussianToeplitzWeilKernel S α t₀ x c).comp (differentiable_id.sub (differentiable_const (1 / 2 : ℂ))) :
      Differentiable ℂ (fun z : ℂ => Φ (z - (1 / 2 : ℂ))))
    (by linarith : 1 - σ < 0) hσ (by linarith : -T < 0) hT hbdry
  have hsplit := rectBoundaryIntegral_split_vert_horiz (logDeriv completedRiemannZeta) Φ σ T
  have hlog_pt : ∀ t : ℝ, logDeriv completedRiemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) =
      logDeriv riemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv Complex.Gammaℝ ((σ : ℂ) + Complex.I * (t : ℂ)) := fun t => by
    set w : ℂ := (σ : ℂ) + Complex.I * (t : ℂ); have hw_re : 1 < w.re := by simp [w, hσ]
    exact logDeriv_completedRiemannZeta_eq_zeta_add_gamma (by linarith)
      (fun h => by have := congrArg Complex.re h; simp [w] at this; linarith) (riemannZeta_ne_zero_of_one_le_re hw_re.le)
  have href_int : (∫ t : ℝ in (-T)..T, logDeriv completedRiemannZeta (1 - ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
      -(∫ t : ℝ in (-T)..T, logDeriv completedRiemannZeta ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ => ?_
    set w : ℂ := (σ : ℂ) + Complex.I * (t : ℂ); have hw_re : 1 < w.re := by simp [w, hσ]
    have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw_re; linarith
    have hw1 : w ≠ 1 := fun h => by have := congrArg Complex.re h; simp [w] at this; linarith
    have hz := riemannZeta_ne_zero_of_one_le_re hw_re.le; rw [riemannZeta_def_of_ne_zero hw0] at hz
    rw [logDeriv_completedRiemannZeta_one_sub hw0 hw1 (fun h0 => by rw [h0, zero_div] at hz; exact hz rfl)]; ring
  refine ⟨Z_rect, hZp, hZm, ?_⟩
  rw [show (0 : ℂ) - 1 / 2 = (-1 / 2 : ℂ) by ring, show (1 : ℂ) - 1 / 2 = (1 / 2 : ℂ) by ring] at hZint
  simp_rw [← hlog_pt]; rw [href_int, mul_neg, sub_neg_eq_add] at hsplit
  exact hsplit.symm.trans (by simpa only [logDeriv_apply] using hZint)

/-- **Stage 10 `D1` Part 1 Summary Theorem (`guinandWeil_finiteRect_contour_summary`):** -/
theorem guinandWeil_finiteRect_contour_summary :
    (∀ {x₁ x₂ y₁ y₂ x₀ y₀ : ℝ}, x₁ < x₀ → x₀ < x₂ → y₁ < y₀ → y₀ < y₂ →
      rectBoundaryIntegral (fun z => (z - ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) x₁ x₂ y₁ y₂ = 2 * (Real.pi : ℂ) * Complex.I) ∧
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {w : ℂ}, DirichletCharacter.completedLFunction χ⁻¹ w ≠ 0 →
        logDeriv (DirichletCharacter.completedLFunction χ) (1 - w) =
          -(logDeriv (DirichletCharacter.completedLFunction χ⁻¹) w + Complex.log (N : ℂ))) ∧
    (∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
      ∀ {ι : Type*} (S : Finset ι) (α t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) {σ T : ℝ}, 1 < σ → 0 < T →
        (∀ z ∈ Set.Icc (1 - σ) σ ×ℂ Set.Icc (-T) T,
          (z.re = 1 - σ ∨ z.re = σ ∨ z.im = -T ∨ z.im = T) → DirichletCharacter.completedLFunction χ z ≠ 0) →
        let Φ := gaussianToeplitzWeilKernel S α t₀ x c; let Lχ := DirichletCharacter.completedLFunction χ
        ∃ Z_rect : Finset ℂ,
          (∀ ρ ∈ Z_rect, 1 - σ < ρ.re ∧ ρ.re < σ ∧ -T < ρ.im ∧ ρ.im < T ∧ Lχ ρ = 0 ∧ 1 ≤ (analyticOrderAt Lχ ρ).toNat) ∧
          ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv χ.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))) +
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, (logDeriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) + logDeriv χ⁻¹.gammaFactor ((σ : ℂ) + Complex.I * (t : ℂ)) + Complex.log (N : ℂ)) * Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) +
            (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ((∫ u : ℝ in (1 - σ)..σ, logDeriv Lχ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) * Φ ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (1 / 2 : ℂ))) -
              (∫ u : ℝ in (1 - σ)..σ, logDeriv Lχ ((u : ℂ) + (T : ℂ) * Complex.I) * Φ ((u : ℂ) + (T : ℂ) * Complex.I - (1 / 2 : ℂ)))) =
            ∑ ρ ∈ Z_rect, ((analyticOrderAt Lχ ρ).toNat : ℂ) * Φ (ρ - (1 / 2 : ℂ))) := by
  refine ⟨fun hx₁ hx₂ hy₁ hy₂ => rectBoundaryIntegral_inv_sub hx₁ hx₂ hy₁ hy₂,
    fun {_} _ hN2 {_} h_prim {_} hw => logDeriv_completedLFunction_one_sub hN2 h_prim hw,
    fun {_} _ hN2 {_} h_prim {_} S α t₀ x c {_ _} hσ hT hbdry => by
      obtain ⟨Z_rect, hZp, _, _, heq2⟩ := finiteRectContour_split_identity hN2 h_prim S α t₀ x c hσ hT hbdry; exact ⟨Z_rect, hZp, heq2⟩⟩
end
end ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilFiniteRectContourBridge
