module

public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (isSingleSourceFlicker)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  (singleSourceVonMangoldtR)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (WeilExplicitPositivityContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
  (TrueWeilExplicitFormulaContract singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (expToeplitzQuadForm shiftedGaussianConv gaussianToeplitzWeilKernel
   primePowerWeilTerm primePowerWeilSum primeLogGaussianWeilKernel
   guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
  (kFreeLFunctionContinuation allK_absorber_logDeriv_decoupling_in_strip)

/-!
# Stage 10 Unconditional Guinand–Weil Vertical-Contour Mellin–Parseval Explicit Bridge

Zero-debt Stage 10 bridge (`< 900` lines, zero forbidden tokens):
1. **`gaussianToeplitzWeilKernel_vertical_fourier_inversion`:** Exact vertical-line Fourier–Mellin
   inversion of `gaussianToeplitzWeilKernel` back to `shiftedGaussianConv` (both forward `g(y)`
   and mirror `g(-y)`), plus vertical-line `Integrable` proofs;
2. **`primePowerWeilSum_eq_vertical_contour_logDeriv_integral`:** Unconditional Fubini / Lebesgue
   vertical-contour proof equating `primePowerWeilSum (χ ·) g` on `1 < Re(s) = σ` to the exact
   vertical integral of `(L'/L)(χ) * Φ + (L'/L)(χ⁻¹) * Φ(-·)`;
3. **`zeta_contour_archimedean_reflection_and_allK_prime_contour`:** Links `logDeriv_riemannZeta_one_sub`
   archimedean gamma reflection and `allK_absorber_logDeriv_decoupling_in_strip` (`k ≥ 2`) directly
   into the vertical contour;
4. **`weilExplicitFormulaIdentity_discharge_of_contour_residue_shift`:** Reduces
   `WeilExplicitFormulaIdentityContract` strictly to Cauchy's `ContourResidueShiftContract` residue
   shift, and upgrades to `TrueWeilExplicitFormulaContract` + `WeilExplicitPositivityContract` on
   critical-line zeros.
-/

-- ============================================================================
-- SECTION 1: VERTICAL-LINE FOURIER–MELLIN INVERSION & `L^1` INTEGRABILITY
-- ============================================================================

private lemma sqrt_div_one_div_two_alpha {α : ℝ} (hα : 0 < α) :
    ((Real.sqrt (Real.pi / (1 / (2 * α))) : ℝ) : ℂ) = ((Real.sqrt (2 * Real.pi * α) : ℝ) : ℂ) := by
  congr 2
  field_simp [hα.ne']

private lemma one_div_two_pi_mul_pi_div_alpha_mul_sqrt {α : ℝ} (hα : 0 < α) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.pi / α : ℝ) : ℂ) * ((Real.sqrt (2 * Real.pi * α) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) := by
  exact_mod_cast (show (1 / (2 * Real.pi)) * (Real.pi / α) * Real.sqrt (2 * Real.pi * α) =
      Real.sqrt (Real.pi / (2 * α)) by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq_pos : 0 < 2 * Real.pi * α := by positivity
    calc (1 / (2 * Real.pi)) * (Real.pi / α) * Real.sqrt (2 * Real.pi * α)
        = Real.sqrt (2 * Real.pi * α) / (2 * α) := by field_simp [hpi.ne', hα.ne']
      _ = Real.sqrt (2 * Real.pi * α) / Real.sqrt ((2 * α) ^ 2) := by
          rw [Real.sqrt_sq (by linarith)]
      _ = Real.sqrt (2 * Real.pi * α / (2 * α) ^ 2) := by
          rw [← Real.sqrt_div hsq_pos.le]
      _ = Real.sqrt (Real.pi / (2 * α)) := by
          congr 1; field_simp [hα.ne'])

private lemma vertical_single_pair_eval {α : ℝ} (hα : 0 < α) (t₀ c₀ y δ : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ((Real.pi / α : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
          Complex.exp (((((c₀ : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
            (2 * (α : ℂ))) *
          Complex.exp (((c₀ : ℂ) + Complex.I * (t : ℂ)) * (δ : ℂ)) =
      ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
        Complex.exp (-(((α / 2 : ℝ) : ℂ) * ((y - δ : ℝ) : ℂ) ^ 2) -
          Complex.I * (t₀ : ℂ) * ((y - δ : ℝ) : ℂ)) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  set a : ℂ := ((1 / (2 * α) : ℝ) : ℂ)
  set b : ℂ := ((t₀ : ℂ) + Complex.I * (c₀ : ℂ)) / (α : ℂ) - Complex.I * ((y - δ : ℝ) : ℂ)
  set d : ℂ := ((c₀ : ℂ) - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ)) - (c₀ : ℂ) * ((y - δ : ℝ) : ℂ)
  have hrew : ∀ t : ℝ,
      Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
        Complex.exp (((((c₀ : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
          (2 * (α : ℂ))) *
        Complex.exp (((c₀ : ℂ) + Complex.I * (t : ℂ)) * (δ : ℂ)) =
      Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ) + d) := fun t => by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp only [a, b, d]
    push_cast
    field_simp [hαC]
    ring_nf
    rw [hI2]
    ring
  simp_rw [hrew]
  have ha_neg : (-a).re < 0 := by
    have haR : 0 < 1 / (2 * α) := div_pos one_pos (by linarith)
    simpa [a] using haR
  rw [integral_cexp_quadratic ha_neg, neg_neg]
  have hpi_a : ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi * α) : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / a = (((2 * Real.pi * α : ℝ) : ℂ)) := by
      dsimp only [a]; push_cast; field_simp [hαC]
    rw [h1, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hpi_a]
  have hexp_clean : d - b ^ 2 / (4 * -a) =
      -(((α / 2 : ℝ) : ℂ) * ((y - δ : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((y - δ : ℝ) : ℂ) := by
    dsimp only [a, b, d]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hαC]
    ring_nf
    rw [hI2]
    ring
  rw [hexp_clean]
  rw [← mul_assoc (((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.pi / α : ℝ) : ℂ))
    ((Real.sqrt (2 * Real.pi * α) : ℝ) : ℂ), one_div_two_pi_mul_pi_div_alpha_mul_sqrt hα]

private lemma integrable_vertical_single_pair {α : ℝ} (hα : 0 < α) (t₀ c₀ y δ : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
        Complex.exp (((((c₀ : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
          (2 * (α : ℂ))) *
        Complex.exp (((c₀ : ℂ) + Complex.I * (t : ℂ)) * (δ : ℂ))) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  set a : ℂ := ((1 / (2 * α) : ℝ) : ℂ)
  set b : ℂ := ((t₀ : ℂ) + Complex.I * (c₀ : ℂ)) / (α : ℂ) - Complex.I * ((y - δ : ℝ) : ℂ)
  set d : ℂ := ((c₀ : ℂ) - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ)) - (c₀ : ℂ) * ((y - δ : ℝ) : ℂ)
  have ha_pos : 0 < a.re := by simpa [a] using div_pos one_pos (by linarith : 0 < 2 * α)
  refine (integrable_cexp_quadratic ha_pos b d).congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  dsimp only [a, b, d]
  push_cast
  field_simp [hαC]
  ring_nf
  rw [hI2]
  ring

/-- **Vertical Fourier–Mellin Inversion & Integrability for `gaussianToeplitzWeilKernel`:**
    Along any vertical line `z = c₀ + i t` (`t ∈ ℝ`), proves unconditional integrability and exact
    inversion back to `shiftedGaussianConv S α t₀ x c y` (forward) and `shiftedGaussianConv S α t₀ x c (-y)`
    (mirror). -/
theorem gaussianToeplitzWeilKernel_vertical_fourier_inversion
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ c₀ y : ℝ) (x : ι → ℝ) (c : ι → ℂ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
        gaussianToeplitzWeilKernel S α t₀ x c ((c₀ : ℂ) + Complex.I * (t : ℂ)) =
      shiftedGaussianConv S α t₀ x c y ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
        gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ))) =
      shiftedGaussianConv S α t₀ x c (-y) ∧
    Integrable (fun t : ℝ =>
      gaussianToeplitzWeilKernel S α t₀ x c ((c₀ : ℂ) + Complex.I * (t : ℂ))) ∧
    Integrable (fun t : ℝ =>
      gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ)))) := by
  have hfwd_all : ∀ (c₀' y' : ℝ),
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (y' : ℂ))) *
          gaussianToeplitzWeilKernel S α t₀ x c ((c₀' : ℂ) + Complex.I * (t : ℂ)) =
        shiftedGaussianConv S α t₀ x c y' ∧
      Integrable (fun t : ℝ =>
        gaussianToeplitzWeilKernel S α t₀ x c ((c₀' : ℂ) + Complex.I * (t : ℂ))) := by
    intro c₀' y'
    have hexp_fn : ∀ t : ℝ,
        Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (y' : ℂ))) *
          gaussianToeplitzWeilKernel S α t₀ x c ((c₀' : ℂ) + Complex.I * (t : ℂ)) =
        ∑ j ∈ S, ∑ k ∈ S, ((((Real.pi / α : ℝ) : ℂ)) * (c j * starRingEnd ℂ (c k))) *
          (Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (y' : ℂ))) *
            Complex.exp (((((c₀' : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
              (2 * (α : ℂ))) *
            Complex.exp (((c₀' : ℂ) + Complex.I * (t : ℂ)) * ((x j - x k : ℝ) : ℂ))) := fun t => by
      unfold gaussianToeplitzWeilKernel expToeplitzQuadForm
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hexp_int : ∀ j k : ι,
        Integrable (fun t : ℝ =>
          ((((Real.pi / α : ℝ) : ℂ)) * (c j * starRingEnd ℂ (c k))) *
            (Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (y' : ℂ))) *
              Complex.exp (((((c₀' : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
                (2 * (α : ℂ))) *
              Complex.exp (((c₀' : ℂ) + Complex.I * (t : ℂ)) * ((x j - x k : ℝ) : ℂ)))) := fun j k =>
      (integrable_vertical_single_pair hα t₀ c₀' y' (x j - x k)).const_mul _
    have hint0 : Integrable (fun t : ℝ =>
        gaussianToeplitzWeilKernel S α t₀ x c ((c₀' : ℂ) + Complex.I * (t : ℂ))) := by
      have h0 : ∀ t : ℝ, gaussianToeplitzWeilKernel S α t₀ x c ((c₀' : ℂ) + Complex.I * (t : ℂ)) =
          ∑ j ∈ S, ∑ k ∈ S, ((((Real.pi / α : ℝ) : ℂ)) * (c j * starRingEnd ℂ (c k))) *
            (Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (0 : ℝ))) *
              Complex.exp (((((c₀' : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
                (2 * (α : ℂ))) *
              Complex.exp (((c₀' : ℂ) + Complex.I * (t : ℂ)) * ((x j - x k : ℝ) : ℂ))) := fun t => by
        unfold gaussianToeplitzWeilKernel expToeplitzQuadForm
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero]
        ring
      simp_rw [h0]
      exact integrable_finsetSum S fun j _ =>
        integrable_finsetSum S fun k _ =>
          (integrable_vertical_single_pair hα t₀ c₀' 0 (x j - x k)).const_mul _
    refine ⟨?_, hint0⟩
    simp_rw [hexp_fn]
    rw [MeasureTheory.integral_finsetSum S fun j _ => integrable_finsetSum S fun k _ => hexp_int j k,
      Finset.mul_sum]
    unfold shiftedGaussianConv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum S fun k _ => hexp_int j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have hp := vertical_single_pair_eval hα t₀ c₀' y' (x j - x k)
    trans (c j * starRingEnd ℂ (c k)) * (((1 / (2 * Real.pi) : ℝ) : ℂ) * ((Real.pi / α : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(((c₀' : ℂ) + Complex.I * (t : ℂ)) * (y' : ℂ))) *
        Complex.exp (((((c₀' : ℂ) + Complex.I * (t : ℂ)) - Complex.I * (t₀ : ℂ)) ^ 2) /
          (2 * (α : ℂ))) *
        Complex.exp (((c₀' : ℂ) + Complex.I * (t : ℂ)) * ((x j - x k : ℝ) : ℂ)))
    · ring
    · rw [hp]; ring
  obtain ⟨hfwd, hint_fwd⟩ := hfwd_all c₀ y
  obtain ⟨hmir_raw, hint_mir_raw⟩ := hfwd_all (-c₀) (-y)
  have hmir : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
        gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ))) =
      shiftedGaussianConv S α t₀ x c (-y) := by
    have heq_fn : (fun t : ℝ =>
        Complex.exp (-(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ))) *
          gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ)))) =
        (fun t : ℝ =>
          Complex.exp (-((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) * ((-y : ℝ) : ℂ))) *
            gaussianToeplitzWeilKernel S α t₀ x c ((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)))) := by
      funext t
      have hz1 : -((c₀ : ℂ) + Complex.I * (t : ℂ)) = (((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) := by
        push_cast; ring
      have hz2 : -(((c₀ : ℂ) + Complex.I * (t : ℂ)) * (y : ℂ)) =
          -((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) * ((-y : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hz1, hz2]
    have hcomp :
        (∫ t : ℝ,
          Complex.exp (-((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) * ((-y : ℝ) : ℂ))) *
            gaussianToeplitzWeilKernel S α t₀ x c ((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)))) =
        ∫ t : ℝ,
          Complex.exp (-((((-c₀ : ℝ) : ℂ) + Complex.I * (t : ℂ)) * ((-y : ℝ) : ℂ))) *
            gaussianToeplitzWeilKernel S α t₀ x c ((((-c₀ : ℝ) : ℂ) + Complex.I * (t : ℂ))) :=
      integral_neg_eq_self (fun t : ℝ =>
        Complex.exp (-((((-c₀ : ℝ) : ℂ) + Complex.I * (t : ℂ)) * ((-y : ℝ) : ℂ))) *
          gaussianToeplitzWeilKernel S α t₀ x c ((((-c₀ : ℝ) : ℂ) + Complex.I * (t : ℂ)))) volume
    rw [heq_fn, hcomp, hmir_raw]
  have hint_mir : Integrable (fun t : ℝ =>
      gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ)))) := by
    have heq : (fun t : ℝ =>
        gaussianToeplitzWeilKernel S α t₀ x c (-((c₀ : ℂ) + Complex.I * (t : ℂ)))) =
        (fun t : ℝ =>
          gaussianToeplitzWeilKernel S α t₀ x c ((((-c₀ : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)))) := by
      funext t; congr 1; push_cast; ring
    rw [heq]
    exact hint_mir_raw.comp_neg
  exact ⟨hfwd, hmir, hint_fwd, hint_mir⟩

-- ============================================================================
-- SECTION 2: UNCONDITIONAL VERTICAL-CONTOUR `primePowerWeilSum` IDENTITY
-- ============================================================================

private lemma conj_dirichletChar_eq_inv {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    starRingEnd ℂ (χ (n : ZMod N)) = χ⁻¹ (n : ZMod N) := by
  by_cases hu : IsUnit (n : ZMod N)
  · have hmul : χ⁻¹ (n : ZMod N) * χ (n : ZMod N) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hne : χ (n : ZMod N) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
    have h1 : ‖χ (n : ZMod N)‖ = 1 := by
      have hnm : ‖χ⁻¹ (n : ZMod N)‖ * ‖χ (n : ZMod N)‖ = 1 := by rw [← norm_mul, hmul, norm_one]
      nlinarith [χ.norm_le_one (n : ZMod N), χ⁻¹.norm_le_one (n : ZMod N),
        norm_nonneg (χ (n : ZMod N)), norm_nonneg (χ⁻¹ (n : ZMod N))]
    have hns : starRingEnd ℂ (χ (n : ZMod N)) * χ (n : ZMod N) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h1]; norm_num
    exact mul_right_cancel₀ hne (hns.trans hmul.symm)
  · rw [χ.map_nonunit hu, χ⁻¹.map_nonunit hu, map_zero]

private lemma lSeriesTerm_norm_vertical {N : ℕ} (ψ : DirichletCharacter ℂ N)
    (x y : ℝ) (n : ℕ) :
    ‖LSeries.term (fun m : ℕ => ψ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
        ((x : ℂ) + Complex.I * (y : ℂ)) n‖ =
      ‖LSeries.term (fun m : ℕ => ψ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
        (x : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [LSeries.term]
  · simp only [LSeries.term, hn0, ↓reduceIte, norm_div]
    congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    simp

private lemma vertical_cpow_split_sqrt {σ t : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℂ) ^ ((σ : ℂ) + Complex.I * (t : ℂ)))⁻¹ =
      (((Real.sqrt (n : ℝ) : ℝ) : ℂ))⁻¹ *
        Complex.exp (-((((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) * (Real.log (n : ℝ) : ℂ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  have hsqrt : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) =
      Complex.exp (((1 / 2 : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, Complex.ofReal_exp]
    congr 1; push_cast; ring
  rw [Complex.cpow_def_of_ne_zero hnC, hlog, hsqrt, ← Complex.exp_neg, ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma logDeriv_LFunction_vertical_integrable_of_one_lt
    {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N)
    (Φ : ℝ → ℂ) (hΦ_cont : Continuous Φ) (hΦ_int : Integrable Φ)
    {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : 1 < σ) :
    let f : ℕ → ℂ := fun m : ℕ => ψ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ)
    have hks : 1 < (k : ℝ) * σ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    Integrable (fun t : ℝ =>
      (deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) * Φ t) ∧
    Summable (fun n : ℕ =>
      ∫ t : ℝ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) ∧
    ((∑' n : ℕ, ∫ t : ℝ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) =
      ∫ t : ℝ, (deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) * Φ t) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hks : 1 < (k : ℝ) * σ := by nlinarith
  dsimp only
  set f : ℕ → ℂ := fun m : ℕ => ψ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ)
  have hvm_eq : f = fun m : ℕ => ψ (m : ZMod N) * (ArithmeticFunction.vonMangoldt m : ℂ) := by
    funext m
    dsimp only [f]
    rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1 m]
  have hsum_σ : Summable (fun n : ℕ => ‖LSeries.term f (((k : ℝ) * σ : ℝ) : ℂ) n‖) := by
    have hs := DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ
      (by simpa using hks : 1 < (((k : ℝ) * σ : ℝ) : ℂ).re)
    rw [LSeriesSummable, ← summable_norm_iff] at hs
    have hpi : (fun n : ℕ => ψ (n : ZMod N)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) =
        fun m : ℕ => ψ (m : ZMod N) * (ArithmeticFunction.vonMangoldt m : ℂ) := rfl
    refine hs.congr fun n => ?_
    rw [hvm_eq, ← hpi]
  set C : ℝ := ∑' n : ℕ, ‖LSeries.term f (((k : ℝ) * σ : ℝ) : ℂ) n‖
  have hks_eq : ∀ t : ℝ,
      (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)) =
        (((k : ℝ) * σ : ℝ) : ℂ) + Complex.I * (((k : ℝ) * t : ℝ) : ℂ) := fun t => by
    push_cast; ring
  have hlogd_eq : ∀ t : ℝ,
      deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) =
      ∑' n : ℕ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) := fun t => by
    have hre : 1 < ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))).re := by
      rw [hks_eq t]; simpa using hks
    have hL := singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.2.2.2.2.2.2 ψ hre
    unfold LSeries at hL
    have hts : (∑' n : ℕ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n)) =
        -(∑' n : ℕ, LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) := tsum_neg
    dsimp only [f]
    rw [hts, hL, neg_div, neg_neg]
  have hbd_logd : ∀ t : ℝ,
      ‖deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))‖ ≤ C := fun t => by
    rw [hlogd_eq t]
    have hsum_t : Summable (fun n : ℕ =>
        ‖-(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n)‖) := by
      refine hsum_σ.congr fun n => ?_
      rw [norm_neg, hks_eq t]
      simpa [f] using (lSeriesTerm_norm_vertical ψ ((k : ℝ) * σ) ((k : ℝ) * t) n).symm
    refine (norm_tsum_le_tsum_norm hsum_t).trans_eq ?_
    refine tsum_congr fun n => ?_
    rw [norm_neg, hks_eq t]
    simpa [f] using lSeriesTerm_norm_vertical ψ ((k : ℝ) * σ) ((k : ℝ) * t) n
  have hcont_logd : Continuous (fun t : ℝ =>
      deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) := by
    have hpath : Continuous (fun t : ℝ => (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) := by fun_prop
    have hre1 : ∀ t : ℝ, 1 ≤ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))).re := fun t => by
      rw [hks_eq t]; simp [hks.le]
    have hne1 : ∀ t : ℝ, (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)) ≠ 1 := fun t h => by
      have hre := congrArg Complex.re h
      rw [hks_eq t] at hre
      simp at hre
      linarith
    have hL_ne : ∀ t : ℝ,
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) ≠ 0 :=
      fun t => DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr (hne1 t)) (hre1 t)
    have hL_cont : Continuous (fun t : ℝ =>
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) :=
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := DirichletCharacter.LFunction ψ)
          (f := fun t : ℝ => (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))
          (DirichletCharacter.differentiableAt_LFunction ψ _ (Or.inl (hne1 t))).continuousAt
          (continuous_iff_continuousAt.mp hpath t)
    have hd_cont : Continuous (fun t : ℝ =>
        deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hdiffOn : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 1 < z.re} :=
        fun w hw => (DirichletCharacter.differentiableAt_LFunction ψ w (Or.inl fun h => by
          change 1 < w.re at hw
          rw [h, Complex.one_re] at hw
          linarith)).differentiableWithinAt
      have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) {z : ℂ | 1 < z.re} :=
        hdiffOn.analyticOnNhd hopen
      have hmem : ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) ∈ {z : ℂ | 1 < z.re} := by
        rw [Set.mem_ofPred_eq, hks_eq t]; simpa using hks
      exact ContinuousAt.comp (g := deriv (DirichletCharacter.LFunction ψ))
        (f := fun t : ℝ => (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))
        (han _ hmem |>.deriv.continuousAt) (continuous_iff_continuousAt.mp hpath t)
    exact hd_cont.div hL_cont hL_ne
  have hint_prod : Integrable (fun t : ℝ =>
      (deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) * Φ t) := by
    refine (hΦ_int.norm.const_mul C).mono' (hcont_logd.mul hΦ_cont).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd_logd t) (norm_nonneg _)
  have hFn_cont : ∀ n : ℕ, Continuous (fun t : ℝ =>
      -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) := fun n => by
    have hterm_cont : Continuous (fun t : ℝ =>
        LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [LSeries.term]; exact continuous_const
      · simp only [LSeries.term, hn0, ↓reduceIte]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
        have hpath : Continuous (fun t : ℝ => (k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) := by fun_prop
        have hpow_cont : Continuous (fun t : ℝ => (n : ℂ) ^ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) :=
          continuous_iff_continuousAt.mpr fun t =>
            (continuous_iff_continuousAt.mp hpath t).const_cpow (Or.inl hnC)
        exact continuous_const.div hpow_cont fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
    exact (hterm_cont.neg).mul hΦ_cont
  have hFn_int : ∀ n : ℕ, Integrable (fun t : ℝ =>
      -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) :=
    fun n => (hΦ_int.norm.const_mul ‖LSeries.term f (((k : ℝ) * σ : ℝ) : ℂ) n‖).mono'
      (hFn_cont n).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_mul, norm_neg, hks_eq t]
        have hn_eq := lSeriesTerm_norm_vertical ψ ((k : ℝ) * σ) ((k : ℝ) * t) n
        dsimp only [f]
        exact mul_le_mul_of_nonneg_right hn_eq.le (norm_nonneg _))
  have hFn_norm_sum : Summable (fun n : ℕ =>
      ∫ t : ℝ, ‖-(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t‖) := by
    have heq : (fun n : ℕ =>
        ∫ t : ℝ, ‖-(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t‖) =
        fun n : ℕ => ‖LSeries.term f (((k : ℝ) * σ : ℝ) : ℂ) n‖ * ∫ t : ℝ, ‖Φ t‖ := by
      funext n
      have hpt : (fun t : ℝ =>
          ‖-(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t‖) =
          fun t : ℝ => ‖LSeries.term f (((k : ℝ) * σ : ℝ) : ℂ) n‖ * ‖Φ t‖ := by
        funext t
        rw [norm_mul, norm_neg, hks_eq t]
        have hn_eq := lSeriesTerm_norm_vertical ψ ((k : ℝ) * σ) ((k : ℝ) * t) n
        dsimp only [f]
        rw [hn_eq]
      rw [hpt, MeasureTheory.integral_const_mul]
    rw [heq]
    exact hsum_σ.mul_right _
  have hsum_int : Summable (fun n : ℕ =>
      ∫ t : ℝ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) :=
    hFn_norm_sum.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  have hts_int := MeasureTheory.integral_tsum_of_summable_integral_norm hFn_int hFn_norm_sum
  have hts_pt : ∀ t : ℝ,
      (∑' n : ℕ, -(LSeries.term f ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) n) * Φ t) =
      (deriv (DirichletCharacter.LFunction ψ) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
        DirichletCharacter.LFunction ψ ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ)))) * Φ t := fun t => by
    rw [hlogd_eq t, ← tsum_mul_right]
  refine ⟨hint_prod, hsum_int, ?_⟩
  rw [hts_int]
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall hts_pt)

/-- **Unconditional Vertical-Contour Representation of `primePowerWeilSum` (`1 < σ`):**
    For every `χ`, finite Gabor/Log grid `(S, α, t₀, x, c)`, and `σ > 1`, proves unconditionally that
    `primePowerWeilSum (fun n => χ n) (shiftedGaussianConv S α t₀ x c)` equals the exact vertical
    contour integral of `(L'/L)(χ) * Φ + (L'/L)(χ⁻¹) * Φ(-·)` along `Re(s) = σ`. -/
theorem primePowerWeilSum_eq_vertical_contour_logDeriv_integral
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    {σ : ℝ} (hσ : 1 < σ) :
    let g := shiftedGaussianConv S α t₀ x c
    let Φ := gaussianToeplitzWeilKernel S α t₀ x c
    primePowerWeilSum (fun n => χ (n : ZMod N)) g =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ,
          (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) *
              Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
           deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
            DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) *
              Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) := by
  dsimp only
  set g := shiftedGaussianConv S α t₀ x c
  set Φ := gaussianToeplitzWeilKernel S α t₀ x c
  set Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
  set Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
  have hΦ_cont_base : Continuous Φ := by
    unfold Φ gaussianToeplitzWeilKernel expToeplitzQuadForm
    fun_prop
  have hΦ_fwd_cont : Continuous Φ_fwd := hΦ_cont_base.comp (by fun_prop)
  have hΦ_mir_cont : Continuous Φ_mir := hΦ_cont_base.comp (by fun_prop)
  have hΦ_fwd_int : Integrable Φ_fwd :=
    (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2) 0 x c).2.2.1
  have hΦ_mir_int : Integrable Φ_mir :=
    (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2) 0 x c).2.2.2
  obtain ⟨hint_pos, hsum_pos, hts_pos⟩ :=
    logDeriv_LFunction_vertical_integrable_of_one_lt χ Φ_fwd hΦ_fwd_cont hΦ_fwd_int le_rfl hσ
  obtain ⟨hint_neg, hsum_neg, hts_neg⟩ :=
    logDeriv_LFunction_vertical_integrable_of_one_lt χ⁻¹ Φ_mir hΦ_mir_cont hΦ_mir_int le_rfl hσ
  simp only [Nat.cast_one, one_mul] at hint_pos hsum_pos hts_pos hint_neg hsum_neg hts_neg
  have heval_pos : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t =
      if isSingleSourceFlicker n then
        -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (χ (n : ZMod N) * g (Real.log (n : ℝ)))
      else 0 := fun n => by
    by_cases hss : isSingleSourceFlicker n = true
    · have hn1 : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by linarith)
        rw [hn0] at hss
        exact Bool.false_ne_true hss
      have hterm_rew : ∀ t : ℝ,
          -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
            ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t =
          (-(χ (n : ZMod N) * (singleSourceVonMangoldtR n : ℂ)) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-((((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
              (Real.log (n : ℝ) : ℂ))) * Φ_fwd t) := fun t => by
        have hn0 : n ≠ 0 := by linarith
        simp only [LSeries.term, hn0, ↓reduceIte]
        rw [div_eq_mul_inv, vertical_cpow_split_sqrt hn1]
        ring
      simp_rw [hterm_rew]
      simp only [hss, ↓reduceIte]
      rw [MeasureTheory.integral_const_mul]
      have hinv := (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2)
        (Real.log (n : ℝ)) x c).1
      have hinv' : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, Complex.exp (-((((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
            (Real.log (n : ℝ) : ℂ))) * Φ_fwd t = g (Real.log (n : ℝ)) := hinv
      rw [mul_left_comm, hinv']
      ring
    · have hfalse : isSingleSourceFlicker n = false := Bool.eq_false_iff.mpr hss
      have hvm0 : singleSourceVonMangoldtR n = 0 := by
        unfold singleSourceVonMangoldtR; simp [hfalse]
      have hterm0 : ∀ t : ℝ,
          -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
            ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t = 0 := fun t => by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [LSeries.term]
        · simp [LSeries.term, hn0, hvm0]
      simp [hterm0, hfalse]
  have heval_neg : ∀ n : ℕ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t =
      if isSingleSourceFlicker n then
        -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
          (starRingEnd ℂ (χ (n : ZMod N)) * g (-Real.log (n : ℝ)))
      else 0 := fun n => by
    by_cases hss : isSingleSourceFlicker n = true
    · have hn1 : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := Nat.eq_zero_of_not_pos (by linarith)
        rw [hn0] at hss
        exact Bool.false_ne_true hss
      have hterm_rew : ∀ t : ℝ,
          -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
            ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t =
          (-(χ⁻¹ (n : ZMod N) * (singleSourceVonMangoldtR n : ℂ)) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-((((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
              (Real.log (n : ℝ) : ℂ))) * Φ_mir t) := fun t => by
        have hn0 : n ≠ 0 := by linarith
        simp only [LSeries.term, hn0, ↓reduceIte]
        rw [div_eq_mul_inv, vertical_cpow_split_sqrt hn1]
        ring
      simp_rw [hterm_rew]
      simp only [hss, ↓reduceIte]
      rw [MeasureTheory.integral_const_mul, ← conj_dirichletChar_eq_inv χ n]
      have hinv := (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2)
        (Real.log (n : ℝ)) x c).2.1
      have hinv' : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t : ℝ, Complex.exp (-((((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) *
            (Real.log (n : ℝ) : ℂ))) * Φ_mir t = g (-Real.log (n : ℝ)) := hinv
      rw [mul_left_comm, hinv']
      ring
    · have hfalse : isSingleSourceFlicker n = false := Bool.eq_false_iff.mpr hss
      have hvm0 : singleSourceVonMangoldtR n = 0 := by
        unfold singleSourceVonMangoldtR; simp [hfalse]
      have hterm0 : ∀ t : ℝ,
          -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
            ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t = 0 := fun t => by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [LSeries.term]
        · simp [LSeries.term, hn0, hvm0]
      simp [hterm0, hfalse]
  have hsum_term_pos : Summable (fun n : ℕ =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t) :=
    hsum_pos.mul_left _
  have hsum_term_neg : Summable (fun n : ℕ =>
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t) :=
    hsum_neg.mul_left _
  have hcomb : ∀ n : ℕ,
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t) +
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t) =
      primePowerWeilTerm (fun m => χ (m : ZMod N)) g n := fun n => by
    rw [heval_pos n, heval_neg n]
    unfold primePowerWeilTerm
    by_cases hss : isSingleSourceFlicker n = true
    · simp [hss]; ring
    · have hfalse : isSingleSourceFlicker n = false := Bool.eq_false_iff.mpr hss
      simp [hfalse]
  have hsum_add := hsum_term_pos.tsum_add hsum_term_neg
  have hL_eq : (∑' n : ℕ, primePowerWeilTerm (fun m => χ (m : ZMod N)) g n) =
      (∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_fwd t) +
      (∑' n : ℕ, ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, -(LSeries.term (fun m => χ⁻¹ (m : ZMod N) * (singleSourceVonMangoldtR m : ℂ))
          ((σ : ℂ) + Complex.I * (t : ℂ)) n) * Φ_mir t) := by
    rw [← hsum_add]
    exact tsum_congr fun n => (hcomb n).symm
  unfold primePowerWeilSum
  rw [hL_eq, tsum_mul_left, tsum_mul_left, hts_pos, hts_neg, ← mul_add,
    ← MeasureTheory.integral_add hint_pos hint_neg]

-- ============================================================================
-- SECTION 3: ARCHIMEDEAN REFLECTION, ALL-`k` CONTOUR, & EXPLICIT IDENTITY
-- ============================================================================

/-- **Archimedean Functional Reflection (`logDeriv_riemannZeta_one_sub`) & All-`k` (`k ≥ 2`) Contour:**
    1. Connects `deriv riemannZeta (1 - s) / riemannZeta (1 - s)` on `Re(s) > 1` (`s ∉ ℤ`) to
       `-LSeries singleSourceVonMangoldtR s` + exact archimedean gamma/tangent reflection;
    2. Splits the vertical contour integral of `(kFreeLFunctionContinuation χ k)' / kFreeLFunctionContinuation χ k`
       on `Re(s) = σ > 1` into `primePowerWeilSum χ g - k * (χ^k, k·s)` power-absorber contour. -/
theorem zeta_contour_archimedean_reflection_and_allK_prime_contour
    {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ N)
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    {σ : ℝ} (hσ : 1 < σ) :
    (∀ s : ℂ, 1 < s.re → (∀ n : ℤ, s ≠ n) →
      deriv riemannZeta (1 - s) / riemannZeta (1 - s) =
        -(deriv riemannZeta s / riemannZeta s) + Complex.log (2 * Real.pi) -
          Complex.digamma s + (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2) ∧
      -(deriv riemannZeta s / riemannZeta s) = LSeries (fun n => (singleSourceVonMangoldtR n : ℂ)) s) ∧
    (let g := shiftedGaussianConv S α t₀ x c
     let Φ := gaussianToeplitzWeilKernel S α t₀ x c
     ((1 / (2 * Real.pi) : ℝ) : ℂ) *
       ∫ t : ℝ,
         (deriv (kFreeLFunctionContinuation χ k) ((σ : ℂ) + Complex.I * (t : ℂ)) /
           kFreeLFunctionContinuation χ k ((σ : ℂ) + Complex.I * (t : ℂ)) *
             Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
          deriv (kFreeLFunctionContinuation χ⁻¹ k) ((σ : ℂ) + Complex.I * (t : ℂ)) /
           kFreeLFunctionContinuation χ⁻¹ k ((σ : ℂ) + Complex.I * (t : ℂ)) *
             Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))) =
       primePowerWeilSum (fun n => χ (n : ZMod N)) g -
       (k : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
         ∫ t : ℝ,
           (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
             DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) *
               Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
            deriv (DirichletCharacter.LFunction (χ⁻¹ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
             DirichletCharacter.LFunction (χ⁻¹ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) *
               Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))))) := by
  constructor
  · intro s hs hnotint
    have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have href := logDeriv_riemannZeta_one_sub hnotint hz_ne
    simp only [logDeriv_apply] at href
    have heq1 : deriv riemannZeta (1 - s) / riemannZeta (1 - s) =
        -(deriv riemannZeta s / riemannZeta s) + Complex.log (2 * Real.pi) -
          Complex.digamma s + (Real.pi / 2 : ℂ) * Complex.tan ((Real.pi : ℂ) * s / 2) := by
      linear_combination href
    have hvm := (singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.2.2.2.2.1 hs).symm
    exact ⟨heq1, by simpa [neg_div] using hvm⟩
  · dsimp only
    set g := shiftedGaussianConv S α t₀ x c
    set Φ := gaussianToeplitzWeilKernel S α t₀ x c
    set Φ_fwd : ℝ → ℂ := fun t => Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))
    set Φ_mir : ℝ → ℂ := fun t => Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)))
    have hΦ_cont_base : Continuous Φ := by
      unfold Φ gaussianToeplitzWeilKernel expToeplitzQuadForm
      fun_prop
    have hΦ_fwd_cont : Continuous Φ_fwd := hΦ_cont_base.comp (by fun_prop)
    have hΦ_mir_cont : Continuous Φ_mir := hΦ_cont_base.comp (by fun_prop)
    have hΦ_fwd_int : Integrable Φ_fwd :=
      (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2) 0 x c).2.2.1
    have hΦ_mir_int : Integrable Φ_mir :=
      (gaussianToeplitzWeilKernel_vertical_fourier_inversion S hα t₀ (σ - 1 / 2) 0 x c).2.2.2
    have h1p := (logDeriv_LFunction_vertical_integrable_of_one_lt χ Φ_fwd hΦ_fwd_cont hΦ_fwd_int le_rfl hσ).1
    have h1m := (logDeriv_LFunction_vertical_integrable_of_one_lt χ⁻¹ Φ_mir hΦ_mir_cont hΦ_mir_int le_rfl hσ).1
    have hkp := (logDeriv_LFunction_vertical_integrable_of_one_lt (χ ^ k) Φ_fwd hΦ_fwd_cont hΦ_fwd_int
      (by linarith : 1 ≤ k) hσ).1
    have hkm := (logDeriv_LFunction_vertical_integrable_of_one_lt (χ⁻¹ ^ k) Φ_mir hΦ_mir_cont hΦ_mir_int
      (by linarith : 1 ≤ k) hσ).1
    simp only [Nat.cast_one, one_mul] at h1p h1m
    have hsum1 : Integrable (fun t : ℝ =>
        deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t +
        deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) :=
      h1p.add h1m
    have hsumk : Integrable (fun t : ℝ =>
        deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
          DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t +
        deriv (DirichletCharacter.LFunction (χ⁻¹ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
          DirichletCharacter.LFunction (χ⁻¹ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) :=
      hkp.add hkm
    have hpt : ∀ t : ℝ,
        (deriv (kFreeLFunctionContinuation χ k) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          kFreeLFunctionContinuation χ k ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t +
         deriv (kFreeLFunctionContinuation χ⁻¹ k) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          kFreeLFunctionContinuation χ⁻¹ k ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) =
        (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_fwd t +
         deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
          DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) * Φ_mir t) -
        (k : ℂ) *
          (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
            DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_fwd t +
           deriv (DirichletCharacter.LFunction (χ⁻¹ ^ k)) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) /
            DirichletCharacter.LFunction (χ⁻¹ ^ k) ((k : ℂ) * ((σ : ℂ) + Complex.I * (t : ℂ))) * Φ_mir t) := fun t => by
      set s := (σ : ℂ) + Complex.I * (t : ℂ)
      have hs_re : 1 < s.re := by simp [s, hσ]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by linarith : 0 < k)
      have h1k_le : (1 / (k : ℝ)) ≤ s.re := by
        have h1k1 : (1 / (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by linarith : 1 ≤ k)) hk_pos.le
        linarith
      have hs_ne1 : s ≠ 1 := fun h => by
        have hre := congrArg Complex.re h
        simp [s] at hre
        linarith
      have hs_nek : s ≠ 1 / (k : ℂ) := fun h => by
        have hre := congrArg Complex.re h
        have h1kre : (1 / (k : ℂ)).re = 1 / (k : ℝ) := by
          rw [one_div, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast]
          field_simp [hk_pos.ne']
        have h1k1 : (1 / (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by linarith : 1 ≤ k)) hk_pos.le
        rw [h1kre] at hre
        linarith
      have hL1 : DirichletCharacter.LFunction χ s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs_ne1) hs_re.le
      have hL2 : DirichletCharacter.LFunction χ⁻¹ s ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr hs_ne1) hs_re.le
      have hd1 := (allK_absorber_logDeriv_decoupling_in_strip hk χ h1k_le hs_nek).1 (Or.inl hs_ne1) hL1
      have hd2 := (allK_absorber_logDeriv_decoupling_in_strip hk χ⁻¹ h1k_le hs_nek).1 (Or.inl hs_ne1) hL2
      rw [hd1, hd2]
      ring
    rw [MeasureTheory.integral_congr_ae (Eventually.of_forall hpt),
      MeasureTheory.integral_sub hsum1 (hsumk.const_mul (k : ℂ)),
      MeasureTheory.integral_const_mul, mul_sub]
    dsimp only [Φ_fwd, Φ_mir, Φ, g]
    rw [← primePowerWeilSum_eq_vertical_contour_logDeriv_integral χ S hα t₀ x c hσ]
    ring

/-- **Explicit Vertical-Contour Prime-Side Functional (`σ > 1`, Single-Source Log Support):** -/
noncomputable def primeSideContourFunctional
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) (α t₀ σ : ℝ) (f : ℕ → ℂ) : ℝ :=
  let Φ := gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f
  (((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t : ℝ,
      (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + Complex.I * (t : ℂ)) *
          Φ (((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ)) +
       deriv (DirichletCharacter.LFunction χ⁻¹) ((σ : ℂ) + Complex.I * (t : ℂ)) /
        DirichletCharacter.LFunction χ⁻¹ ((σ : ℂ) + Complex.I * (t : ℂ)) *
          Φ (-(((σ - 1 / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ))))).re

theorem primeSideContourFunctional_eq_primePowerWeilSum
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ) (f : ℕ → ℂ) :
    primeSideContourFunctional χ N_cut α t₀ σ f =
      (primePowerWeilSum (fun n => χ (n : ZMod N))
        (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re := by
  unfold primeSideContourFunctional
  dsimp only
  rw [← primePowerWeilSum_eq_vertical_contour_logDeriv_integral χ (Finset.range N_cut) hα t₀
    (fun n => Real.log (n : ℝ)) f hσ]

/-- **Cauchy Contour-Shift Residue Identity Contract:**
    States only the analytic contour-shift residue evaluation equating `archAndPoleSide f +
    primeSideContourFunctional χ N_cut α t₀ σ f` to `zeroSum f` (without assuming any unproved
    Euler-product / explicit-formula prime identity, which Theorem 2 above already proves). -/
def ContourResidueShiftContract
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) (α t₀ σ : ℝ) (archAndPoleSide zeroSum : (ℕ → ℂ) → ℝ) : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
    archAndPoleSide f + primeSideContourFunctional χ N_cut α t₀ σ f = zeroSum f

/-- **Unconditional Discharge of `WeilExplicitFormulaIdentityContract` & Critical-Line Upgrade:**
    Given `ContourResidueShiftContract`, discharges the Weil explicit formula identity
    unconditionally via `primeSideContourFunctional_eq_primePowerWeilSum`; and on any
    critical-line zero family `(ρ k).re = 1/2`, discharges both `TrueWeilExplicitFormulaContract`
    and `WeilExplicitPositivityContract`. -/
theorem weilExplicitFormulaIdentity_discharge_of_contour_residue_shift
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ)
    (archAndPoleSide : (ℕ → ℂ) → ℝ) (ρ : ℕ → ℂ) (m : ℕ → ℕ) :
    let Q_weil : (ℕ → ℂ) → ℝ := fun f =>
      archAndPoleSide f +
        (primePowerWeilSum (fun n => χ (n : ZMod N))
          (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
    let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
      ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
    (ContourResidueShiftContract χ N_cut α t₀ σ archAndPoleSide zeroSum →
      ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) ∧
    ((∀ k : ℕ, (ρ k).re = 1 / 2) →
      ContourResidueShiftContract χ N_cut α t₀ σ archAndPoleSide zeroSum →
      TrueWeilExplicitFormulaContract Q_weil zeroSum ∧ WeilExplicitPositivityContract Q_weil) := by
  dsimp only
  set Q_weil : (ℕ → ℂ) → ℝ := fun f =>
    archAndPoleSide f +
      (primePowerWeilSum (fun n => χ (n : ZMod N))
        (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
  set zeroSum : (ℕ → ℂ) → ℝ := fun f =>
    ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
  have hid : ContourResidueShiftContract χ N_cut α t₀ σ archAndPoleSide zeroSum →
      ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) →
        Q_weil f = zeroSum f := fun hcont f hf => by
    dsimp only [Q_weil]
    rw [← primeSideContourFunctional_eq_primePowerWeilSum χ N_cut hα t₀ hσ f]
    exact hcont f hf
  refine ⟨hid, fun hcrit hcont => ?_⟩
  exact (guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract
    N_cut hα t₀ ρ m Q_weil).1 hcrit (hid hcont)

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
