module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
public import RiemannHypothesis.Research.SignedClockToThetaAbsorberBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiGrowthCriterion
open ExactFlickerTheorem.RiemannHypothesis.Research.SignedClockToThetaAbsorberBridge

@[expose] public section

-- ============================================================================
-- SECTION 1 (`GRH5.1`): UNITARY HILBERT-90 / BURAU HERMITIAN TOEPLITZ POSITIVITY
--                       VS. OFF-LINE HYPERBOLIC SHEAR REFUTATION
-- ============================================================================

/-- Exponential Toeplitz quadratic form `∑_{j,k ∈ S} c_j conj(c_k) exp(z (x_j - x_k))`. -/
noncomputable def expToeplitzQuadForm {ι : Type*} (S : Finset ι) (z : ℂ) (x : ι → ℝ) (c : ι → ℂ) : ℂ :=
  ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) * Complex.exp (z * ((x j - x k : ℝ) : ℂ))

/-- Discrete Toeplitz quadratic form `∑_{j,k < N} c_j conj(c_k) u^{j - k}` for a complex phase `u`. -/
noncomputable def unitaryToeplitzForm (N : ℕ) (u : ℂ) (c : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, c j * starRingEnd ℂ (c k) * u ^ ((j : ℤ) - (k : ℤ))

private theorem expToeplitzQuadForm_factor {ι : Type*} (S : Finset ι) (z : ℂ) (x : ι → ℝ) (c : ι → ℂ) :
    expToeplitzQuadForm S z x c =
      (∑ j ∈ S, c j * Complex.exp (z * (x j : ℂ))) *
      (∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-(z * (x k : ℂ)))) := by
  unfold expToeplitzQuadForm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show z * ((x j - x k : ℝ) : ℂ) = z * (x j : ℂ) + -(z * (x k : ℂ)) by push_cast; ring, Complex.exp_add]
  ring

private theorem expToeplitzQuadForm_criticalLine {ι : Type*} (S : Finset ι) {z : ℂ} (hre : z.re = 0)
    (x : ι → ℝ) (c : ι → ℂ) :
    expToeplitzQuadForm S z x c =
      ((Complex.normSq (∑ j ∈ S, c j * Complex.exp (z * (x j : ℂ))) : ℝ) : ℂ) ∧
    (expToeplitzQuadForm S z x c).im = 0 ∧
    0 ≤ (expToeplitzQuadForm S z x c).re := by
  have hconj_z : starRingEnd ℂ z = -z := by apply Complex.ext <;> simp [hre]
  have hsum_conj : ∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-(z * (x k : ℂ))) =
      starRingEnd ℂ (∑ k ∈ S, c k * Complex.exp (z * (x k : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, hconj_z, Complex.conj_ofReal, neg_mul]
  have heq : expToeplitzQuadForm S z x c =
      ((Complex.normSq (∑ j ∈ S, c j * Complex.exp (z * (x j : ℂ))) : ℝ) : ℂ) := by
    rw [expToeplitzQuadForm_factor, hsum_conj, Complex.mul_conj]
  exact ⟨heq, by rw [heq, Complex.ofReal_im], by rw [heq, Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩

private theorem sinh_sq_pos_of_ne_zero {a : ℝ} (ha : a ≠ 0) : 0 < Real.sinh a ^ 2 :=
  sq_pos_of_ne_zero fun hs => ha (by
    have h1 : Real.exp a = Real.exp (-a) := by rw [Real.sinh_eq] at hs; linarith
    linarith [Real.exp_injective h1])

private theorem sinh_sq_identity_complex (a : ℝ) :
    (1 - Complex.exp (a : ℂ)) * (1 - Complex.exp (-(a : ℂ))) =
      ((-4 * Real.sinh (a / 2) ^ 2 : ℝ) : ℂ) := by
  have hreal : (1 - Real.exp a) * (1 - Real.exp (-a)) = -4 * Real.sinh (a / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 : Real.exp (-(a / 2)) ^ 2 = Real.exp (-a) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h3 : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg] using congrArg Complex.ofReal hreal

private theorem expToeplitzQuadForm_fin2 (z : ℂ) (x : Fin 2 → ℝ) (c : Fin 2 → ℂ) :
    expToeplitzQuadForm Finset.univ z x c =
      (c 0 * Complex.exp (z * (x 0 : ℂ)) + c 1 * Complex.exp (z * (x 1 : ℂ))) *
      (starRingEnd ℂ (c 0) * Complex.exp (-(z * (x 0 : ℂ))) +
       starRingEnd ℂ (c 1) * Complex.exp (-(z * (x 1 : ℂ)))) := by
  rw [expToeplitzQuadForm_factor, Fin.sum_univ_two, Fin.sum_univ_two]

private theorem exp_complex_period_two_pi_mul_I (w : ℂ) (Δ : ℝ)
    (hper : w.im * Δ = 0 ∨ w.im * Δ = 2 * Real.pi ∨ w.im * Δ = -(2 * Real.pi)) :
    Complex.exp (w * (Δ : ℂ)) = Complex.exp ((w.re * Δ : ℝ) : ℂ) := by
  have hw : w * (Δ : ℂ) = ((w.re * Δ : ℝ) : ℂ) + ((w.im * Δ : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    push_cast; ring
  rw [hw, Complex.exp_add]
  suffices h1 : Complex.exp (((w.im * Δ : ℝ) : ℂ) * Complex.I) = 1 by rw [h1, mul_one]
  rcases hper with h0 | hp | hm
  · rw [h0]; simp
  · rw [hp]; push_cast; exact Complex.exp_two_pi_mul_I
  · rw [hm]; push_cast
    rw [show -(2 * (Real.pi : ℂ)) * Complex.I = -(2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- **`GRH5.1a` (Exact Critical-Line ↔ Hermitian Toeplitz PSD Dichotomy & Bilateral Quartet Refutation):**
    1. On the critical line (`z.re = 0`), `expToeplitzQuadForm S z x c = ‖∑ c_j e^{z x_j}‖^2 ≥ 0` unconditionally.
    2. Off the critical line (`z.re ≠ 0`), with pure real weights `c = ![1, -1]` and shift
       `Δ = if z.im = 0 then 1 else 2π / |z.im|`, EVERY member `w ∈ {z, -z, conj z, -conj z}`
       of the `#144`/`#145` bilateral quartet evaluates to `-4 sinh^2(z.re * Δ / 2) < 0`
       (quartet sum `-16 sinh^2(z.re * Δ / 2) < 0`).
    3. Exact `↔` characterization: `expToeplitzQuadForm` on `Fin 2` is real-nonnegative for all `(x, c)`
       iff `z.re = 0` (placing every nonzero `z` on `#145`'s Negative PseudoPrime Ray). -/
theorem expToeplitzQuadForm_psd_iff_criticalLine_and_quartet_refutation (z : ℂ) :
    (z.re = 0 → ∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ) (c : ι → ℂ),
      expToeplitzQuadForm S z x c =
        ((Complex.normSq (∑ j ∈ S, c j * Complex.exp (z * (x j : ℂ))) : ℝ) : ℂ) ∧
      (expToeplitzQuadForm S z x c).im = 0 ∧
      0 ≤ (expToeplitzQuadForm S z x c).re) ∧
    (z.re ≠ 0 →
      let Δ : ℝ := if z.im = 0 then 1 else 2 * Real.pi / |z.im|
      let x : Fin 2 → ℝ := ![0, Δ]
      let c : Fin 2 → ℂ := ![1, -1]
      0 < Δ ∧
      (∀ w : ℂ, (w = z ∨ w = -z ∨ w = starRingEnd ℂ z ∨ w = -starRingEnd ℂ z) →
        expToeplitzQuadForm Finset.univ w x c = ((-4 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ)) ∧
      (expToeplitzQuadForm Finset.univ z x c + expToeplitzQuadForm Finset.univ (-z) x c +
       expToeplitzQuadForm Finset.univ (starRingEnd ℂ z) x c +
       expToeplitzQuadForm Finset.univ (-starRingEnd ℂ z) x c) =
        ((-16 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ) ∧
      -16 * Real.sinh (z.re * Δ / 2) ^ 2 < 0) ∧
    ((∀ (x : Fin 2 → ℝ) (c : Fin 2 → ℂ),
        (expToeplitzQuadForm Finset.univ z x c).im = 0 ∧
        0 ≤ (expToeplitzQuadForm Finset.univ z x c).re) ↔ z.re = 0) ∧
    (z.re = 0 ∧ z.im ≠ 0 ↔ (z * z).im = 0 ∧ (z * z).re < 0) := by
  have hoff : z.re ≠ 0 →
      let Δ : ℝ := if z.im = 0 then 1 else 2 * Real.pi / |z.im|
      let x : Fin 2 → ℝ := ![0, Δ]
      let c : Fin 2 → ℂ := ![1, -1]
      0 < Δ ∧
      (∀ w : ℂ, (w = z ∨ w = -z ∨ w = starRingEnd ℂ z ∨ w = -starRingEnd ℂ z) →
        expToeplitzQuadForm Finset.univ w x c = ((-4 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ)) ∧
      (expToeplitzQuadForm Finset.univ z x c + expToeplitzQuadForm Finset.univ (-z) x c +
       expToeplitzQuadForm Finset.univ (starRingEnd ℂ z) x c +
       expToeplitzQuadForm Finset.univ (-starRingEnd ℂ z) x c) =
        ((-16 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ) ∧
      -16 * Real.sinh (z.re * Δ / 2) ^ 2 < 0 := by
    intro hre; dsimp only
    set Δ : ℝ := if z.im = 0 then 1 else 2 * Real.pi / |z.im|
    have hΔ_pos : 0 < Δ := by
      by_cases hi : z.im = 0
      · simp [Δ, hi]
      · simp only [Δ, hi, ↓reduceIte]; exact div_pos (by positivity [Real.pi_pos]) (abs_pos.mpr hi)
    have hzim_per : z.im * Δ = 0 ∨ z.im * Δ = 2 * Real.pi ∨ z.im * Δ = -(2 * Real.pi) := by
      by_cases hi : z.im = 0
      · left; simp [hi]
      · right; rw [show Δ = 2 * Real.pi / |z.im| by simp [Δ, hi]]
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · right; rw [abs_of_neg hlt]; field_simp [hi]
        · left; rw [abs_of_pos hgt]; field_simp [hi]
    have hper_neg : ∀ u : ℝ, (u = 0 ∨ u = 2 * Real.pi ∨ u = -(2 * Real.pi)) →
        (-u = 0 ∨ -u = 2 * Real.pi ∨ -u = -(2 * Real.pi)) := by
      rintro u (h | h | h) <;> [left; (right; right); (right; left)] <;> simp [h]
    have hw_eval : ∀ w : ℂ, (w = z ∨ w = -z ∨ w = starRingEnd ℂ z ∨ w = -starRingEnd ℂ z) →
        expToeplitzQuadForm Finset.univ w ![0, Δ] ![1, -1] =
          ((-4 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ) := by
      intro w hw
      have hw_im : w.im * Δ = 0 ∨ w.im * Δ = 2 * Real.pi ∨ w.im * Δ = -(2 * Real.pi) := by
        rcases hw with rfl | rfl | rfl | rfl
        · exact hzim_per
        · simpa [neg_mul] using hper_neg (z.im * Δ) hzim_per
        · simpa [neg_mul] using hper_neg (z.im * Δ) hzim_per
        · simpa using hzim_per
      have hw_im_neg : (-w).im * Δ = 0 ∨ (-w).im * Δ = 2 * Real.pi ∨ (-w).im * Δ = -(2 * Real.pi) := by
        simpa [neg_mul] using hper_neg (w.im * Δ) hw_im
      rw [expToeplitzQuadForm_fin2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
        neg_zero, Complex.exp_zero, mul_one, map_one, map_neg, neg_one_mul, ← sub_eq_add_neg]
      rw [show -(w * (Δ : ℂ)) = (-w) * (Δ : ℂ) by ring,
        exp_complex_period_two_pi_mul_I w Δ hw_im,
        exp_complex_period_two_pi_mul_I (-w) Δ hw_im_neg,
        show (((-w).re * Δ : ℝ) : ℂ) = -((w.re * Δ : ℝ) : ℂ) by simp,
        sinh_sq_identity_complex (w.re * Δ)]
      have hsq : Real.sinh (w.re * Δ / 2) ^ 2 = Real.sinh (z.re * Δ / 2) ^ 2 := by
        rcases hw with rfl | rfl | rfl | rfl <;> simp [neg_mul, neg_div]
      rw [hsq]
    have hsum4 : (expToeplitzQuadForm Finset.univ z ![0, Δ] ![1, -1] +
        expToeplitzQuadForm Finset.univ (-z) ![0, Δ] ![1, -1] +
        expToeplitzQuadForm Finset.univ (starRingEnd ℂ z) ![0, Δ] ![1, -1] +
        expToeplitzQuadForm Finset.univ (-starRingEnd ℂ z) ![0, Δ] ![1, -1]) =
        ((-16 * Real.sinh (z.re * Δ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [hw_eval z (Or.inl rfl), hw_eval (-z) (Or.inr (Or.inl rfl)),
        hw_eval (starRingEnd ℂ z) (Or.inr (Or.inr (Or.inl rfl))),
        hw_eval (-starRingEnd ℂ z) (Or.inr (Or.inr (Or.inr rfl)))]
      push_cast; ring
    have hneg16 : -16 * Real.sinh (z.re * Δ / 2) ^ 2 < 0 := by
      have hpos := sinh_sq_pos_of_ne_zero (a := z.re * Δ / 2) (by
        intro h0; have hm : z.re * Δ = 0 := by linarith
        rcases mul_eq_zero.mp hm with hr | hd
        · exact hre hr
        · exact hΔ_pos.ne' hd)
      linarith
    exact ⟨hΔ_pos, hw_eval, hsum4, hneg16⟩
  refine ⟨fun hre {ι} S x c => expToeplitzQuadForm_criticalLine S hre x c, hoff, ?_,
    (grh_absorber_three_regime_classification z).1⟩
  constructor
  · intro hall; by_contra hne
    obtain ⟨_, hw, _, hneg16⟩ := hoff hne
    set Δ : ℝ := if z.im = 0 then 1 else 2 * Real.pi / |z.im|
    have hnn := (hall ![0, Δ] ![1, -1]).2
    rw [hw z (Or.inl rfl), Complex.ofReal_re] at hnn; linarith
  · intro hre x c
    exact ⟨(expToeplitzQuadForm_criticalLine Finset.univ hre x c).2.1,
      (expToeplitzQuadForm_criticalLine Finset.univ hre x c).2.2⟩

/-- **`GRH5.1b` (Unitary Hilbert-90 & Gaussian Burau Hermitian Toeplitz PSD Theorem):**
    Every unit-circle phase `u` (`Complex.normSq u = 1`) generates a Hermitian PSD Toeplitz form
    `T_{j,k} = u^{j - k}`, instantiated directly to `#085` `signedHilbert90GridSwitch t r`
    and `G7b`/`#133` Gaussian Burau 4-cycle parameter `gaussIntToComplex (chi4BurauParam p)`. -/
theorem hilbert90_and_burau_unitary_toeplitz_psd (N : ℕ) (c : ℕ → ℂ) :
    (∀ u : ℂ, Complex.normSq u = 1 →
      unitaryToeplitzForm N u c = ((Complex.normSq (∑ j ∈ Finset.range N, c j * u ^ j) : ℝ) : ℂ) ∧
      (unitaryToeplitzForm N u c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N u c).re) ∧
    (∀ (t r : ℤ), (t ≠ 0 ∨ r ≠ 0) →
      (unitaryToeplitzForm N (signedHilbert90GridSwitch t r) c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N (signedHilbert90GridSwitch t r) c).re) ∧
    (∀ {p : ℕ}, p % 2 = 1 →
      Complex.normSq (gaussIntToComplex (chi4BurauParam p)) = 1 ∧
      (unitaryToeplitzForm N (gaussIntToComplex (chi4BurauParam p)) c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N (gaussIntToComplex (chi4BurauParam p)) c).re) := by
  have hgen : ∀ u : ℂ, Complex.normSq u = 1 →
      unitaryToeplitzForm N u c = ((Complex.normSq (∑ j ∈ Finset.range N, c j * u ^ j) : ℝ) : ℂ) ∧
      (unitaryToeplitzForm N u c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N u c).re := by
    intro u hu
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, map_zero] at hu; norm_num at hu
    have hu_inv : u⁻¹ = starRingEnd ℂ u :=
      inv_eq_of_mul_eq_one_right (by rw [Complex.mul_conj, hu]; norm_num)
    have hrew : unitaryToeplitzForm N u c =
        (∑ j ∈ Finset.range N, c j * u ^ j) * starRingEnd ℂ (∑ k ∈ Finset.range N, c k * u ^ k) := by
      unfold unitaryToeplitzForm; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [zpow_sub₀ hu_ne, zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow, hu_inv,
        map_mul, map_pow]; ring
    have heq : unitaryToeplitzForm N u c =
        ((Complex.normSq (∑ j ∈ Finset.range N, c j * u ^ j) : ℝ) : ℂ) := by
      rw [hrew, Complex.mul_conj]
    exact ⟨heq, by rw [heq, Complex.ofReal_im], by rw [heq, Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  refine ⟨hgen, fun t r hne => ?_, fun {p} hodd => ?_⟩
  · have hns := (signedHilbert90GridSwitch_bangZero_axes_and_inv t r).2.2.2.1 hne
    exact ⟨(hgen _ hns).2.1, (hgen _ hns).2.2⟩
  · have hns : Complex.normSq (gaussIntToComplex (chi4BurauParam p)) = 1 := by
      unfold chi4BurauParam gaussIntToComplex
      by_cases h4 : p % 4 = 1
      · simp [h4, Complex.normSq_apply]
      · have hdp := Nat.div_add_mod p 2; rw [hodd] at hdp
        have hdq := Nat.div_add_mod (p / 2) 2
        have h43 : p % 4 = 3 := by
          rcases Nat.mod_two_eq_zero_or_one (p / 2) with hq0 | hq1
          · have hp1 : p = 4 * (p / 2 / 2) + 1 := by linarith
            rw [hp1, Nat.mul_add_mod] at h4; exact False.elim (h4 rfl)
          · have hp3 : p = 4 * (p / 2 / 2) + 3 := by linarith
            rw [hp3, Nat.mul_add_mod]
        simp [h43, Complex.normSq_apply]
    exact ⟨hns, (hgen _ hns).2.1, (hgen _ hns).2.2⟩

-- ============================================================================
-- SECTION 2 (`GRH5.2`): GAUSSIAN-TRANSLATE WEIL TEST FUNCTIONS & EXACT
--                       FOURIER–PARSEVAL CONVOLUTION FACTORIZATION
-- ============================================================================

/-- Frequency-centered Gaussian-translate test function `ϕ(u) = ∑ c_j exp(-α(u - x_j)^2 - i t₀(u - x_j))`. -/
noncomputable def shiftedGaussianTest {ι : Type*} (S : Finset ι) (α t₀ : ℝ)
    (x : ι → ℝ) (c : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ S, c j * Complex.exp (-((α : ℂ) * ((u - x j : ℝ) : ℂ) ^ 2) -
    Complex.I * (t₀ : ℂ) * ((u - x j : ℝ) : ℂ))

/-- Exact Hermitian autocorrelation `(ϕ * ϕ̃)(y) = ∫ ϕ(u) conj(ϕ(u - y)) du`. -/
noncomputable def shiftedGaussianConv {ι : Type*} (S : Finset ι) (α t₀ : ℝ)
    (x : ι → ℝ) (c : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
    Complex.exp (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
      Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ))

/-- Exact Fourier–Mellin transform `ϕ̂(r) = ∫ exp(i r u) ϕ(u) du` for all complex `r : ℂ`. -/
noncomputable def shiftedGaussianFourier {ι : Type*} (S : Finset ι) (α t₀ : ℝ)
    (x : ι → ℝ) (c : ι → ℂ) (r : ℂ) : ℂ :=
  ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (α : ℂ))) *
    ∑ j ∈ S, c j * Complex.exp (Complex.I * r * (x j : ℂ))

/-- Exact Guinand–Weil spectral kernel `H_ϕ(z) = (π/α) exp((z - i t₀)^2 / (2α)) · expToeplitzQuadForm S z x c`
    in the `#122`/`#145` centered coordinate `z = ρ - 1/2 = i r`. -/
noncomputable def gaussianToeplitzWeilKernel {ι : Type*} (S : Finset ι) (α t₀ : ℝ)
    (x : ι → ℝ) (c : ι → ℂ) (z : ℂ) : ℂ :=
  (((Real.pi / α : ℝ) : ℂ)) * Complex.exp ((z - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ))) *
    expToeplitzQuadForm S z x c

private theorem ofReal_pi_div_cpow_half {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
  push_cast; rfl

private theorem integral_shiftedGaussian_single {a : ℝ} (ha : 0 < a) (t₀ x₀ : ℝ) (r : ℂ) :
    ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) *
        Complex.exp (-((a : ℂ) * ((u - x₀ : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((u - x₀ : ℝ) : ℂ)) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (a : ℂ))) *
        Complex.exp (Complex.I * r * (x₀ : ℂ)) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrew : ∀ u : ℝ,
      Complex.exp (Complex.I * r * (u : ℂ)) *
        Complex.exp (-((a : ℂ) * ((u - x₀ : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((u - x₀ : ℝ) : ℂ)) =
      Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2 +
        (2 * (a : ℂ) * (x₀ : ℂ) + Complex.I * (r - (t₀ : ℂ))) * (u : ℂ) +
        (-((a : ℂ) * (x₀ : ℂ) ^ 2) + Complex.I * (t₀ : ℂ) * (x₀ : ℂ))) := fun u => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hrew]
  rw [integral_cexp_quadratic (show (-(a : ℂ)).re < 0 by simpa using ha), neg_neg,
    ofReal_pi_div_cpow_half ha, mul_assoc (((Real.sqrt (Real.pi / a) : ℝ) : ℂ)), ← Complex.exp_add]
  congr 2
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [haC]; linear_combination (r - (t₀ : ℂ)) ^ 2 * hI2

private theorem integrable_shiftedGaussian_single {a : ℝ} (ha : 0 < a) (t₀ x₀ : ℝ) (r : ℂ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * r * (u : ℂ)) *
      Complex.exp (-((a : ℂ) * ((u - x₀ : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((u - x₀ : ℝ) : ℂ))) := by
  refine (integrable_cexp_quadratic (show (0 : ℝ) < (a : ℂ).re by simpa using ha)
    (2 * (a : ℂ) * (x₀ : ℂ) + Complex.I * (r - (t₀ : ℂ)))
    (-((a : ℂ) * (x₀ : ℂ) ^ 2) + Complex.I * (t₀ : ℂ) * (x₀ : ℂ))).congr (Eventually.of_forall fun u => ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **`GRH5.2` (Exact Gaussian-Translate Fourier Transform, Hermitian Autocorrelation, and Parseval–Weil Kernel Factorization):**
    For all finite `S`, `α > 0`, `t₀ : ℝ`, `x : ι → ℝ`, `c : ι → ℂ`, `y : ℝ`, and `r, z : ℂ`:
    1. `∫ exp(i r u) ϕ(u) du = shiftedGaussianFourier S α t₀ x c r`;
    2. `∫ ϕ(u) conj(ϕ(u - y)) du = shiftedGaussianConv S α t₀ x c y`;
    3. `∫ exp(i r y) (ϕ * ϕ̃)(y) dy = ϕ̂(r) * conj(ϕ̂(conj r))`;
    4. At `r = -i z` (`z = i r`): `ϕ̂(-i z) * conj(ϕ̂(conj(-i z))) = gaussianToeplitzWeilKernel S α t₀ x c z`. -/
theorem shiftedGaussian_fourier_convolution_and_weil_kernel_factorization
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) :
    (∀ r : ℂ, ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) * shiftedGaussianTest S α t₀ x c u =
      shiftedGaussianFourier S α t₀ x c r) ∧
    (∀ y : ℝ, ∫ u : ℝ, shiftedGaussianTest S α t₀ x c u *
        starRingEnd ℂ (shiftedGaussianTest S α t₀ x c (u - y)) =
      shiftedGaussianConv S α t₀ x c y) ∧
    (∀ r : ℂ, ∫ y : ℝ, Complex.exp (Complex.I * r * (y : ℂ)) * shiftedGaussianConv S α t₀ x c y =
      shiftedGaussianFourier S α t₀ x c r *
        starRingEnd ℂ (shiftedGaussianFourier S α t₀ x c (starRingEnd ℂ r))) ∧
    (∀ z : ℂ,
      shiftedGaussianFourier S α t₀ x c (-Complex.I * z) *
        starRingEnd ℂ (shiftedGaussianFourier S α t₀ x c (starRingEnd ℂ (-Complex.I * z))) =
      gaussianToeplitzWeilKernel S α t₀ x c z) := by
  have h2α : 0 < 2 * α := by linarith
  have hα2 : 0 < α / 2 := by linarith
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsc2 : ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) =
      ((Real.pi / α : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (div_pos Real.pi_pos hα).le
  have hF_conj : ∀ r : ℂ,
      shiftedGaussianFourier S α t₀ x c r *
        starRingEnd ℂ (shiftedGaussianFourier S α t₀ x c (starRingEnd ℂ r)) =
      (((Real.pi / α : ℝ) : ℂ)) * Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (2 * (α : ℂ))) *
        expToeplitzQuadForm S (Complex.I * r) x c := by
    intro r; unfold shiftedGaussianFourier
    rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_neg, map_pow,
      map_sub, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
      map_mul, map_ofNat, Complex.conj_ofReal, map_sum]
    have hcsum : (∑ k ∈ S, starRingEnd ℂ (c k * Complex.exp (Complex.I * starRingEnd ℂ r * (x k : ℂ)))) =
        ∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-(Complex.I * r * (x k : ℂ))) :=
      Finset.sum_congr rfl fun k _ => by
        rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]; congr 2; ring
    have hexp2 : Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (α : ℂ))) *
        Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (α : ℂ))) =
        Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (2 * (α : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hαC]; ring
    rw [hcsum, expToeplitzQuadForm_factor]
    calc _ = (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) *
        (Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (α : ℂ))) *
         Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (α : ℂ)))) *
        ((∑ j ∈ S, c j * Complex.exp (Complex.I * r * (x j : ℂ))) *
         (∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-(Complex.I * r * (x k : ℂ))))) := by ring
      _ = _ := by rw [hsc2, hexp2]
  have hF : ∀ r : ℂ, ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) * shiftedGaussianTest S α t₀ x c u =
      shiftedGaussianFourier S α t₀ x c r := by
    intro r; unfold shiftedGaussianTest shiftedGaussianFourier
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum S fun j _ =>
      (integrable_shiftedGaussian_single hα t₀ (x j) r).const_mul (c j) |>.congr
        (Eventually.of_forall fun u => by ring)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (fun u : ℝ => Complex.exp (Complex.I * r * (u : ℂ)) *
        (c j * Complex.exp (-((α : ℂ) * ((u - x j : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((u - x j : ℝ) : ℂ)))) =
        fun u : ℝ => c j * (Complex.exp (Complex.I * r * (u : ℂ)) *
          Complex.exp (-((α : ℂ) * ((u - x j : ℝ) : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * ((u - x j : ℝ) : ℂ))) :=
      funext fun u => by ring
    rw [hmul, MeasureTheory.integral_const_mul, integral_shiftedGaussian_single hα t₀ (x j) r]; ring
  have hConv : ∀ y : ℝ, ∫ u : ℝ, shiftedGaussianTest S α t₀ x c u *
      starRingEnd ℂ (shiftedGaussianTest S α t₀ x c (u - y)) =
      shiftedGaussianConv S α t₀ x c y := by
    intro y
    have hpair_int : ∀ j k : ι,
        Integrable (fun u : ℝ => c j * starRingEnd ℂ (c k) *
          Complex.exp (-(2 * (α : ℂ)) * (u : ℂ) ^ 2 + (2 * (α : ℂ) * ((x j + y + x k : ℝ) : ℂ)) * (u : ℂ) +
            (-((α : ℂ) * ((x j : ℂ) ^ 2 + ((y + x k : ℝ) : ℂ) ^ 2)) -
              Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ)))) := fun j k =>
      (integrable_cexp_quadratic (show (0 : ℝ) < (2 * (α : ℂ)).re by simpa using h2α) _ _).const_mul _
    have hexpand : ∀ u : ℝ, shiftedGaussianTest S α t₀ x c u *
        starRingEnd ℂ (shiftedGaussianTest S α t₀ x c (u - y)) =
        ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) *
          Complex.exp (-(2 * (α : ℂ)) * (u : ℂ) ^ 2 + (2 * (α : ℂ) * ((x j + y + x k : ℝ) : ℂ)) * (u : ℂ) +
            (-((α : ℂ) * ((x j : ℂ) ^ 2 + ((y + x k : ℝ) : ℂ) ^ 2)) -
              Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ))) := fun u => by
      unfold shiftedGaussianTest; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← Complex.exp_conj, map_sub, map_neg, map_mul, map_pow, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
        mul_mul_mul_comm (c j), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hexpand]
    rw [MeasureTheory.integral_finsetSum S fun j _ => integrable_finsetSum S fun k _ => hpair_int j k]
    unfold shiftedGaussianConv
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum S fun k _ => hpair_int j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, integral_cexp_quadratic (show (-(2 * (α : ℂ))).re < 0 by simpa using h2α),
      neg_neg, show (Real.pi : ℂ) / (2 * (α : ℂ)) = (Real.pi : ℂ) / ((2 * α : ℝ) : ℂ) by push_cast; rfl,
      ofReal_pi_div_cpow_half h2α, ← mul_assoc]
    congr 2; push_cast; field_simp [hαC]; ring
  have hParseval : ∀ r : ℂ, ∫ y : ℝ, Complex.exp (Complex.I * r * (y : ℂ)) * shiftedGaussianConv S α t₀ x c y =
      shiftedGaussianFourier S α t₀ x c r *
        starRingEnd ℂ (shiftedGaussianFourier S α t₀ x c (starRingEnd ℂ r)) := by
    intro r; rw [hF_conj r]; unfold shiftedGaussianConv expToeplitzQuadForm
    simp_rw [Finset.mul_sum]
    have hterm_int : ∀ j k : ι,
        Integrable (fun y : ℝ => (c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * r * (y : ℂ)) *
            Complex.exp (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
              Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ)))) := fun j k =>
      (integrable_shiftedGaussian_single hα2 t₀ (x j - x k) r).const_mul _
    rw [MeasureTheory.integral_finsetSum S fun j _ =>
      integrable_finsetSum S fun k _ => (hterm_int j k).congr (Eventually.of_forall fun y => by ring)]
    have hsc : ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / (α / 2)) : ℝ) : ℂ) =
        ((Real.pi / α : ℝ) : ℂ) := by
      exact_mod_cast (by
        rw [← Real.sqrt_mul (div_pos Real.pi_pos h2α).le,
          show (Real.pi / (2 * α)) * (Real.pi / (α / 2)) = (Real.pi / α) ^ 2 by field_simp [hα.ne'],
          Real.sqrt_sq (div_pos Real.pi_pos hα).le] :
        Real.sqrt (Real.pi / (2 * α)) * Real.sqrt (Real.pi / (α / 2)) = Real.pi / α)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum S fun k _ => (hterm_int j k).congr (Eventually.of_forall fun y => by ring)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : (fun y : ℝ => Complex.exp (Complex.I * r * (y : ℂ)) *
        (c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
          Complex.exp (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
            Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ)))) =
        fun y : ℝ => (c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * r * (y : ℂ)) *
            Complex.exp (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
              Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ))) := funext fun y => by ring
    rw [hpull, MeasureTheory.integral_const_mul, integral_shiftedGaussian_single hα2 t₀ (x j - x k) r,
      show -((r - (t₀ : ℂ)) ^ 2) / (4 * ((α / 2 : ℝ) : ℂ)) = -((r - (t₀ : ℂ)) ^ 2) / (2 * (α : ℂ)) by
        push_cast; field_simp [hαC]; ring]
    calc _ = (((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / (α / 2)) : ℝ) : ℂ)) *
        Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (2 * (α : ℂ))) *
        (c j * starRingEnd ℂ (c k) * Complex.exp (Complex.I * r * ((x j - x k : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hsc]
  refine ⟨hF, hConv, hParseval, fun z => ?_⟩
  rw [hF_conj (-Complex.I * z)]
  unfold gaussianToeplitzWeilKernel
  have hir : Complex.I * (-Complex.I * z) = z := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hsq : -((-Complex.I * z - (t₀ : ℂ)) ^ 2) = (z - Complex.I * (t₀ : ℂ)) ^ 2 := by
    linear_combination -(z ^ 2 + (t₀ : ℂ) ^ 2) * Complex.I_sq
  rw [hir, hsq]

-- ============================================================================
-- SECTION 3 (`GRH5.3`): SINGLE-SOURCE PRIME-POWER WEIL FUNCTIONAL &
--                       `6! = 720` LIGHTHOUSE BISECTION
-- ============================================================================

/-- Single-source prime-power term of the Guinand–Weil prime side, strictly supported on `#119`'s
    `isSingleSourceFlicker n = true` channels. -/
noncomputable def primePowerWeilTerm (χZ : ℕ → ℂ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  if isSingleSourceFlicker n then
    -((singleSourceVonMangoldtR n : ℝ) : ℂ) / ((Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      (χZ n * g (Real.log (n : ℝ)) + starRingEnd ℂ (χZ n) * g (-Real.log (n : ℝ)))
  else 0

/-- Full Guinand–Weil prime-power channel sum `W_prime(χZ, g)`. -/
noncomputable def primePowerWeilSum (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, primePowerWeilTerm χZ g n

/-- Jesse's `6! = 720` Lighthouse Prefix prime-power Weil sum (`n < 720`). -/
noncomputable def primePowerWeilPrefix720 (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑ n ∈ Finset.range lighthouseFactorial6Anchor, primePowerWeilTerm χZ g n

/-- Jesse's `6! = 720` Lighthouse Wave prime-power Weil tail (`n ≥ 720`). -/
noncomputable def primePowerWeilWave720 (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, primePowerWeilTerm χZ g (n + lighthouseFactorial6Anchor)

/-- **`GRH5.3` (Unconditional Super-Polynomial Prime-Power Convergence & `6! = 720` Bisection):**
    For EVERY bounded channel twist `‖χZ n‖ ≤ 1` (covering both `ζ(s)` and all Dirichlet `L(s, χ)`)
    and EVERY Gaussian-translate autocorrelation `g = shiftedGaussianConv S α t₀ x c` (`α > 0`):
    1. `primePowerWeilTerm χZ g n = 0` outside `isSingleSourceFlicker n = true`;
    2. `Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖)`;
    3. Exact `6! = 720` Lighthouse Bisection conservation & triangle contraction. -/
theorem primePowerWeilSum_summable_and_6fact_bisection
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ)
    (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) :
    let g := shiftedGaussianConv S α t₀ x c
    (∀ n : ℕ, isSingleSourceFlicker n = false → primePowerWeilTerm χZ g n = 0) ∧
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
    primePowerWeilSum χZ g = primePowerWeilPrefix720 χZ g + primePowerWeilWave720 χZ g ∧
    ‖primePowerWeilSum χZ g‖ ≤ ‖primePowerWeilPrefix720 χZ g‖ + ‖primePowerWeilWave720 χZ g‖ := by
  dsimp only
  set g := shiftedGaussianConv S α t₀ x c
  have hsupp : ∀ n : ℕ, isSingleSourceFlicker n = false → primePowerWeilTerm χZ g n = 0 := fun n hn => by
    unfold primePowerWeilTerm; simp [hn]
  set Cg : ℝ := ∑ j ∈ S, ∑ k ∈ S, ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) *
    Real.exp ((α / 2) * (x j - x k) ^ 2)
  have hCg_nn : 0 ≤ Cg := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hg_bound : ∀ y : ℝ, ‖g y‖ ≤ Cg * Real.exp (-(α / 4) * y ^ 2) := by
    intro y; unfold g shiftedGaussianConv
    refine (norm_sum_le S _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (norm_sum_le S _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hre_exp : (-(((α / 2 : ℝ) : ℂ) * ((y - (x j - x k) : ℝ) : ℂ) ^ 2) -
        Complex.I * (t₀ : ℂ) * ((y - (x j - x k) : ℝ) : ℂ)).re = -(α / 2) * (y - (x j - x k)) ^ 2 := by
      simp [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, sq]
    rw [hre_exp]
    have hexp_le : Real.exp (-(α / 2) * (y - (x j - x k)) ^ 2) ≤
        Real.exp ((α / 2) * (x j - x k) ^ 2) * Real.exp (-(α / 4) * y ^ 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 2 * (x j - x k))])
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)))
    linarith [show ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) *
      (Real.exp ((α / 2) * (x j - x k) ^ 2) * Real.exp (-(α / 4) * y ^ 2)) =
      ‖c j‖ * ‖c k‖ * Real.sqrt (Real.pi / (2 * α)) * Real.exp ((α / 2) * (x j - x k) ^ 2) *
        Real.exp (-(α / 4) * y ^ 2) by ring]
  set K : ℝ := 2 * Cg * Real.exp (9 / α)
  have hK_nn : 0 ≤ K := by positivity
  have hsumm_norm : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left K)
    unfold primePowerWeilTerm
    split_ifs with hss
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
        have hvm_nn : 0 ≤ singleSourceVonMangoldtR n := by
          rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]; exact ArithmeticFunction.vonMangoldt_nonneg
        have hvm_le : singleSourceVonMangoldtR n ≤ (n : ℝ) := by
          rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
          exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos hn_pos).trans (by linarith))
        have hsum_g : ‖χZ n * g (Real.log (n : ℝ)) + starRingEnd ℂ (χZ n) * g (-Real.log (n : ℝ))‖ ≤
            2 * Cg * Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 := (mul_le_mul (hχ n) (hg_bound (Real.log (n : ℝ))) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
          have hb := hg_bound (-Real.log (n : ℝ)); rw [neg_sq] at hb
          have h2 := (mul_le_mul (hχ n) hb (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
          linarith
        have hexp_cub : Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2) ≤ Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹ := by
          have hcs : -(α / 4) * (Real.log (n : ℝ)) ^ 2 ≤ 9 / α + (-3 * Real.log (n : ℝ)) := by
            have hmul := mul_nonneg (show 0 ≤ α / 4 by linarith) (sq_nonneg (Real.log (n : ℝ) - 6 / α))
            have hid : (α / 4) * (Real.log (n : ℝ) - 6 / α) ^ 2 =
                (α / 4) * (Real.log (n : ℝ)) ^ 2 - 3 * Real.log (n : ℝ) + 9 / α := by
              field_simp [hα.ne']; ring
            linarith
          calc Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2)
              ≤ Real.exp (9 / α + (-3 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr hcs
            _ = Real.exp (9 / α) * Real.exp (-(3 * Real.log (n : ℝ))) := by rw [Real.exp_add]; ring_nf
            _ = Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹ := by
                rw [Real.exp_neg, show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
                  Real.exp_natCast_mul, Real.exp_log hn_pos]
        rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hvm_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc singleSourceVonMangoldtR n / Real.sqrt (n : ℝ) *
              ‖χZ n * g (Real.log (n : ℝ)) + starRingEnd ℂ (χZ n) * g (-Real.log (n : ℝ))‖
            ≤ (n : ℝ) * (2 * Cg * Real.exp (-(α / 4) * (Real.log (n : ℝ)) ^ 2)) :=
              mul_le_mul ((div_le_self hvm_nn hsqrt1).trans hvm_le) hsum_g (norm_nonneg _) hn_pos.le
          _ ≤ (n : ℝ) * (2 * Cg * (Real.exp (9 / α) * ((n : ℝ) ^ 3)⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cub (by positivity)) hn_pos.le
          _ = K * ((n : ℝ) ^ 2)⁻¹ := by dsimp only [K]; field_simp [hn_pos.ne']
    · simp only [norm_zero]; positivity
  have hsplit : primePowerWeilSum χZ g = primePowerWeilPrefix720 χZ g + primePowerWeilWave720 χZ g :=
    ((Summable.of_norm hsumm_norm).sum_add_tsum_nat_add lighthouseFactorial6Anchor).symm
  exact ⟨hsupp, hsumm_norm, hsplit, by rw [hsplit]; exact norm_add_le _ _⟩

-- ============================================================================
-- SECTION 4 (`GRH5.4`): EXACT FINITE-WINDOW BILATERAL WEIL POSITIVITY EQUIVALENCE
--                       & `GRH1` `TrueWeilExplicitFormulaContract` BRIDGE
-- ============================================================================

/-- Gaussian-smoothed prime-power Dirichlet Weil kernel accepting any single-source test sequence `f : ℕ → ℂ`. -/
noncomputable def primeLogGaussianWeilKernel (N_cut : ℕ) (α t₀ : ℝ) (f : ℕ → ℂ) (z : ℂ) : ℂ :=
  gaussianToeplitzWeilKernel (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f z

private theorem gaussianToeplitzWeilKernel_criticalLine_nonneg {ι : Type*} (S : Finset ι)
    {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ) {z : ℂ} (hre : z.re = 0) :
    (gaussianToeplitzWeilKernel S α t₀ x c z).im = 0 ∧
    0 ≤ (gaussianToeplitzWeilKernel S α t₀ x c z).re := by
  unfold gaussianToeplitzWeilKernel
  have hz : z - Complex.I * (t₀ : ℂ) = Complex.I * ((z.im - t₀ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hre]
  have hsq : (z - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ)) =
      ((-((z.im - t₀) ^ 2) / (2 * α) : ℝ) : ℂ) := by
    rw [hz, mul_pow, Complex.I_sq]; push_cast; ring
  rw [hsq, ← Complex.ofReal_exp, (expToeplitzQuadForm_criticalLine S hre x c).1,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have h1 : 0 < Real.pi / α := div_pos Real.pi_pos hα
  have h2 : 0 < Real.exp (-((z.im - t₀) ^ 2) / (2 * α)) := Real.exp_pos _
  have h3 : 0 ≤ Complex.normSq (∑ j ∈ S, c j * Complex.exp (z * (x j : ℂ))) := Complex.normSq_nonneg _
  positivity

/-- **`GRH5.4` (Exact Two-Way Finite-Window Bilateral Guinand–Weil Positivity Equivalence):**
    For EVERY finite spectral zero window `Z : Finset ℂ`:
    `(∀ z ∈ Z, z.re = 0)`
    **if and only if**
    `(∀ α > 0, ∀ t₀ Δ : ℝ, ∀ c : Fin 2 → ℂ, 0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, Δ] c z).re)`! -/
theorem finite_bilateral_zeroSet_criticalLine_iff_gaussianWeil_positivity (Z : Finset ℂ) :
    (∀ z ∈ Z, z.re = 0) ↔
    (∀ (α : ℝ), 0 < α → ∀ (t₀ Δ : ℝ) (c : Fin 2 → ℂ),
      0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, Δ] c z).re) := by
  constructor
  · intro hcrit α hα t₀ Δ c
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun z hz =>
      (gaussianToeplitzWeilKernel_criticalLine_nonneg Finset.univ hα t₀ ![0, Δ] c (hcrit z hz)).2
  · intro hpos
    by_contra hnot; push Not at hnot
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := hnot
    obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := Finset.exists_max_image Z (fun z => |z.re|) ⟨z₀, hz₀_mem⟩
    set σ : ℝ := |zStar.re|
    have hσ_pos : 0 < σ := lt_of_lt_of_le (abs_pos.mpr hz₀_ne) (hzStar_max z₀ hz₀_mem)
    set t₀ : ℝ := zStar.im
    set c : Fin 2 → ℂ := ![1, -Complex.exp (-(Complex.I * (t₀ : ℂ)))]
    set Z_max : Finset ℂ := Z.filter (fun z => |z.re| = σ ∧ z.im = t₀)
    set Z_rest : Finset ℂ := Z.filter (fun z => ¬ (|z.re| = σ ∧ z.im = t₀))
    have hzStar_in : zStar ∈ Z_max := Finset.mem_filter.mpr ⟨hzStar_mem, rfl, rfl⟩
    have hcard_pos : (1 : ℝ) ≤ (Z_max.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨zStar, hzStar_in⟩
    have hsinh_pos : 0 < Real.sinh (σ / 2) ^ 2 := sinh_sq_pos_of_ne_zero (by linarith)
    have hmax_eval : ∀ (α : ℝ), 0 < α → ∀ z ∈ Z_max,
        (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re =
          -((Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (4 * Real.sinh (σ / 2) ^ 2)) := by
      intro α hα z hz
      have hz_prop := (Finset.mem_filter.mp hz).2
      have hw : z - Complex.I * (t₀ : ℂ) = (z.re : ℂ) := by apply Complex.ext <;> simp [hz_prop.2]
      have hzsq : z.re ^ 2 = σ ^ 2 := by rw [← sq_abs z.re, hz_prop.1]
      have htoep : expToeplitzQuadForm Finset.univ z ![0, 1] c = ((-4 * Real.sinh (σ / 2) ^ 2 : ℝ) : ℂ) := by
        rw [expToeplitzQuadForm_fin2]
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_one,
          mul_zero, mul_one, neg_zero, Complex.exp_zero, map_one, map_neg, ← Complex.exp_conj,
          map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg, ← sub_eq_add_neg]
        rw [← Complex.exp_add, ← Complex.exp_add,
          show -(Complex.I * (t₀ : ℂ)) + z = z - Complex.I * (t₀ : ℂ) by ring,
          show Complex.I * (t₀ : ℂ) + -z = -(z - Complex.I * (t₀ : ℂ)) by ring,
          hw, sinh_sq_identity_complex z.re]
        have hsq_s : Real.sinh (z.re / 2) ^ 2 = Real.sinh (σ / 2) ^ 2 := by
          rcases (abs_eq hσ_pos.le).mp hz_prop.1 with h1 | h2
          · rw [h1]
          · rw [h2]; simp [neg_div]
        rw [hsq_s]; congr 1; ring
      unfold gaussianToeplitzWeilKernel
      rw [hw, htoep, show ((z.re : ℂ) ^ 2) / (2 * (α : ℂ)) = ((σ ^ 2 / (2 * α) : ℝ) : ℂ) by
        rw [← hzsq]; push_cast; rfl, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Complex.ofReal_re]
      ring
    have hrest_lt : ∀ z ∈ Z_rest, 0 < σ ^ 2 - (z.re ^ 2 - (z.im - t₀) ^ 2) := by
      intro z hz
      have hle : |z.re| ≤ σ := hzStar_max z (Finset.mem_filter.mp hz).1
      rcases lt_or_eq_of_le hle with hlt | heq
      · have : z.re ^ 2 < σ ^ 2 := by rw [← sq_abs z.re]; nlinarith [abs_nonneg z.re]
        nlinarith [sq_nonneg (z.im - t₀)]
      · have him_ne : z.im ≠ t₀ := fun him => (Finset.mem_filter.mp hz).2 ⟨heq, him⟩
        have : z.re ^ 2 = σ ^ 2 := by rw [← sq_abs z.re, heq]
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr him_ne)]
    have hsplit : ∀ α : ℝ,
        (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re =
        (∑ z ∈ Z_max, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re) +
        (∑ z ∈ Z_rest, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re) := fun α => by
      rw [Complex.re_sum, ← Finset.sum_filter_add_sum_filter_not Z (fun z => |z.re| = σ ∧ z.im = t₀)]
    by_cases hrem : Z_rest.Nonempty
    · obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
        Finset.exists_min_image Z_rest (fun z => σ ^ 2 - (z.re ^ 2 - (z.im - t₀) ^ 2)) hrem
      set δ : ℝ := σ ^ 2 - (z_min.re ^ 2 - (z_min.im - t₀) ^ 2)
      have hδ_pos : 0 < δ := hrest_lt z_min hz_min_mem
      set M : ℝ := ∑ z ∈ Z_rest, ‖expToeplitzQuadForm Finset.univ z ![0, 1] c‖
      have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
      set α : ℝ := δ * (2 * Real.sinh (σ / 2) ^ 2) / (2 * (M + 1))
      have hα_pos : 0 < α := by positivity
      have hmax_sum : (∑ z ∈ Z_max, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re) ≤
          -((Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (4 * Real.sinh (σ / 2) ^ 2)) := by
        rw [Finset.sum_congr rfl fun z hz => hmax_eval α hα_pos z hz, Finset.sum_const, nsmul_eq_mul]
        have : 0 < (Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (4 * Real.sinh (σ / 2) ^ 2) := by
          positivity [Real.pi_pos]
        nlinarith
      have hrest_sum : (∑ z ∈ Z_rest, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re) ≤
          (Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) * (Real.exp (-δ / (2 * α)) * M) := by
        have hterm : ∀ z ∈ Z_rest, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re ≤
            (Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) *
              (Real.exp (-δ / (2 * α)) * ‖expToeplitzQuadForm Finset.univ z ![0, 1] c‖) := by
          intro z hz
          refine (Complex.re_le_norm _).trans ?_
          unfold gaussianToeplitzWeilKernel
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (div_pos Real.pi_pos hα_pos), Complex.norm_exp]
          have hre_sq : ((z - Complex.I * (t₀ : ℂ)) ^ 2 / (2 * (α : ℂ))).re =
              (z.re ^ 2 - (z.im - t₀) ^ 2) / (2 * α) := by
            have hd : (z - Complex.I * (t₀ : ℂ)) ^ 2 =
                ((z.re ^ 2 - (z.im - t₀) ^ 2 : ℝ) : ℂ) +
                ((2 * z.re * (z.im - t₀) : ℝ) : ℂ) * Complex.I := by
              conv_lhs => rw [← Complex.re_add_im z]
              push_cast; linear_combination ((z.im - t₀ : ℂ) ^ 2) * Complex.I_sq
            rw [hd, show (2 : ℂ) * (α : ℂ) = ((2 * α : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
              Complex.ofReal_im]; ring
          rw [hre_sq]
          have hle_exp : (z.re ^ 2 - (z.im - t₀) ^ 2) / (2 * α) ≤ σ ^ 2 / (2 * α) + (-δ / (2 * α)) := by
            have hnum : z.re ^ 2 - (z.im - t₀) ^ 2 ≤ σ ^ 2 - δ := by linarith [hz_min_le z hz]
            rw [← add_div, show σ ^ 2 + -δ = σ ^ 2 - δ by ring]
            exact div_le_div_of_nonneg_right hnum (by linarith)
          have hexp_le : Real.exp ((z.re ^ 2 - (z.im - t₀) ^ 2) / (2 * α)) ≤
              Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-δ / (2 * α)) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hle_exp
          calc (Real.pi / α) * Real.exp ((z.re ^ 2 - (z.im - t₀) ^ 2) / (2 * α)) *
                ‖expToeplitzQuadForm Finset.univ z ![0, 1] c‖
              ≤ (Real.pi / α) * (Real.exp (σ ^ 2 / (2 * α)) * Real.exp (-δ / (2 * α))) *
                ‖expToeplitzQuadForm Finset.univ z ![0, 1] c‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (div_pos Real.pi_pos hα_pos).le) (norm_nonneg _)
            _ = _ := by ring
        calc (∑ z ∈ Z_rest, (gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re)
            ≤ ∑ z ∈ Z_rest, (Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) *
                (Real.exp (-δ / (2 * α)) * ‖expToeplitzQuadForm Finset.univ z ![0, 1] c‖) :=
              Finset.sum_le_sum hterm
          _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum]
      have hexp_small : Real.exp (-δ / (2 * α)) * M < 4 * Real.sinh (σ / 2) ^ 2 := by
        have hpos_x : 0 < δ / (2 * α) := by positivity
        have hinv : Real.exp (-δ / (2 * α)) < 2 * α / δ := by
          rw [show -δ / (2 * α) = -(δ / (2 * α)) by ring, Real.exp_neg,
            show 2 * α / δ = (δ / (2 * α))⁻¹ by field_simp [hδ_pos.ne', hα_pos.ne']]
          exact (inv_lt_inv₀ (Real.exp_pos _) hpos_x).mpr (by linarith [Real.add_one_le_exp (δ / (2 * α))])
        have hval : 2 * α / δ = 2 * Real.sinh (σ / 2) ^ 2 / (M + 1) := by
          dsimp only [α]; field_simp [hδ_pos.ne', (show M + 1 ≠ 0 by linarith)]
        have hlt1 := mul_le_mul_of_nonneg_right hinv.le hM_nn
        have hlt2 : (2 * Real.sinh (σ / 2) ^ 2 / (M + 1)) * M < 2 * Real.sinh (σ / 2) ^ 2 := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < M + 1)]; nlinarith
        linarith [hval ▸ hlt1]
      have htot_neg : (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ α t₀ ![0, 1] c z).re < 0 := by
        rw [hsplit α]
        have : 0 < (Real.pi / α) * Real.exp (σ ^ 2 / (2 * α)) := by positivity [Real.pi_pos]
        nlinarith
      linarith [hpos α hα_pos t₀ 1 c]
    · have htot_neg : (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ 1 t₀ ![0, 1] c z).re < 0 := by
        rw [hsplit 1, Finset.not_nonempty_iff_eq_empty.mp hrem, Finset.sum_empty, add_zero,
          Finset.sum_congr rfl fun z hz => hmax_eval 1 one_pos z hz, Finset.sum_const, nsmul_eq_mul]
        have : 0 < (Real.pi / 1) * Real.exp (σ ^ 2 / (2 * 1)) * (4 * Real.sinh (σ / 2) ^ 2) := by
          positivity [Real.pi_pos]
        nlinarith
      linarith [hpos 1 one_pos t₀ 1 c]

-- ============================================================================
-- SECTION 5 (`GRH5.5` & `GRH5.6`): `GRH1` `TrueWeilExplicitFormulaContract`
--                                  DISCHARGE, `#144`/`#145` BILATERAL WELD &
--                                  RH / MULTI-CHARACTER GRH INSTANTIATIONS
-- ============================================================================

/-- **`GRH5.5` (Guinand–Weil Critical-Line Discharge of `GRH1` `TrueWeilExplicitFormulaContract`
    & `#144`/`#145` Bilateral Absorber Weld):**
    1. Any critical-line zero family `ρ : ℕ → ℂ` (`∀ k, (ρ k).re = 1/2`) satisfying the explicit-formula
       identity on single-source prime-power sequences `f` unconditionally discharges BOTH
       `GRH1`'s `TrueWeilExplicitFormulaContract Q_weil zeroSum` AND `#123`'s `WeilExplicitPositivityContract Q_weil`.
    2. For ANY `#144` bilateral pair `(LambdaChi, LambdaBar)` with `W * Wbar = 1`, Gaussian–Toeplitz
       Weil Positivity on a finite zero window `Z` of `Pi(z) = LambdaChi(z) * LambdaBar(z)` forces
       every `z ∈ Z` onto the critical line (`z.re = 0`), every nonzero `z ∈ Z` onto `#145`'s
       Negative PseudoPrime Ray, and `-z` to remain a zero of `Pi`. -/
theorem guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ)
    (ρ : ℕ → ℂ) (m : ℕ → ℕ) (Q_weil : (ℕ → ℂ) → ℝ) :
    let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
      ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re
    ((∀ k : ℕ, (ρ k).re = 1 / 2) →
     (∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f) →
     TrueWeilExplicitFormulaContract Q_weil zeroSum ∧ WeilExplicitPositivityContract Q_weil) ∧
    (∀ (LambdaChi LambdaBar : ℂ → ℂ) (W Wbar : ℂ),
      W * Wbar = 1 →
      (∀ z : ℂ, LambdaChi (-z) = W * LambdaBar z) →
      (∀ z : ℂ, LambdaBar (-z) = Wbar * LambdaChi z) →
      ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, LambdaChi z * LambdaBar z = 0) →
        (∀ (a : ℝ), 0 < a → ∀ (t1 Δ : ℝ) (c : Fin 2 → ℂ),
          0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel Finset.univ a t1 ![0, Δ] c z).re) →
        ∀ z ∈ Z, z.re = 0 ∧ LambdaChi (-z) * LambdaBar (-z) = 0 ∧
          (z.im ≠ 0 → (z * z).im = 0 ∧ (z * z).re < 0)) := by
  dsimp only
  constructor
  · intro hcrit hid
    have hpos_z : ∀ f : ℕ → ℂ,
        0 ≤ ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re := fun f =>
      tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg _)
        (gaussianToeplitzWeilKernel_criticalLine_nonneg (Finset.range N_cut) hα t₀ _ f (by simp [hcrit k])).2
    have hweil : WeilExplicitPositivityContract Q_weil := fun f hf => by rw [hid f hf]; exact hpos_z f
    exact ⟨⟨hid, hweil⟩, hweil⟩
  · intro LambdaChi LambdaBar W Wbar hunit hfe1 hfe2 Z hZ_zero hZ_pos z hz
    have hre0 : z.re = 0 :=
      (finite_bilateral_zeroSet_criticalLine_iff_gaussianWeil_positivity Z).mpr hZ_pos z hz
    have hneg_zero : LambdaChi (-z) * LambdaBar (-z) = 0 := by
      rw [bilateral_completed_pair_even_of_unit_root_number LambdaChi LambdaBar W Wbar hunit hfe1 hfe2 z]
      exact hZ_zero z hz
    exact ⟨hre0, hneg_zero, fun him => (grh_absorber_three_regime_classification z).1.mp ⟨hre0, him⟩⟩

/-- **`GRH5.6` (`RiemannHypothesisTarget` & `GeneralizedRiemannHypothesisTarget` →
    Universal Finite-Window Gaussian–Toeplitz Weil Positivity):** -/
theorem rh_and_grh_imply_all_finite_zeroWindow_gaussianWeil_positivity :
    (RiemannHypothesisTarget →
      ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < (z + (1 / 2 : ℂ)).re ∧ (z + (1 / 2 : ℂ)).re < 1 ∧ riemannZeta (z + (1 / 2 : ℂ)) = 0) →
        ∀ {ι : Type*} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ),
          (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).im = 0 ∧
          0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).re) ∧
    (GeneralizedRiemannHypothesisTarget →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), 2 ≤ N → χ.IsPrimitive →
      ∀ (Z : Finset ℂ),
        (∀ z ∈ Z, 0 < (z + (1 / 2 : ℂ)).re ∧ (z + (1 / 2 : ℂ)).re < 1 ∧
          DirichletCharacter.LFunction χ (z + (1 / 2 : ℂ)) = 0) →
        ∀ {ι : Type*} (S : Finset ι) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) (x : ι → ℝ) (c : ι → ℂ),
          (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).im = 0 ∧
          0 ≤ (∑ z ∈ Z, gaussianToeplitzWeilKernel S α t₀ x c z).re) := by
  constructor
  · intro hRH Z hZ ι S α hα t₀ x c
    have hre : ∀ z ∈ Z, z.re = 0 := fun z hz => by
      obtain ⟨h0, h1, h0z⟩ := hZ z hz
      have hhalf := hRH (z + (1 / 2 : ℂ)) h0z h0 h1
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re] at hhalf; linarith
    rw [Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun z hz => (gaussianToeplitzWeilKernel_criticalLine_nonneg S hα t₀ x c (hre z hz)).1,
      Finset.sum_nonneg fun z hz => (gaussianToeplitzWeilKernel_criticalLine_nonneg S hα t₀ x c (hre z hz)).2⟩
  · intro hGRH N _ χ _ _ Z hZ ι S α hα t₀ x c
    have hre : ∀ z ∈ Z, z.re = 0 := fun z hz => by
      obtain ⟨h0, h1, h0z⟩ := hZ z hz
      have hhalf := hGRH N χ (z + (1 / 2 : ℂ)) h0z h0 h1
      simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re] at hhalf; linarith
    rw [Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun z hz => (gaussianToeplitzWeilKernel_criticalLine_nonneg S hα t₀ x c (hre z hz)).1,
      Finset.sum_nonneg fun z hz => (gaussianToeplitzWeilKernel_criticalLine_nonneg S hα t₀ x c (hre z hz)).2⟩

end

#print axioms expToeplitzQuadForm_psd_iff_criticalLine_and_quartet_refutation
#print axioms hilbert90_and_burau_unitary_toeplitz_psd
#print axioms shiftedGaussian_fourier_convolution_and_weil_kernel_factorization
#print axioms primePowerWeilSum_summable_and_6fact_bisection
#print axioms finite_bilateral_zeroSet_criticalLine_iff_gaussianWeil_positivity
#print axioms guinandWeil_criticalLine_discharges_trueWeilExplicitFormulaContract
#print axioms rh_and_grh_imply_all_finite_zeroWindow_gaussianWeil_positivity

end ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
