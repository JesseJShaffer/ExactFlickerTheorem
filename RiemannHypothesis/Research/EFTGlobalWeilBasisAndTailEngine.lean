module

public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine

open Complex MeasureTheory Filter Set Topology Matrix
open scoped Classical BigOperators ComplexOrder
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeOmegaV4WeilAndAnchorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge

@[expose] public section

/-!
# `GRH26` (Lane G4, Part 1): Multi-Frequency Gaussian Weil Basis & Super-Polynomial Tail Bounds

Provides the first half of Lane G4:
1. Multi-frequency Gabor/Gaussian test functions `phi(u) = sum_j c_j exp(-alpha u^2 - i t_j u)`,
   exact Hermitian autocorrelation `multiFreqGaussianConv`, Fourier-Mellin transform,
   Parseval factorization onto `multiFreqGaussianWeilKernel`, `#141` Negative PseudoPrime Ray
   critical-line bridge, and `Matrix.PosSemidef` for `multiFreqZeroGramMatrix`;
2. `lcmAnchorB B = B.lcmUpto` (`Chebyshev.psi_eq_log_lcmUpto`), elementary MVT `rpow` telescoping
   tail bound (`rpow_tail_telescoping_bound`), elementary Gaussian tangent bound, unconditional
   Mathlib Chebyshev-Abel bound (`C_psi = log 4 + 4`), and `RH-GUARD-16b` super-polynomial decay.
-/

-- ============================================================================
-- SECTION 1: MULTI-FREQUENCY GAUSSIAN WEIL OPERATOR & NEGATIVE PSEUDOPRIME PSD
-- ============================================================================

/-- Multi-frequency Gabor/Gaussian test function `phi(u) = sum_j c_j exp(-alpha u^2 - i t_j u)`. -/
noncomputable def multiFreqGaussianTest {ι : Type*} (S : Finset ι) (α : ℝ)
    (t : ι → ℝ) (c : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ j ∈ S, c j * Complex.exp (-((α : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t j : ℂ) * (u : ℂ))

/-- Pairwise Hermitian autocorrelation basis element `(phi_j * tilde(phi_k))(y)`. -/
noncomputable def weilBasisConvPair (α tj tk y : ℝ) : ℂ :=
  ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
    Complex.exp (-(((tj - tk : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ))) *
    Complex.exp (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) -
      Complex.I * (((tj + tk) / 2 : ℝ) : ℂ) * (y : ℂ))

/-- Multi-frequency Hermitian autocorrelation `(phi * tilde(phi))(y) = int phi(u) conj(phi(u - y)) du`. -/
noncomputable def multiFreqGaussianConv {ι : Type*} (S : Finset ι) (α : ℝ)
    (t : ι → ℝ) (c : ι → ℂ) (y : ℝ) : ℂ :=
  ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) * weilBasisConvPair α (t j) (t k) y

/-- Complex Fourier-Mellin transform `phi_hat(r) = int exp(i r u) phi(u) du`. -/
noncomputable def multiFreqGaussianFourier {ι : Type*} (S : Finset ι) (α : ℝ)
    (t : ι → ℝ) (c : ι → ℂ) (r : ℂ) : ℂ :=
  ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) *
    ∑ j ∈ S, c j * Complex.exp (-((r - (t j : ℂ)) ^ 2) / (4 * (α : ℂ)))

/-- Multi-frequency Guinand-Weil spectral kernel in the `#141`/`#145` centered coordinate `z = rho - 1/2`. -/
noncomputable def multiFreqGaussianWeilKernel {ι : Type*} (S : Finset ι) (α : ℝ)
    (t : ι → ℝ) (c : ι → ℂ) (z : ℂ) : ℂ :=
  (((Real.pi / α : ℝ) : ℂ)) * ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) *
    Complex.exp (((z - Complex.I * (t j : ℂ)) ^ 2 + (z - Complex.I * (t k : ℂ)) ^ 2) /
      (4 * (α : ℂ)))

/-- `N x N` spectral zero-sum Gram matrix for a finite zero window `Z : Finset ℂ`. -/
noncomputable def multiFreqZeroGramMatrix (N : ℕ) (α : ℝ) (t : Fin N → ℝ)
    (Z : Finset ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k =>
    ∑ z ∈ Z, (((Real.pi / α : ℝ) : ℂ)) *
      Complex.exp (((z - Complex.I * (t j : ℂ)) ^ 2 + (z - Complex.I * (t k : ℂ)) ^ 2) /
        (4 * (α : ℂ)))

private theorem ofReal_pi_div_cpow_half_loc {a : ℝ} (ha : 0 < a) :
    ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_pos Real.pi_pos ha).le]
  push_cast; rfl

private theorem integral_multiFreq_single {a : ℝ} (ha : 0 < a) (t₀ : ℝ) (r : ℂ) :
    ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) *
        Complex.exp (-((a : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * (u : ℂ)) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-((r - (t₀ : ℂ)) ^ 2) / (4 * (a : ℂ))) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hrew : ∀ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) *
      Complex.exp (-((a : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * (u : ℂ)) =
      Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2 + (Complex.I * (r - (t₀ : ℂ))) * (u : ℂ) + 0) := fun u => by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hrew]
  rw [integral_cexp_quadratic (show (-(a : ℂ)).re < 0 by simpa using ha), neg_neg,
    ofReal_pi_div_cpow_half_loc ha]
  congr 2; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [haC]; linear_combination (r - (t₀ : ℂ)) ^ 2 * hI2

private theorem integrable_multiFreq_single {a : ℝ} (ha : 0 < a) (t₀ : ℝ) (r : ℂ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * r * (u : ℂ)) *
      Complex.exp (-((a : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t₀ : ℂ) * (u : ℂ))) := by
  refine (integrable_cexp_quadratic (show (0 : ℝ) < (a : ℂ).re by simpa using ha)
    (Complex.I * (r - (t₀ : ℂ))) 0).congr (Eventually.of_forall fun u => ?_)
  dsimp only; rw [← Complex.exp_add]; congr 1; ring

theorem weilKernel_factor {ι : Type*} (S : Finset ι) (α : ℝ) (t : ι → ℝ) (c : ι → ℂ) (z : ℂ) :
    multiFreqGaussianWeilKernel S α t c z =
      (((Real.pi / α : ℝ) : ℂ)) *
        (∑ j ∈ S, c j * Complex.exp ((z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ)))) *
        (∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp ((z - Complex.I * (t k : ℂ)) ^ 2 / (4 * (α : ℂ)))) := by
  unfold multiFreqGaussianWeilKernel
  rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_; rw [add_div, Complex.exp_add]; ring

theorem weilKernel_criticalLine_nonneg {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α)
    (t : ι → ℝ) (c : ι → ℂ) {z : ℂ} (hre : z.re = 0) :
    multiFreqGaussianWeilKernel S α t c z =
      ((Real.pi / α * Complex.normSq
        (∑ j ∈ S, c j * Complex.exp ((z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ)))) : ℝ) : ℂ) ∧
    (multiFreqGaussianWeilKernel S α t c z).im = 0 ∧
    0 ≤ (multiFreqGaussianWeilKernel S α t c z).re := by
  have hreal_exp : ∀ j : ι,
      starRingEnd ℂ (Complex.exp ((z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ)))) =
        Complex.exp ((z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ))) := fun j => by
    have hz : z - Complex.I * (t j : ℂ) = Complex.I * ((z.im - t j : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hre]
    have hsq : (z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ)) =
        ((-((z.im - t j) ^ 2) / (4 * α) : ℝ) : ℂ) := by
      rw [hz, mul_pow, Complex.I_sq]; push_cast; ring
    rw [hsq, ← Complex.ofReal_exp, Complex.conj_ofReal]
  have hsum_conj : (∑ k ∈ S, starRingEnd ℂ (c k) *
        Complex.exp ((z - Complex.I * (t k : ℂ)) ^ 2 / (4 * (α : ℂ)))) =
      starRingEnd ℂ (∑ k ∈ S, c k * Complex.exp ((z - Complex.I * (t k : ℂ)) ^ 2 / (4 * (α : ℂ)))) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_mul, hreal_exp k]
  have heq : multiFreqGaussianWeilKernel S α t c z =
      ((Real.pi / α * Complex.normSq
        (∑ j ∈ S, c j * Complex.exp ((z - Complex.I * (t j : ℂ)) ^ 2 / (4 * (α : ℂ)))) : ℝ) : ℂ) := by
    rw [weilKernel_factor, mul_assoc, hsum_conj, Complex.mul_conj, ← Complex.ofReal_mul]
  refine ⟨heq, by rw [heq, Complex.ofReal_im], ?_⟩
  rw [heq, Complex.ofReal_re]
  exact mul_nonneg (div_pos Real.pi_pos hα).le (Complex.normSq_nonneg _)

/-- **Theorem 1 (`GRH26.1` — Multi-Frequency Gaussian Fourier-Parseval Factorization & Critical-Line PSD):** -/
theorem multiFreqGaussian_fourier_conv_parseval_and_critical_psd
    {ι : Type*} (S : Finset ι) {α : ℝ} (hα : 0 < α) (t : ι → ℝ) (c : ι → ℂ) :
    (∀ r : ℂ, ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) * multiFreqGaussianTest S α t c u =
      multiFreqGaussianFourier S α t c r) ∧
    (∀ y : ℝ, ∫ u : ℝ, multiFreqGaussianTest S α t c u *
        starRingEnd ℂ (multiFreqGaussianTest S α t c (u - y)) =
      multiFreqGaussianConv S α t c y) ∧
    (∀ r : ℂ, ∫ y : ℝ, Complex.exp (Complex.I * r * (y : ℂ)) * multiFreqGaussianConv S α t c y =
      multiFreqGaussianFourier S α t c r *
        starRingEnd ℂ (multiFreqGaussianFourier S α t c (starRingEnd ℂ r))) ∧
    (∀ z : ℂ,
      multiFreqGaussianFourier S α t c (-Complex.I * z) *
        starRingEnd ℂ (multiFreqGaussianFourier S α t c (starRingEnd ℂ (-Complex.I * z))) =
      multiFreqGaussianWeilKernel S α t c z) ∧
    (∀ (N : ℕ) (tN : Fin N → ℝ) (Z : Finset ℂ),
      (∀ z ∈ Z, z.re = 0) →
      (∀ z ∈ Z, (multiFreqGaussianWeilKernel S α t c z).im = 0 ∧
        0 ≤ (multiFreqGaussianWeilKernel S α t c z).re ∧
        (z.im ≠ 0 → (spectralAbsorberA z).im = 0 ∧ (1 / 4 : ℝ) < (spectralAbsorberA z).re)) ∧
      (multiFreqZeroGramMatrix N α tN Z).PosSemidef) := by
  have h2α : 0 < 2 * α := by linarith
  have hα2 : 0 < α / 2 := by linarith
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hsc2 : ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ) =
      ((Real.pi / α : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (div_pos Real.pi_pos hα).le
  have hF : ∀ r : ℂ, ∫ u : ℝ, Complex.exp (Complex.I * r * (u : ℂ)) * multiFreqGaussianTest S α t c u =
      multiFreqGaussianFourier S α t c r := by
    intro r; unfold multiFreqGaussianTest multiFreqGaussianFourier
    simp_rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum S fun j _ =>
      (integrable_multiFreq_single hα (t j) r).const_mul (c j) |>.congr (Eventually.of_forall fun u => by ring)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (fun u : ℝ => Complex.exp (Complex.I * r * (u : ℂ)) *
        (c j * Complex.exp (-((α : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t j : ℂ) * (u : ℂ)))) =
        fun u : ℝ => c j * (Complex.exp (Complex.I * r * (u : ℂ)) *
          Complex.exp (-((α : ℂ) * (u : ℂ) ^ 2) - Complex.I * (t j : ℂ) * (u : ℂ))) := funext fun u => by ring
    rw [hmul, MeasureTheory.integral_const_mul, integral_multiFreq_single hα (t j) r]; ring
  have hConv : ∀ y : ℝ, ∫ u : ℝ, multiFreqGaussianTest S α t c u *
      starRingEnd ℂ (multiFreqGaussianTest S α t c (u - y)) =
      multiFreqGaussianConv S α t c y := by
    intro y
    have hpair_int : ∀ j k : ι, Integrable (fun u : ℝ => c j * starRingEnd ℂ (c k) *
        Complex.exp (-(2 * (α : ℂ)) * (u : ℂ) ^ 2 +
          (2 * (α : ℂ) * (y : ℂ) - Complex.I * ((t j - t k : ℝ) : ℂ)) * (u : ℂ) +
          (-((α : ℂ) * (y : ℂ) ^ 2) - Complex.I * (t k : ℂ) * (y : ℂ)))) := fun j k =>
      (integrable_cexp_quadratic (show (0 : ℝ) < (2 * (α : ℂ)).re by simpa using h2α) _ _).const_mul _
    have hexp : ∀ u : ℝ, multiFreqGaussianTest S α t c u *
        starRingEnd ℂ (multiFreqGaussianTest S α t c (u - y)) =
        ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) *
          Complex.exp (-(2 * (α : ℂ)) * (u : ℂ) ^ 2 +
            (2 * (α : ℂ) * (y : ℂ) - Complex.I * ((t j - t k : ℝ) : ℂ)) * (u : ℂ) +
            (-((α : ℂ) * (y : ℂ) ^ 2) - Complex.I * (t k : ℂ) * (y : ℂ))) := fun u => by
      unfold multiFreqGaussianTest; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ← Complex.exp_conj, map_sub, map_neg, map_mul, map_pow, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
        mul_mul_mul_comm (c j), ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hexp]
    rw [MeasureTheory.integral_finsetSum S fun j _ => integrable_finsetSum S fun k _ => hpair_int j k]
    unfold multiFreqGaussianConv weilBasisConvPair
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum S fun k _ => hpair_int j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_const_mul,
      integral_cexp_quadratic (show (-(2 * (α : ℂ))).re < 0 by simpa using h2α), neg_neg,
      show (Real.pi : ℂ) / (2 * (α : ℂ)) = (Real.pi : ℂ) / ((2 * α : ℝ) : ℂ) by push_cast; rfl,
      ofReal_pi_div_cpow_half_loc h2α]
    congr 1; rw [mul_assoc ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ), ← Complex.exp_add]
    congr 2; have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; field_simp [hαC]; ring_nf; simp only [hI2]; ring
  have hF_conj : ∀ r : ℂ,
      multiFreqGaussianFourier S α t c r *
        starRingEnd ℂ (multiFreqGaussianFourier S α t c (starRingEnd ℂ r)) =
      (((Real.pi / α : ℝ) : ℂ)) * ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) *
        Complex.exp (-((r - (t j : ℂ)) ^ 2 + (r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))) := by
    intro r; unfold multiFreqGaussianFourier
    rw [map_mul, Complex.conj_ofReal, map_sum]
    have hcsum : (∑ k ∈ S, starRingEnd ℂ (c k * Complex.exp (-((starRingEnd ℂ r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))))) =
        ∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-((r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))) :=
      Finset.sum_congr rfl fun k _ => by
        rw [map_mul, ← Complex.exp_conj, map_div₀, map_neg, map_pow, map_sub,
          RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal, map_mul,
          map_ofNat, Complex.conj_ofReal]
    rw [hcsum]
    calc (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ∑ j ∈ S, c j * Complex.exp (-((r - (t j : ℂ)) ^ 2) / (4 * (α : ℂ)))) *
          (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-((r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))))
        = (((Real.sqrt (Real.pi / α) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / α) : ℝ) : ℂ)) *
            ((∑ j ∈ S, c j * Complex.exp (-((r - (t j : ℂ)) ^ 2) / (4 * (α : ℂ)))) *
             (∑ k ∈ S, starRingEnd ℂ (c k) * Complex.exp (-((r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))))) := by ring
      _ = (((Real.pi / α : ℝ) : ℂ)) * ∑ j ∈ S, ∑ k ∈ S, c j * starRingEnd ℂ (c k) *
            Complex.exp (-((r - (t j : ℂ)) ^ 2 + (r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ))) := by
          rw [hsc2]; congr 1; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show -((r - (t j : ℂ)) ^ 2 + (r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ)) =
            -((r - (t j : ℂ)) ^ 2) / (4 * (α : ℂ)) + -((r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ)) by ring,
            Complex.exp_add]; ring
  have hParseval : ∀ r : ℂ, ∫ y : ℝ, Complex.exp (Complex.I * r * (y : ℂ)) * multiFreqGaussianConv S α t c y =
      multiFreqGaussianFourier S α t c r *
        starRingEnd ℂ (multiFreqGaussianFourier S α t c (starRingEnd ℂ r)) := by
    intro r; rw [hF_conj r]; unfold multiFreqGaussianConv weilBasisConvPair
    have hterm_int : ∀ j k : ι, Integrable (fun y : ℝ =>
        (c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
          Complex.exp (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)))) *
        (Complex.exp (Complex.I * r * (y : ℂ)) *
          Complex.exp (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) - Complex.I * (((t j + t k) / 2 : ℝ) : ℂ) * (y : ℂ)))) :=
      fun j k => (integrable_multiFreq_single hα2 ((t j + t k) / 2) r).const_mul _
    conv_lhs =>
      arg 2; ext y; rw [Finset.mul_sum]
      arg 2; ext j; rw [Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum S fun j _ =>
      integrable_finsetSum S fun k _ => (hterm_int j k).congr (Eventually.of_forall fun y => by ring)]
    have hsc : ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) * ((Real.sqrt (Real.pi / (α / 2)) : ℝ) : ℂ) =
        ((Real.pi / α : ℝ) : ℂ) := by
      exact_mod_cast (by
        rw [← Real.sqrt_mul (div_pos Real.pi_pos h2α).le,
          show (Real.pi / (2 * α)) * (Real.pi / (α / 2)) = (Real.pi / α) ^ 2 by field_simp [hα.ne'],
          Real.sqrt_sq (div_pos Real.pi_pos hα).le] :
        Real.sqrt (Real.pi / (2 * α)) * Real.sqrt (Real.pi / (α / 2)) = Real.pi / α)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum S fun k _ => (hterm_int j k).congr (Eventually.of_forall fun y => by ring),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpull : (fun y : ℝ => Complex.exp (Complex.I * r * (y : ℂ)) *
        (c j * starRingEnd ℂ (c k) * (((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
          Complex.exp (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ))) *
          Complex.exp (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) - Complex.I * (((t j + t k) / 2 : ℝ) : ℂ) * (y : ℂ))))) =
        fun y : ℝ => (c j * starRingEnd ℂ (c k) * ((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
          Complex.exp (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)))) *
          (Complex.exp (Complex.I * r * (y : ℂ)) *
            Complex.exp (-(((α / 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) - Complex.I * (((t j + t k) / 2 : ℝ) : ℂ) * (y : ℂ))) :=
      funext fun y => by ring
    rw [hpull, MeasureTheory.integral_const_mul, integral_multiFreq_single hα2 ((t j + t k) / 2) r]
    have hexp_eq : -(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ)) +
        -((r - (((t j + t k) / 2 : ℝ) : ℂ)) ^ 2) / (4 * ((α / 2 : ℝ) : ℂ)) =
        -((r - (t j : ℂ)) ^ 2 + (r - (t k : ℂ)) ^ 2) / (4 * (α : ℂ)) := by
      push_cast; field_simp [hαC]; ring
    calc _ = (c j * starRingEnd ℂ (c k)) * (((Real.sqrt (Real.pi / (2 * α)) : ℝ) : ℂ) *
            ((Real.sqrt (Real.pi / (α / 2)) : ℝ) : ℂ)) *
            (Complex.exp (-(((t j - t k : ℝ) : ℂ) ^ 2) / (8 * (α : ℂ))) *
              Complex.exp (-((r - (((t j + t k) / 2 : ℝ) : ℂ)) ^ 2) / (4 * ((α / 2 : ℝ) : ℂ)))) := by ring
      _ = _ := by rw [hsc, ← Complex.exp_add, hexp_eq]; ring
  have hSpec : ∀ z : ℂ, multiFreqGaussianFourier S α t c (-Complex.I * z) *
      starRingEnd ℂ (multiFreqGaussianFourier S α t c (starRingEnd ℂ (-Complex.I * z))) =
      multiFreqGaussianWeilKernel S α t c z := fun z => by
    rw [hF_conj (-Complex.I * z)]
    unfold multiFreqGaussianWeilKernel; congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hsq : ∀ tj : ℝ, -((-Complex.I * z - (tj : ℂ)) ^ 2) = (z - Complex.I * (tj : ℂ)) ^ 2 := fun tj => by
      linear_combination -(z ^ 2 + (tj : ℂ) ^ 2) * Complex.I_sq
    rw [show -((-Complex.I * z - (t j : ℂ)) ^ 2 + (-Complex.I * z - (t k : ℂ)) ^ 2) =
      -((-Complex.I * z - (t j : ℂ)) ^ 2) + -((-Complex.I * z - (t k : ℂ)) ^ 2) by ring,
      hsq (t j), hsq (t k)]
  refine ⟨hF, hConv, hParseval, hSpec, fun N tN Z hZ => ?_⟩
  refine ⟨fun z hz => ?_, ?_⟩
  · have hkn := weilKernel_criticalLine_nonneg S hα t c (hZ z hz)
    exact ⟨hkn.2.1, hkn.2.2, fun him => (spectralAbsorberA_critical_line_isomorphism z).mpr ⟨hZ z hz, him⟩⟩
  · have hHerm : (multiFreqZeroGramMatrix N α tN Z).IsHermitian := by
      ext j k
      simp only [Matrix.conjTranspose_apply, multiFreqZeroGramMatrix, Matrix.of_apply]
      change (starRingEnd ℂ) (∑ z ∈ Z, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hzr := hZ z hz
      have hre_term : ∀ a : ℝ, ((z - Complex.I * (a : ℂ)) ^ 2) = ((-((z.im - a) ^ 2) : ℝ) : ℂ) := fun a => by
        have hza : z - Complex.I * (a : ℂ) = Complex.I * ((z.im - a : ℝ) : ℂ) := by apply Complex.ext <;> simp [hzr]
        rw [hza, mul_pow, Complex.I_sq]; push_cast; ring
      simp_rw [map_mul, Complex.conj_ofReal, hre_term (tN k), hre_term (tN j),
        show (4 : ℂ) * (α : ℂ) = ((4 * α : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_exp, Complex.conj_ofReal]
      rw [add_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun cN => ?_
    have hquad : star cN ⬝ᵥ (multiFreqZeroGramMatrix N α tN Z).mulVec cN =
        ∑ z ∈ Z, multiFreqGaussianWeilKernel Finset.univ α tN cN z := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ k : Fin N, ∑ j : Fin N, starRingEnd ℂ (cN j) *
            ((multiFreqZeroGramMatrix N α tN Z j k) * cN k)
          = ∑ j : Fin N, ∑ k : Fin N, cN j * starRingEnd ℂ (cN k) *
              multiFreqZeroGramMatrix N α tN Z j k := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            unfold multiFreqZeroGramMatrix; simp only [Matrix.of_apply, add_comm]; ring
        _ = ∑ z ∈ Z, multiFreqGaussianWeilKernel Finset.univ α tN cN z := by
            unfold multiFreqZeroGramMatrix multiFreqGaussianWeilKernel
            simp only [Matrix.of_apply, Finset.mul_sum]
            rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hquad, Complex.le_def]
    refine ⟨?_, ?_⟩
    · rw [Complex.zero_re, Complex.re_sum]
      exact Finset.sum_nonneg fun z hz => (weilKernel_criticalLine_nonneg Finset.univ hα tN cN (hZ z hz)).2.2
    · rw [Complex.zero_im, Complex.im_sum]
      exact (Finset.sum_eq_zero fun z hz => (weilKernel_criticalLine_nonneg Finset.univ hα tN cN (hZ z hz)).2.1).symm

-- ============================================================================
-- SECTION 2: SYMBOLIC PRIME-POWER TAIL BOUNDS & `RH-GUARD-16b` SCALING LAW
-- ============================================================================

/-- Minimal LCM anchor `lcmAnchorB B = Nat.lcmUpto B = lcm(1..B)`. -/
def lcmAnchorB (B : ℕ) : ℕ := B.lcmUpto

/-- Prime-power Weil tail `[B + 1, ∞)` complementing `primePowerWeilPrefixAnchor (B + 1)`. -/
noncomputable def primePowerWeilTail (B : ℕ) (χZ : ℕ → ℂ) (g : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, primePowerWeilTerm χZ g (n + (B + 1))

/-- Purely elementary Gaussian tangent tail bound (zero Chebyshev constant needed). -/
noncomputable def weilTailElemTangentBound (α Cg : ℝ) (B : ℕ) : ℝ :=
  2 * Cg * (1 + ((B + 1 : ℝ) / (α * Real.log (B + 1 : ℝ) - 1 / 2 - 1 / Real.log (B + 1 : ℝ)))) *
    (Real.log (B + 1 : ℝ) / Real.sqrt (B + 1 : ℝ)) * Real.exp (-(α / 2) * (Real.log (B + 1 : ℝ)) ^ 2)

/-- Unconditional Mathlib Chebyshev-Abel tail bound (`C_ψ = log 4 + 4`). -/
noncomputable def weilTailChebyshevAbelBound (α A_norm : ℝ) (B : ℕ) : ℝ :=
  (Real.log 4 + 4) * (2 * Real.sqrt (Real.pi / (2 * α)) * A_norm) *
    (1 + 1 / (α * Real.log (B : ℝ) - 1 / 2)) * Real.sqrt (B : ℝ) *
    Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)

/-- Parametric two-sided Chebyshev-Abel tail bound for weights obeying `C_lo B ≤ F B` and `F n ≤ C_up n`. -/
noncomputable def weilTailChebyshevAbelBoundWith (C_up C_lo α A_norm : ℝ) (B : ℕ) : ℝ :=
  ((C_up - C_lo) + C_up / (α * Real.log (B : ℝ) - 1 / 2)) *
    (2 * Real.sqrt (Real.pi / (2 * α)) * A_norm) * Real.sqrt (B : ℝ) *
    Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)

/-- Kummer `#073` + `GRH8` Chebyshev-Abel tail bound (`C_up = log 4 + log B / √B`, `C_lo = 0`). -/
noncomputable def weilTailNativeKummerGrh8Bound (α A_norm : ℝ) (B : ℕ) : ℝ :=
  weilTailChebyshevAbelBoundWith (kummerGrh8PsiRatio B) 0 α A_norm B

/-- Native 30-wheel two-sided Chebyshev-Abel tail bound (`C_up = wheel30PsiRatio B`, `C_lo = wheel30LowerRatio B`). -/
noncomputable def weilTailNativeWheel30Bound (α A_norm : ℝ) (B : ℕ) : ℝ :=
  weilTailChebyshevAbelBoundWith (wheel30PsiRatio B) (wheel30LowerRatio B) α A_norm B

/-- **Theorem 2 (`GRH26.2` — Elementary Telescoping `rpow` Tail Bound):**
    For ALL `B ≥ 1` and `q > 1`, `∑' k, (k + B + 1)^(-q) ≤ B^(1 - q) / (q - 1)`. -/
theorem rpow_tail_telescoping_bound {B : ℕ} (hB : 1 ≤ B) {q : ℝ} (hq : 1 < q) :
    Summable (fun k : ℕ => ((k + (B + 1) : ℕ) : ℝ) ^ (-q)) ∧
    ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) ^ (-q) ≤ (B : ℝ) ^ (1 - q) / (q - 1) := by
  have hsum0 : Summable (fun n : ℕ => ((n : ℝ) ^ q)⁻¹) := Real.summable_nat_rpow_inv.mpr hq
  have hsum : Summable (fun k : ℕ => ((k + (B + 1) : ℕ) : ℝ) ^ (-q)) := by
    refine ((summable_nat_add_iff (B + 1)).mpr hsum0).congr fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℝ) ^ (-q) ≤ ((m : ℝ) ^ (1 - q) - ((m + 1 : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    let f : ℝ → ℝ := fun x => ((m + 1 : ℕ) : ℝ) ^ (-q) * (x - (m : ℝ))
    let f' : ℝ → ℝ := fun _ => ((m + 1 : ℕ) : ℝ) ^ (-q)
    let Bfn : ℝ → ℝ := fun x => ((m : ℝ) ^ (1 - q) - x ^ (1 - q)) / (q - 1)
    let Bfn' : ℝ → ℝ := fun x => x ^ (-q)
    have hcont_f : ContinuousOn f (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by fun_prop
    have hderiv_f : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), HasDerivWithinAt f (f' x) (Set.Ici x) x := fun x _ =>
      (((hasDerivAt_id x).sub_const (m : ℝ)).const_mul (((m + 1 : ℕ) : ℝ) ^ (-q)) |>.congr_deriv (by ring)).hasDerivWithinAt
    have hcont_B : ContinuousOn Bfn (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := fun x hx => by
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm_pos hx.1)
      exact ((continuousAt_const.sub (Real.continuousAt_rpow_const x (1 - q) (Or.inl hx0))).div_const
        (q - 1)).continuousWithinAt
    have hderiv_B : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), HasDerivWithinAt Bfn (Bfn' x) (Set.Ici x) x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hm_pos hx.1)
      have hd1 := Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hx0)
      have hd2 : HasDerivAt Bfn ((-(1 - q) * x ^ ((1 - q) - 1)) / (q - 1)) x :=
        ((hd1.const_sub ((m : ℝ) ^ (1 - q))).div_const (q - 1)).congr_deriv (by ring)
      have hval : (-(1 - q) * x ^ ((1 - q) - 1)) / (q - 1) = Bfn' x := by
        have hq0 : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
        rw [show (1 - q) - 1 = -q by ring]; field_simp [hq0]; ring
      rw [hval] at hd2; exact hd2.hasDerivWithinAt
    have hbound : ∀ x ∈ Set.Ico (m : ℝ) ((m : ℝ) + 1), f' x ≤ Bfn' x := fun x hx => by
      dsimp only [f', Bfn']; rw [hm1_eq]
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_pos hx.1) hx.2.le (by linarith)
    have hres := image_le_of_deriv_right_le_deriv_boundary hcont_f hderiv_f
      (by simp [f, Bfn] : f (m : ℝ) ≤ Bfn (m : ℝ)) hcont_B hderiv_B hbound
      (Set.right_mem_Icc.mpr (by linarith : (m : ℝ) ≤ (m : ℝ) + 1))
    dsimp only [f, Bfn] at hres
    rw [hm1_eq] at hres ⊢
    linarith
  have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, ((k + (B + 1) : ℕ) : ℝ) ^ (-q) ≤ (B : ℝ) ^ (1 - q) / (q - 1) := by
    intro M
    have hle : ∑ k ∈ Finset.range M, ((k + (B + 1) : ℕ) : ℝ) ^ (-q) ≤
        ∑ k ∈ Finset.range M,
          (((k + B : ℕ) : ℝ) ^ (1 - q) / (q - 1) - ((k + 1 + B : ℕ) : ℝ) ^ (1 - q) / (q - 1)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hkm := hstep (k + B) (by lia)
      rw [show k + B + 1 = k + (B + 1) by lia] at hkm
      rw [show k + 1 + B = k + (B + 1) by lia, ← sub_div]; exact hkm
    rw [Finset.sum_range_sub' (fun k => ((k + B : ℕ) : ℝ) ^ (1 - q) / (q - 1)) M] at hle
    have htail_nn : 0 ≤ ((M + B : ℕ) : ℝ) ^ (1 - q) / (q - 1) :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
    simp only [Nat.zero_add] at hle; linarith
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart⟩

private theorem abel_sum_Icc_identity (F : ℕ → ℝ) (w : ℕ → ℝ) (B M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc (B + 1) (B + M), (F n - F (n - 1)) * w n =
      F (B + M) * w (B + M) - F B * w (B + 1) +
        ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), F n * (w n - w (n + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc (B + 1) (B + 1 - 1) = ∅ := Finset.Icc_eq_empty (by lia)
    rw [Finset.Icc_self, Finset.sum_singleton, hemp, Finset.sum_empty, add_zero, Nat.add_sub_cancel]; ring
  | succ m hm ih =>
    have hsplit1 : Finset.Icc (B + 1) (B + (m + 1)) = insert (B + (m + 1)) (Finset.Icc (B + 1) (B + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hsplit2 : Finset.Icc (B + 1) (B + (m + 1) - 1) = insert (B + m) (Finset.Icc (B + 1) (B + m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hsplit1, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia), ih,
      hsplit2, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia),
      show B + (m + 1) - 1 = B + m by lia]; ring

theorem psi_step_eq_vm {n : ℕ} (hn : 1 ≤ n) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n - 1 : ℕ) : ℝ) = ArithmeticFunction.vonMangoldt n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : Finset.Icc 0 n = insert n (Finset.Icc 0 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia)]; ring

theorem gauss_tan_rpow_le {α : ℝ} (hα : 0 < α) {B0 n : ℕ} (hB0 : 1 ≤ B0) (hn : B0 ≤ n) :
    (Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ≤
      (B0 : ℝ) ^ (α * Real.log (B0 : ℝ)) * Real.exp (-(α / 2) * (Real.log (B0 : ℝ)) ^ 2) *
        (n : ℝ) ^ (-(α * Real.log (B0 : ℝ) + 1 / 2)) := by
  set u₀ : ℝ := Real.log (B0 : ℝ)
  have hB0_pos : (0 : ℝ) < (B0 : ℝ) := by exact_mod_cast hB0
  have hn_ge : (B0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hB0_pos hn_ge
  have hratio_pos : 0 < (n : ℝ) / (B0 : ℝ) := div_pos hn_pos hB0_pos
  have hexp_diff : Real.log (n : ℝ) - u₀ = Real.log ((n : ℝ) / (B0 : ℝ)) := (Real.log_div hn_pos.ne' hB0_pos.ne').symm
  have htan : -(α / 2) * (Real.log (n : ℝ)) ^ 2 ≤ -(α / 2) * u₀ ^ 2 - α * u₀ * (Real.log (n : ℝ) - u₀) := by
    have hsq : 0 ≤ (α / 2) * (Real.log (n : ℝ) - u₀) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hexp_le : Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ≤
      Real.exp (-(α / 2) * u₀ ^ 2) * ((n : ℝ) / (B0 : ℝ)) ^ (-(α * u₀)) := by
    calc Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)
        ≤ Real.exp (-(α / 2) * u₀ ^ 2 + -(α * u₀ * (Real.log (n : ℝ) - u₀))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(α / 2) * u₀ ^ 2) * ((n : ℝ) / (B0 : ℝ)) ^ (-(α * u₀)) := by
          rw [Real.exp_add, Real.rpow_def_of_pos hratio_pos, ← hexp_diff]; congr 2; ring
  have hcomb : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) / (B0 : ℝ)) ^ (-(α * u₀)) =
      (B0 : ℝ) ^ (α * u₀) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)) := by
    rw [Real.div_rpow hn_pos.le hB0_pos.le, Real.rpow_neg hB0_pos.le,
      div_eq_mul_inv ((n : ℝ) ^ (-(α * u₀))), inv_inv, mul_comm ((n : ℝ) ^ (-(1 / 2 : ℝ))),
      mul_assoc ((n : ℝ) ^ (-(α * u₀))), mul_comm ((B0 : ℝ) ^ (α * u₀)) ((n : ℝ) ^ (-(1 / 2 : ℝ))),
      ← mul_assoc, ← Real.rpow_add hn_pos, mul_comm _ ((B0 : ℝ) ^ (α * u₀)),
      show -(α * u₀) + -(1 / 2 : ℝ) = -(α * u₀ + 1 / 2) by ring]
  calc (Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)
      = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.exp (-(α / 2) * u₀ ^ 2) * ((n : ℝ) / (B0 : ℝ)) ^ (-(α * u₀))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hn_pos.le _)
    _ = (B0 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)) := by
        rw [← mul_assoc, mul_comm _ (Real.exp _), mul_assoc, hcomb]; ring

private theorem sum_range_shift_eq_Icc (f : ℕ → ℝ) (B M : ℕ) :
    ∑ k ∈ Finset.range M, f (k + (B + 1)) = ∑ n ∈ Finset.Icc (B + 1) (B + M), f n :=
  Finset.sum_nbij (fun k => k + (B + 1))
    (fun k hk => Finset.mem_Icc.mpr ⟨by lia, by have := Finset.mem_range.mp hk; lia⟩)
    (fun _ _ _ _ h => by lia)
    (fun n hn => ⟨n - (B + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; lia), by
      have := Finset.mem_Icc.mp hn; lia⟩)
    (fun _ _ => rfl)

/-- Shared Gaussian pointwise majorant on `‖primePowerWeilTerm χZ g n‖`. -/
theorem primePowerWeilTerm_gauss_bound (α : ℝ) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1)
    (g : ℝ → ℂ) {K : ℝ} (hK : 0 ≤ K) (n : ℕ)
    (hgb : ‖g (Real.log (n : ℝ))‖ ≤ K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
      ‖g (-Real.log (n : ℝ))‖ ≤ K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) :
    ‖primePowerWeilTerm χZ g n‖ ≤
      2 * K * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) *
        Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) := by
  unfold primePowerWeilTerm; split_ifs with hss
  · have hvm_nn : 0 ≤ singleSourceVonMangoldtR n := by
      rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]; exact ArithmeticFunction.vonMangoldt_nonneg
    rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hvm_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_g : ‖χZ n * g (Real.log (n : ℝ)) + starRingEnd ℂ (χZ n) * g (-Real.log (n : ℝ))‖ ≤
        2 * K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) := by
      refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, Complex.norm_conj]
      have h1 := (mul_le_mul (hχ n) hgb.1 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h2 := (mul_le_mul (hχ n) hgb.2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul]); linarith
    rw [singleSourceFlicker_vonMangoldt_jumps_and_logDeriv_bridge.1]
    calc ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) *
          ‖χZ n * g (Real.log (n : ℝ)) + starRingEnd ℂ (χZ n) * g (-Real.log (n : ℝ))‖
        ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) *
            (2 * K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_g (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      _ = _ := by ring
  · simp only [norm_zero]
    exact mul_nonneg (by linarith) (mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) (Real.exp_pos _).le)

/-- **Parametric Two-Sided Chebyshev-Abel Tail Engine** for any nonnegative sequence `f : ℕ → ℝ`
    with cumulative sums `F n = ∑ k ∈ Icc 1 n, f k` satisfying `C_lo B ≤ F B` and `F n ≤ C_up n` (`n ≥ B`). -/
theorem nativeAbel_nonneg_seq_tail_bound
    {α A_norm C_up C_lo : ℝ} (hα : 0 < α) (hA : 0 ≤ A_norm) (hClo : 0 ≤ C_lo) (hClo_up : C_lo ≤ C_up)
    (f : ℕ → ℝ) (_hf_nn : ∀ n : ℕ, 0 ≤ f n) (T : ℕ → ℂ) {B : ℕ} (hB1 : 1 ≤ B) (hcond : 1 / 2 < α * Real.log (B : ℝ))
    (hT : ∀ n : ℕ, B + 1 ≤ n → ‖T n‖ ≤ 2 * (Real.sqrt (Real.pi / (2 * α)) * A_norm) * (f n / Real.sqrt (n : ℝ) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)))
    (hF_up : ∀ n : ℕ, B ≤ n → ∑ k ∈ Finset.Icc 1 n, f k ≤ C_up * (n : ℝ)) (hF_lo : C_lo * (B : ℝ) ≤ ∑ k ∈ Finset.Icc 1 B, f k) :
    Summable (fun k : ℕ => ‖T (k + (B + 1))‖) ∧ ∑' k : ℕ, ‖T (k + (B + 1))‖ ≤ weilTailChebyshevAbelBoundWith C_up C_lo α A_norm B ∧
    ‖∑' k : ℕ, T (k + (B + 1))‖ ≤ weilTailChebyshevAbelBoundWith C_up C_lo α A_norm B := by
  set C_u : ℝ := Real.sqrt (Real.pi / (2 * α)) * A_norm; have hC_u_nn : 0 ≤ C_u := mul_nonneg (Real.sqrt_nonneg _) hA
  set uB : ℝ := Real.log (B : ℝ); have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  set qB : ℝ := α * uB + 1 / 2; have hqB : 1 < qB := by dsimp only [qB]; linarith
  have hsub_nn : 0 ≤ C_up - C_lo := sub_nonneg.mpr hClo_up; have hCup_nn : 0 ≤ C_up := hClo.trans hClo_up
  let F : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, f k
  have hF_step : ∀ n : ℕ, 1 ≤ n → F n - F (n - 1) = f n := fun n hn1 => by
    have hs : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    dsimp only [F]; rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; lia)]; ring
  let w : ℕ → ℝ := fun n => (Real.sqrt (n : ℝ))⁻¹ * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)
  have hw_nn : ∀ n : ℕ, 0 ≤ w n := fun n => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hw_anti : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → w n ≤ w m := fun {m n} hm hmn => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt hmnR))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hm)) (Real.log_le_log hm_pos hmnR) 2) (by linarith)))
      (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have htelB := rpow_tail_telescoping_bound hB1 hqB
  have hpart_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖T (k + (B + 1))‖ ≤ weilTailChebyshevAbelBoundWith C_up C_lo α A_norm B := fun M => by
    rcases eq_or_ne M 0 with rfl | hM0
    · rw [Finset.sum_range_zero]; unfold weilTailChebyshevAbelBoundWith; have hden : 0 < α * Real.log (B : ℝ) - 1 / 2 := sub_pos.mpr hcond; positivity
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0; rw [sum_range_shift_eq_Icc (fun n => ‖T n‖) B M]
      have h1 : ∑ n ∈ Finset.Icc (B + 1) (B + M), ‖T n‖ ≤ 2 * C_u * ∑ n ∈ Finset.Icc (B + 1) (B + M), f n * w n := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_; simpa [w, div_eq_mul_inv, mul_assoc] using hT n (Finset.mem_Icc.mp hn).1
      have h2 : ∑ n ∈ Finset.Icc (B + 1) (B + M), f n * w n ≤ (C_up - C_lo) * ((B : ℝ) * w (B + 1)) + C_up * ∑ n ∈ Finset.Icc (B + 1) (B + M), w n := by
        have hid1 := abel_sum_Icc_identity F w B M hM1; have hid2 := abel_sum_Icc_identity (fun n => (n : ℝ)) w B M hM1
        have hL1 : ∑ n ∈ Finset.Icc (B + 1) (B + M), f n * w n = ∑ n ∈ Finset.Icc (B + 1) (B + M), (F n - F (n - 1)) * w n :=
          Finset.sum_congr rfl fun n hn => by rw [hF_step n (by have := (Finset.mem_Icc.mp hn).1; lia)]
        have hL2 : ∑ n ∈ Finset.Icc (B + 1) (B + M), w n = ∑ n ∈ Finset.Icc (B + 1) (B + M), ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * w n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; lia
          rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        have hterm_ab : ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), F n * (w n - w (n + 1)) ≤ C_up * ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), (n : ℝ) * (w n - w (n + 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n hn =>
            (mul_le_mul_of_nonneg_right (hF_up n (by have := (Finset.mem_Icc.mp hn).1; lia)) (sub_nonneg.mpr (hw_anti (by have := (Finset.mem_Icc.mp hn).1; lia) (Nat.le_succ n)))).trans_eq (mul_assoc _ _ _)
        have hlead : F (B + M) * w (B + M) ≤ C_up * (((B + M : ℕ) : ℝ) * w (B + M)) := (mul_le_mul_of_nonneg_right (hF_up (B + M) (by lia)) (hw_nn (B + M))).trans_eq (mul_assoc _ _ _)
        have hsub_lo : C_lo * (B : ℝ) * w (B + 1) ≤ F B * w (B + 1) := mul_le_mul_of_nonneg_right hF_lo (hw_nn (B + 1))
        calc ∑ n ∈ Finset.Icc (B + 1) (B + M), f n * w n = F (B + M) * w (B + M) - F B * w (B + 1) + ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), F n * (w n - w (n + 1)) := hL1.trans hid1
          _ ≤ C_up * (((B + M : ℕ) : ℝ) * w (B + M)) - C_lo * (B : ℝ) * w (B + 1) + C_up * ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), (n : ℝ) * (w n - w (n + 1)) := by linarith
          _ = (C_up - C_lo) * ((B : ℝ) * w (B + 1)) + C_up * (((B + M : ℕ) : ℝ) * w (B + M) - (B : ℝ) * w (B + 1) + ∑ n ∈ Finset.Icc (B + 1) (B + M - 1), (n : ℝ) * (w n - w (n + 1))) := by ring
          _ = (C_up - C_lo) * ((B : ℝ) * w (B + 1)) + C_up * ∑ n ∈ Finset.Icc (B + 1) (B + M), w n := by rw [← hid2, ← hL2]
      have hBw : (B : ℝ) * w (B + 1) ≤ Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * uB ^ 2) := by
        have hB_eq : (B : ℝ) * w B = Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * uB ^ 2) := by dsimp only [w, uB]; rw [← mul_assoc]; congr 1; rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hB_pos).ne', Real.mul_self_sqrt hB_pos.le]
        exact (mul_le_mul_of_nonneg_left (hw_anti hB1 (Nat.le_succ B)) hB_pos.le).trans_eq hB_eq
      have hwsum : ∑ n ∈ Finset.Icc (B + 1) (B + M), w n ≤ (1 / (α * uB - 1 / 2)) * Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * uB ^ 2) := by
        rw [← sum_range_shift_eq_Icc w B M]
        have hsum_r : ∑ k ∈ Finset.range M, w (k + (B + 1)) ≤ (B : ℝ) ^ (α * uB) * Real.exp (-(α / 2) * uB ^ 2) * ∑ k ∈ Finset.range M, ((k + (B + 1) : ℕ) : ℝ) ^ (-qB) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => gauss_tan_rpow_le hα hB1 (by lia)
        have hts := hsum_r.trans (mul_le_mul_of_nonneg_left ((htelB.1.sum_le_tsum (Finset.range M) fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).trans htelB.2) (by positivity))
        have hpow_comb : (B : ℝ) ^ (α * uB) * ((B : ℝ) ^ (1 - qB) / (qB - 1)) = (1 / (α * uB - 1 / 2)) * Real.sqrt (B : ℝ) := by
          calc (B : ℝ) ^ (α * uB) * ((B : ℝ) ^ (1 - qB) / (qB - 1)) = ((B : ℝ) ^ (α * uB) * (B : ℝ) ^ (1 - qB)) / (qB - 1) := by ring
            _ = (B : ℝ) ^ (1 / 2 : ℝ) / (α * uB - 1 / 2) := by rw [← Real.rpow_add hB_pos]; congr 1 <;> [congr 1; skip] <;> [dsimp only [qB]; dsimp only [qB]] <;> ring
            _ = (1 / (α * uB - 1 / 2)) * Real.sqrt (B : ℝ) := by rw [← Real.sqrt_eq_rpow]; ring
        exact hts.trans_eq (by rw [mul_right_comm, hpow_comb])
      have hcomb : ∑ n ∈ Finset.Icc (B + 1) (B + M), f n * w n ≤ ((C_up - C_lo) + C_up / (α * uB - 1 / 2)) * Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * uB ^ 2) :=
        (h2.trans (add_le_add (mul_le_mul_of_nonneg_left hBw hsub_nn) (mul_le_mul_of_nonneg_left hwsum hCup_nn))).trans_eq (by ring)
      exact (h1.trans (mul_le_mul_of_nonneg_left hcomb (by linarith))).trans_eq (by unfold weilTailChebyshevAbelBoundWith; dsimp only [C_u, uB]; ring)
  have hsum_tail : Summable (fun k : ℕ => ‖T (k + (B + 1))‖) := summable_of_sum_range_le (fun _ => norm_nonneg _) hpart_le
  have hts_norm : ∑' k : ℕ, ‖T (k + (B + 1))‖ ≤ weilTailChebyshevAbelBoundWith C_up C_lo α A_norm B := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart_le
  exact ⟨hsum_tail, hts_norm, (norm_tsum_le_tsum_norm hsum_tail).trans hts_norm⟩

/-- **Theorem 3 (`GRH26.3` — Elementary Tangent & Unconditional Mathlib Chebyshev-Abel Tail Bounds,
    and `RH-GUARD-16b` Bisection Scaling Law):** -/
theorem primePowerWeilTail_elem_and_chebyshev_abel_bounds
    {α : ℝ} (hα : 0 < α) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1)
    (g : ℝ → ℂ) {B : ℕ} (hB : 2 ≤ B) :
    (∀ Cg : ℝ, 0 ≤ Cg →
      (∀ n : ℕ, B + 1 ≤ n → ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
        ‖g (-Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) →
      1 / 2 + 1 / Real.log (B + 1 : ℝ) < α * Real.log (B + 1 : ℝ) →
      Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
      primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g ∧
      ‖primePowerWeilTail B χZ g‖ ≤ weilTailElemTangentBound α Cg B) ∧
    (∀ A_norm : ℝ, 0 ≤ A_norm →
      (∀ n : ℕ, B + 1 ≤ n →
        ‖g (Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
        ‖g (-Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) →
      1 / 2 < α * Real.log (B : ℝ) →
      Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
      primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g ∧
      ‖primePowerWeilTail B χZ g‖ ≤ weilTailChebyshevAbelBound α A_norm B) ∧
    (Real.log (lcmAnchorB B : ℝ) = Chebyshev.psi (B : ℝ) ∧
      (Real.exp (1 / α) ≤ (B : ℝ) → 1 / 2 < α * Real.log (B : ℝ) ∧
        (1 / 2) * Real.log (B : ℝ) - (α / 2) * (Real.log (B : ℝ)) ^ 2 ≤ 0) ∧
      (∀ p : ℝ, Real.exp ((2 * p + 1) / α) ≤ (B : ℝ) →
        (B : ℝ) ^ p * (Real.sqrt (B : ℝ) * Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)) ≤ 1)) := by
  have hB1_ge3 : (3 : ℝ) ≤ (B + 1 : ℝ) := by exact_mod_cast show 3 ≤ B + 1 by lia
  have hB_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hterm_le : ∀ (K : ℝ), 0 ≤ K → ∀ n : ℕ, B + 1 ≤ n →
      (‖g (Real.log (n : ℝ))‖ ≤ K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
       ‖g (-Real.log (n : ℝ))‖ ≤ K * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) →
      ‖primePowerWeilTerm χZ g n‖ ≤
        2 * K * (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) :=
    fun _ hK n _ hgb => primePowerWeilTerm_gauss_bound α χZ hχ g hK n hgb
  have helem : ∀ Cg : ℝ, 0 ≤ Cg →
      (∀ n : ℕ, B + 1 ≤ n → ‖g (Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
        ‖g (-Real.log (n : ℝ))‖ ≤ Cg * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) →
      1 / 2 + 1 / Real.log (B + 1 : ℝ) < α * Real.log (B + 1 : ℝ) →
      Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
      primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g ∧
      ‖primePowerWeilTail B χZ g‖ ≤ weilTailElemTangentBound α Cg B := by
    intro Cg hCg hgb hcond
    set u₀ : ℝ := Real.log (B + 1 : ℝ)
    have hu₀_pos : 0 < u₀ := Real.log_pos (by linarith)
    set q₀ : ℝ := α * u₀ + 1 / 2 - 1 / u₀
    have hq₀ : 1 < q₀ := by dsimp only [q₀]; linarith
    have hB1_pos : (0 : ℝ) < (B + 1 : ℝ) := by positivity
    have hpt_rpow : ∀ n : ℕ, B + 1 ≤ n →
        ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ≤
          (u₀ * (B + 1 : ℝ) ^ (q₀ - 1 / 2) * Real.exp (-(α / 2) * u₀ ^ 2)) * ((n : ℝ) ^ (-q₀)) := by
      intro n hn
      have hn_ge : (B + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hB1_pos hn_ge
      have hratio_pos : 0 < (n : ℝ) / (B + 1 : ℝ) := div_pos hn_pos hB1_pos
      have hexp_diff : Real.log (n : ℝ) - u₀ = Real.log ((n : ℝ) / (B + 1 : ℝ)) := (Real.log_div hn_pos.ne' hB1_pos.ne').symm
      have hlog_tan : Real.log (n : ℝ) / u₀ ≤ Real.exp ((Real.log (n : ℝ) - u₀) / u₀) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hu₀_pos (Real.log_le_log hB1_pos hn_ge)) hu₀_pos)
        rw [show Real.log (n : ℝ) / u₀ - 1 = (Real.log (n : ℝ) - u₀) / u₀ by field_simp [hu₀_pos.ne']] at h1
        calc Real.log (n : ℝ) / u₀ = Real.exp (Real.log (Real.log (n : ℝ) / u₀)) :=
              (Real.exp_log (div_pos (lt_of_lt_of_le hu₀_pos (Real.log_le_log hB1_pos hn_ge)) hu₀_pos)).symm
          _ ≤ Real.exp ((Real.log (n : ℝ) - u₀) / u₀) := Real.exp_le_exp.mpr h1
      have hr1 : Real.log (n : ℝ) ≤ u₀ * (B + 1 : ℝ) ^ (-(1 / u₀)) * (n : ℝ) ^ (1 / u₀) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_tan hu₀_pos.le
        rw [mul_div_cancel₀ _ hu₀_pos.ne'] at hmul
        refine hmul.trans_eq ?_
        rw [mul_assoc, Real.rpow_neg hB1_pos.le, mul_comm ((B + 1 : ℝ) ^ (1 / u₀))⁻¹, ← div_eq_mul_inv,
          ← Real.div_rpow hn_pos.le hB1_pos.le, Real.rpow_def_of_pos hratio_pos, ← hexp_diff]; congr 2; ring
      have hgt := gauss_tan_rpow_le hα (by lia : 1 ≤ B + 1) hn
      have hB1_cast : ((B + 1 : ℕ) : ℝ) = (B + 1 : ℝ) := by push_cast; rfl
      rw [hB1_cast] at hgt
      have hvm_mul := mul_le_mul (ArithmeticFunction.vonMangoldt_le_log (n := n)) hgt
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le) (Real.log_nonneg (by linarith))
      rw [div_eq_mul_inv, mul_assoc]; refine hvm_mul.trans ?_
      have hr1_mul : Real.log (n : ℝ) * ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2) *
            (n : ℝ) ^ (-(α * u₀ + 1 / 2))) ≤
          (u₀ * (B + 1 : ℝ) ^ (-(1 / u₀)) * (n : ℝ) ^ (1 / u₀)) *
            ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2) * (n : ℝ) ^ (-(α * u₀ + 1 / 2))) :=
        mul_le_mul_of_nonneg_right hr1 (by positivity)
      refine hr1_mul.trans_eq ?_
      have hrpow_B : (B + 1 : ℝ) ^ (-(1 / u₀)) * (B + 1 : ℝ) ^ (α * u₀) = (B + 1 : ℝ) ^ (q₀ - 1 / 2) := by
        rw [← Real.rpow_add hB1_pos]; congr 1; dsimp only [q₀]; ring
      have hrpow_n : (n : ℝ) ^ (1 / u₀) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)) = (n : ℝ) ^ (-q₀) := by
        rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [q₀]; ring
      calc u₀ * (B + 1 : ℝ) ^ (-(1 / u₀)) * (n : ℝ) ^ (1 / u₀) *
            ((B + 1 : ℝ) ^ (α * u₀) * Real.exp (-(α / 2) * u₀ ^ 2) * (n : ℝ) ^ (-(α * u₀ + 1 / 2)))
          = u₀ * ((B + 1 : ℝ) ^ (-(1 / u₀)) * (B + 1 : ℝ) ^ (α * u₀)) * Real.exp (-(α / 2) * u₀ ^ 2) *
              ((n : ℝ) ^ (1 / u₀) * (n : ℝ) ^ (-(α * u₀ + 1 / 2))) := by ring
        _ = _ := by rw [hrpow_B, hrpow_n]
    set C_k : ℝ := 2 * Cg * (u₀ * (B + 1 : ℝ) ^ (q₀ - 1 / 2) * Real.exp (-(α / 2) * u₀ ^ 2))
    have hC_k_nn : 0 ≤ C_k := by positivity
    have htail_norm_le : ∀ k : ℕ, ‖primePowerWeilTerm χZ g (k + (B + 1))‖ ≤ C_k * ((k + (B + 1) : ℕ) : ℝ) ^ (-q₀) := fun k => by
      have hk := (hterm_le Cg hCg (k + (B + 1)) (by lia) (hgb _ (by lia))).trans
        (mul_le_mul_of_nonneg_left (hpt_rpow _ (by lia)) (by linarith))
      exact hk.trans_eq (by dsimp only [C_k]; ring)
    have htel0 := rpow_tail_telescoping_bound (by lia : 1 ≤ B) hq₀
    have htel1 := rpow_tail_telescoping_bound (by lia : 1 ≤ B + 1) hq₀
    have hsum_tail_norm : Summable (fun k : ℕ => ‖primePowerWeilTerm χZ g (k + (B + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_norm_le (htel0.1.mul_left C_k)
    have hsum_full_norm : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) :=
      (summable_nat_add_iff (B + 1)).mp hsum_tail_norm
    have hsplit : primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g :=
      ((Summable.of_norm hsum_full_norm).sum_add_tsum_nat_add (B + 1)).symm
    have hsum_rpow_split : ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) ^ (-q₀) ≤
        ((B + 1 : ℝ) ^ (-q₀) + (B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1)) := by
      rw [← htel0.1.sum_add_tsum_nat_add 1, Finset.sum_range_one]
      simp only [Nat.zero_add, Nat.cast_add, Nat.cast_one]
      have hts : (∑' i : ℕ, ((i + 1 : ℝ) + ((B : ℝ) + 1)) ^ (-q₀)) =
          ∑' i : ℕ, ((i + ((B + 1) + 1) : ℕ) : ℝ) ^ (-q₀) :=
        tsum_congr fun i => by congr 1; push_cast; ring
      rw [hts]
      simpa [Nat.cast_add] using add_le_add_left htel1.2 ((B + 1 : ℝ) ^ (-q₀))
    have htail_bd : ‖primePowerWeilTail B χZ g‖ ≤ weilTailElemTangentBound α Cg B := by
      refine (norm_tsum_le_tsum_norm hsum_tail_norm).trans ?_
      have hts_le : ∑' k : ℕ, ‖primePowerWeilTerm χZ g (k + (B + 1))‖ ≤
          C_k * ∑' k : ℕ, ((k + (B + 1) : ℕ) : ℝ) ^ (-q₀) := by
        rw [← tsum_mul_left]; exact hsum_tail_norm.tsum_le_tsum htail_norm_le (htel0.1.mul_left C_k)
      refine hts_le.trans ((mul_le_mul_of_nonneg_left hsum_rpow_split hC_k_nn).trans ?_)
      have h1_eq : (B + 1 : ℝ) ^ (q₀ - 1 / 2) * ((B + 1 : ℝ) ^ (-q₀) + (B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1)) =
          (1 + (B + 1 : ℝ) / (q₀ - 1)) / Real.sqrt (B + 1 : ℝ) := by
        rw [mul_add, ← Real.rpow_add hB1_pos, show q₀ - 1 / 2 + -q₀ = -(1 / 2 : ℝ) by ring,
          ← mul_div_assoc, ← Real.rpow_add hB1_pos, show q₀ - 1 / 2 + (1 - q₀) = 1 / 2 by ring,
          Real.rpow_neg hB1_pos.le, ← Real.sqrt_eq_rpow]
        have hs0 : Real.sqrt (B + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hB1_pos).ne'
        have hq0 : q₀ - 1 ≠ 0 := sub_ne_zero.mpr hq₀.ne'
        field_simp [hs0, hq0]; rw [Real.sq_sqrt hB1_pos.le]
      unfold weilTailElemTangentBound
      rw [show C_k * ((B + 1 : ℝ) ^ (-q₀) + (B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1)) =
        2 * Cg * ((B + 1 : ℝ) ^ (q₀ - 1 / 2) * ((B + 1 : ℝ) ^ (-q₀) + (B + 1 : ℝ) ^ (1 - q₀) / (q₀ - 1))) *
          u₀ * Real.exp (-(α / 2) * u₀ ^ 2) by dsimp only [C_k]; ring,
        h1_eq, show q₀ - 1 = α * u₀ - 1 / 2 - 1 / u₀ by dsimp only [q₀]; ring]
      refine le_of_eq ?_; dsimp only [u₀]; ring
    exact ⟨hsum_full_norm, hsplit, htail_bd⟩
  have habel : ∀ A_norm : ℝ, 0 ≤ A_norm →
      (∀ n : ℕ, B + 1 ≤ n →
        ‖g (Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
        ‖g (-Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2)) →
      1 / 2 < α * Real.log (B : ℝ) →
      Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
      primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g ∧
      ‖primePowerWeilTail B χZ g‖ ≤ weilTailChebyshevAbelBound α A_norm B := fun A_norm hA hgb hcond => by
    have hpsi_sum : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (m : ℝ) :=
      fun m => (log_lcmAnchor_eq_sum_vonMangoldt m).symm.trans (chebyshev_psi_eq_log_lcmAnchor m).symm
    obtain ⟨hsum_tail_norm, _, hts⟩ := nativeAbel_nonneg_seq_tail_bound hα hA (le_refl (0 : ℝ))
      (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)] : (0 : ℝ) ≤ Real.log 4 + 4)
      ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
      (primePowerWeilTerm χZ g) (by lia) hcond
      (fun n hn => primePowerWeilTerm_gauss_bound α χZ hχ g (mul_nonneg (Real.sqrt_nonneg _) hA) n (hgb n hn))
      (fun n _ => by rw [hpsi_sum n]; exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n))
      (by rw [zero_mul]; exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hsum_full_norm : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) :=
      (summable_nat_add_iff (B + 1)).mp hsum_tail_norm
    have hsplit : primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g :=
      ((Summable.of_norm hsum_full_norm).sum_add_tsum_nat_add (B + 1)).symm
    have htail_bd : ‖primePowerWeilTail B χZ g‖ ≤ weilTailChebyshevAbelBound α A_norm B :=
      hts.trans_eq (by unfold weilTailChebyshevAbelBoundWith weilTailChebyshevAbelBound; ring)
    exact ⟨hsum_full_norm, hsplit, htail_bd⟩
  refine ⟨helem, habel, ?_, ?_, ?_⟩
  · unfold lcmAnchorB; exact (Chebyshev.psi_eq_log_lcmUpto B).symm
  · intro hexp
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hal : 1 ≤ α * Real.log (B : ℝ) := (div_le_iff₀ hα).mp hlog |>.trans_eq (by ring)
    have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by linarith)
    refine ⟨by linarith, ?_⟩
    rw [show (1 / 2) * Real.log (B : ℝ) - (α / 2) * (Real.log (B : ℝ)) ^ 2 =
      (Real.log (B : ℝ) / 2) * (1 - α * Real.log (B : ℝ)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · intro p hexp
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    have hal : 2 * p + 1 ≤ α * Real.log (B : ℝ) := (div_le_iff₀ hα).mp hlog |>.trans_eq (by ring)
    have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by linarith)
    rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hB_pos, Real.rpow_def_of_pos hB_pos,
      ← Real.exp_add]
    calc Real.exp (Real.log (B : ℝ) * (p + 1 / 2) + -(α / 2) * (Real.log (B : ℝ)) ^ 2)
        = Real.exp ((Real.log (B : ℝ) / 2) * (2 * p + 1 - α * Real.log (B : ℝ))) := by congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      _ = 1 := Real.exp_zero

private theorem weilTailWith_lt_with_zeroLo
    {C1_up C1_lo C2_up α A_norm : ℝ} {B : ℕ}
    (hα : 0 < α) (hA : 0 < A_norm) (hB : 1 ≤ B) (hcond : 1 / 2 < α * Real.log (B : ℝ))
    (hlo : 0 ≤ C1_lo) (hup : C1_up < C2_up) :
    weilTailChebyshevAbelBoundWith C1_up C1_lo α A_norm B <
      weilTailChebyshevAbelBoundWith C2_up 0 α A_norm B := by
  have hd_pos : 0 < α * Real.log (B : ℝ) - 1 / 2 := sub_pos.mpr hcond
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hfac_pos : 0 < (2 * Real.sqrt (Real.pi / (2 * α)) * A_norm) * Real.sqrt (B : ℝ) *
      Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2) := by positivity [Real.pi_pos]
  have hcoeff : (C1_up - C1_lo) + C1_up / (α * Real.log (B : ℝ) - 1 / 2) <
      (C2_up - 0) + C2_up / (α * Real.log (B : ℝ) - 1 / 2) := by
    have hs := (sub_le_self C1_up hlo).trans_lt hup
    have hd := div_lt_div_of_pos_right hup hd_pos
    linarith
  calc weilTailChebyshevAbelBoundWith C1_up C1_lo α A_norm B
      = ((C1_up - C1_lo) + C1_up / (α * Real.log (B : ℝ) - 1 / 2)) *
          ((2 * Real.sqrt (Real.pi / (2 * α)) * A_norm) * Real.sqrt (B : ℝ) *
            Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)) := by unfold weilTailChebyshevAbelBoundWith; ring
    _ < ((C2_up - 0) + C2_up / (α * Real.log (B : ℝ) - 1 / 2)) *
          ((2 * Real.sqrt (Real.pi / (2 * α)) * A_norm) * Real.sqrt (B : ℝ) *
            Real.exp (-(α / 2) * (Real.log (B : ℝ)) ^ 2)) := mul_lt_mul_of_pos_right hcoeff hfac_pos
    _ = weilTailChebyshevAbelBoundWith C2_up 0 α A_norm B := by unfold weilTailChebyshevAbelBoundWith; ring

private lemma weilTailWith_zeroLo_eq_abel (α A_norm : ℝ) (B : ℕ) :
    weilTailChebyshevAbelBoundWith (Real.log 4 + 4) 0 α A_norm B = weilTailChebyshevAbelBound α A_norm B := by
  unfold weilTailChebyshevAbelBoundWith weilTailChebyshevAbelBound; ring

/-- **`GRH36.3` (Native Kummer `#073` + `GRH8` & 30-Wheel Two-Sided Chebyshev-Abel Weil Tail Bounds):** -/
theorem nativeChebyshev_kummer_and_wheel30_weil_tail_bounds
    {α : ℝ} (hα : 0 < α) (χZ : ℕ → ℂ) (hχ : ∀ n : ℕ, ‖χZ n‖ ≤ 1) (g : ℝ → ℂ) {B : ℕ} (hB : 8 ≤ B) {A_norm : ℝ} (hA : 0 ≤ A_norm)
    (hgb : ∀ n : ℕ, B + 1 ≤ n →
      ‖g (Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2) ∧
      ‖g (-Real.log (n : ℝ))‖ ≤ Real.sqrt (Real.pi / (2 * α)) * A_norm * Real.exp (-(α / 2) * (Real.log (n : ℝ)) ^ 2))
    (hcond : 1 / 2 < α * Real.log (B : ℝ)) :
    Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) ∧
    primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g ∧
    ‖primePowerWeilTail B χZ g‖ ≤ weilTailNativeKummerGrh8Bound α A_norm B ∧
    ‖primePowerWeilTail B χZ g‖ ≤ weilTailNativeWheel30Bound α A_norm B ∧
    (0 < A_norm → weilTailNativeWheel30Bound α A_norm B < weilTailChebyshevAbelBound α A_norm B ∧
      weilTailNativeKummerGrh8Bound α A_norm B < weilTailChebyshevAbelBound α A_norm B) := by
  have hk_bd := log_lcmAnchor_kummer_grh8_upper_bound; have hw_bd := log_lcmAnchor_wheel30_factorial_bounds
  have hk_nn : 0 ≤ kummerGrh8PsiRatio B :=
    add_nonneg (Real.log_nonneg (by norm_num)) (div_nonneg (Real.log_nonneg (by exact_mod_cast (by lia : 1 ≤ B))) (Real.sqrt_nonneg _))
  have hw_lo_nn : 0 ≤ wheel30LowerRatio B := le_max_left 0 _
  have hw_pair := hw_bd.2.2.2.2.1 B B hB le_rfl
  have hpt := fun n hn => primePowerWeilTerm_gauss_bound α χZ hχ g (mul_nonneg (Real.sqrt_nonneg _) hA) n (hgb n hn)
  obtain ⟨hsum_tail_norm, _, hts_k⟩ := nativeAbel_nonneg_seq_tail_bound hα hA (le_refl (0 : ℝ)) hk_nn
    ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (primePowerWeilTerm χZ g) (by lia) hcond hpt
    (fun n hn => by rw [← log_lcmAnchor_eq_sum_vonMangoldt]; exact hk_bd.2.2.2 B n hB hn)
    (by rw [zero_mul]; exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨_, _, hts_w⟩ := nativeAbel_nonneg_seq_tail_bound hα hA hw_lo_nn hw_pair.2.2.1
    ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg) (primePowerWeilTerm χZ g) (by lia) hcond hpt
    (fun n hn => by rw [← log_lcmAnchor_eq_sum_vonMangoldt]; exact (hw_bd.2.2.2.2.1 B n hB hn).1) (by rw [← log_lcmAnchor_eq_sum_vonMangoldt]; exact hw_pair.2.1)
  have hsum_full_norm : Summable (fun n : ℕ => ‖primePowerWeilTerm χZ g n‖) := (summable_nat_add_iff (B + 1)).mp hsum_tail_norm
  have hsplit : primePowerWeilSum χZ g = primePowerWeilPrefixAnchor (B + 1) χZ g + primePowerWeilTail B χZ g :=
    ((Summable.of_norm hsum_full_norm).sum_add_tsum_nat_add (B + 1)).symm
  refine ⟨hsum_full_norm, hsplit, hts_k, hts_w, fun hA_pos => ⟨?_, ?_⟩⟩
  · exact (weilTailWith_lt_with_zeroLo hα hA_pos (by lia) hcond hw_lo_nn hw_pair.2.2.2).trans_eq
      (weilTailWith_zeroLo_eq_abel α A_norm B)
  · exact (weilTailWith_lt_with_zeroLo hα hA_pos (by lia) hcond le_rfl (hk_bd.2.2.1 B (by lia)).2.2).trans_eq
      (weilTailWith_zeroLo_eq_abel α A_norm B)

/-- Exact `B = 27720` anchor comparison: 30-wheel `<` Kummer-GRH8 `<` Mathlib `log 4 + 4`, cutting baseline tail by `> 4.8x`. -/
theorem nativeChebyshev_27720_tail_improvement
    {α A_norm : ℝ} (hα : 0 < α) (hA : 0 < A_norm) (hcond : 1 / 2 < α * Real.log (27720 : ℝ)) :
    weilTailNativeWheel30Bound α A_norm 27720 < weilTailNativeKummerGrh8Bound α A_norm 27720 ∧
    weilTailNativeKummerGrh8Bound α A_norm 27720 < weilTailChebyshevAbelBound α A_norm 27720 ∧
    weilTailNativeWheel30Bound α A_norm 27720 < ((112 / 100 : ℝ) / (Real.log 4 + 4)) * weilTailChebyshevAbelBound α A_norm 27720 := by
  have hw := log_lcmAnchor_wheel30_factorial_bounds.2.2.2.2.2; have hw_lo : 0 ≤ wheel30LowerRatio 27720 := le_max_left 0 _
  have hcond' : 1 / 2 < α * Real.log ((27720 : ℕ) : ℝ) := by simpa using hcond
  have hc_pos : 0 < Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨weilTailWith_lt_with_zeroLo hα hA (by norm_num : 1 ≤ 27720) hcond' hw_lo hw.2.2.1,
    (weilTailWith_lt_with_zeroLo hα hA (by norm_num : 1 ≤ 27720) hcond' le_rfl hw.2.2.2).trans_eq
      (weilTailWith_zeroLo_eq_abel α A_norm 27720), ?_⟩
  exact (weilTailWith_lt_with_zeroLo hα hA (by norm_num : 1 ≤ 27720) hcond' hw_lo
      (hw.1.trans_eq (by norm_num : (1.12 : ℝ) = 112 / 100))).trans_eq (by
    unfold weilTailChebyshevAbelBoundWith weilTailChebyshevAbelBound
    rw [show (112 / 100 : ℝ) - 0 + (112 / 100 : ℝ) / (α * Real.log ((27720 : ℕ) : ℝ) - 1 / 2) =
        (112 / 100 : ℝ) * (1 + 1 / (α * Real.log ((27720 : ℕ) : ℝ) - 1 / 2)) from by ring]
    conv_lhs => rw [(div_mul_cancel₀ ((112 / 100 : ℝ)) hc_pos.ne').symm]
    ring)

end

#print axioms weilKernel_factor
#print axioms weilKernel_criticalLine_nonneg
#print axioms multiFreqGaussian_fourier_conv_parseval_and_critical_psd
#print axioms rpow_tail_telescoping_bound
#print axioms psi_step_eq_vm
#print axioms gauss_tan_rpow_le
#print axioms primePowerWeilTerm_gauss_bound
#print axioms nativeAbel_nonneg_seq_tail_bound
#print axioms primePowerWeilTail_elem_and_chebyshev_abel_bounds
#print axioms nativeChebyshev_kummer_and_wheel30_weil_tail_bounds
#print axioms nativeChebyshev_27720_tail_improvement

end ExactFlickerTheorem.RiemannHypothesis.Research.EFTGlobalWeilBasisAndTailEngine
