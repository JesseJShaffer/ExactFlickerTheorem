module

public import Topologies.ComplexExtensionTopology
public import Topologies.SignedModularSignatures
public import ExactSpecies.SignedRSC_CarrierBridge
public import Operations.MUR.SignedMURReflection
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SignedClockToThetaAbsorberBridge

@[expose] public section

open scoped BigOperators
open Complex
open Topologies.Domains.SignedIntegerDomains
open Topologies.ComplexExtensionTopology
open FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
open RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber

-- ============================================================================
-- SECTION 1: TYPED 4-TIER 5iBER SQUARE CORRESPONDENCE & ABSORBER GEOMETRY
-- ============================================================================

/-- **Rule 5 Anti-Drift 4-Tier 5iBER Square Correspondence:**
    Explicitly separates arithmetic Gate-1 square (`p^2 : ℕ`), signed clock fiber
    (`SignedRootSquareFiber`), prime-square phasor (`p^{-2s} : ℂ`), and negative-square
    spectral coordinate `A_neg = (s - 1/2)^2 : ℂ` (related to `#122`'s `A_#122 = s(1-s) = 1/4 - A_neg`). -/
structure FourTierSquareCorrespondence (s : ℂ) where
  arithSq : ℕ
  signedClockFiber : SignedRootSquareFiber
  phasorSq : ℂ
  spectralAbsorberA : ℂ
  hArith : arithSq = signedClockFiber.rootMag * signedClockFiber.rootMag
  hSpectral : spectralAbsorberA = (s - (1 / 2 : ℂ)) ^ 2

/-- Exact algebraic conversion between negative-square coordinate `A_neg = (s - 1/2)^2`
    and `#122`'s `ClockToThetaMellinAbsorber.spectralAbsorberA (s - 1/2) = s * (1 - s)`. -/
theorem fourTier_spectral_bridge_to_122 {s : ℂ} (C : FourTierSquareCorrespondence s) :
    C.spectralAbsorberA +
      ComplexBridge.ClockToThetaMellinAbsorber.spectralAbsorberA (s - (1 / 2 : ℂ)) =
      (1 / 4 : ℂ) := by
  rw [C.hSpectral]
  unfold ComplexBridge.ClockToThetaMellinAbsorber.spectralAbsorberA
  ring

/-- **Critical-Line Negative-Square Dichotomy:**
    For `s = 1/2 + u + i t` (`u, t : ℝ`), `A_neg = (s - 1/2)^2 = (u^2 - t^2) + 2 i u t`.
    Hence `A_neg ∈ (-∞, 0]` (`im = 0 ∧ re ≤ 0`) if and only if `u = 0` (critical line!). -/
theorem spectralAbsorber_real_nonpos_iff_criticalLine (u t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (u : ℂ) + Complex.I * (t : ℂ)
    let A : ℂ := (s - (1 / 2 : ℂ)) ^ 2
    A.re = u ^ 2 - t ^ 2 ∧
    A.im = 2 * u * t ∧
    ((A.im = 0 ∧ A.re ≤ 0) ↔ u = 0) := by
  dsimp only
  have hA : ((1 / 2 : ℂ) + (u : ℂ) + Complex.I * (t : ℂ) - (1 / 2 : ℂ)) ^ 2 =
      ((u ^ 2 - t ^ 2 : ℝ) : ℂ) + ((2 * u * t : ℝ) : ℂ) * Complex.I := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    calc ((1 / 2 : ℂ) + (u : ℂ) + Complex.I * (t : ℂ) - (1 / 2 : ℂ)) ^ 2
        = ((u : ℂ) + Complex.I * (t : ℂ)) ^ 2 := by ring
      _ = (u : ℂ) ^ 2 + (Complex.I ^ 2) * (t : ℂ) ^ 2 + 2 * (u : ℂ) * (t : ℂ) * Complex.I := by ring
      _ = ((u : ℂ) ^ 2 - (t : ℂ) ^ 2) + 2 * (u : ℂ) * (t : ℂ) * Complex.I := by rw [hI2]; ring
  have hre : (((1 / 2 : ℂ) + (u : ℂ) + Complex.I * (t : ℂ) - (1 / 2 : ℂ)) ^ 2).re = u ^ 2 - t ^ 2 := by
    rw [hA, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (((1 / 2 : ℂ) + (u : ℂ) + Complex.I * (t : ℂ) - (1 / 2 : ℂ)) ^ 2).im = 2 * u * t := by
    rw [hA, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨hre, him, ?_⟩
  rw [hre, him]
  constructor
  · rintro ⟨him0, hre0⟩
    rcases mul_eq_zero.mp him0 with h2u | ht0
    · linarith
    · rw [ht0] at hre0; nlinarith [sq_nonneg u]
  · intro hu0
    rw [hu0]; exact ⟨by ring, by nlinarith [sq_nonneg t]⟩

-- ============================================================================
-- SECTION 2: OFM POSITIONAL REFLECTION SPLIT & CLOCK-TO-THETA DERIVATIVE BRIDGE
-- ============================================================================

/-- **OFM Positional Square Reflection Split (`2 cos(p^2 θ)` vs. `2 i sin(p^2 θ)`):**
    Unsigned reflected squares lie on the real cosine axis; `χ_4`-signed reflected odd squares
    lie strictly on the imaginary `i`-sine axis! -/
theorem ofm_positional_reflection_split {p : ℕ} (hodd : p % 2 = 1) (θ : ℝ) :
    Complex.exp (Complex.I * ((p * p : ℕ) : ℂ) * (θ : ℂ)) +
      Complex.exp (-(Complex.I * ((p * p : ℕ) : ℂ) * (θ : ℂ))) =
        2 * Complex.cos (((p * p : ℕ) : ℂ) * (θ : ℂ)) ∧
    (chi4Int ((p * p : ℕ) : ℤ) : ℂ) * Complex.exp (Complex.I * ((p * p : ℕ) : ℂ) * (θ : ℂ)) +
      (chi4Int (-((p * p : ℕ) : ℤ)) : ℂ) * Complex.exp (-(Complex.I * ((p * p : ℕ) : ℂ) * (θ : ℂ))) =
        2 * Complex.I * Complex.sin (((p * p : ℕ) : ℂ) * (θ : ℂ)) := by
  have hsq_mod4 : (p * p) % 4 = 1 := by
    have hdm := Nat.div_add_mod p 2
    rw [hodd] at hdm
    set k := p / 2
    have hp_eq : p = 2 * k + 1 := by linarith
    rw [hp_eq, show (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 by ring, Nat.mul_add_mod]
  have hsq_odd : (p * p) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have hchi_pos : chi4Int ((p * p : ℕ) : ℤ) = 1 := by
    rw [chi4Int_natCast, hsq_odd, hsq_mod4]; norm_num
  have hchi_neg : chi4Int (-((p * p : ℕ) : ℤ)) = -1 := by
    rw [chi4Int_neg, hchi_pos]
  set z : ℂ := ((p * p : ℕ) : ℂ) * (θ : ℂ)
  have hmul : Complex.I * ((p * p : ℕ) : ℂ) * (θ : ℂ) = z * Complex.I := by dsimp only [z]; ring
  constructor
  · rw [hmul, Complex.cos, show -(z * Complex.I) = -z * Complex.I by ring]
    ring
  · rw [hchi_pos, hchi_neg, hmul, Complex.sin, show -(z * Complex.I) = -z * Complex.I by ring]
    push_cast
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

/-- Finite `SignedRootSquareFiber`-indexed OFM Gaussian wave `W_{χ_4, S}(θ, t)`. -/
noncomputable def finiteSignedClockWave (S : Finset SignedRootSquareFiber) (t : ℝ) (θ : ℂ) : ℂ :=
  ∑ f ∈ S, (chi4Int (signedRootVal f) : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4) +
      Complex.I * (signedRootVal f : ℂ) * θ)

/-- Finite `SignedRootSquareFiber`-indexed odd Dirichlet theta kernel `Θ_{χ_4, S}(t)`. -/
noncomputable def finiteSignedClockTheta (S : Finset SignedRootSquareFiber) (t : ℝ) : ℂ :=
  ∑ f ∈ S, (signedRootVal f : ℂ) * (chi4Int (signedRootVal f) : ℂ) *
    Complex.exp (-((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4))

/-- **Finite Clock-to-Theta Derivative Bridge & Opposite-`q1Sign` Reinforcement:**
    1. Differentiating `finiteSignedClockWave S t θ` at `θ = 0` yields `i * finiteSignedClockTheta S t`
       (hence `Θ_{χ_4, S}(t) = -i * (∂_θ W_{χ_4, S})(0, t)`).
    2. Summing over the `q1Sign ∈ {+1, -1}` pair above any `p : ℕ` reinforces to
       `2 * p * χ_4(p) * exp(-π p^2 t / 4)` instead of canceling to `0`! -/
theorem finite_clock_to_theta_derivative_and_reinforcement
    (S : Finset SignedRootSquareFiber) (t : ℝ) (p : ℕ) :
    HasDerivAt (fun θ : ℂ => finiteSignedClockWave S t θ)
      (Complex.I * finiteSignedClockTheta S t) 0 ∧
    (-Complex.I) * deriv (fun θ : ℂ => finiteSignedClockWave S t θ) 0 =
      finiteSignedClockTheta S t ∧
    (let fPos : SignedRootSquareFiber :=
      { rootMag := p, q1Sign := 1, q2Sign := 1, hq1 := Or.inl rfl, hq2 := Or.inl rfl }
     let fNeg : SignedRootSquareFiber :=
      { rootMag := p, q1Sign := -1, q2Sign := 1, hq1 := Or.inr rfl, hq2 := Or.inl rfl }
     (signedRootVal fPos : ℂ) * (chi4Int (signedRootVal fPos) : ℂ) *
       Complex.exp (-((Real.pi : ℂ) * (p : ℂ) ^ 2 * (t : ℂ) / 4)) +
     (signedRootVal fNeg : ℂ) * (chi4Int (signedRootVal fNeg) : ℂ) *
       Complex.exp (-((Real.pi : ℂ) * (p : ℂ) ^ 2 * (t : ℂ) / 4)) =
       2 * (p : ℂ) * (chi4Int (p : ℤ) : ℂ) *
         Complex.exp (-((Real.pi : ℂ) * (p : ℂ) ^ 2 * (t : ℂ) / 4))) := by
  have hderiv : HasDerivAt (fun θ : ℂ => finiteSignedClockWave S t θ)
      (Complex.I * finiteSignedClockTheta S t) 0 := by
    unfold finiteSignedClockWave finiteSignedClockTheta
    rw [Finset.mul_sum]
    have hsum := HasDerivAt.fun_sum (u := S)
      (A := fun f θ => (chi4Int (signedRootVal f) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4) +
          Complex.I * (signedRootVal f : ℂ) * θ))
      (A' := fun f => Complex.I * ((signedRootVal f : ℂ) * (chi4Int (signedRootVal f) : ℂ) *
        Complex.exp (-((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4))))
      (x := (0 : ℂ)) fun f _ => by
        have hlin : HasDerivAt (fun θ : ℂ =>
            -((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4) +
              Complex.I * (signedRootVal f : ℂ) * θ)
            (Complex.I * (signedRootVal f : ℂ)) 0 := by
          have h1 : HasDerivAt (fun _ : ℂ =>
              -((Real.pi : ℂ) * (f.rootMag : ℂ) ^ 2 * (t : ℂ) / 4)) 0 0 :=
            hasDerivAt_const (0 : ℂ) _
          have h2 : HasDerivAt (fun θ : ℂ => Complex.I * (signedRootVal f : ℂ) * θ)
              (0 * (0 : ℂ) + Complex.I * (signedRootVal f : ℂ) * 1) 0 :=
            (hasDerivAt_const (0 : ℂ) (Complex.I * (signedRootVal f : ℂ))).fun_mul (hasDerivAt_id' (0 : ℂ))
          convert h1.fun_add h2 using 1
          ring
        have hexp := hlin.cexp
        have hmul := hexp.const_mul (chi4Int (signedRootVal f) : ℂ)
        convert hmul using 1
        simp only [mul_zero, add_zero]
        ring
    exact hsum
  refine ⟨hderiv, ?_, ?_⟩
  · rw [hderiv.deriv, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · dsimp only
    unfold signedRootVal
    have h1 : (1 : ℤ) * (p : ℤ) = (p : ℤ) := one_mul _
    have hm1 : (-1 : ℤ) * (p : ℤ) = -(p : ℤ) := by ring
    rw [h1, hm1]
    have heven : (-(p : ℤ)) * chi4Int (-(p : ℤ)) = (p : ℤ) * chi4Int (p : ℤ) :=
      chi4_weighted_root_even_under_q1_flip (p : ℤ)
    have hevenC : ((-(p : ℤ) : ℤ) : ℂ) * (chi4Int (-(p : ℤ)) : ℂ) =
        ((p : ℤ) : ℂ) * (chi4Int (p : ℤ) : ℂ) := by exact_mod_cast heven
    rw [hevenC]
    push_cast
    ring

-- ============================================================================
-- SECTION 3: ONE-LINE `gaussIntToComplex` TRANSPORT OF GAUSSIAN BURAU & FTDM
-- ============================================================================

/-- Transport of `GaussInt` 3-strand Burau triples into `ℂ × ℂ × ℂ` via `gaussIntToComplex`. -/
noncomputable def liftGaussTriple (d : GaussInt × GaussInt × GaussInt) : ℂ × ℂ × ℂ :=
  (gaussIntToComplex d.1, gaussIntToComplex d.2.1, gaussIntToComplex d.2.2)

theorem liftGaussTriple_burauStep (t : GaussInt) (d : GaussInt × GaussInt × GaussInt) :
    liftGaussTriple (burauStep t d) =
      burauStep (gaussIntToComplex t) (liftGaussTriple d) := by
  rcases d with ⟨d₁, d₂, d₃⟩
  unfold liftGaussTriple burauStep
  simp only [map_add, map_mul, map_neg]

/-- **One-Line Transport of the `i`-Complexity Gaussian Burau 4-Cycle & FTDM Signed Energy into `ℂ`:** -/
theorem gaussIntToComplex_burau_and_ftdm_transport {p : ℕ} (hodd : p % 2 = 1)
    (d : GaussInt × GaussInt × GaussInt) (r r0 : ℤ) :
    (burauStep (gaussIntToComplex (chi4BurauParam p)))^[4] (liftGaussTriple d) =
      liftGaussTriple d ∧
    (gaussIntToComplex (gaussFTDMWeight p r r0)) ^ 2 =
      (chi4Int (p : ℤ) : ℂ) * ((orthCombWeightInt p r r0 : ℂ) ^ 2) ∧
    Complex.normSq (gaussIntToComplex (gaussFTDMWeight p r r0)) =
      ((orthCombWeightInt p r r0 : ℝ) ^ 2) := by
  have hiter : ∀ k : ℕ, (burauStep (gaussIntToComplex (chi4BurauParam p)))^[k] (liftGaussTriple d) =
      liftGaussTriple ((burauStep (chi4BurauParam p))^[k] d) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← liftGaussTriple_burauStep]
  obtain ⟨hsq, hnorm⟩ := gaussFTDMWeight_holomorphic_vs_hermitian_energy hodd r r0
  refine ⟨?_, ?_, ?_⟩
  · rw [hiter 4, chi4BurauParam_iter_four_eq_id hodd d]
  · rw [← map_pow, hsq]
    change ((chi4Int (p : ℤ) * (orthCombWeightInt p r r0) ^ 2 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ) = _
    push_cast; ring
  · have hns : ∀ z : GaussInt, Complex.normSq (gaussIntToComplex z) = (gaussNormSq z : ℝ) := fun z => by
      change Complex.normSq ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = ((z.re * z.re + z.im * z.im : ℤ) : ℝ)
      rw [Complex.normSq_apply]
      simp
    rw [hns, hnorm]; push_cast; rfl

-- ============================================================================
-- SECTION 4: BRANCH-FREE TRUNCATED HYPERBOLIC KERNEL REMAINDER BRIDGE (`#122`)
-- ============================================================================

/-- Truncated polynomial part `∑_{k=0}^K A_neg^k u^{2k} / (2k)!` of `cosh(z u)` in `A_neg = z^2`. -/
noncomputable def absorberCoshPolyTrunc (K : ℕ) (A_neg u : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (K + 1), A_neg ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)

/-- Exact tail remainder `R_K(A_neg, u) = ∑'_{k ≥ 0} A_neg^{k + K + 1} u^{2(k + K + 1)} / (2(k + K + 1))!`. -/
noncomputable def absorberCoshRemainder (K : ℕ) (A_neg u : ℂ) : ℂ :=
  ∑' k : ℕ,
    A_neg ^ (k + (K + 1)) * u ^ (2 * (k + (K + 1))) /
      ((Nat.factorial (2 * (k + (K + 1))) : ℕ) : ℂ)

/-- **Exact Branch-Free Hyperbolic Kernel Decomposition Welded to `#122`:**
    For every `z, u : ℂ` and truncation order `K : ℕ`, with `A_neg = z^2`:
    `cosh(z * u) = absorberCoshKernel (1/4 - A_neg) u = absorberCoshPolyTrunc K A_neg u + absorberCoshRemainder K A_neg u`. -/
theorem cosh_eq_absorberCoshPolyTrunc_add_remainder (K : ℕ) (z u : ℂ) :
    let A_neg := z ^ 2
    Complex.cosh (z * u) =
      ComplexBridge.ClockToThetaMellinAbsorber.absorberCoshKernel ((1 / 4 : ℂ) - A_neg) u ∧
    ComplexBridge.ClockToThetaMellinAbsorber.absorberCoshKernel ((1 / 4 : ℂ) - A_neg) u =
      absorberCoshPolyTrunc K A_neg u + absorberCoshRemainder K A_neg u := by
  dsimp only
  have h122 : ComplexBridge.ClockToThetaMellinAbsorber.absorberCoshKernel ((1 / 4 : ℂ) - z ^ 2) u =
      Complex.cosh (z * u) := absorberCoshKernel_eq_cosh z u
  refine ⟨h122.symm, ?_⟩
  unfold ComplexBridge.ClockToThetaMellinAbsorber.absorberCoshKernel absorberCoshPolyTrunc absorberCoshRemainder
  have hterm : ∀ k : ℕ,
      ((1 / 4 : ℂ) - ((1 / 4 : ℂ) - z ^ 2)) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ) =
        (z ^ 2) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ) := fun k => by
    rw [show (1 / 4 : ℂ) - ((1 / 4 : ℂ) - z ^ 2) = z ^ 2 by ring]
  simp_rw [hterm]
  have hsumm : Summable (fun k : ℕ =>
      (z ^ 2) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ)) := by
    have hpow : ∀ k : ℕ, (z ^ 2) ^ k * u ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ) =
        (z * u) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℂ) := fun k => by
      rw [mul_pow, ← pow_mul]
    simp_rw [hpow]
    exact (Complex.hasSum_cosh (z * u)).summable
  exact (hsumm.sum_add_tsum_nat_add (K + 1)).symm

end

#print axioms fourTier_spectral_bridge_to_122
#print axioms spectralAbsorber_real_nonpos_iff_criticalLine
#print axioms ofm_positional_reflection_split
#print axioms finite_clock_to_theta_derivative_and_reinforcement
#print axioms liftGaussTriple_burauStep
#print axioms gaussIntToComplex_burau_and_ftdm_transport
#print axioms cosh_eq_absorberCoshPolyTrunc_add_remainder

end ExactFlickerTheorem.RiemannHypothesis.Research.SignedClockToThetaAbsorberBridge
