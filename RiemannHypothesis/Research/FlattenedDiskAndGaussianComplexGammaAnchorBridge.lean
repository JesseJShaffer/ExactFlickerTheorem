module

public import Topologies.ComplexExtensionTopology
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
public import RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge
public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge

@[expose] public section

open Complex MeasureTheory Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine

/-!
# Flattened Disk Geometry (`#085`) & Branch-Cut-Free 2D Gaussian `Θ_{ℤ[i]}` Complex Gamma Anchor

1. **Flattened Disk Geometry (`#085`, `CGA-GUARD-C2`, `zEFT5Marker` → `#148` `V4-G01`, Catalan `s = 2`):**
   Proves that nested `#085` `k ≥ 2` root circles lie strictly outside `|u(s)| < 1`, repairs them
   via `dilatedKRootDiskU k s := mobiusUnitDiskU (k * s)` (`normSq (u_k s) = 1`), connects
   `zEFT5Marker (I, 1, -I, 1, -1)` to `evalFullGaussRSC` & `#148` `quarter_turn_euler_factor_identity`,
   and proves the Catalan / `s = 2` Gaussian zeta link (`ζ(2) * L(χ₋₄, 2) = (π² / 6) * L(χ₋₄, 2)`).
2. **Branch-Cut-Free 2D Gaussian `Θ_{ℤ[i]}(A) = (jacobiTheta (I * A))^2` Anchor (`0 < A.re`):**
   Proves `gaussLatticeTheta (1 / A) = A * gaussLatticeTheta A` (zero square-root branch cuts),
   instantiates `lambdaZiComplexAnchor` and `xiZiComplexAnchor` via `WeightOneComplexGammaAnchorEngine`,
   and proves `(s, A) ↔ (1 - s, 1 / A)` duality, `∂_A ≡ 0`, and entirety in `s`.
-/

-- ============================================================================
-- SECTION 1: FLATTENED DISK (`CGA-GUARD-C2`), `zEFT5Marker` & CATALAN LINK
-- ============================================================================

/-- Rescaled `k`-root disk coordinate `u_k(s) = mobiusUnitDiskU (k * s)`. -/
noncomputable def dilatedKRootDiskU (k : ℕ) (s : ℂ) : ℂ :=
  mobiusUnitDiskU ((k : ℂ) * s)

theorem dilatedKRootDiskU_eq_neg_kRoot_shift {k : ℕ} (hk : 1 ≤ k) {s : ℂ} (hs : s ≠ 0) :
    dilatedKRootDiskU k s = -(mobiusUnitInversion s - ((k : ℂ) - 1)) / (k : ℂ) := by
  have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  unfold dilatedKRootDiskU mobiusUnitDiskU mobiusUnitInversion
  field_simp [hkc, hs]; ring

/-- **`CGA-GUARD-C2` (`#085` `k ≥ 2` Circle Placement):** every `k ≥ 2` critical strip line
    `Re(s) = 1 / (2 k)` lies strictly outside `|u(s)| < 1`, while `|u_k(s)| = 1` on `dilatedKRootDiskU`. -/
theorem kRootCircle_outside_unrescaled_unitDisk {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs : s ≠ 0) (hre : s.re = 1 / (2 * (k : ℝ))) :
    1 < Complex.normSq (mobiusUnitDiskU s) ∧
    Complex.normSq (dilatedKRootDiskU k s) = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hk)
  have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have hns_u : Complex.normSq (mobiusUnitDiskU s) =
      1 + (1 - 2 * s.re) / Complex.normSq s := by
    have heq := mobiusUnitInversion_kRoot_normSq_sub 1 hs
    simp only [Complex.ofReal_one, sub_self, sub_zero, one_pow, mul_one] at heq
    have hu : Complex.normSq (mobiusUnitDiskU s) = Complex.normSq (mobiusUnitInversion s) := by
      rw [(mobiusUnitDiskU_neg_and_absorber_eq (s := s) (u := 0)).1 hs, Complex.normSq_neg]
    linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsre_lt : 2 * s.re < 1 := by
    rw [hre]
    have h2 : 2 * (1 / (2 * (k : ℝ))) = 1 / (k : ℝ) := by field_simp [hk_pos.ne']
    rw [h2, div_lt_one hk_pos]; linarith
  have hpos_def : 0 < (1 - 2 * s.re) / Complex.normSq s := div_pos (by linarith) hns_pos
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  have hks_ne : (k : ℂ) * s ≠ 0 := mul_ne_zero hkc hs
  have hks_re : ((k : ℂ) * s).re = 1 / 2 := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hre]; field_simp [hk_pos.ne']
  have hcrit := (mobiusUnitInversion_criticalLine_iff_unitCircle hks_ne).2.2.1.mpr hks_re
  exact ⟨by linarith, hcrit⟩

/-- **Quarter-Turn `zEFT5Marker` Specialization (`(i, 1, -i, 1, -1)` ↔ `FullGaussRSC` & `#148` `V4-G01`):** -/
theorem zEFT5Marker_quarterTurn_euler
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (W : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∀ n : ℕ, 1 ≤ n →
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment Complex.I 1 (-Complex.I) 1 (-1))
        (wavesetFlicker5MarkerPoly 1 n 0) * (n : ℂ) =
      gaussIntToComplex (evalFullGaussRSC (mkCanonicalFullGaussRSC n))) ∧
    zEFT5Marker χ W s Complex.I 1 (-Complex.I) 1 (-1) =
      (∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n W then
        Complex.I ^ bigOmega5UP n * χ (n : ZMod N) * ((n : ℂ) ^ (-s)) else 0) ∧
    (∀ p : ℕ, Nat.Prime p →
      let zp := χ (p : ZMod N) * ((p : ℂ) ^ (-s))
      ‖zp‖ < 1 ∧ 1 / (1 - Complex.I * zp) = (1 + Complex.I * zp) / (1 + zp * zp)) := by
  have heval_tri : ∀ n : ℕ,
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fiveMarkerAssignment Complex.I 1 (-Complex.I) 1 (-1))
        (wavesetFlicker5MarkerPoly 1 n 0) =
      gaussIntToComplex (triadicIndexedRotor (indexedRSC5Of n).k (indexedRSC5Of n).B (indexedRSC5Of n).ell) := by
    intro n
    simp only [wavesetFlicker5MarkerPoly, one_mul, add_zero, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, fiveMarkerAssignment, one_pow, mul_one]
    unfold triadicIndexedRotor
    have hi : gaussIntToComplex gaussI = Complex.I := by simp [gaussIntToComplex, gaussI]
    have hneg1 : gaussIntToComplex (-1 : GaussInt) = -1 := (map_neg _ 1).trans (by rw [map_one])
    have hnegI : gaussIntToComplex (-gaussI) = -Complex.I := by rw [map_neg, hi]
    simp only [map_mul, map_pow, hi, hneg1, hnegI]; ring
  refine ⟨fun n hn => ?_, ?_, fun p hp => ?_⟩
  · have hcan := (evalFullGaussRSC_mkCanonical hn).1
    have hmul : gaussIntToComplex (triadicIndexedRotor (indexedRSC5Of n).k (indexedRSC5Of n).B
        (indexedRSC5Of n).ell * ⟨(n : ℤ), 0⟩) =
        gaussIntToComplex (triadicIndexedRotor (indexedRSC5Of n).k (indexedRSC5Of n).B
          (indexedRSC5Of n).ell) * (n : ℂ) := by
      rw [map_mul]; congr 1; simp [gaussIntToComplex]
    rw [heval_tri n, ← hmul, ← hcan]
  · unfold zEFT5Marker
    refine tsum_congr fun n => ?_
    split_ifs with h1W
    · rw [heval_tri n, ← omegaQuarterTurnRotor_eq_triadicIndexedRotor h1W.1,
        (gaussIntToComplex_omegaQuarterTurnRotor (bigOmega5UP n)).1]
    · rfl
  · dsimp only
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    have hp_lt : (p : ℝ) ^ (-s.re) < 1 := by
      rw [Real.rpow_neg hp_pos.le, inv_lt_one₀ (Real.rpow_pos_of_pos hp_pos _)]
      exact Real.one_lt_rpow hp1 (by linarith)
    have hzp_lt : ‖χ (p : ZMod N) * ((p : ℂ) ^ (-s))‖ < 1 := by
      rw [norm_mul, hnorm_p]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _)
        (DirichletCharacter.norm_le_one χ _)).trans_lt hp_lt
    exact ⟨hzp_lt, (quarter_turn_euler_factor_identity _ hzp_lt).2.2⟩

/-- **Catalan / Gaussian Squarefree Density Link (`s = 2`):** connects `LSeries 1 * LSeries char4C`
    to `ζ(s) * L(s, χ₋₄)` (`Re(s) > 1`) and exact `ζ(2) = π² / 6`. -/
theorem gaussian_squarefree_catalan_link {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun _ => (1 : ℂ)) s * LSeries (fun n => char4C (n : ZMod 4)) s =
      riemannZeta s * DirichletCharacter.LFunction char4C s ∧
    riemannZeta 2 * DirichletCharacter.LFunction char4C 2 =
      (((Real.pi : ℂ) ^ 2 / 6)) * DirichletCharacter.LFunction char4C 2 := by
  refine ⟨?_, ?_⟩
  · have h1 : LSeries (fun _ => (1 : ℂ)) s = riemannZeta s := LSeries_one_eq_riemannZeta hs
    have h4 : LSeries (fun n => char4C (n : ZMod 4)) s = DirichletCharacter.LFunction char4C s :=
      (DirichletCharacter.LFunction_eq_LSeries char4C hs).symm
    rw [h1, h4]
  · rw [riemannZeta_two]

-- ============================================================================
-- SECTION 2: BRANCH-CUT-FREE 2D GAUSSIAN `Θ_{ℤ[i]}(A) = (jacobiTheta (I * A))^2` ANCHOR
-- ============================================================================

/-- Branch-cut-free 2D Gaussian theta kernel `Θ_{ℤ[i]}(A) = (jacobiTheta (I * A))^2` (`0 < A.re`). -/
noncomputable def gaussLatticeTheta (A : ℂ) : ℂ :=
  (jacobiTheta (Complex.I * A)) ^ 2

/-- Normalized 2D Gaussian wave `W_4(A) = (Θ_{ℤ[i]}(A) - 1) / 4`. -/
noncomputable def gaussWaveW (A : ℂ) : ℂ :=
  (gaussLatticeTheta A - 1) / 4

/-- Un-multiplied 2D Gaussian complex Gamma anchor `Λ_{ℚ(i)}(s; A)` (`CGA-GUARD-A3`). -/
noncomputable def lambdaZiComplexAnchor (s A : ℂ) : ℂ :=
  weightOneLambdaAnchor gaussWaveW (1 / 4 : ℂ) s A

/-- Entire `s(s - 1)`-cleared 2D Gaussian complex Gamma anchor `Ξ_{ℚ(i)}(s; A)` (`CGA-GUARD-A3`). -/
noncomputable def xiZiComplexAnchor (s A : ℂ) : ℂ :=
  weightOneXiAnchor gaussWaveW (1 / 4 : ℂ) s A

/-- **Branch-Cut-Free Weight-1 Modular Involution (`Θ_{ℤ[i]}(1 / A) = A * Θ_{ℤ[i]}(A)`):**
    squares `jacobiTheta_S_smul`, eliminating any fractional square-root branch cut (`0 < A.re`). -/
theorem gaussLatticeTheta_modular_involution {A : ℂ} (hA : 0 < A.re) :
    gaussLatticeTheta (1 / A) = A * gaussLatticeTheta A := by
  have him : 0 < (Complex.I * A).im := by simp [hA]
  let τ : UpperHalfPlane := ⟨Complex.I * A, him⟩
  have hS := jacobiTheta_S_smul τ
  have hS_arg : (↑(ModularGroup.S • τ) : ℂ) = Complex.I * (1 / A) := by
    rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
    have hAne : A ≠ 0 := rightHalfPlane_ne_zero hA
    have hτ : (τ : ℂ) = Complex.I * A := rfl
    rw [hτ]; field_simp [hAne, Complex.I_ne_zero]; rw [Complex.I_sq]
  have hfac : (-Complex.I * (τ : ℂ)) = A := by
    change -Complex.I * (Complex.I * A) = A
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hsq : (A ^ (1 / 2 : ℂ)) ^ 2 = A := by
    rw [sq, ← Complex.cpow_add _ _ (rightHalfPlane_ne_zero hA)]; norm_num
  unfold gaussLatticeTheta
  rw [← hS_arg, hS, hfac, mul_pow, hsq]

theorem gaussWaveW_involution {t : ℝ} (ht : 0 < t) :
    gaussWaveW (1 / (t : ℂ)) = (t : ℂ) * gaussWaveW (t : ℂ) + (1 / 4 : ℂ) * ((t : ℂ) - 1) := by
  unfold gaussWaveW
  rw [gaussLatticeTheta_modular_involution (by simp [ht])]
  ring

private noncomputable def gaussThetaHalfSeries (A : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)

private noncomputable def gaussThetaHalfSeriesDeriv (A : ℂ) : ℂ :=
  ∑' n : ℕ, -((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
    Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)

private lemma gaussWaveW_hol_and_decay :
    ∃ W' : ℂ → ℂ,
      (∀ A : ℂ, 0 < A.re → HasDerivAt gaussWaveW (W' A) A) ∧
      (∀ δ : ℝ, 0 < δ → ∃ M α : ℝ, 0 ≤ M ∧ 0 < α ∧
        ∀ A : ℂ, δ ≤ A.re → ‖gaussWaveW A‖ ≤ M * Real.exp (-α * A.re) ∧
          ‖W' A‖ ≤ M * Real.exp (-α * A.re)) := by
  let W' : ℂ → ℂ := fun A => (1 + 2 * gaussThetaHalfSeries A) * gaussThetaHalfSeriesDeriv A
  have hS_eq : ∀ {A : ℂ} (hA : 0 < A.re),
      jacobiTheta (Complex.I * A) = 1 + 2 * gaussThetaHalfSeries A := fun {A} hA => by
    rw [jacobiTheta_eq_tsum_nat (by simp [hA])]
    unfold gaussThetaHalfSeries
    congr 1; congr 1
    refine tsum_congr fun n => congrArg Complex.exp ?_
    push_cast
    linear_combination ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * A) * Complex.I_sq
  have hW_eq : ∀ {A : ℂ} (hA : 0 < A.re),
      gaussWaveW A = gaussThetaHalfSeries A + (gaussThetaHalfSeries A) ^ 2 := fun hA => by
    unfold gaussWaveW gaussLatticeTheta; rw [hS_eq hA]; ring
  have hterm_norm : ∀ (n : ℕ) {A : ℂ}, 0 < A.re →
      ‖Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ =
        Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re)) := fun n A _ => by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]; ring_nf
  have hexp_split : ∀ (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {A : ℂ} (hA : δ ≤ A.re),
      Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re)) ≤
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))) := fun n δ hδ A hA => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hA0 : 0 ≤ A.re := le_trans hδ.le hA
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hm1_sq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hm2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1 : (Real.pi / 2) * A.re ≤ (Real.pi / 2) * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re := by
      have htmp := mul_le_mul_of_nonneg_right hm1_sq hA0
      rw [one_mul] at htmp
      calc (Real.pi / 2) * A.re ≤ (Real.pi / 2) * (((n + 1 : ℕ) : ℝ) ^ 2 * A.re) :=
            mul_le_mul_of_nonneg_left htmp (by positivity)
        _ = _ := by ring
    have h2 : (Real.pi / 2) * δ * ((n + 1 : ℕ) : ℝ) ≤ (Real.pi / 2) * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re := by
      have htmp := mul_le_mul hA hm2 (by positivity) hA0
      calc (Real.pi / 2) * δ * ((n + 1 : ℕ) : ℝ) = (Real.pi / 2) * (δ * ((n + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (Real.pi / 2) * (A.re * ((n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left htmp (by positivity)
        _ = _ := by ring
    linarith
  have hdecay_aux : ∀ (d : ℕ) {r : ℝ} (hr : 0 < r),
      Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))) := by
    intro d r hr
    have hs := summable_nat_pow_exp_neg_lin_engine d (z₀ := Real.pi / 2 * r) (by positivity)
    exact (hs.comp_injective Nat.succ_injective).congr fun n => by
      dsimp only [Function.comp_def]; rw [Nat.succ_eq_add_one]; ring_nf
  have hS_norm : ∀ {δ : ℝ} (hδ : 0 < δ) {A : ℂ} (hA : δ ≤ A.re),
      ‖gaussThetaHalfSeries A‖ ≤ (∑' n : ℕ, Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) *
        Real.exp (-(Real.pi / 2) * A.re) := by
    intro δ hδ A hA
    have hA_pos : 0 < A.re := lt_of_lt_of_le hδ hA
    have hmaj : Summable (fun n : ℕ =>
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) :=
      ((hdecay_aux 0 hδ).mul_left (Real.exp (-(Real.pi / 2) * A.re))).congr fun n => by
        simp [pow_zero, one_mul]
    have hle : ∀ n : ℕ, ‖Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ ≤
        Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))) := fun n => by
      rw [hterm_norm n hA_pos]; exact hexp_split n hδ hA
    have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans_eq ?_)
    rw [tsum_mul_left, mul_comm]
  have hS'_norm : ∀ {δ : ℝ} (hδ : 0 < δ) {A : ℂ} (hA : δ ≤ A.re),
      ‖gaussThetaHalfSeriesDeriv A‖ ≤
        (Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) *
          Real.exp (-(Real.pi / 2) * A.re) := by
    intro δ hδ A hA
    have hA_pos : 0 < A.re := lt_of_lt_of_le hδ hA
    have hmaj : Summable (fun n : ℕ => (Real.pi * Real.exp (-(Real.pi / 2) * A.re)) *
        (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ))))) :=
      (hdecay_aux 2 hδ).mul_left _
    have hle : ∀ n : ℕ, ‖-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A)‖ ≤
        (Real.pi * Real.exp (-(Real.pi / 2) * A.re)) *
          (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) := fun n => by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        hterm_norm n hA_pos]
      calc Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re))
          ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 *
              (Real.exp (-(Real.pi / 2) * A.re) * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hexp_split n hδ hA) (by positivity)
        _ = _ := by ring
    have hsm := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    refine (norm_tsum_le_tsum_norm hsm).trans ((Summable.tsum_le_tsum hle hsm hmaj).trans_eq ?_)
    rw [tsum_mul_left]; ring
  have hhol : ∀ A₀ : ℂ, 0 < A₀.re → HasDerivAt gaussWaveW (W' A₀) A₀ := fun A₀ hA₀ => by
    set r : ℝ := A₀.re / 2
    have hr : 0 < r := half_pos hA₀
    have hball_re : ∀ A ∈ Metric.ball A₀ r, r ≤ A.re := fun A hA => by
      have hd := abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm (A - A₀))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hA))
      rw [Complex.sub_re] at hd; dsimp only [r] at hd ⊢; linarith
    let u : ℕ → ℝ := fun n => Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))
    have hu : Summable u := (hdecay_aux 2 hr).mul_left Real.pi |>.congr fun n => by dsimp only [u]; ring
    have hmaj0 : Summable (fun n : ℕ =>
        Real.exp (-(Real.pi / 2) * A₀.re) * Real.exp (-(Real.pi / 2 * A₀.re * ((n + 1 : ℕ) : ℝ)))) :=
      ((hdecay_aux 0 hA₀).mul_left (Real.exp (-(Real.pi / 2) * A₀.re))).congr fun n => by
        simp [pow_zero, one_mul]
    have hS0 : Summable (fun n : ℕ => Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A₀)) :=
      Summable.of_norm_bounded hmaj0 fun n => by
        rw [hterm_norm n hA₀]; exact hexp_split n hA₀ le_rfl
    have hd_S : HasDerivAt gaussThetaHalfSeries (gaussThetaHalfSeriesDeriv A₀) A₀ := by
      refine hasDerivAt_tsum_of_isPreconnected
        (g := fun n A => Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A))
        (g' := fun n A => -((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * A))
        hu Metric.isOpen_ball (convex_ball A₀ r).isPreconnected
        (fun n A _ => ?_) (fun n A hA => ?_)
        (Metric.mem_ball_self hr) hS0 (Metric.mem_ball_self hr)
      · exact (((hasDerivAt_id' A).const_mul
            (-((Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ))).cexp).congr_deriv (by simp [mul_comm])
      · have hA_le := hball_re A hA
        have hA_pos : 0 < A.re := lt_of_lt_of_le hr hA_le
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          hterm_norm n hA_pos]
        have hle := hexp_split n hr hA_le
        have he1 : Real.exp (-(Real.pi / 2) * A.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
        calc Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * A.re))
            ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (1 * Real.exp (-(Real.pi / 2 * r * ((n + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le)) (by positivity)
          _ = u n := by dsimp only [u]; ring
    have hd_sum : HasDerivAt (fun z => gaussThetaHalfSeries z + (gaussThetaHalfSeries z) ^ 2) (W' A₀) A₀ :=
      (hd_S.add (hd_S.pow 2)).congr_deriv (by dsimp only [W']; ring)
    exact hd_sum.congr_of_eventuallyEq ((isOpen_re_pos.eventually_mem hA₀).mono fun z hz => hW_eq hz)
  refine ⟨W', hhol, fun δ hδ => ?_⟩
  set C₀ : ℝ := ∑' n : ℕ, Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))
  set C₂ : ℝ := Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(Real.pi / 2 * δ * ((n + 1 : ℕ) : ℝ)))
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hC₂ : 0 ≤ C₂ := mul_nonneg Real.pi_pos.le (tsum_nonneg fun _ => by positivity)
  refine ⟨max (C₀ * (1 + C₀)) ((1 + 2 * C₀) * C₂), Real.pi / 2, by positivity, by positivity, fun A hA => ?_⟩
  have hA_pos : 0 < A.re := lt_of_lt_of_le hδ hA
  have hS_bd := hS_norm hδ hA
  have hS'_bd := hS'_norm hδ hA
  have he_le1 : Real.exp (-(Real.pi / 2) * A.re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hS_C0 : ‖gaussThetaHalfSeries A‖ ≤ C₀ := hS_bd.trans (mul_le_of_le_one_right hC₀ he_le1)
  refine ⟨?_, ?_⟩
  · rw [hW_eq hA_pos, show gaussThetaHalfSeries A + (gaussThetaHalfSeries A) ^ 2 =
        gaussThetaHalfSeries A * (1 + gaussThetaHalfSeries A) by ring, norm_mul]
    have h1S : ‖1 + gaussThetaHalfSeries A‖ ≤ 1 + C₀ := (norm_add_le 1 _).trans (by rw [norm_one]; linarith)
    calc ‖gaussThetaHalfSeries A‖ * ‖1 + gaussThetaHalfSeries A‖
        ≤ (C₀ * Real.exp (-(Real.pi / 2) * A.re)) * (1 + C₀) :=
          mul_le_mul hS_bd h1S (norm_nonneg _) (by positivity)
      _ ≤ max (C₀ * (1 + C₀)) ((1 + 2 * C₀) * C₂) * Real.exp (-(Real.pi / 2) * A.re) := by
          rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · dsimp only [W']; rw [norm_mul]
    have h12S : ‖1 + 2 * gaussThetaHalfSeries A‖ ≤ 1 + 2 * C₀ := by
      calc ‖1 + 2 * gaussThetaHalfSeries A‖ ≤ ‖(1 : ℂ)‖ + ‖2 * gaussThetaHalfSeries A‖ := norm_add_le _ _
        _ = 1 + 2 * ‖gaussThetaHalfSeries A‖ := by rw [norm_one, norm_mul, Complex.norm_two]
        _ ≤ 1 + 2 * C₀ := by linarith
    calc ‖1 + 2 * gaussThetaHalfSeries A‖ * ‖gaussThetaHalfSeriesDeriv A‖
        ≤ (1 + 2 * C₀) * (C₂ * Real.exp (-(Real.pi / 2) * A.re)) :=
          mul_le_mul h12S hS'_bd (norm_nonneg _) (by positivity)
      _ ≤ max (C₀ * (1 + C₀)) ((1 + 2 * C₀) * C₂) * Real.exp (-(Real.pi / 2) * A.re) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **2D Gaussian Complex Gamma Anchor Theorem (`Θ_{ℤ[i]}(A) = θ(A)²`, `0 < A.re`):**
    Proves `(s, A) ↔ (1 - s, 1/A)` duality, global anchor invariance (`Ξ_{ℚ(i)}(s; A) = Ξ_{ℚ(i)}(s; 1)`),
    `∂_A ≡ 0`, and entirety in `s`. -/
theorem xiZiComplexAnchor_duality_invariance_and_deriv_zero :
    (∀ s A : ℂ, 0 < A.re → xiZiComplexAnchor (1 - s) (1 / A) = xiZiComplexAnchor s A) ∧
    (∀ s A : ℂ, 0 < A.re → xiZiComplexAnchor s A = xiZiComplexAnchor s 1) ∧
    (∀ s A : ℂ, 0 < A.re → HasDerivAt (fun A' => xiZiComplexAnchor s A') 0 A) ∧
    (∀ s A : ℂ, s ≠ 0 → s ≠ 1 → 0 < A.re →
      lambdaZiComplexAnchor (1 - s) (1 / A) = lambdaZiComplexAnchor s A ∧
      lambdaZiComplexAnchor s A = lambdaZiComplexAnchor s 1 ∧
      HasDerivAt (fun A' => lambdaZiComplexAnchor s A') 0 A) ∧
    Differentiable ℂ (fun s : ℂ => xiZiComplexAnchor s 1) := by
  obtain ⟨W', hhol, hdec⟩ := gaussWaveW_hol_and_decay
  have hcore := weightOneXiAnchor_invariance_and_deriv_zero gaussWaveW W' (1 / 4 : ℂ)
    hhol hdec (fun _ ht => gaussWaveW_involution ht)
  refine ⟨fun s A hA => weightOneXiAnchor_duality _ _ s hA, hcore.2.1, hcore.2.2.1,
    fun s A hs0 hs1 hA => ⟨weightOneLambdaAnchor_duality _ _ s hA, hcore.2.2.2.1 s A hs0 hs1 hA⟩,
    hcore.2.2.2.2⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
