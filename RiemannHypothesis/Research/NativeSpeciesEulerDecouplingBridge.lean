module

public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.EulerProduct.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.NativeSpeciesEulerDecouplingBridge

@[expose] public section

open Complex Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone

/-!
# Native Species Euler-Product & Channel-Decoupling Bridge (`GRH39`)

Clean-room Stage 10 bridge (`0` imports of `ES_Zeros`, `FiberSpace`, or `FiveUP`) connecting Mathlib's
Euler products for `riemannZeta` and `DirichletCharacter.LFunction` (`1 < s.re`) to `#027`'s
14-species channel decoupling and `#120`'s `globalOddSquareBackbone`.

**Honest Scope Note:** Absolute convergence of the Euler products in `nativeDirichlet_hasEulerProduct`
and `nativeSpecies_discharge_120_on_halfPlane_gt_one` holds strictly on the right half-plane `1 < s.re`.
Inside the critical strip `1 / 2 < s.re ≤ 1`, `#120`'s `globalOddSquareBackbone s ≠ 0` still holds
unconditionally for `s ≠ 1 / 2`, while the quotient factorization `L(s, χ) = H_factor * globalOddSquareBackbone s`
crosses `s.re = 1` via meromorphic/analytic continuation rather than absolute Euler product convergence.
-/

private lemma prime_cpow_neg_sq_eq (p : Nat.Primes) (s : ℂ) :
    ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [sq, ← Complex.cpow_add _ _ hp0]
  congr 1
  ring

private lemma prime_norm_cpow_neg_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hgt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by linarith)

/-- **Theorem 1 (`GRH39.1`): Mathlib Euler Products for `DirichletCharacter.LFunction` & `riemannZeta` on `1 < s.re`:** -/
theorem nativeDirichlet_hasEulerProduct {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
      (DirichletCharacter.LFunction χ s) ∧
    (∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹) = DirichletCharacter.LFunction χ s ∧
    HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) ∧
    (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹) = riemannZeta s := by
  refine ⟨?_, ?_, riemannZeta_eulerProduct_hasProd hs, riemannZeta_eulerProduct_tprod hs⟩
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  · rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_tprod χ hs

/-- **Theorem 2 (`GRH39.2`): Masked-Phase 14-Species & Primewise Square-Backbone Decoupling:** -/
theorem maskedPhaseTotalSeries_decouples (S : Finset ℕ) (phase : ℕ → ℂ) {s : ℂ}
    (hS : ∀ p ∈ S, Nat.Prime p) (h_unit : ∀ p : ℕ, ‖phase p‖ ≤ 1) (hs : 0 < s.re) :
    (complexLocalSpeciesBundle S phase s).H_PQC =
      (complexLocalSpeciesBundle S phase s).H_P * (complexLocalSpeciesBundle S phase s).H_Q ∧
    (∀ p : Nat.Primes,
      (1 - phase p * (p : ℂ) ^ (-s))⁻¹ =
        (1 + phase p * (p : ℂ) ^ (-s)) * (1 - (phase p * (p : ℂ) ^ (-s)) ^ 2)⁻¹) ∧
    (∀ p : Nat.Primes, phase p ^ 2 = 1 →
      (1 - phase p * (p : ℂ) ^ (-s))⁻¹ =
        (1 + phase p * (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) := by
  refine ⟨complexLocalSpeciesBundle_decouples_HP_HQ S phase hS (fun p _ => h_unit p) hs,
    fun p => ?_, fun p hp2 => ?_⟩
  · have hw_lt : ‖phase p * (p : ℂ) ^ (-s)‖ < 1 := by
      calc ‖phase p * (p : ℂ) ^ (-s)‖ = ‖phase p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right (h_unit p) (norm_nonneg _)
        _ < 1 := by simpa only [one_mul] using prime_norm_cpow_neg_lt_one p hs
    have hw2_lt : ‖(phase p * (p : ℂ) ^ (-s)) ^ 2‖ < 1 := by
      rw [norm_pow]; nlinarith [norm_nonneg (phase p * (p : ℂ) ^ (-s))]
    have hden : 1 - (phase p * (p : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
      intro h; have h1 := (sub_eq_zero.mp h).symm; rw [h1, norm_one] at hw2_lt; exact lt_irrefl 1 hw2_lt
    have hprod : (1 - phase p * (p : ℂ) ^ (-s)) * (1 + phase p * (p : ℂ) ^ (-s)) =
        1 - (phase p * (p : ℂ) ^ (-s)) ^ 2 := by ring
    have h1p : 1 + phase p * (p : ℂ) ^ (-s) ≠ 0 := fun h => by
      rw [h, mul_zero] at hprod; exact hden hprod.symm
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← hprod, mul_comm (1 - _), inv_mul_cancel_left₀ h1p]
  · have hz2_lt : ‖(p : ℂ) ^ (-(2 * s))‖ < 1 := by
      rw [← prime_cpow_neg_sq_eq p s, norm_pow]
      have hz := prime_norm_cpow_neg_lt_one p hs
      nlinarith [norm_nonneg ((p : ℂ) ^ (-s))]
    have hden2 : 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0 := by
      intro h; have h1 := (sub_eq_zero.mp h).symm; rw [h1, norm_one] at hz2_lt; exact lt_irrefl 1 hz2_lt
    have hsq_eq : (phase p * (p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
      rw [mul_pow, hp2, one_mul, prime_cpow_neg_sq_eq p s]
    have hprod : (1 - phase p * (p : ℂ) ^ (-s)) * (1 + phase p * (p : ℂ) ^ (-s)) =
        1 - (p : ℂ) ^ (-(2 * s)) := by rw [← hsq_eq]; ring
    have h1p : 1 + phase p * (p : ℂ) ^ (-s) ≠ 0 := fun h => by
      rw [h, mul_zero] at hprod; exact hden2 hprod.symm
    rw [inv_eq_iff_eq_inv, mul_inv, inv_inv, ← hprod, mul_comm (1 - _), inv_mul_cancel_left₀ h1p]

/-- **Theorem 3 (`GRH39.3`): FTDM Families Recover `riemannZeta` & `globalOddSquareBackbone`:** -/
theorem ftdmFamilies_recover_zeta (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹) = riemannZeta s ∧
    ((1 - (2 : ℂ) ^ (-(2 * s))) * ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) =
      globalOddSquareBackbone s ∧
    (∀ p : Nat.Primes,
      (1 - (p : ℂ) ^ (-s))⁻¹ =
        (1 + (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) ∧
    finiteEulerChannel S (fun _ => 1) s =
      squarefreeSpine S (fun _ => 1) s * sharedSQABackbone S s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h2s : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hdec := (maskedPhaseTotalSeries_decouples S (fun _ => 1) hS (fun _ => by simp) hs0).2.2
  have hS1 : ∀ p ∈ S, Nat.Prime p ∧ ((1 : ℤ) = 1 ∨ (1 : ℤ) = -1) := fun p hp => ⟨hS p hp, Or.inl rfl⟩
  refine ⟨riemannZeta_eulerProduct_tprod hs, ?_, fun p => ?_,
    (dual_channel_sqa_factorization_and_backbone_nonzero S (fun _ => 1) hS1 hs0).1⟩
  · unfold globalOddSquareBackbone
    rw [riemannZeta_eulerProduct_tprod h2s]
  · simpa only [one_mul, one_pow] using hdec p (one_pow 2)

/-- **Theorem 4 (`GRH39.4`): Unconditional Discharge of `#120`'s `h_fac` on `1 < s.re`:**
    Supplies `L(s, χ) = H_factor * globalOddSquareBackbone s` from Mathlib Euler products on `1 < s.re`,
    then invokes `#120`'s `globalOddSquareBackbone_ne_zero_and_zero_isolation` directly.
    Extension into `1/2 < s.re ≤ 1` relies on analytic continuation of `L(s, χ) / globalOddSquareBackbone s`
    rather than absolute Euler product convergence. -/
theorem nativeSpecies_discharge_120_on_halfPlane_gt_one
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    let L_euler : ℂ := ∏' p : Nat.Primes, (1 - χ p * (p : ℂ) ^ (-s))⁻¹
    let B_euler : ℂ := (1 - (2 : ℂ) ^ (-(2 * s))) * ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹
    let H_factor : ℂ := L_euler / B_euler
    L_euler = DirichletCharacter.LFunction χ s ∧
    B_euler = globalOddSquareBackbone s ∧
    DirichletCharacter.LFunction χ s = H_factor * globalOddSquareBackbone s ∧
    globalOddSquareBackbone s ≠ 0 ∧
    (DirichletCharacter.LFunction χ s = 0 ↔ H_factor = 0) := by
  intro L_euler B_euler H_factor
  have hL_eq : L_euler = DirichletCharacter.LFunction χ s :=
    (nativeDirichlet_hasEulerProduct χ hs).2.1
  have hB_eq : B_euler = globalOddSquareBackbone s := by
    have h2s : 1 < (2 * s).re := by
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    dsimp only [B_euler]
    unfold globalOddSquareBackbone
    rw [riemannZeta_eulerProduct_tprod h2s]
  have hs_half : (1 / 2 : ℝ) ≤ s.re := by linarith
  have hs_ne : s ≠ (1 / 2 : ℂ) := fun h => by
    have hre := congrArg Complex.re h
    simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hre
    norm_num at hre
    linarith
  have hbb_ne0 : globalOddSquareBackbone s ≠ 0 :=
    (globalOddSquareBackbone_ne_zero_and_zero_isolation (L_val := 0) (H_factor := 0)
      hs_half hs_ne (by ring)).1
  have h_fac : DirichletCharacter.LFunction χ s = H_factor * globalOddSquareBackbone s := by
    dsimp only [H_factor]
    rw [hL_eq, hB_eq, div_mul_cancel₀ _ hbb_ne0]
  obtain ⟨hbb, hiff⟩ := globalOddSquareBackbone_ne_zero_and_zero_isolation hs_half hs_ne h_fac
  exact ⟨hL_eq, hB_eq, h_fac, hbb, hiff⟩

/-- **Theorem 5 (`v1.16.0` Cascade): Deterministic Generator `PseudoSpecies9` Backbone Discharge on `1 < Re(s)`:**
    Upgrades `nativeSpecies_discharge_120_on_halfPlane_gt_one` from an arbitrary `Finset ℕ` to
    `#158`'s deterministic `derivedGeneratorFinset cut` across all `9` `PseudoSpecies9` channels,
    proving convergence to `DirichletCharacter.LFunction χ s` and `riemannZeta s` modulo `#120`. -/
theorem deterministicPseudoSpecies9_discharge_120_on_halfPlane_gt_one
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) (B_max : ℕ) :
    (∀ cut : ℕ,
      let B := ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge.deterministicPseudoSpeciesBundle
        cut (fun p => χ (p : ℕ)) s B_max
      B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC +
        B.psPSQ + B.psPC + B.psSQC + B.psPSQC = B.totalEuler) ∧
    Filter.Tendsto
      (fun cut : ℕ =>
        (ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge.deterministicPseudoSpeciesBundle
          cut (fun p => χ (p : ℕ)) s B_max).totalEuler)
      Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) ∧
    Filter.Tendsto
      (fun cut : ℕ =>
        (ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge.deterministicPseudoSpeciesBundle
          cut (fun _ => 1) s B_max).totalEuler)
      Filter.atTop (nhds (riemannZeta s)) ∧
    globalOddSquareBackbone s ≠ 0 ∧
    (DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.LFunction χ s / globalOddSquareBackbone s = 0) := by
  have h := ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge.deterministicPseudoSpeciesBundle_nine_sum_and_euler_limit
    χ hs B_max
  exact ⟨fun cut => (h.1 cut).1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end


end ExactFlickerTheorem.RiemannHypothesis.Research.NativeSpeciesEulerDecouplingBridge
