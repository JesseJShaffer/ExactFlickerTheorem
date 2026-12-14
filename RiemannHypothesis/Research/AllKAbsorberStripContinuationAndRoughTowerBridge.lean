module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
public import LegendreClosure.KRootReciprocalTower
public import RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
public import RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.GeneralComplexCharAbsorber
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge

@[expose] public section

open Complex Filter
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega smallOmega mem_primeDivisorSupport_iff eDepthExec_spec)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
  (cbExp linExp sqExp sqInd sharedInd local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
  (PseudoSpecies9 pseudoSpeciesOf presenceCoarse9Of)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (nativePrimeAt nativePrimeAt_prime primorialAnchor)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (korialPrimeProdNat primorialProdNat primorialProdNat_eq_primorialAnchor_prod
   prime_mem_nativePrimeAt_range_or_ge korial_rough_smallOmega_le
   historySurplus_eq_zero_iff_no_alt_history)
open ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules (historySurplus)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitInversion mobiusUnitDiskU bangZeroCircleSwitch
   mobiusUnitInversion_kRoot_normSq_sub mobiusUnitInversion_criticalLine_iff_unitCircle
   bangZeroCircleSwitch_pven_owner_to_neg_cofactor)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (lighthouseCoprimeSlots liouvilleParityZ)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (completedXiAbsorber_eq_completedRiemannZeta)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (rawLighthouseWaveBlock signedLighthouseWaveBlock)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (RiemannHypothesisTarget GeneralizedRiemannHypothesisTarget
   dirichlet_LFunction_ne_zero_of_one_le_re)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (isKPowerFree kFreePart kRootPart allK_powerAbsorber_unique_factorization
   allK_powerAbsorber_euler_decoupling_on_re_gt_one)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
  (xiUnitDiskH xiUnitDiskH_origin_and_circle_ray riemannHypothesisTarget_iff_unitDisk_nonzero)
open ExactFlickerTheorem.RiemannHypothesis.Research.GeneralComplexCharAbsorber
  (generalCharAbsorber generalCharUnitDiskH generalCharAbsorber_eq_completedLFunction
   generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero)
open ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower
  (SingleKPowerShell zRoughSlice bandPrimeMultCount IsKLike peelCofactor peelPrime
   dualReciprocalList peelCofactor_step_exact dualReciprocal_prod_eq_pow
   post_kRoot_omega_lt singleKPowerShell_no_kth_powers
   singleKPowerShell_band_hit_cap_and_top_prime kRoot_peel_liouville_flip)

/-!
# Stage 10 All-`k` Absorber Strip Continuation & Rough `N^k` / `#126` Wave-Tail Collapse Bridge

Pure Stage 10 (`RiemannHypothesis/Research/`, zero forbidden tokens, `< 900` lines):
1. **All-`k` Absorber Strip Continuation (`k ≥ 2`):**
   Lifts `allK_powerAbsorber_euler_decoupling_on_re_gt_one` across `1 / k ≤ Re(s)` (`s ≠ 1 / k`)
   via `kFreeZetaContinuation` and `kFreeLFunctionContinuation`, proving holomorphic continuation,
   nonzero denominators `ζ(ks) ≠ 0` & `L(ks, χ^k) ≠ 0`, exact zero isolation, logarithmic-derivative
   decoupling, and `RH` / `GRH` equivalences;
2. **Rough `N^k` Cutoff & `#126` `KRootReciprocalTower` Stage 10 Bridge:**
   Bridges rough `N^k` multiplicity ceilings (`x < (z + 1)^k → Ω(x) < k` & `v_p(x) < k`), `#155`
   primorial `K`-orial contributor bounds, and `#126`'s `SingleKPowerShell` + iterated LPF peel tower
   directly onto `#121` primorial Wave-Tail blocks and `#085` factor-pair circle switching.
-/

-- ============================================================================
-- SECTION 1: ALL-`k` ABSORBER STRIP CONTINUATION & ZERO ISOLATION (`k ≥ 2`)
-- ============================================================================

/-- Meromorphic continuation ratio `ζ(s) / ζ(k s)` for the `k`-free core channel. -/
noncomputable def kFreeZetaContinuation (k : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s / riemannZeta ((k : ℂ) * s)

/-- Meromorphic continuation ratio `L(s, χ) / L(k s, χ^k)` for the `k`-free Dirichlet channel. -/
noncomputable def kFreeLFunctionContinuation {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ s / DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s)

private theorem one_div_natCast_re (k : ℕ) :
    (1 / (k : ℂ)).re = 1 / (k : ℝ) := by
  rw [one_div, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast, one_div]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp [hkR]

private theorem mul_re_ge_one_and_ne_one {k : ℕ} (hk : 2 ≤ k) {s : ℂ}
    (hs_re : (1 / (k : ℝ)) ≤ s.re) (hs_ne : s ≠ 1 / (k : ℂ)) :
    (1 : ℝ) ≤ ((k : ℂ) * s).re ∧ (k : ℂ) * s ≠ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by linarith : 0 < k)
  have hk_ne0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  have hre : ((k : ℂ) * s).re = (k : ℝ) * s.re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have h1_le : (1 : ℝ) ≤ ((k : ℂ) * s).re := by
    rw [hre]
    have hmul := mul_le_mul_of_nonneg_left hs_re hk_pos.le
    have hk_eq : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
    linarith
  have hne1 : (k : ℂ) * s ≠ 1 := by
    intro h
    apply hs_ne
    calc s = ((k : ℂ) * s) / (k : ℂ) := by field_simp [hk_ne0]
      _ = 1 / (k : ℂ) := by rw [h]
  exact ⟨h1_le, hne1⟩

/-- **All-`k` Absorber Strip Holomorphy, Nonvanishing, & Zero Isolation (`1/k ≤ Re(s)`, `s ≠ 1/k`):**
    Stays explicitly away from the pole `k * s = 1` via `hs_ne`, proving `ζ(ks) ≠ 0` and
    `L(ks, χ^k) ≠ 0`, exact zero equivalence, holomorphy, and matching the `k`-free Euler product
    on `1 < Re(s)`. -/
theorem allK_absorber_strip_holomorphy_and_zero_isolation
    {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs_re : (1 / (k : ℝ)) ≤ s.re) (hs_ne : s ≠ 1 / (k : ℂ)) :
    riemannZeta ((k : ℂ) * s) ≠ 0 ∧
    DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) ≠ 0 ∧
    (riemannZeta s = 0 ↔ kFreeZetaContinuation k s = 0) ∧
    (DirichletCharacter.LFunction χ s = 0 ↔ kFreeLFunctionContinuation χ k s = 0) ∧
    (kFreeZetaContinuation k s * riemannZeta ((k : ℂ) * s) = riemannZeta s) ∧
    (kFreeLFunctionContinuation χ k s * DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) =
      DirichletCharacter.LFunction χ s) ∧
    (s ≠ 1 → DifferentiableAt ℂ (kFreeZetaContinuation k) s) ∧
    ((s ≠ 1 ∨ χ ≠ 1) → DifferentiableAt ℂ (kFreeLFunctionContinuation χ k) s) ∧
    (1 < s.re →
      kFreeZetaContinuation k s = LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s ∧
      kFreeLFunctionContinuation χ k s =
        LSeries (fun n => if isKPowerFree k n then χ (n : ZMod N) else 0) s) := by
  obtain ⟨hk_re, hk_ne1⟩ := mul_re_ge_one_and_ne_one hk hs_re hs_ne
  have hzeta_ne : riemannZeta ((k : ℂ) * s) ≠ 0 := by
    have h1 := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := (1 : DirichletCharacter ℂ 1))
      (Or.inr hk_ne1) hk_re
    simpa [DirichletCharacter.LFunction_modOne_eq] using h1
  have hLk_ne : DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ ^ k) (Or.inr hk_ne1) hk_re
  have hmul_z : kFreeZetaContinuation k s * riemannZeta ((k : ℂ) * s) = riemannZeta s := by
    unfold kFreeZetaContinuation
    exact div_mul_cancel₀ _ hzeta_ne
  have hmul_L : kFreeLFunctionContinuation χ k s * DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) =
      DirichletCharacter.LFunction χ s := by
    unfold kFreeLFunctionContinuation
    exact div_mul_cancel₀ _ hLk_ne
  have hiff_z : riemannZeta s = 0 ↔ kFreeZetaContinuation k s = 0 := by
    rw [← hmul_z, mul_eq_zero]
    exact ⟨fun h => h.elim id (fun hb => absurd hb hzeta_ne), Or.inl⟩
  have hiff_L : DirichletCharacter.LFunction χ s = 0 ↔ kFreeLFunctionContinuation χ k s = 0 := by
    rw [← hmul_L, mul_eq_zero]
    exact ⟨fun h => h.elim id (fun hb => absurd hb hLk_ne), Or.inl⟩
  have hdiff_mul : DifferentiableAt ℂ (fun z : ℂ => (k : ℂ) * z) s :=
    (differentiableAt_id).const_mul (k : ℂ)
  have hdiff_zk : DifferentiableAt ℂ (fun z : ℂ => riemannZeta ((k : ℂ) * z)) s :=
    (differentiableAt_riemannZeta hk_ne1).comp s hdiff_mul
  have hdiff_Lk : DifferentiableAt ℂ (fun z : ℂ => DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * z)) s :=
    (DirichletCharacter.differentiableAt_LFunction (χ ^ k) ((k : ℂ) * s) (Or.inl hk_ne1)).comp s hdiff_mul
  refine ⟨hzeta_ne, hLk_ne, hiff_z, hiff_L, hmul_z, hmul_L, ?_, ?_, ?_⟩
  · intro hs1
    exact (differentiableAt_riemannZeta hs1).div hdiff_zk hzeta_ne
  · intro hdiff
    exact (DirichletCharacter.differentiableAt_LFunction χ s hdiff).div hdiff_Lk hLk_ne
  · intro hs1
    have heul := allK_powerAbsorber_euler_decoupling_on_re_gt_one (k := k) (by linarith) hs1
    refine ⟨?_, ?_⟩
    · unfold kFreeZetaContinuation
      rw [← heul.2.1]
      exact mul_div_cancel_right₀ _ hzeta_ne
    · unfold kFreeLFunctionContinuation
      rw [← heul.2.2 χ]
      exact mul_div_cancel_right₀ _ hLk_ne

/-- **Right Half-Strip (`1/2 < Re(s)`, `k ≥ 2`) & Critical-Line (`1/2 ≤ Re(s)`, `k ≥ 3`) Zero Isolation:**
    For every `k ≥ 2`, `1/2 < Re(s)` automatically places `Re(ks) > 1` with `|u(s)| < 1` and
    `|w(s) - (k - 1)| < k`; for `k ≥ 3`, even `1/2 ≤ Re(s)` (including `s = 1/2`) keeps `Re(ks) > 1`. -/
theorem allK_absorber_rightHalfStrip_and_kGe3_criticalLine
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (∀ {k : ℕ}, 2 ≤ k → ∀ {s : ℂ}, 1 / 2 < s.re →
      (1 / (k : ℝ)) < s.re ∧ s ≠ 1 / (k : ℂ) ∧
      riemannZeta ((k : ℂ) * s) ≠ 0 ∧
      DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) ≠ 0 ∧
      Complex.normSq (mobiusUnitDiskU s) < 1 ∧
      Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) < (k : ℝ) ^ 2) ∧
    (∀ {k : ℕ}, 3 ≤ k → ∀ {s : ℂ}, 1 / 2 ≤ s.re →
      (1 / (k : ℝ)) < s.re ∧ s ≠ 1 / (k : ℂ) ∧
      riemannZeta ((k : ℂ) * s) ≠ 0 ∧
      DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) ≠ 0 ∧
      (DirichletCharacter.LFunction χ s = 0 ↔ kFreeLFunctionContinuation χ k s = 0)) := by
  constructor
  · intro k hk s hs
    have h2_le : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1k_le : (1 / (k : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) h2_le
    have h1k_lt : (1 / (k : ℝ)) < s.re := lt_of_le_of_lt h1k_le hs
    have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; linarith
    have hs_ne : s ≠ 1 / (k : ℂ) := fun h => by
      have hre := congrArg Complex.re h
      rw [one_div_natCast_re] at hre
      linarith
    have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk χ h1k_lt.le hs_ne
    have hns_pos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs0
    have hdef : Complex.normSq (mobiusUnitInversion s - ((k : ℂ) - 1)) - (k : ℝ) ^ 2 =
        (1 - 2 * (k : ℝ) * s.re) / Complex.normSq s := by
      simpa using mobiusUnitInversion_kRoot_normSq_sub (k : ℝ) hs0
    have hnum_neg : 1 - 2 * (k : ℝ) * s.re < 0 := by nlinarith
    have hdiv_neg : (1 - 2 * (k : ℝ) * s.re) / Complex.normSq s < 0 :=
      div_neg_of_neg_of_pos hnum_neg hns_pos
    exact ⟨h1k_lt, hs_ne, hiso.1, hiso.2.1,
      (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mp hs,
      by linarith⟩
  · intro k hk s hs
    have h3_le : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1k_lt_half : (1 / (k : ℝ)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have h1k_lt : (1 / (k : ℝ)) < s.re := lt_of_lt_of_le h1k_lt_half hs
    have hs_ne : s ≠ 1 / (k : ℂ) := fun h => by
      have hre := congrArg Complex.re h
      rw [one_div_natCast_re] at hre
      linarith
    have hiso := allK_absorber_strip_holomorphy_and_zero_isolation (by linarith : 2 ≤ k) χ h1k_lt.le hs_ne
    exact ⟨h1k_lt, hs_ne, hiso.1, hiso.2.1, hiso.2.2.2.1⟩

/-- **Logarithmic-Derivative Decoupling in `1/k ≤ Re(s)` (`s ≠ 1/k`, `k ≥ 2`):** -/
theorem allK_absorber_logDeriv_decoupling_in_strip
    {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs_re : (1 / (k : ℝ)) ≤ s.re) (hs_ne : s ≠ 1 / (k : ℂ)) :
    ((s ≠ 1 ∨ χ ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 →
      deriv (kFreeLFunctionContinuation χ k) s / kFreeLFunctionContinuation χ k s =
        deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
          (k : ℂ) * (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * s) /
            DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s))) ∧
    (s ≠ 1 → riemannZeta s ≠ 0 →
      deriv (kFreeZetaContinuation k) s / kFreeZetaContinuation k s =
        deriv riemannZeta s / riemannZeta s -
          (k : ℂ) * (deriv riemannZeta ((k : ℂ) * s) / riemannZeta ((k : ℂ) * s))) := by
  obtain ⟨_, hk_ne1⟩ := mul_re_ge_one_and_ne_one hk hs_re hs_ne
  have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk χ hs_re hs_ne
  have hzeta_ne := hiso.1
  have hLk_ne := hiso.2.1
  have hmul_deriv : HasDerivAt (fun z : ℂ => (k : ℂ) * z) (k : ℂ) s := by
    simpa using (hasDerivAt_id s).const_mul (k : ℂ)
  constructor
  · intro hdiff hL_ne
    have hL_deriv := (DirichletCharacter.differentiableAt_LFunction χ s hdiff).hasDerivAt
    have hLk_comp :
        HasDerivAt (fun z : ℂ => DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * z))
          (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * s) * (k : ℂ)) s :=
      (DirichletCharacter.differentiableAt_LFunction (χ ^ k) ((k : ℂ) * s) (Or.inl hk_ne1)).hasDerivAt.comp
        s hmul_deriv
    have hdiv :
        HasDerivAt (kFreeLFunctionContinuation χ k)
          ((deriv (DirichletCharacter.LFunction χ) s *
            DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) -
            DirichletCharacter.LFunction χ s *
              (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * s) * (k : ℂ))) /
            (DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s)) ^ 2) s :=
      hL_deriv.div hLk_comp hLk_ne
    have hcont_eq :
        kFreeLFunctionContinuation χ k s =
          DirichletCharacter.LFunction χ s / DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) :=
      rfl
    rw [hdiv.deriv, hcont_eq]
    field_simp [hL_ne, hLk_ne]
  · intro hs1 hZ_ne
    have hZ_deriv := (differentiableAt_riemannZeta hs1).hasDerivAt
    have hZk_comp :
        HasDerivAt (fun z : ℂ => riemannZeta ((k : ℂ) * z))
          (deriv riemannZeta ((k : ℂ) * s) * (k : ℂ)) s :=
      (differentiableAt_riemannZeta hk_ne1).hasDerivAt.comp s hmul_deriv
    have hdiv :
        HasDerivAt (kFreeZetaContinuation k)
          ((deriv riemannZeta s * riemannZeta ((k : ℂ) * s) -
            riemannZeta s * (deriv riemannZeta ((k : ℂ) * s) * (k : ℂ))) /
            (riemannZeta ((k : ℂ) * s)) ^ 2) s :=
      hZ_deriv.div hZk_comp hzeta_ne
    have hcont_eq : kFreeZetaContinuation k s = riemannZeta s / riemannZeta ((k : ℂ) * s) := rfl
    rw [hdiv.deriv, hcont_eq]
    field_simp [hZ_ne, hzeta_ne]

/-- **All-`k` Continuation `RH` and `GRH` Equivalences (`k ≥ 2`):**
    `RiemannHypothesisTarget` holds iff `kFreeZetaContinuation k s ≠ 0` on `1/2 < Re(s) < 1`,
    and `GeneralizedRiemannHypothesisTarget` holds iff `kFreeLFunctionContinuation χ k s ≠ 0`
    on `1/2 < Re(s) < 1` for every `N ≥ 1` and `χ`. -/
theorem allK_kFreeContinuation_rh_and_grh_iff {k : ℕ} (hk : 2 ≤ k) :
    (RiemannHypothesisTarget ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → kFreeZetaContinuation k s ≠ 0) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → s.re < 1 → kFreeLFunctionContinuation χ k s ≠ 0) := by
  have hRH :
      RiemannHypothesisTarget ↔
        ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → kFreeZetaContinuation k s ≠ 0 := by
    constructor
    · intro hrh s hs_lo hs_hi h0
      have h1 := ((allK_absorber_rightHalfStrip_and_kGe3_criticalLine (1 : DirichletCharacter ℂ 1)).1
        hk hs_lo)
      have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk (1 : DirichletCharacter ℂ 1)
        h1.1.le h1.2.1
      have hz0 : riemannZeta s = 0 := hiso.2.2.1.mpr h0
      have hhalf := hrh s hz0 (by linarith) hs_hi
      linarith
    · intro hcont
      rw [riemannHypothesisTarget_iff_unitDisk_nonzero]
      intro u hu
      by_cases hu0 : u = 0
      · rw [hu0, xiUnitDiskH_origin_and_circle_ray.1]; norm_num
      · have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
        have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
        set s : ℂ := 1 / (1 - u)
        have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
        have hs1 : s ≠ 1 := by
          intro h1
          have hsub1 : 1 - u = 1 := by
            have := congrArg (· * (1 - u)) h1
            dsimp only [s] at this
            rw [div_mul_cancel₀ _ h1u, one_mul] at this
            exact this.symm
          exact hu0 (by linear_combination -hsub1)
        have hu_eq : mobiusUnitDiskU s = u := by
          unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring
        have hs_half : 1 / 2 < s.re := by
          have hns : Complex.normSq (mobiusUnitDiskU s) < 1 := by
            rw [hu_eq, Complex.normSq_eq_norm_sq]
            nlinarith [norm_nonneg u]
          exact (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mpr hns
        have hzeta_ne : riemannZeta s ≠ 0 := by
          by_cases hge1 : 1 ≤ s.re
          · exact riemannZeta_ne_zero_of_one_le_re hge1
          · have hlt1 : s.re < 1 := not_le.mp hge1
            have h1 := (allK_absorber_rightHalfStrip_and_kGe3_criticalLine
              (1 : DirichletCharacter ℂ 1)).1 hk hs_half
            have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk
              (1 : DirichletCharacter ℂ 1) h1.1.le h1.2.1
            intro hz0
            exact hcont s hs_half hlt1 (hiso.2.2.1.mp hz0)
        have hcomp_ne : completedRiemannZeta s ≠ 0 := by
          intro hc0
          rw [riemannZeta_def_of_ne_zero hs0, hc0, zero_div] at hzeta_ne
          exact hzeta_ne rfl
        rw [← hu_eq, xiUnitDiskH_origin_and_circle_ray.2.1 s hs0,
          completedXiAbsorber_eq_completedRiemannZeta hs0 hs1]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs0) (sub_ne_zero.mpr hs1)) hcomp_ne
  refine ⟨hRH, ?_⟩
  constructor
  · intro hgrh N _ χ s hs_lo hs_hi h0
    have h1 := (allK_absorber_rightHalfStrip_and_kGe3_criticalLine χ).1 hk hs_lo
    have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk χ h1.1.le h1.2.1
    have hL0 : DirichletCharacter.LFunction χ s = 0 := hiso.2.2.2.1.mpr h0
    have hhalf := hgrh N χ s hL0 (by linarith) hs_hi
    linarith
  · intro hcont
    rw [generalizedRiemannHypothesisTarget_iff_all_primitive_unitDisk_nonzero.2]
    have hzeta_cont : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → kFreeZetaContinuation k s ≠ 0 := by
      intro s hs_lo hs_hi
      have h1 := hcont 1 (1 : DirichletCharacter ℂ 1) s hs_lo hs_hi
      simpa [kFreeLFunctionContinuation, kFreeZetaContinuation, DirichletCharacter.LFunction_modOne_eq,
        one_pow] using h1
    refine ⟨riemannHypothesisTarget_iff_unitDisk_nonzero.mp (hRH.mpr hzeta_cont),
      fun N _ hN2 χ h_prim u hu => ?_⟩
    have hN_c0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
    have hχ_ne1 : χ ≠ 1 := fun h => by
      rw [DirichletCharacter.IsPrimitive, h, DirichletCharacter.conductor_one] at h_prim
      linarith
    have hu1 : u ≠ 1 := fun h => by rw [h, norm_one] at hu; exact lt_irrefl 1 hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    set s : ℂ := 1 / (1 - u)
    have hs0 : s ≠ 0 := div_ne_zero one_ne_zero h1u
    have hs_half : 1 / 2 < s.re := (mobiusUnitInversion_criticalLine_iff_unitCircle hs0).2.2.2.mpr
      (by
        rw [show mobiusUnitDiskU s = u by unfold mobiusUnitDiskU; dsimp only [s]; field_simp [h1u]; ring,
          Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg u])
    unfold generalCharUnitDiskH
    change generalCharAbsorber N χ s ≠ 0
    rw [(generalCharAbsorber_eq_completedLFunction hN2 h_prim s).1]
    have hpow_ne : (N : ℂ) ^ ((s + (if χ.Even then (0 : ℂ) else 1)) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hN_c0
    have hL_ne : DirichletCharacter.LFunction χ s ≠ 0 := by
      by_cases hge1 : 1 ≤ s.re
      · exact dirichlet_LFunction_ne_zero_of_one_le_re χ (Or.inl hχ_ne1) hge1
      · have hlt1 : s.re < 1 := not_le.mp hge1
        have h1 := (allK_absorber_rightHalfStrip_and_kGe3_criticalLine χ).1 hk hs_half
        have hiso := allK_absorber_strip_holomorphy_and_zero_isolation hk χ h1.1.le h1.2.1
        intro hz0
        exact hcont N χ s hs_half hlt1 (hiso.2.2.2.1.mp hz0)
    exact mul_ne_zero hpow_ne fun hc0 => hL_ne (by
      rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), hc0, zero_div])

-- ============================================================================
-- SECTION 2: ROUGH `N^k` CUTOFF & `#126` TOWER ON STAGE 10 WAVE-TAIL BLOCKS
-- ============================================================================

private theorem two_le_primorialAnchor_prod {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ primorialAnchor.prod m := by
  rw [← primorialProdNat_eq_primorialAnchor_prod m]
  rcases Nat.exists_eq_add_of_le' hm with ⟨k, rfl⟩
  unfold primorialProdNat korialPrimeProdNat
  rw [Finset.prod_range_succ']
  have hp0 : 2 ≤ nativePrimeAt 0 := (nativePrimeAt_prime 0).two_le
  have hprod_pos : 1 ≤ ∏ x ∈ Finset.range k, nativePrimeAt (0 + (x + 1)) :=
    Finset.one_le_prod fun i _ => (nativePrimeAt_prime _).pos
  nlinarith

private theorem primorialWaveSlot_rough_ge_nativePrimeAt {m j u : ℕ}
    (hm : 1 ≤ m) (hj : 1 ≤ j) (hu : u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m)) :
    let W := primorialAnchor.prod m
    let n := j * W + u
    2 ≤ n ∧
    n < (j + 1) * W ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ n → nativePrimeAt m ≤ p) ∧
    (∀ p : ℕ, Nat.Prime p → p ≤ nativePrimeAt m - 1 → ¬ p ∣ n) := by
  dsimp only
  set W := primorialAnchor.prod m
  have hW2 : 2 ≤ W := two_le_primorialAnchor_prod hm
  obtain ⟨hioo, hcop⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu_pos, hu_lt⟩ := Finset.mem_Ioo.mp hioo
  have h1W : W ≤ j * W := Nat.le_mul_of_pos_left W hj
  have hn2 : 2 ≤ j * W + u := by linarith
  have hn_lt : j * W + u < (j + 1) * W := by
    have heq : (j + 1) * W = j * W + W := by ring
    linarith
  have hge : ∀ p : ℕ, Nat.Prime p → p ∣ j * W + u → nativePrimeAt m ≤ p := by
    intro p hp hpd
    rcases prime_mem_nativePrimeAt_range_or_ge m hp with ⟨i, him, rfl⟩ | hge_p
    · exfalso
      have hdvd_W : nativePrimeAt i ∣ W := by
        dsimp only [W]
        rw [← primorialProdNat_eq_primorialAnchor_prod m]
        unfold primorialProdNat korialPrimeProdNat
        simp only [zero_add]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr him)
      have hdvd_u : nativePrimeAt i ∣ u :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd_W j)).mp hpd
      have hdvd_1 : nativePrimeAt i ∣ Nat.gcd u W := Nat.dvd_gcd hdvd_u hdvd_W
      rw [hcop.gcd_eq_one] at hdvd_1
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd_1)
    · exact hge_p
  refine ⟨hn2, hn_lt, hge, fun p hp hple hpd => ?_⟩
  have hpm : nativePrimeAt m ≤ p := hge p hp hpd
  have hp_pos : 1 ≤ nativePrimeAt m := (nativePrimeAt_prime m).pos
  have hsub := Nat.sub_add_cancel hp_pos
  linarith

private theorem eDepthExec_eq_factorization {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) :
    eDepthExec n p = n.factorization p := by
  obtain ⟨hd, hnd⟩ := eDepthExec_spec hn hp.two_le
  have h1 : eDepthExec n p ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization (by linarith : n ≠ 0)).mp hd
  have h2 : ¬ (eDepthExec n p + 1 ≤ n.factorization p) := fun hle =>
    hnd ((hp.pow_dvd_iff_le_factorization (by linarith : n ≠ 0)).mpr hle)
  exact le_antisymm h1 (Nat.lt_succ_iff.mp (Nat.not_le.mp h2))

private theorem factorization_le_bigOmega {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    n.factorization p ≤ bigOmega n := by
  by_cases hp : Nat.Prime p
  · by_cases hdvd : p ∣ n
    · have hmem : p ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport n :=
        (mem_primeDivisorSupport_iff hn).mpr ⟨hp, hdvd⟩
      rw [← eDepthExec_eq_factorization hn hp]
      unfold bigOmega
      exact Finset.single_le_sum (f := fun q => eDepthExec n q) (fun _ _ => Nat.zero_le _) hmem
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

private theorem sqExp_le_one_of_le_three {e : ℕ} (he : e ≤ 3) : sqExp e ≤ 1 := by
  unfold sqExp cbExp Topologies.Domains.NaturalNumbers.natMin
  rcases eq_or_lt_of_le he with rfl | he2
  · norm_num
  · have he2' : e ≤ 2 := Nat.lt_succ_iff.mp he2
    rcases eq_or_lt_of_le he2' with rfl | he1
    · norm_num
    · have he1' : e ≤ 1 := Nat.lt_succ_iff.mp he1
      rcases eq_or_lt_of_le he1' with rfl | he0
      · norm_num
      · have hez : e = 0 := Nat.eq_zero_of_not_pos (by linarith)
        subst hez; norm_num

private theorem prime_pseudoSpeciesOf_eq_PA {p : ℕ} (hp : Nat.Prime p) :
    pseudoSpeciesOf p = .PS_PA := by
  have hp1 : 1 ≤ p := hp.pos
  have hsub : primeSupportFinset p = {p} := by
    ext q
    unfold primeSupportFinset
    rw [Finset.mem_singleton, mem_primeDivisorSupport_iff hp1]
    constructor
    · rintro ⟨hq, hqp⟩
      exact ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    · intro hq; rw [hq]; exact ⟨hp, dvd_refl p⟩
  have hed : eDepthExec p p = 1 := by
    rw [eDepthExec_eq_factorization hp1 hp, hp.factorization_self]
  unfold pseudoSpeciesOf indexedRSC5Of
  rw [hsub]
  simp [hed, linExp, sqInd, cbExp, sqExp, Topologies.Domains.NaturalNumbers.natMin,
    presenceCoarse9Of]

private theorem pseudoSpeciesOf_sub_cubic_trichotomy {n : ℕ}
    (hn2 : 2 ≤ n) (hbo : bigOmega n < 3) :
    pseudoSpeciesOf n = .PS_PA ∨ pseudoSpeciesOf n = .PS_PB ∨ pseudoSpeciesOf n = .PS_SQ := by
  have hn1 : 1 ≤ n := by linarith
  have hcons := indexedRSC5_omega_and_bigOmega_conservation hn1
  set I := indexedRSC5Of n
  have hkB_le : I.k + 2 * I.B + 3 * I.ell = bigOmega n := hcons.2.2.2.2.2.2
  have hell0 : I.ell = 0 := by
    by_contra hne
    have h1 : 1 ≤ I.ell := Nat.pos_of_ne_zero hne
    linarith
  have hB_le : I.B ≤ 1 := by linarith
  have hk_not_both : ¬ (I.k ≠ 0 ∧ I.j ≠ 0) := by
    rintro ⟨hk0, hj0⟩
    have hk1 : 1 ≤ I.k := Nat.pos_of_ne_zero hk0
    have hB_ge_j : I.j ≤ I.B := by
      dsimp only [I, indexedRSC5Of]
      refine Finset.sum_le_sum fun p _ => ?_
      unfold sqInd Topologies.Domains.NaturalNumbers.natMin
      rcases le_or_gt 1 (sqExp (eDepthExec n p)) with h | h
      · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
      · rw [Nat.sub_sub_self h.le]
    have hj1 : 1 ≤ I.j := Nat.pos_of_ne_zero hj0
    linarith
  have hnot_all_zero : ¬ (I.k = 0 ∧ I.j = 0) := by
    rintro ⟨hk0, hj0⟩
    have hB0 : I.B = 0 := by
      dsimp only [I, indexedRSC5Of] at hj0 ⊢
      rw [Finset.sum_eq_zero_iff] at hj0 ⊢
      intro p hp
      have hsq := hj0 p hp
      unfold sqInd Topologies.Domains.NaturalNumbers.natMin at hsq
      by_contra hne
      have h1 : 1 ≤ sqExp (eDepthExec n p) := Nat.pos_of_ne_zero hne
      rw [Nat.sub_eq_zero_of_le h1, Nat.sub_zero] at hsq
      exact Nat.one_ne_zero hsq
    have hbo0 : bigOmega n = 0 := by linarith
    have hp_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hmem : n.minFac ∈ primeSupportFinset n :=
      (mem_primeDivisorSupport_iff hn1).mpr ⟨hp_pr, Nat.minFac_dvd n⟩
    have hed_pos : 1 ≤ eDepthExec n n.minFac := by
      rw [eDepthExec_eq_factorization hn1 hp_pr]
      exact Nat.Prime.factorization_pos_of_dvd hp_pr (by linarith) (Nat.minFac_dvd n)
    have hle_bo : eDepthExec n n.minFac ≤ bigOmega n := by
      unfold bigOmega
      exact Finset.single_le_sum (f := fun p => eDepthExec n p) (fun _ _ => Nat.zero_le _) hmem
    linarith
  unfold pseudoSpeciesOf presenceCoarse9Of
  change (if I.k == 0 && I.j == 0 && I.ell == 0 then PseudoSpecies9.PS_UNIT
    else if I.j == 0 && I.ell == 0 then (if I.k == 1 then PseudoSpecies9.PS_PA else PseudoSpecies9.PS_PB)
    else if I.k == 0 && I.ell == 0 then PseudoSpecies9.PS_SQ
    else if I.k == 0 && I.j == 0 then PseudoSpecies9.PS_C
    else if I.ell == 0 then PseudoSpecies9.PS_P_SQ
    else if I.j == 0 then PseudoSpecies9.PS_P_C
    else if I.k == 0 then PseudoSpecies9.PS_SQ_C
    else PseudoSpecies9.PS_P_SQ_C) = PseudoSpecies9.PS_PA ∨ _
  dsimp only [I] at hell0
  rw [hell0]
  by_cases hk0 : (indexedRSC5Of n).k = 0
  · have hj_ne : (indexedRSC5Of n).j ≠ 0 := fun h => hnot_all_zero ⟨hk0, h⟩
    dsimp only [I]
    simp [hk0, hj_ne]
  · have hj0 : (indexedRSC5Of n).j = 0 := by
      by_contra hj_ne; exact hk_not_both ⟨hk0, hj_ne⟩
    by_cases hk1 : (indexedRSC5Of n).k = 1
    · dsimp only [I]
      simp [hk1, hj0]
    · dsimp only [I]
      simp [hk0, hj0, hk1]

private theorem historySurplus_zero_of_factorization_lt_four {n : ℕ}
    (hn1 : 1 ≤ n) (hfac : ∀ p : ℕ, n.factorization p < 4) :
    historySurplus n = 0 := by
  rw [historySurplus_eq_zero_iff_no_alt_history hn1]
  intro p hp
  have hp_pr := ((mem_primeDivisorSupport_iff hn1).mp hp).1
  rw [eDepthExec_eq_factorization hn1 hp_pr]
  exact sqExp_le_one_of_le_three (Nat.lt_succ_iff.mp (hfac p))

/-- **Pre-Power All-`k` Collapse on Stage 10 Primorial Wave-Tail Blocks (`#126` + `#155` → `#121`):**
    On any `P_m#`-rough Wave-Tail block `[j·W + 1, (j+1)·W - 1]` satisfying `(j + 1)·W ≤ q_m^k`:
    1. Every coprime slot `n = j·W + u` has `Ω(n) < k`, `v_p(n) < k`, `isKPowerFree k n`,
       `kFreePart k n = n`, and `kRootPart k n = 1`;
    2. At `k = 2`, every slot is prime (`PS_PA`); at `k = 3`, only `PS_PA / PS_PB / PS_SQ` survive;
       for all `k ≤ 4`, alternate history surplus vanishes identically (`historySurplus n = 0`);
    3. Both `#121` `signedLighthouseWaveBlock` and `rawLighthouseWaveBlock` match their `k`-free
       absorber-filtered Wave-Blocks verbatim. -/
theorem primorial_waveTail_prePower_allK_collapse_and_lighthouse_eq
    {m k j : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hpow : (j + 1) * primorialAnchor.prod m ≤ (nativePrimeAt m) ^ k)
    (χ : ℕ → ℤ) (s : ℂ) :
    let W := primorialAnchor.prod m
    (∀ u ∈ lighthouseCoprimeSlots W,
      let n := j * W + u
      bigOmega n < k ∧
      (∀ p : ℕ, n.factorization p < k) ∧
      isKPowerFree k n ∧
      kFreePart k n = n ∧
      kRootPart k n = 1 ∧
      (k = 2 → Nat.Prime n ∧ pseudoSpeciesOf n = .PS_PA) ∧
      (k = 3 → pseudoSpeciesOf n = .PS_PA ∨ pseudoSpeciesOf n = .PS_PB ∨ pseudoSpeciesOf n = .PS_SQ) ∧
      (k ≤ 4 → historySurplus n = 0)) ∧
    (∑ u ∈ lighthouseCoprimeSlots W,
      (if isKPowerFree k (j * W + u) then (χ u : ℂ) else 0) * ((j * W + u : ℕ) : ℂ) ^ (-s)) =
      signedLighthouseWaveBlock W j χ s ∧
    (∑ u ∈ lighthouseCoprimeSlots W,
      (if isKPowerFree k (j * W + u) then (1 : ℂ) else 0) * ((j * W + u : ℕ) : ℂ) ^ (-s)) =
      rawLighthouseWaveBlock W j s ∧
    (∀ r : ℕ, (j + 1) * W ≤ korialPrimeProdNat m (r + 1) →
      ∀ u ∈ lighthouseCoprimeSlots W, smallOmega (j * W + u) ≤ r) := by
  dsimp only
  set W := primorialAnchor.prod m
  have hp_pos : 1 ≤ nativePrimeAt m := (nativePrimeAt_prime m).pos
  have hsub_add : (nativePrimeAt m - 1) + 1 = nativePrimeAt m := Nat.sub_add_cancel hp_pos
  have hslot : ∀ u ∈ lighthouseCoprimeSlots W,
      let n := j * W + u
      bigOmega n < k ∧
      (∀ p : ℕ, n.factorization p < k) ∧
      isKPowerFree k n ∧
      kFreePart k n = n ∧
      kRootPart k n = 1 ∧
      (k = 2 → Nat.Prime n ∧ pseudoSpeciesOf n = .PS_PA) ∧
      (k = 3 → pseudoSpeciesOf n = .PS_PA ∨ pseudoSpeciesOf n = .PS_PB ∨ pseudoSpeciesOf n = .PS_SQ) ∧
      (k ≤ 4 → historySurplus n = 0) := by
    intro u hu
    dsimp only
    obtain ⟨hn2, hn_lt, hge_p, hrough⟩ := primorialWaveSlot_rough_ge_nativePrimeAt hm hj hu
    have hn1 : 1 ≤ j * W + u := Nat.le_trans (by norm_num) hn2
    have hn_lt_pow : j * W + u < ((nativePrimeAt m - 1) + 1) ^ k := by
      rw [hsub_add]
      exact lt_of_lt_of_le hn_lt hpow
    have hbo_lt : bigOmega (j * W + u) < k :=
      post_kRoot_omega_lt (by linarith) hn2 le_rfl hn_lt_pow hrough
    have hfac_lt : ∀ p : ℕ, (j * W + u).factorization p < k := fun p =>
      lt_of_le_of_lt (factorization_le_bigOmega hn1 p) hbo_lt
    have hfree : isKPowerFree k (j * W + u) := by
      refine ⟨hn1, fun p hp hpk => ?_⟩
      have hn0 : j * W + u ≠ 0 := by linarith
      have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hpk
      have hlt := hfac_lt p
      linarith
    have huniq := (allK_powerAbsorber_unique_factorization (by linarith : 1 ≤ k) hn1).2.2.2.1
      (j * W + u) 1 hfree (by ring)
    refine ⟨hbo_lt, hfac_lt, hfree, huniq.1.symm, huniq.2.symm, ?_, ?_, ?_⟩
    · intro hk2
      subst hk2
      have hpr : Nat.Prime (j * W + u) := by
        by_contra hnot
        have hn_pos : 0 < j * W + u := by linarith
        have hmin_pr : Nat.Prime (j * W + u).minFac := Nat.minFac_prime (by linarith)
        have hmin_ge : nativePrimeAt m ≤ (j * W + u).minFac :=
          hge_p (j * W + u).minFac hmin_pr (Nat.minFac_dvd _)
        have hmin_sq : (j * W + u).minFac ^ 2 ≤ j * W + u := by
          simpa [sq] using Nat.minFac_sq_le_self hn_pos hnot
        have hpow2 : (nativePrimeAt m) ^ 2 ≤ j * W + u :=
          (Nat.pow_le_pow_left hmin_ge 2).trans hmin_sq
        have hn_lt_pow2 : j * W + u < (nativePrimeAt m) ^ 2 := lt_of_lt_of_le hn_lt hpow
        linarith
      exact ⟨hpr, prime_pseudoSpeciesOf_eq_PA hpr⟩
    · intro hk3
      subst hk3
      exact pseudoSpeciesOf_sub_cubic_trichotomy hn2 hbo_lt
    · intro hk4
      exact historySurplus_zero_of_factorization_lt_four hn1 fun p => lt_of_lt_of_le (hfac_lt p) hk4
  refine ⟨hslot, ?_, ?_, ?_⟩
  · unfold signedLighthouseWaveBlock
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ite_eq_left (hslot u hu).2.2.1]
  · unfold rawLighthouseWaveBlock
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [ite_eq_left (hslot u hu).2.2.1]
    ring
  · intro r hkor u hu
    obtain ⟨hn2, hn_lt, hge_p, _⟩ := primorialWaveSlot_rough_ge_nativePrimeAt hm hj hu
    have hn1 : 1 ≤ j * W + u := Nat.le_trans (by norm_num) hn2
    refine korial_rough_smallOmega_le hn1 ?_ (lt_of_lt_of_le hn_lt hkor)
    intro p hp
    obtain ⟨hp_pr, hpd⟩ := (mem_primeDivisorSupport_iff hn1).mp hp
    exact hge_p p hp_pr hpd

/-- **`#126` `SingleKPowerShell` × Smooth Flicker × `#085` Circle-Switch Stage 10 Bridge:**
    Certifies `(k+1)`-power-freedom across every rough `SingleKPowerShell`, collapses the
    `(k+1)`-free filter on `zRoughSlice z A B` Dirichlet sums, and transports `#126`'s dual
    reciprocal product, Liouville peel flip, and `#085` `+d ↔ -u` circle switch into `ℂ`. -/
theorem rough_singleKPowerShell_tower_and_smoothFlicker_bridge
    {k M z A B : ℕ} (hk : 2 ≤ k) (hshell : SingleKPowerShell k M A B)
    (hB : B < (z + 1) ^ (k + 1)) (w : ℕ → ℂ) (s : ℂ) :
    (∀ n ∈ Finset.Icc A B, ∀ r : ℕ, r ^ k ≠ n) ∧
    (∀ n ∈ zRoughSlice z A B,
      bigOmega n < k + 1 ∧
      isKPowerFree (k + 1) n ∧
      bandPrimeMultCount z M n ≤ k - 1 ∧
      (bandPrimeMultCount z M n = k - 1 →
        let Q := (n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M)).prod
        Q ∣ n ∧ M < n / Q ∧ Nat.Prime (n / Q))) ∧
    (∑ n ∈ zRoughSlice z A B,
      (if isKPowerFree (k + 1) n then w n else 0) * ((n : ℂ) ^ (-s))) =
      ∑ n ∈ zRoughSlice z A B, w n * ((n : ℂ) ^ (-s)) ∧
    (∀ r n : ℕ, 2 ≤ r → IsKLike r n →
      (((dualReciprocalList n r).prod : ℕ) : ℂ) = (n : ℂ) ^ (r - 1) ∧
      (∀ i < r, liouvilleParityZ (peelCofactor n (i + 1)) = -liouvilleParityZ (peelCofactor n i)) ∧
      bangZeroCircleSwitch (Real.sqrt (n : ℝ)) (peelPrime n 0 : ℂ) =
        -((peelCofactor n 1 : ℕ) : ℂ)) := by
  have hrough_props : ∀ n ∈ zRoughSlice z A B,
      bigOmega n < k + 1 ∧
      isKPowerFree (k + 1) n ∧
      bandPrimeMultCount z M n ≤ k - 1 ∧
      (bandPrimeMultCount z M n = k - 1 →
        let Q := (n.primeFactorsList.filter (fun p => Nat.blt z p && Nat.ble p M)).prod
        Q ∣ n ∧ M < n / Q ∧ Nat.Prime (n / Q)) := by
    intro n hn
    have hmem := hn
    simp only [zRoughSlice, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hAn, hnB⟩, hn2, hrough⟩
    have hn1 : 1 ≤ n := by linarith
    have hbo : bigOmega n < k + 1 := post_kRoot_omega_lt (by linarith) hn2 hnB hB hrough
    have hfac : ∀ p : ℕ, n.factorization p < k + 1 := fun p =>
      lt_of_le_of_lt (factorization_le_bigOmega hn1 p) hbo
    have hfree : isKPowerFree (k + 1) n := by
      refine ⟨hn1, fun p hp hpk => ?_⟩
      have hle := (hp.pow_dvd_iff_le_factorization (by linarith : n ≠ 0)).mp hpk
      have hlt := hfac p
      linarith
    have hcap := singleKPowerShell_band_hit_cap_and_top_prime hk hshell hB hmem
    exact ⟨hbo, hfree, hcap.1, hcap.2⟩
  refine ⟨fun n hn r => singleKPowerShell_no_kth_powers hshell hn r, hrough_props, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [ite_eq_left (hrough_props n hn).2.1]
  · intro r n hr hK
    have hdual := dualReciprocal_prod_eq_pow hK (by linarith)
    have hdualC : (((dualReciprocalList n r).prod : ℕ) : ℂ) = (n : ℂ) ^ (r - 1) := by
      exact_mod_cast hdual
    have hc2 : 2 ≤ peelCofactor n 0 := by
      have h0 : peelCofactor n 0 = n := rfl
      rw [h0]
      by_contra hlt
      have hn1 : n = 1 := le_antisymm (Nat.le_of_not_lt hlt) hK.1
      have hbo1 : bigOmega 1 = 0 := by
        unfold bigOmega
        have hsup : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
          ext p
          simp only [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl,
            Finset.notMem_empty, iff_false]
          rintro ⟨hp, hdvd⟩
          exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
        rw [hsup, Finset.sum_empty]
      have hbo_eq : bigOmega n = r := hK.2
      rw [hn1, hbo1] at hbo_eq
      linarith
    have hstep := peelCofactor_step_exact hc2
    have hfac : peelPrime n 0 * peelCofactor n 1 = n := hstep.2.1
    have hc1_pos : 0 < peelCofactor n 1 := by
      by_contra h0
      have hc10 : peelCofactor n 1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hc10, mul_zero] at hfac
      linarith [hK.1]
    have hswitch := bangZeroCircleSwitch_pven_owner_to_neg_cofactor hstep.1.pos hc1_pos hfac
    refine ⟨hdualC, fun i hi => kRoot_peel_liouville_flip hK hi, hswitch.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
