module

public import ExactSpecies.RSC_canonicalDefinitions
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import FlickerWaveform.EuclideanAnchorBridge
public import Operations.ReciprocityRules.ComplexReciprocalRules
public import LegendreClosure.KRootReciprocalTower
public import Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
public import RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
public import RiemannHypothesis.Research.ProjRatHemisphereBridge
public import RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
public import RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeterministicExactSpecies14AndProjectedCircleBridge

@[expose] public section

open Complex Filter
open scoped Classical BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (purePkSymmetricSum sum_purePkSymmetricSum_eq_H_P)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (GlobalExactSpeciesFormulaBundle mkGlobalExactSpeciesFormulas
   master_fourteen_species_partition_and_HP_HQ_decoupling)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (lcmAnchorNat lcmAnchorNat_pos)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (hilbert90GridUnit kRootTowerGridLift mobiusUnitInversionInv bangZeroCircleSwitch
   signedHilbert90GridSwitch bangZeroCircleSwitch_fixed_iff_neg_sq_absorber)
open ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower
  (IsKLike peelCofactor peelPrime peelCofactor_step_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
  (ProjRat pluckerDet projDot projNorm_pos projRat_insertion_drop_identity)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  (complexLocalSpeciesBundle complexLocalSpeciesBundle_decouples_HP_HQ)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
  (complexLocalPseudoSpeciesBundle deterministicPseudoSpeciesBundle
   complexLocalPseudoSpeciesBundle_nine_sum_eq_total)
open ExactFlickerTheorem.RiemannHypothesis.Research.ProjRatHemisphereBridge
  (projRatToCircle)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (unitaryToeplitzForm hilbert90_and_burau_unitary_toeplitz_psd)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
  (kFreeZetaContinuation kFreeLFunctionContinuation
   allK_absorber_rightHalfStrip_and_kGe3_criticalLine)

/-!
# Stage 10 Deterministic 14-Species (`ExactSpecies14`) + `PureP(k)` & Unified Projected Number Circle

Zero-debt Stage 10 integration bridge (`< 500` lines, zero forbidden tokens):
1. **Deterministic 14-Species + `PureP(k)` Euler Limit:**
   Binds `#120`'s 14-species `complexLocalSpeciesBundle` (`H_PQC = H_P * H_Q`) to deterministic
   `derivedGeneratorFinset cut`, proves exact Fine-14 ↔ Coarse-9 coarsening into `#158`'s
   `deterministicPseudoSpeciesBundle`, decomposes the squarefree spine `H_P` via `#026` `PureP(k)`
   elementary symmetric channels, and proves `Filter.Tendsto` limits `H_PQC → L(s, χ)`,
   `H_Q → L(2s, χ^2)`, and `H_P → kFreeLFunctionContinuation χ 2 s` (plus `ζ` specializations);
2. **Unified Projected Number Circle Bridge:**
   Unifies `G2.64` `ProjRat` (anchored on `lcmAnchorNat m`), `#085` `signedHilbert90GridSwitch`,
   `kRootTowerGridLift k` (`Re(s) = 1/(2k)`), Hermitian Toeplitz PSD, exact Plücker–Ptolemy chord
   & insertion-drop geometry on `S¹ ⊂ ℂ`, `#085` `bangZeroCircleSwitch`, and `kFreeLFunctionContinuation`.
-/

-- ============================================================================
-- SECTION 1: DETERMINISTIC 14-SPECIES + `PureP(k)` EULER LIMIT & COARSENING
-- ============================================================================

/-- Deterministic `#120` 14-species complex local formula bundle driven by `derivedGeneratorFinset cut`. -/
noncomputable def deterministicExactSpecies14Bundle
    (cut : ℕ) (phase : ℕ → ℂ) (s : ℂ) : GlobalExactSpeciesFormulaBundle ℂ :=
  complexLocalSpeciesBundle (derivedGeneratorFinset cut) phase s

private theorem norm_natCast_cpow_neg_lt_one_gen {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  rw [Complex.norm_natCast_cpow_of_pos (by linarith : 0 < p), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)

private theorem one_sub_ne_zero_of_norm_lt_one_gen {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have heq : w = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hw
  linarith

private theorem cpow_neg_two_mul_eq_sq {p : ℕ} (hp : 1 ≤ p) (s : ℂ) :
    ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith)
  rw [sq, ← Complex.cpow_add _ _ hp0]
  congr 1; ring

private theorem sq_dirichletChar_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    (χ ^ 2) x = (χ x) ^ 2 := by
  rw [sq, sq, MulChar.mul_apply]

/-- **Deterministic 14-Species Partition, Fine-14 ↔ Coarse-9 Coarsening & `PureP(k)` Identity:**
    Across every deterministic generator cutoff `cut`, proves:
    1. Exact `#027` 14-species global sum = `B14.H_PQC` and `#120` decoupling `B14.H_PQC = B14.H_P * B14.H_Q`;
    2. Exact Fine-14 ↔ Coarse-9 conservation into `#158`'s `deterministicPseudoSpeciesBundle`,
       with `B14.H_PQC = B9.totalEuler = ∏_{p ∈ derivedGeneratorFinset cut} (1 - z p)⁻¹`;
    3. Exact `#026` `PureP(k)` symmetric sum decomposition `∑ PureP(r) = B14.H_P`. -/
theorem deterministicExactSpecies14_partition_coarsening_and_purePk
    (cut : ℕ) (phase : ℕ → ℂ) {s : ℂ} (B_max : ℕ)
    (h_unit : ∀ p ∈ derivedGeneratorFinset cut, ‖phase p‖ ≤ 1)
    (hs : 0 < s.re) :
    let S := derivedGeneratorFinset cut
    let z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
    let B14 := deterministicExactSpecies14Bundle cut phase s
    let B9 := deterministicPseudoSpeciesBundle cut phase s B_max
    (1 + B14.D_PA + B14.D_PB + B14.D_SQA + B14.D_SQB + B14.D_SQSQ +
      B14.D_CA + B14.D_SQACA + B14.D_SQBCA + B14.D_CC +
      B14.D_PSQ + B14.D_PC + B14.D_SQC + B14.D_PSQC = B14.H_PQC) ∧
    (B14.H_PQC = B14.H_P * B14.H_Q) ∧
    (B14.H_PQC = B9.totalEuler) ∧
    (B14.H_PQC = ∏ p ∈ S, (1 - z p)⁻¹) ∧
    (B14.D_PA = B9.psPA ∧ B14.D_PB = B9.psPB ∧
      B14.D_SQA + B14.D_SQB + B14.D_SQSQ = B9.psSQ ∧ B14.D_PSQ = B9.psPSQ) ∧
    (B14.D_CA + B14.D_SQACA + B14.D_SQBCA + B14.D_CC +
      B14.D_PC + B14.D_SQC + B14.D_PSQC =
      B9.psC + B9.psPC + B9.psSQC + B9.psPSQC) ∧
    ((∑ r ∈ Finset.range (S.card + 1), purePkSymmetricSum S z r) = B14.H_P) := by
  dsimp only
  set S := derivedGeneratorFinset cut
  set z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
  set B14 := deterministicExactSpecies14Bundle cut phase s
  set B9 := deterministicPseudoSpeciesBundle cut phase s B_max
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (mem_derivedGeneratorFinset_iff_prime.mp hp).2
  have hpart := (master_fourteen_species_partition_and_HP_HQ_decoupling S
    (fun p => z p) (fun p => (z p) ^ 2) (fun p => (z p) ^ 4 * (1 - (z p) ^ 2)⁻¹)
    (fun p => (z p) ^ 3) (fun p => (z p) ^ 5) (fun p => (z p) ^ 7 * (1 - (z p) ^ 2)⁻¹)).1
  have hdec := complexLocalSpeciesBundle_decouples_HP_HQ S phase hS h_unit hs
  have h9 := complexLocalPseudoSpeciesBundle_nine_sum_eq_total S phase B_max hS h_unit hs
  have hden : ∀ p ∈ S, 1 - (z p) ^ 2 ≠ 0 := fun p hp => by
    have hz_lt : ‖z p‖ < 1 := by
      have h1 := norm_natCast_cpow_neg_lt_one_gen (hS p hp).two_le hs
      have h2 := h_unit p hp
      calc ‖z p‖ = ‖phase p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < 1 := by linarith
    have hz2_lt : ‖(z p) ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg (z p)]
    exact one_sub_ne_zero_of_norm_lt_one_gen hz2_lt
  have hQ_eq : ∀ p ∈ S, (z p) ^ 2 + (z p) ^ 4 * (1 - (z p) ^ 2)⁻¹ =
      (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹ := fun p hp => by
    have h := hden p hp; field_simp [h]; ring
  have hC_eq : ∀ p ∈ S, (z p) ^ 3 + (z p) ^ 5 + (z p) ^ 7 * (1 - (z p) ^ 2)⁻¹ =
      (z p) ^ 3 + (z p) ^ 5 * (1 - (z p) ^ 2)⁻¹ := fun p hp => by
    have h := hden p hp; field_simp [h]; ring
  have hHP_eq : B14.H_P = ∏ p ∈ S, (1 + z p) := rfl
  have hHQ_eq : B14.H_Q = ∏ p ∈ S, (1 + (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹) := by
    dsimp only [B14, deterministicExactSpecies14Bundle, complexLocalSpeciesBundle,
      mkGlobalExactSpeciesFormulas]
    exact Finset.prod_congr rfl fun p hp => by rw [hQ_eq p hp]
  have hHPQ_eq : B14.H_PQ = ∏ p ∈ S, (1 + z p + (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹) := by
    dsimp only [B14, deterministicExactSpecies14Bundle, complexLocalSpeciesBundle,
      mkGlobalExactSpeciesFormulas]
    exact Finset.prod_congr rfl fun p hp => by rw [add_assoc, hQ_eq p hp, ← add_assoc]
  have hHPQC_eq : B14.H_PQC = B9.totalEuler := by
    dsimp only [B14, B9, deterministicExactSpecies14Bundle, deterministicPseudoSpeciesBundle,
      complexLocalSpeciesBundle, mkGlobalExactSpeciesFormulas, complexLocalPseudoSpeciesBundle]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := hQ_eq p hp
    have h2 := hC_eq p hp
    calc 1 + z p + ((z p) ^ 2 + (z p) ^ 4 * (1 - (z p) ^ 2)⁻¹) +
          ((z p) ^ 3 + (z p) ^ 5 + (z p) ^ 7 * (1 - (z p) ^ 2)⁻¹)
        = 1 + z p + (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹ +
          ((z p) ^ 3 + (z p) ^ 5 * (1 - (z p) ^ 2)⁻¹) := by rw [h1, h2]
      _ = 1 + z p + (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹ + (z p) ^ 3 +
          (z p) ^ 5 * (1 - (z p) ^ 2)⁻¹ := by ring
  have htot_eq : B14.H_PQC = ∏ p ∈ S, (1 - z p)⁻¹ := hHPQC_eq.trans h9.2
  have hPA_eq : B14.D_PA = B9.psPA := rfl
  have hPB_eq : B14.D_PB = B9.psPB := by
    dsimp only [B14, B9, deterministicExactSpecies14Bundle, deterministicPseudoSpeciesBundle,
      complexLocalSpeciesBundle, mkGlobalExactSpeciesFormulas, complexLocalPseudoSpeciesBundle]
  have hSQ_eq : B14.D_SQA + B14.D_SQB + B14.D_SQSQ = B9.psSQ := by
    dsimp only [B14, B9, deterministicExactSpecies14Bundle, deterministicPseudoSpeciesBundle,
      complexLocalSpeciesBundle, mkGlobalExactSpeciesFormulas, complexLocalPseudoSpeciesBundle] at hHQ_eq ⊢
    rw [hHQ_eq]
    ring
  have hPSQ_eq : B14.D_PSQ = B9.psPSQ := by
    dsimp only [B14, B9, deterministicExactSpecies14Bundle, deterministicPseudoSpeciesBundle,
      complexLocalSpeciesBundle, mkGlobalExactSpeciesFormulas, complexLocalPseudoSpeciesBundle] at hHQ_eq hHPQ_eq ⊢
    rw [hHQ_eq, hHPQ_eq]
  have hC_rem_eq :
      B14.D_CA + B14.D_SQACA + B14.D_SQBCA + B14.D_CC +
        B14.D_PC + B14.D_SQC + B14.D_PSQC =
      B9.psC + B9.psPC + B9.psSQC + B9.psPSQC := by
    have h9sum := h9.1
    have hpsUnit : B9.psUnit = 1 := rfl
    have hpart' :
        1 + B14.D_PA + B14.D_PB + B14.D_SQA + B14.D_SQB + B14.D_SQSQ +
          B14.D_CA + B14.D_SQACA + B14.D_SQBCA + B14.D_CC +
          B14.D_PSQ + B14.D_PC + B14.D_SQC + B14.D_PSQC = B14.H_PQC := hpart
    have h9sum' :
        B9.psUnit + B9.psPA + B9.psPB + B9.psSQ + B9.psC +
          B9.psPSQ + B9.psPC + B9.psSQC + B9.psPSQC = B9.totalEuler := h9sum
    linear_combination hpart' - h9sum' + hpsUnit + hHPQC_eq - hPA_eq - hPB_eq - hSQ_eq - hPSQ_eq
  have hpure : (∑ r ∈ Finset.range (S.card + 1), purePkSymmetricSum S z r) = B14.H_P :=
    (sum_purePkSymmetricSum_eq_H_P S z).trans hHP_eq.symm
  exact ⟨hpart, hdec, hHPQC_eq, htot_eq, ⟨hPA_eq, hPB_eq, hSQ_eq, hPSQ_eq⟩, hC_rem_eq, hpure⟩

/-- **Deterministic 14-Species `Filter.Tendsto` Euler Limits & Squarefree `kFreeContinuation` Convergence:**
    As `cut → ∞` on `1 < Re(s)`:
    1. `B14.H_PQC → DirichletCharacter.LFunction χ s` and `riemannZeta s`;
    2. Pure-square channel `B14.H_Q → DirichletCharacter.LFunction (χ ^ 2) (2 * s)` and `riemannZeta (2 * s)`;
    3. Squarefree spine `B14.H_P → kFreeLFunctionContinuation χ 2 s` and `kFreeZetaContinuation 2 s`. -/
theorem deterministicExactSpecies14_euler_limit_and_kFree_squarefree_convergence
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_PQC)
      Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_Q)
      Filter.atTop (nhds (DirichletCharacter.LFunction (χ ^ 2) (2 * s))) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_P)
      Filter.atTop (nhds (kFreeLFunctionContinuation χ 2 s)) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun _ => 1) s).H_PQC)
      Filter.atTop (nhds (riemannZeta s)) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun _ => 1) s).H_Q)
      Filter.atTop (nhds (riemannZeta (2 * s))) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun _ => 1) s).H_P)
      Filter.atTop (nhds (kFreeZetaContinuation 2 s)) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h2s : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have h_cof : Filter.Tendsto (fun cut : ℕ => (derivedGeneratorFinset cut).subtype Nat.Prime)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    refine ⟨T.sup (fun p => (p : ℕ)), fun cut hcut p hpT => ?_⟩
    rw [Finset.mem_subtype]
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨(Finset.le_sup hpT).trans hcut, p.prop⟩
  have hL_char : ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M),
      Filter.Tendsto
        (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_PQC)
        Filter.atTop (nhds (DirichletCharacter.LFunction ψ s)) := by
    intro M _ ψ
    have hL_prod : HasProd (fun p : Nat.Primes => (1 - ψ p * (p : ℂ) ^ (-s))⁻¹)
        (DirichletCharacter.LFunction ψ s) := by
      rw [DirichletCharacter.LFunction_eq_LSeries ψ hs]
      exact DirichletCharacter.LSeries_eulerProduct_hasProd ψ hs
    refine (hL_prod.comp h_cof).congr fun cut => ?_
    dsimp only [Function.comp_apply]
    have htot := (deterministicExactSpecies14_partition_coarsening_and_purePk cut
      (fun p => ψ (p : ℕ)) 0 (fun p _ => ψ.norm_le_one (p : ZMod M)) hs0).2.2.2.1
    rw [htot]
    refine Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, (mem_derivedGeneratorFinset_iff_prime.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩
  have hHQ_char : ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M),
      Filter.Tendsto
        (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_Q)
        Filter.atTop (nhds (DirichletCharacter.LFunction (ψ ^ 2) (2 * s))) := by
    intro M _ ψ
    have hL2_prod : HasProd (fun p : Nat.Primes => (1 - (ψ ^ 2) p * (p : ℂ) ^ (-(2 * s)))⁻¹)
        (DirichletCharacter.LFunction (ψ ^ 2) (2 * s)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries (ψ ^ 2) h2s]
      exact DirichletCharacter.LSeries_eulerProduct_hasProd (ψ ^ 2) h2s
    refine (hL2_prod.comp h_cof).congr fun cut => ?_
    dsimp only [Function.comp_apply, deterministicExactSpecies14Bundle, complexLocalSpeciesBundle,
      mkGlobalExactSpeciesFormulas]
    refine Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ)) ?_ ?_ ?_ (fun p hp => ?_)
    · intro p hp; exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, (mem_derivedGeneratorFinset_iff_prime.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩
    · have hp_pr : Nat.Prime (p : ℕ) := p.prop
      set z : ℂ := ψ (p : ZMod M) * ((p : ℕ) : ℂ) ^ (-s)
      have hz_lt : ‖z‖ < 1 := by
        have h1 := norm_natCast_cpow_neg_lt_one_gen hp_pr.two_le hs0
        have h2 := ψ.norm_le_one (p : ZMod M)
        calc ‖z‖ = ‖ψ (p : ZMod M)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖ := norm_mul _ _
          _ ≤ 1 * ‖((p : ℕ) : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ < 1 := by linarith
      have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
      have hden : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one_gen hz2_lt
      have hz2_eq : z ^ 2 = (ψ ^ 2) (p : ZMod M) * ((p : ℕ) : ℂ) ^ (-(2 * s)) := by
        dsimp only [z]
        rw [mul_pow, ← sq_dirichletChar_apply, cpow_neg_two_mul_eq_sq hp_pr.pos s]
      have hfrac : 1 + (z ^ 2 + z ^ 4 * (1 - z ^ 2)⁻¹) = (1 - z ^ 2)⁻¹ := by
        field_simp [hden]; ring
      show (1 - (ψ ^ 2) p * ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ =
          1 + (z ^ 2 + z ^ 4 * (1 - z ^ 2)⁻¹)
      rw [hfrac, ← hz2_eq]
  have hHP_char : ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M),
      Filter.Tendsto
        (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_P)
        Filter.atTop (nhds (kFreeLFunctionContinuation ψ 2 s)) := by
    intro M _ ψ
    have h2ne1 : (2 : ℂ) * s ≠ 1 := fun h => by
      have hre := congrArg Complex.re h
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        Complex.one_re] at hre
      linarith
    have hL2_ne : DirichletCharacter.LFunction (ψ ^ 2) ((2 : ℂ) * s) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (ψ ^ 2) (Or.inr h2ne1) h2s.le
    have hdiv_tend := (hL_char ψ).div (hHQ_char ψ) hL2_ne
    refine hdiv_tend.congr fun cut => ?_
    have hdec := (deterministicExactSpecies14_partition_coarsening_and_purePk cut
      (fun p => ψ (p : ℕ)) 0 (fun p _ => ψ.norm_le_one (p : ZMod M)) hs0).2.1
    have hQ_ne : (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_Q ≠ 0 := by
      dsimp only [deterministicExactSpecies14Bundle, complexLocalSpeciesBundle,
        mkGlobalExactSpeciesFormulas]
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp_pr := (mem_derivedGeneratorFinset_iff_prime.mp hp).2
      set z : ℂ := ψ (p : ZMod M) * (p : ℂ) ^ (-s)
      have hz_lt : ‖z‖ < 1 := by
        have h1 := norm_natCast_cpow_neg_lt_one_gen hp_pr.two_le hs0
        have h2 := ψ.norm_le_one (p : ZMod M)
        calc ‖z‖ = ‖ψ (p : ZMod M)‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
          _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ < 1 := by linarith
      have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
      have hden : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one_gen hz2_lt
      have hrew : 1 + (z ^ 2 + z ^ 4 * (1 - z ^ 2)⁻¹) = (1 - z ^ 2)⁻¹ := by
        field_simp [hden]; ring
      show 1 + (z ^ 2 + z ^ 4 * (1 - z ^ 2)⁻¹) ≠ 0
      rw [hrew]
      exact inv_ne_zero hden
    change (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_PQC /
        (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_Q =
        (deterministicExactSpecies14Bundle cut (fun p => ψ (p : ℕ)) s).H_P
    rw [hdec, mul_div_cancel_right₀ _ hQ_ne]
  have hphase_one : (fun p : ℕ => (1 : DirichletCharacter ℂ 1) (p : ℕ)) = fun _ => (1 : ℂ) := by
    funext p; simp
  refine ⟨hL_char χ, hHQ_char χ, hHP_char χ, ?_, ?_, ?_⟩
  · simpa [DirichletCharacter.LFunction_modOne_eq, hphase_one] using
      hL_char (1 : DirichletCharacter ℂ 1)
  · simpa [DirichletCharacter.LFunction_modOne_eq, one_pow, hphase_one] using
      hHQ_char (1 : DirichletCharacter ℂ 1)
  · simpa [kFreeLFunctionContinuation, kFreeZetaContinuation, DirichletCharacter.LFunction_modOne_eq,
      one_pow, hphase_one] using hHP_char (1 : DirichletCharacter ℂ 1)

-- ============================================================================
-- SECTION 2: UNIFIED PROJECTED NUMBER CIRCLE BRIDGE
-- ============================================================================

private lemma projRat_signedZ_ne_zero (u : ProjRat) :
    (u.q : ℂ) - Complex.I * (u.p : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp at hre him
  exact u.ne_zero ⟨him, hre⟩

private lemma projRatToCircle_re_im (u : ProjRat) :
    (projRatToCircle u).re = (u.cayleyCone.xNum : ℝ) / (u.cayleyCone.norm : ℝ) ∧
    (projRatToCircle u).im = (u.cayleyCone.yNum : ℝ) / (u.cayleyCone.norm : ℝ) ∧
    Complex.normSq (projRatToCircle u) = 1 := by
  have hn_pos : (0 : ℝ) < (u.cayleyCone.norm : ℝ) := by exact_mod_cast projNorm_pos u
  have hpyth : (u.cayleyCone.xNum : ℝ) ^ 2 + (u.cayleyCone.yNum : ℝ) ^ 2 =
      (u.cayleyCone.norm : ℝ) ^ 2 := by
    unfold ProjRat.cayleyCone
    push_cast
    ring
  have hre : (projRatToCircle u).re = (u.cayleyCone.xNum : ℝ) / (u.cayleyCone.norm : ℝ) := by
    unfold projRatToCircle
    rw [← Complex.ofReal_intCast u.cayleyCone.xNum, ← Complex.ofReal_intCast u.cayleyCone.yNum,
      ← Complex.ofReal_intCast u.cayleyCone.norm, Complex.div_ofReal_re]
    simp [Complex.add_re, Complex.mul_re]
  have him : (projRatToCircle u).im = (u.cayleyCone.yNum : ℝ) / (u.cayleyCone.norm : ℝ) := by
    unfold projRatToCircle
    rw [← Complex.ofReal_intCast u.cayleyCone.xNum, ← Complex.ofReal_intCast u.cayleyCone.yNum,
      ← Complex.ofReal_intCast u.cayleyCone.norm, Complex.div_ofReal_im]
    simp [Complex.add_im, Complex.mul_im]
  have hns : Complex.normSq (projRatToCircle u) = 1 := by
    rw [Complex.normSq_apply, hre, him]
    field_simp [hn_pos.ne']
    linarith
  exact ⟨hre, him, hns⟩

/-- **Projected Number Circle ↔ Signed Hilbert-90 Grid Switch ↔ Plücker–Ptolemy Chord Energy:**
    1. For every `u : ProjRat`, `signedHilbert90GridSwitch u.q (-u.p) = projRatToCircle u`;
    2. Anchored on `#151` `lcmAnchorNat m`, every `ProjRat.ofLcmAnchor m r` drives a Hermitian PSD
       `unitaryToeplitzForm`;
    3. Exact Plücker–Ptolemy chord-length squared and insertion-drop energy on `S¹ ⊂ ℂ`. -/
theorem projRat_signedHilbert90_and_plucker_chord_energy_on_circle :
    (∀ u : ProjRat, signedHilbert90GridSwitch u.q (-u.p) = projRatToCircle u) ∧
    (∀ (m N : ℕ) (r : ℤ) (c : ℕ → ℂ),
      signedHilbert90GridSwitch (lcmAnchorNat m : ℤ) (-r) =
        projRatToCircle (ProjRat.ofLcmAnchor m r) ∧
      (unitaryToeplitzForm N (projRatToCircle (ProjRat.ofLcmAnchor m r)) c).im = 0 ∧
      0 ≤ (unitaryToeplitzForm N (projRatToCircle (ProjRat.ofLcmAnchor m r)) c).re) ∧
    (∀ u v : ProjRat,
      Complex.normSq (projRatToCircle u - projRatToCircle v) =
        4 * ((pluckerDet u v : ℝ) ^ 2) / ((u.projNorm : ℝ) * (v.projNorm : ℝ))) ∧
    (∀ u v w : ProjRat,
      Complex.normSq (projRatToCircle u - projRatToCircle w) -
      Complex.normSq (projRatToCircle u - projRatToCircle v) -
      Complex.normSq (projRatToCircle v - projRatToCircle w) =
        8 * (pluckerDet u v : ℝ) * (pluckerDet v w : ℝ) * (projDot u w : ℝ) /
          ((u.projNorm : ℝ) * (v.projNorm : ℝ) * (w.projNorm : ℝ))) := by
  have hsh90 : ∀ u : ProjRat, signedHilbert90GridSwitch u.q (-u.p) = projRatToCircle u := fun u => by
    unfold signedHilbert90GridSwitch projRatToCircle ProjRat.cayleyCone
    have hz : (Topologies.ComplexExtensionTopology.signedComplexGridEmbed u.q (-u.p)) =
        (u.q : ℂ) - Complex.I * (u.p : ℂ) := by
      unfold Topologies.ComplexExtensionTopology.signedComplexGridEmbed
      push_cast; ring
    have hz_ne : (u.q : ℂ) - Complex.I * (u.p : ℂ) ≠ 0 := projRat_signedZ_ne_zero u
    have hn_ne : ((u.q ^ 2 + u.p ^ 2 : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (projNorm_pos u).ne'
    have hconj : starRingEnd ℂ ((u.q : ℂ) - Complex.I * (u.p : ℂ)) =
        (u.q : ℂ) + Complex.I * (u.p : ℂ) := by
      simp [Complex.conj_I]
    rw [hz, hconj, div_eq_div_iff hz_ne hn_ne]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf
    rw [hI2]
    ring
  have hchord : ∀ u v : ProjRat,
      Complex.normSq (projRatToCircle u - projRatToCircle v) =
        4 * ((pluckerDet u v : ℝ) ^ 2) / ((u.projNorm : ℝ) * (v.projNorm : ℝ)) := fun u v => by
    obtain ⟨hur, hui, huns⟩ := projRatToCircle_re_im u
    obtain ⟨hvr, hvi, hvns⟩ := projRatToCircle_re_im v
    have hu_pos : (0 : ℝ) < (u.projNorm : ℝ) := by exact_mod_cast projNorm_pos u
    have hv_pos : (0 : ℝ) < (v.projNorm : ℝ) := by exact_mod_cast projNorm_pos v
    have hsub : Complex.normSq (projRatToCircle u - projRatToCircle v) =
        Complex.normSq (projRatToCircle u) + Complex.normSq (projRatToCircle v) -
          2 * ((projRatToCircle u).re * (projRatToCircle v).re +
            (projRatToCircle u).im * (projRatToCircle v).im) := by
      rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]
      ring
    rw [hsub, huns, hvns, hur, hui, hvr, hvi]
    have hnu : (u.cayleyCone.norm : ℝ) = (u.projNorm : ℝ) := rfl
    have hnv : (v.cayleyCone.norm : ℝ) = (v.projNorm : ℝ) := rfl
    rw [hnu, hnv]
    field_simp [hu_pos.ne', hv_pos.ne']
    unfold ProjRat.cayleyCone ProjRat.projNorm pluckerDet
    push_cast
    ring
  refine ⟨hsh90, fun m N r c => ?_, hchord, fun u v w => ?_⟩
  · have h_eq : signedHilbert90GridSwitch (lcmAnchorNat m : ℤ) (-r) =
        projRatToCircle (ProjRat.ofLcmAnchor m r) := hsh90 (ProjRat.ofLcmAnchor m r)
    have hlcm_pos : 0 < lcmAnchorNat m := lcmAnchorNat_pos m
    have hne : ((lcmAnchorNat m : ℤ) ≠ 0 ∨ -r ≠ 0) :=
      Or.inl (Int.natCast_pos.mpr hlcm_pos).ne'
    have hpsd := (hilbert90_and_burau_unitary_toeplitz_psd N c).2.1 (lcmAnchorNat m : ℤ) (-r) hne
    rw [h_eq] at hpsd
    exact ⟨h_eq, hpsd.1, hpsd.2⟩
  · have hu_pos : (0 : ℝ) < (u.projNorm : ℝ) := by exact_mod_cast projNorm_pos u
    have hv_pos : (0 : ℝ) < (v.projNorm : ℝ) := by exact_mod_cast projNorm_pos v
    have hw_pos : (0 : ℝ) < (w.projNorm : ℝ) := by exact_mod_cast projNorm_pos w
    rw [hchord u w, hchord u v, hchord v w]
    have hid : (4 * (pluckerDet u w : ℝ) ^ 2 * (v.projNorm : ℝ) -
        4 * (pluckerDet u v : ℝ) ^ 2 * (w.projNorm : ℝ) -
        4 * (pluckerDet v w : ℝ) ^ 2 * (u.projNorm : ℝ)) =
        8 * (pluckerDet u v : ℝ) * (pluckerDet v w : ℝ) * (projDot u w : ℝ) := by
      exact_mod_cast projRat_insertion_drop_identity u v w
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    nlinarith [hid]

/-- **Unified `#085` `kRootTowerGridLift` ↔ `ProjRat` ↔ `bangZeroCircleSwitch` ↔ `kFreeLFunctionContinuation`:**
    1. Identifies every discrete `(t_wave, r_slot)` grid point under `hilbert90GridUnit` and `#085`
       `kRootTowerGridLift` with `projRatToCircle`, landing at `k = 1` on `Re(s) = 1/2`;
    2. For all `m ≥ 3`, certifies nonvanishing of `L(m·s₁, χ^m)` and `kFreeLFunctionContinuation`
       zero equivalence right at the projected circle critical-line points `s₁`;
    3. Couples `#085` `bangZeroCircleSwitch` on `#126` `IsKLike r n` (`r ≥ 2`), swapping the first
       LPF prime owner `+peelPrime n 0` with `-(peelCofactor n 1)` while fixing the Negative
       PseudoPrime poles `±i·√n`. -/
theorem unified_projectedCircle_kRootTower_bangZero_and_allK_bridge
    {k t_wave r_slot : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t_wave) :
    let u : ProjRat := ⟨-(r_slot : ℤ), (t_wave : ℤ), fun h => by
      have ht0 : (t_wave : ℤ) ≠ 0 := Int.natCast_pos.mpr ht |>.ne'
      exact ht0 h.2⟩
    hilbert90GridUnit t_wave r_slot = projRatToCircle u ∧
    kRootTowerGridLift k t_wave r_slot = ((k : ℂ) - 1) + (k : ℂ) * projRatToCircle u ∧
    mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
      (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ))) ∧
    (∀ {N m : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), 3 ≤ m →
      let s₁ := mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)
      s₁.re = 1 / 2 ∧
      DirichletCharacter.LFunction (χ ^ m) ((m : ℂ) * s₁) ≠ 0 ∧
      (DirichletCharacter.LFunction χ s₁ = 0 ↔ kFreeLFunctionContinuation χ m s₁ = 0)) ∧
    (∀ r n : ℕ, 2 ≤ r → IsKLike r n →
      bangZeroCircleSwitch (Real.sqrt (n : ℝ)) (peelPrime n 0 : ℂ) =
        -((peelCofactor n 1 : ℕ) : ℂ) ∧
      bangZeroCircleSwitch (Real.sqrt (n : ℝ)) (Complex.I * (Real.sqrt (n : ℝ) : ℂ)) =
        Complex.I * (Real.sqrt (n : ℝ) : ℂ)) := by
  dsimp only
  set u : ProjRat := ⟨-(r_slot : ℤ), (t_wave : ℤ), fun h => by
    have ht0 : (t_wave : ℤ) ≠ 0 := Int.natCast_pos.mpr ht |>.ne'
    exact ht0 h.2⟩
  have hh90 : hilbert90GridUnit t_wave r_slot = projRatToCircle u := by
    rw [← Operations.ReciprocityRules.ComplexReciprocalRules.signedHilbert90GridSwitch_compat_nat]
    have hneg : (r_slot : ℤ) = -(-(r_slot : ℤ)) := by ring
    conv_lhs => rw [hneg]
    exact projRat_signedHilbert90_and_plucker_chord_energy_on_circle.1 u
  have hlift : kRootTowerGridLift k t_wave r_slot =
      ((k : ℂ) - 1) + (k : ℂ) * projRatToCircle u := by
    unfold kRootTowerGridLift; rw [hh90]
  have hinv := (Operations.ReciprocityRules.ComplexReciprocalRules.kRootTowerGridLift_maps_to_evenRoot_line
    hk ht (r_slot := r_slot)).2
  refine ⟨hh90, hlift, hinv, ?_, ?_⟩
  · intro N _ m χ hm3
    set s₁ := mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)
    have hinv1 := (Operations.ReciprocityRules.ComplexReciprocalRules.kRootTowerGridLift_maps_to_evenRoot_line
      (le_rfl : 1 ≤ 1) ht (r_slot := r_slot)).2
    have hs₁_re : s₁.re = 1 / 2 := by
      dsimp only [s₁]; rw [hinv1]
      have hdiv : ((r_slot : ℂ) / (2 * ((1 : ℕ) : ℂ) * (t_wave : ℂ))) =
          (((r_slot : ℝ) / (2 * (t_wave : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv]
      simp only [Nat.cast_one, mul_one, one_div, Complex.add_re, Complex.inv_re,
        Complex.re_ofNat, Complex.normSq_ofNat, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul]
      norm_num
    have hiso := (allK_absorber_rightHalfStrip_and_kGe3_criticalLine χ).2 hm3 hs₁_re.ge
    exact ⟨hs₁_re, hiso.2.2.2.1, hiso.2.2.2.2⟩
  · intro r n hr hK
    have hc2 : 2 ≤ peelCofactor n 0 := by
      change 2 ≤ n
      by_contra hlt
      have hn1 : n = 1 := le_antisymm (Nat.le_of_not_lt hlt) hK.1
      have hbo1 : ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega 1 = 0 := by
        unfold ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
        have hsup : ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport 1 = ∅ := by
          ext p
          simp only [ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff le_rfl,
            Finset.notMem_empty, iff_false]
          rintro ⟨hp, hdvd⟩
          exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
        rw [hsup, Finset.sum_empty]
      have hbo_eq := hK.2
      rw [hn1, hbo1] at hbo_eq
      linarith
    have hstep := peelCofactor_step_exact hc2
    have hfac : peelPrime n 0 * peelCofactor n 1 = n := hstep.2.1
    have hc1_pos : 0 < peelCofactor n 1 := by
      by_contra h0
      have hc10 : peelCofactor n 1 = 0 := Nat.eq_zero_of_not_pos h0
      rw [hc10, mul_zero] at hfac
      linarith [hK.1]
    have hsw := (Operations.ReciprocityRules.ComplexReciprocalRules.bangZeroCircleSwitch_pven_owner_to_neg_cofactor
      hstep.1.pos hc1_pos hfac).1
    have hsq_pole : (Complex.I * (Real.sqrt (n : ℝ) : ℂ)) ^ 2 = -((Real.sqrt (n : ℝ) : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hK.1
    have hpole_ne : Complex.I * (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne')
    have hfix := (bangZeroCircleSwitch_fixed_iff_neg_sq_absorber hpole_ne).mpr hsq_pole
    exact ⟨hsw, hfix⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.DeterministicExactSpecies14AndProjectedCircleBridge
