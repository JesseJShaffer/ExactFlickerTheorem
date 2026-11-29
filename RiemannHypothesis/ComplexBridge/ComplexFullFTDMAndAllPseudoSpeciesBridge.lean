module

public import Topologies.EuclideanFractionSignatures
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import PrimePulseGenerator.SquareOnsetWaveSumBridge
public import FlickerWaveform.EuclideanAnchorBridge
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
public import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
public import RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
public import RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge

@[expose] public section

open Complex Filter
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt)
open ExactFlickerTheorem.Topologies.ModularTopologies (unitResidueFinset)
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology (gaussIntToComplex)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset mem_derivedGeneratorFinset_iff_prime)
open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator (UnifiedPrimeCarrier)
open ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions
  (pseudoModelAEulerProduct pseudoModelBEulerProduct)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (primorialAnchor nativePrimeAt nativePrimeAt_prime)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep pnPlusOne_survivor_card_evolution pnPlusOne_square_onset_lucas_jump
   pnPlusOne_square_frontier_certifies_primes)
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions
  (fibExec fibExec_cassini_int)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (PrimorialStageSpec runPrimorialTower primorialBurauStage_tower_and_cyclic_energy_laws)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
  (burauHead3Channel3)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
  (chi4BurauParam)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
  (OFMLighthouseRegime classifyOFMChannelRegime FTDMWindowDeconstruction
   buildFTDMWindowDeconstruction)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (mkSignedGaussRSC evalGaussRSC_mkSignedGaussRSC burauHead3Channel3_iter_four_chi4)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
  (shadowBombQuad fwdDiff1 shadowBombQuad_finite_differences fibGear_cassini_and_shell_pssq_cap)
open ExactFlickerTheorem.ExactSpecies.SignedPseudoRSC_AbsorberBridge (evalGaussRSC)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  (finiteEulerChannel globalOddSquareBackbone globalOddSquareBackbone_ne_zero_and_zero_isolation)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (screenedWaveBlock signedLighthouseWaveBlock
   screenedWaveBlock_summable_of_neg_one_lt_re signedLighthouseWaveBlock_summable_of_pos_re)

/-!
# Module `#158` — `RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge`

Quarantined Stage 10 (`ComplexBridge`, `quarantined_rc = true`) complex bridge unifying:
1. All `9` `PseudoSpecies9` exponential-offset Euler channels (`PS_UNIT`, `PS_PA`, `PS_PB`,
   `PS_SQ`, `PS_C`, `PS_P_SQ`, `PS_P_C`, `PS_SQ_C`, `PS_P_SQ_C`) + `#028` Model A/B ranks
   in `ComplexPseudoSpecies9Bundle` (generalizing `#141` beyond `-T^2`);
2. Full `#059` `FTDMWindowDeconstruction` complex Dirichlet splitting & `#151` `primorialAnchor`
   Square-Cutoff Lighthouse regime classification;
3. Complex transport of `#154` 3-channel `GaussInt` Timing Burau 4-beat supercycle, `#156` Offset
   Shadow Bomb `Δ^3 = 0`, and `#044` Fibonacci Cassini invariants.
-/

-- ============================================================================
-- SECTION 1: ALL-9 `PseudoSpecies9` COMPLEX EULER BUNDLE & MODEL A/B
-- ============================================================================

/-- Complete all-9 `PseudoSpecies9` complex local Euler bundle + Model A / Model B specializations. -/
structure ComplexPseudoSpecies9Bundle where
  psUnit : ℂ
  psPA : ℂ
  psPB : ℂ
  psSQ : ℂ
  psC : ℂ
  psPSQ : ℂ
  psPC : ℂ
  psSQC : ℂ
  psPSQC : ℂ
  totalEuler : ℂ
  modelAEuler : ℂ → ℂ
  modelBEuler : ℂ → ℂ

/-- Constructs `ComplexPseudoSpecies9Bundle` over finite prime support `S`, phase mask `phase`,
    complex point `s`, and amplitude horizon `B_max`. -/
noncomputable def complexLocalPseudoSpeciesBundle
    (S : Finset ℕ) (phase : ℕ → ℂ) (s : ℂ) (B_max : ℕ) :
    ComplexPseudoSpecies9Bundle :=
  let z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
  let L : ℕ → ℂ := fun p => z p
  let Q : ℕ → ℂ := fun p => (z p) ^ 2 * (1 - (z p) ^ 2)⁻¹
  let C0 : ℕ → ℂ := fun p => (z p) ^ 3
  let SC : ℕ → ℂ := fun p => (z p) ^ 5 * (1 - (z p) ^ 2)⁻¹
  let H_L := ∏ p ∈ S, (1 + L p)
  let H_Q := ∏ p ∈ S, (1 + Q p)
  let H_C0 := ∏ p ∈ S, (1 + C0 p)
  let H_LQ := ∏ p ∈ S, (1 + L p + Q p)
  let H_LC := ∏ p ∈ S, (1 + L p + C0 p)
  let H_QC := ∏ p ∈ S, (1 + Q p + C0 p + SC p)
  let H_all := ∏ p ∈ S, (1 + L p + Q p + C0 p + SC p)
  let psPA := ∑ p ∈ S, L p
  { psUnit := 1
    psPA := psPA
    psPB := H_L - 1 - psPA
    psSQ := H_Q - 1
    psC := H_C0 - 1
    psPSQ := H_LQ - H_L - H_Q + 1
    psPC := H_LC - H_L - H_C0 + 1
    psSQC := H_QC - H_Q - H_C0 + 1
    psPSQC := H_all - H_LQ - H_LC - H_QC + H_L + H_Q + H_C0 - 1
    totalEuler := H_all
    modelAEuler := fun r => Polynomial.eval r (pseudoModelAEulerProduct S z B_max)
    modelBEuler := fun r => Polynomial.eval r (pseudoModelBEulerProduct S z B_max) }

private theorem norm_natCast_cpow_neg_lt_one_local {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 1 < p)
  rw [Complex.norm_natCast_cpow_of_pos (by linarith : 0 < p), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)

private theorem one_sub_ne_zero_of_norm_lt {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have heq : w = 1 := (sub_eq_zero.mp h0).symm
  rw [heq, norm_one] at hw
  linarith

/-- **Exact 9-Channel Partition & Euler Product Sum for `ComplexPseudoSpecies9Bundle`:**
    Across all `9` `PseudoSpecies9` channels (`PS_UNIT` .. `PS_P_SQ_C`), their sum recovers
    `∏_{p ∈ S} (1 - phase p * p^(-s))⁻¹` unconditionally on `Re(s) > 0` (`‖phase p‖ ≤ 1`). -/
theorem complexLocalPseudoSpeciesBundle_nine_sum_eq_total
    (S : Finset ℕ) (phase : ℕ → ℂ) {s : ℂ} (B_max : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (h_unit : ∀ p ∈ S, ‖phase p‖ ≤ 1)
    (hs : 0 < s.re) :
    let B := complexLocalPseudoSpeciesBundle S phase s B_max
    B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC +
      B.psPSQ + B.psPC + B.psSQC + B.psPSQC = B.totalEuler ∧
    B.totalEuler = ∏ p ∈ S, (1 - phase p * (p : ℂ) ^ (-s))⁻¹ := by
  dsimp only [complexLocalPseudoSpeciesBundle]
  refine ⟨by ring, ?_⟩
  refine Finset.prod_congr rfl fun p hp => ?_
  set w : ℂ := phase p * (p : ℂ) ^ (-s)
  have hw_lt : ‖w‖ < 1 := by
    have h1 := norm_natCast_cpow_neg_lt_one_local (hS p hp).two_le hs
    have h2 := h_unit p hp
    calc ‖w‖ = ‖phase p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ < 1 := by linarith
  have hw2_lt : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg w]
  have h1 : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt hw_lt
  have h2 : 1 - w ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt hw2_lt
  field_simp [h1, h2]
  ring

/-- **Model B Complex Specializations (`r = 1` Full Kernel vs. `r = -1` Squarefree Reflection):** -/
theorem complexLocalPseudoSpeciesBundle_modelB_specializations
    (S : Finset ℕ) (phase : ℕ → ℂ) (s : ℂ) (B_max : ℕ) (r : ℂ) :
    let B := complexLocalPseudoSpeciesBundle S phase s B_max
    let z : ℕ → ℂ := fun p => phase p * (p : ℂ) ^ (-s)
    let E_fun : ℂ → ℂ := fun u => ∏ p ∈ S, (1 + u * z p)
    let Z_ker : ℂ → ℂ := fun u =>
      ∏ p ∈ S,
        ((∑ m ∈ Finset.range (B_max + 1), (z p) ^ (2 * m)) +
          (∑ m ∈ Finset.range (B_max + 2), (z p) ^ (2 * m + 1)) * u)
    B.modelBEuler r = (1 - r) * E_fun r + r * Z_ker r ∧
    B.modelBEuler 1 = Z_ker 1 ∧
    B.modelBEuler (-1) = 2 * E_fun (-1) - Z_ker (-1) := by
  dsimp only [complexLocalPseudoSpeciesBundle, pseudoModelBEulerProduct]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_one, Polynomial.eval_C]
  have hE : ∀ u : ℂ,
      (∏ p ∈ S, (1 + phase p * (p : ℂ) ^ (-s) * u)) =
        ∏ p ∈ S, (1 + u * (phase p * (p : ℂ) ^ (-s))) := fun u =>
    Finset.prod_congr rfl fun p _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hE r]; ring
  · rw [hE 1]; ring
  · rw [hE (-1)]; ring

/-- **General Complex Pushforward of Signed Gaussian RSC (`#154` generalizing `#141`):**
    Maps `mkSignedGaussRSC x orientPos` to `(x : ℂ)` via `#015` `gaussIntToComplex` for all `x ≠ 0`. -/
theorem complex_mkSignedGaussRSC_eq {x : ℤ} (hx : x ≠ 0) (orientPos : Bool) :
    gaussIntToComplex (evalGaussRSC (mkSignedGaussRSC x orientPos)) = (x : ℂ) := by
  rw [evalGaussRSC_mkSignedGaussRSC hx orientPos]
  unfold gaussIntToComplex
  simp

-- ============================================================================
-- SECTION 2: FTDM LIGHTHOUSE, `#151` PRIMORIAL ANCHOR & NEWTON/BURAU IN `ℂ`
-- ============================================================================

/-- **Complete `#059` FTDM Window Deconstruction Dirichlet Sum Partition in `ℂ`:**
    Splits any finite weighted Dirichlet sum `∑_{n ∈ W} w n * n^(-s)` cleanly across `#059`'s five
    disjoint channels (`units`, `primesPA`, `chain2PseudoSq`, `chain3CubeAbsorbers`, `lpfResidual`). -/
theorem ftdm_window_deconstruction_complex_dirichlet_sum
    (W : Finset ℕ) (w : ℕ → ℂ) (s : ℂ) :
    let D := buildFTDMWindowDeconstruction W
    (∑ n ∈ D.units, w n * (n : ℂ) ^ (-s)) +
    (∑ n ∈ D.primesPA, w n * (n : ℂ) ^ (-s)) +
    (∑ n ∈ D.chain2PseudoSq, w n * (n : ℂ) ^ (-s)) +
    (∑ n ∈ D.chain3CubeAbsorbers, w n * (n : ℂ) ^ (-s)) +
    (∑ n ∈ D.lpfResidualComposites, w n * (n : ℂ) ^ (-s)) =
      ∑ n ∈ W, w n * (n : ℂ) ^ (-s) := by
  dsimp only
  set D := buildFTDMWindowDeconstruction W
  have hdisj_pc : Disjoint D.primesPA D.chain2PseudoSq := by
    refine Finset.disjoint_left.mpr fun n hp hc => ?_
    rw [D.h_primesPA] at hp
    rw [D.h_chain2PseudoSq] at hc
    exact FTDM_Orthogonal_WaveModulator.FTDMWaveform.not_both_PA_and_PS_SQ n
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hc).2.2
  have hdisj_other : Disjoint (D.primesPA ∪ D.chain2PseudoSq) D.otherComposites := by
    refine Finset.disjoint_left.mpr fun n hpc ho => ?_
    rw [D.h_other_eq] at ho
    rcases Finset.mem_union.mp ho with h3 | hl
    · rw [D.h_chain3Cube] at h3
      obtain ⟨_, _, hpa, hps, _⟩ := Finset.mem_filter.mp h3
      rcases Finset.mem_union.mp hpc with hp | hc
      · rw [D.h_primesPA] at hp; exact hpa (Finset.mem_filter.mp hp).2
      · rw [D.h_chain2PseudoSq] at hc; exact hps (Finset.mem_filter.mp hc).2.2
    · rw [D.h_lpfResidual] at hl
      obtain ⟨_, _, hpa, hps, _⟩ := Finset.mem_filter.mp hl
      rcases Finset.mem_union.mp hpc with hp | hc
      · rw [D.h_primesPA] at hp; exact hpa (Finset.mem_filter.mp hp).2
      · rw [D.h_chain2PseudoSq] at hc; exact hps (Finset.mem_filter.mp hc).2.2
  have hdisj_u : Disjoint D.units ((D.primesPA ∪ D.chain2PseudoSq) ∪ D.otherComposites) := by
    refine Finset.disjoint_left.mpr fun n hu hrest => ?_
    rw [D.h_units] at hu
    have hn1 : n ≤ 1 := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_union.mp hrest with hpc | ho
    · rcases Finset.mem_union.mp hpc with hp | hc
      · rw [D.h_primesPA] at hp
        have hpa := (Finset.mem_filter.mp hp).2
        rcases n with _ | _ | k
        · have : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 0 = .UNIT := rfl
          rw [this] at hpa; cases hpa
        · have : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 1 = .UNIT := rfl
          rw [this] at hpa; cases hpa
        · linarith
      · rw [D.h_chain2PseudoSq] at hc
        have h2 := (Finset.mem_filter.mp hc).2.1; linarith
    · rw [D.h_other_eq] at ho
      rcases Finset.mem_union.mp ho with h3 | hl
      · rw [D.h_chain3Cube] at h3; linarith [(Finset.mem_filter.mp h3).2.1]
      · rw [D.h_lpfResidual] at hl; linarith [(Finset.mem_filter.mp hl).2.1]
  conv_rhs =>
    rw [← D.h_union, Finset.sum_union hdisj_u, Finset.sum_union hdisj_other,
      Finset.sum_union hdisj_pc, D.h_other_eq, Finset.sum_union D.h_disj_chain3_res]
  ring

private theorem three_le_primorialAnchor_prod : ∀ {m : ℕ}, 2 ≤ m → 3 ≤ primorialAnchor.prod m
  | 0, hm => by exfalso; linarith
  | 1, hm => by exfalso; linarith
  | 2, _ => by
      have h0 : 2 ≤ nativePrimeAt 0 := (nativePrimeAt_prime 0).two_le
      have h1 : 2 ≤ nativePrimeAt 1 := (nativePrimeAt_prime 1).two_le
      change 3 ≤ ((1 * (nativePrimeAt 0) ^ 1) * (nativePrimeAt 1) ^ 1)
      nlinarith
  | k + 3, _ => by
      have ih : 3 ≤ primorialAnchor.prod (k + 2) := three_le_primorialAnchor_prod (by linarith)
      have hf : 1 ≤ primorialAnchor.factor (k + 3) := primorialAnchor.hpos (k + 3)
      change 3 ≤ primorialAnchor.prod (k + 2) * primorialAnchor.factor (k + 3)
      nlinarith

/-- Deterministic `ComplexPseudoSpecies9Bundle` driven by `derivedGeneratorFinset cut` (`#020`). -/
noncomputable def deterministicPseudoSpeciesBundle
    (cut : ℕ) (phase : ℕ → ℂ) (s : ℂ) (B_max : ℕ) :
    ComplexPseudoSpecies9Bundle :=
  complexLocalPseudoSpeciesBundle (derivedGeneratorFinset cut) phase s B_max

/-- **Deterministic Generator `PseudoSpecies9` Euler Limit & `#120` Backbone Discharge (`ESB-03`):**
    Binds all 9 `PseudoSpecies9` channels to `derivedGeneratorFinset cut`, proves convergence
    as `cut → ∞` to `DirichletCharacter.LFunction χ s` and `riemannZeta s` on `1 < Re(s)`,
    and isolates zeros modulo `#120`'s pole-free `globalOddSquareBackbone s ≠ 0`. -/
theorem deterministicPseudoSpeciesBundle_nine_sum_and_euler_limit
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) (B_max : ℕ) :
    (∀ cut : ℕ,
      let B := deterministicPseudoSpeciesBundle cut (fun p => χ (p : ℕ)) s B_max
      B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC +
        B.psPSQ + B.psPC + B.psSQC + B.psPSQC = B.totalEuler ∧
      B.totalEuler =
        ∏ p ∈ derivedGeneratorFinset cut, (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))⁻¹) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicPseudoSpeciesBundle cut (fun p => χ (p : ℕ)) s B_max).totalEuler)
      Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) ∧
    Filter.Tendsto
      (fun cut : ℕ => (deterministicPseudoSpeciesBundle cut (fun _ => 1) s B_max).totalEuler)
      Filter.atTop (nhds (riemannZeta s)) ∧
    globalOddSquareBackbone s ≠ 0 ∧
    (DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.LFunction χ s / globalOddSquareBackbone s = 0) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h9 : ∀ cut : ℕ,
      let B := deterministicPseudoSpeciesBundle cut (fun p => χ (p : ℕ)) s B_max
      B.psUnit + B.psPA + B.psPB + B.psSQ + B.psC +
        B.psPSQ + B.psPC + B.psSQC + B.psPSQC = B.totalEuler ∧
      B.totalEuler =
        ∏ p ∈ derivedGeneratorFinset cut, (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))⁻¹ := fun cut => by
    exact complexLocalPseudoSpeciesBundle_nine_sum_eq_total (derivedGeneratorFinset cut)
      (fun p => χ (p : ℕ)) B_max
      (fun p hp => (mem_derivedGeneratorFinset_iff_prime.mp hp).2)
      (fun p _ => χ.norm_le_one (p : ZMod N)) hs0
  have h_cof : Filter.Tendsto (fun cut : ℕ => (derivedGeneratorFinset cut).subtype Nat.Prime)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    refine ⟨T.sup (fun p => (p : ℕ)), fun cut hcut p hpT => ?_⟩
    rw [Finset.mem_subtype]
    exact mem_derivedGeneratorFinset_iff_prime.mpr ⟨(Finset.le_sup hpT).trans hcut, p.prop⟩
  have hL_prod :
      HasProd (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-s))⁻¹)
        (DirichletCharacter.LFunction χ s) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  have hL_tend :
      Filter.Tendsto
        (fun cut : ℕ =>
          (deterministicPseudoSpeciesBundle cut (fun p => χ (p : ℕ)) s B_max).totalEuler)
        Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) := by
    refine (hL_prod.comp h_cof).congr fun cut => ?_
    dsimp only [Function.comp_apply]
    rw [(h9 cut).2]
    refine Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, (mem_derivedGeneratorFinset_iff_prime.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩
  have hZ_prod :
      HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs
  have hZ_tend :
      Filter.Tendsto
        (fun cut : ℕ => (deterministicPseudoSpeciesBundle cut (fun _ => 1) s B_max).totalEuler)
        Filter.atTop (nhds (riemannZeta s)) := by
    refine (hZ_prod.comp h_cof).congr fun cut => ?_
    have h9z := complexLocalPseudoSpeciesBundle_nine_sum_eq_total (derivedGeneratorFinset cut)
      (fun _ => (1 : ℂ)) B_max
      (fun p hp => (mem_derivedGeneratorFinset_iff_prime.mp hp).2)
      (fun _ _ => by simp) hs0
    dsimp only [Function.comp_apply, deterministicPseudoSpeciesBundle]
    rw [h9z.2]
    refine Finset.prod_bij (fun (p : Nat.Primes) _ => (p : ℕ)) ?_ ?_ ?_ (fun _ _ => by simp)
    · intro p hp; exact Finset.mem_subtype.mp hp
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      exact ⟨⟨p, (mem_derivedGeneratorFinset_iff_prime.mp hp).2⟩, Finset.mem_subtype.mpr hp, rfl⟩
  have hs_half : (1 / 2 : ℝ) ≤ s.re := by linarith
  have hs_ne : s ≠ (1 / 2 : ℂ) := fun h => by
    have hre := congrArg Complex.re h
    simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat] at hre
    norm_num at hre
    linarith
  obtain ⟨hbb_ne, hbb_iff⟩ := globalOddSquareBackbone_ne_zero_and_zero_isolation
    (L_val := DirichletCharacter.LFunction χ s)
    (H_factor := DirichletCharacter.LFunction χ s / globalOddSquareBackbone s) hs_half hs_ne
    (by
      have hne0 := (globalOddSquareBackbone_ne_zero_and_zero_isolation (L_val := 0) (H_factor := 0)
        hs_half hs_ne (by ring)).1
      exact (div_mul_cancel₀ _ hne0).symm)
  exact ⟨h9, hL_tend, hZ_tend, hbb_ne, hbb_iff⟩

/-- **Timing Burau Primorial Tower & `P_{n+1}` Square-Frontier Complex Bridge (`ESB-03`):**
    Connects `PnPlusOneEvolutionStep` survivors directly to `UnifiedPrimeCarrier`,
    `derivedGeneratorFinset`, and `FTDMWindowDeconstruction.primesPA`, while transporting
    the unbounded `runPrimorialTower` span law and Lucas square-onset step into `ℂ`. -/
theorem burauPrimorialTower_and_pnPlusOne_squareFrontier_complex_bridge
    (E : PnPlusOneEvolutionStep)
    (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
    (t : ℤ) (stages : List PrimorialStageSpec) (ds : List ℤ) (W : Finset ℕ) :
    (∀ u : ℕ, u ∈ unitResidueFinset (E.p_next * E.W_n) → 2 ≤ u → u < E.p_after * E.p_after →
      u ∈ UnifiedPrimeCarrier ∧
      u ∈ derivedGeneratorFinset (E.p_after * E.p_after - 1) ∧
      (u ∈ W → u ∈ (buildFTDMWindowDeconstruction W).primesPA)) ∧
    (((runPrimorialTower t stages ds).sum : ℤ) : ℂ) =
      ((stages.map (fun st => (st.q : ℤ))).prod : ℂ) * ((ds.sum : ℤ) : ℂ) ∧
    (((E.p_after * E.p_after - E.p_next * E.p_next : ℕ) : ℂ) =
      ((E.p_after - E.p_next : ℕ) : ℂ) * ((E.p_next + E.p_after : ℕ) : ℂ)) ∧
    (((unitResidueFinset (E.p_next * E.W_n)).card : ℂ) =
      ((E.p_next - 1 : ℕ) : ℂ) * ((unitResidueFinset E.W_n).card : ℂ)) := by
  refine ⟨fun u hu hu2 hu_sq => ?_, ?_, ?_, ?_⟩
  · have hpr : Nat.Prime u := pnPlusOne_square_frontier_certifies_primes E h_all_le hu hu2 hu_sq
    have hmem_gen : u ∈ derivedGeneratorFinset (E.p_after * E.p_after - 1) :=
      mem_derivedGeneratorFinset_iff_prime.mpr ⟨Nat.le_pred_of_lt hu_sq, hpr⟩
    refine ⟨hpr, hmem_gen, fun huW => ?_⟩
    rw [(buildFTDMWindowDeconstruction W).h_primesPA]
    exact Finset.mem_filter.mpr ⟨huW,
      (FlickerWaveform.ExactSpeciesBridge.exactSpeciesOf_eq_PA_iff_prime hu2).mpr hpr⟩
  · have hsum := (primorialBurauStage_tower_and_cyclic_energy_laws t 1 [] [] stages 0 0 0 ds []).2.2.2.2.1
    rw [hsum, Int.cast_mul]
  · rw [pnPlusOne_square_onset_lucas_jump E, Nat.cast_mul]
  · rw [pnPlusOne_survivor_card_evolution E, Nat.cast_mul]

/-- **Primorial Anchor `#151` Screened Lighthouse & Convergent Wave-Tail Decomposition (`ESB-02`):**
    Proves `#121` absolute summability and exact finite-prefix `J` Spine + convergent Wave-Tail
    splitting for both the quadrupole `screenedWaveBlock` and anti-symmetric signed
    `signedLighthouseWaveBlock` channels on `W = primorialAnchor.prod m` (`2 ≤ m`),
    alongside exact Square-Cutoff OFM regime classification. -/
theorem ofm_primorial_lighthouse_screened_block
    {m : ℕ} (hm : 2 ≤ m) (J X_hi p : ℕ) (χ : ℕ → ℤ)
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m),
      χ (primorialAnchor.prod m - u) = -χ u)
    {s : ℂ} (hs : 0 < s.re) :
    let W := primorialAnchor.prod m
    3 ≤ W ∧
    Summable (fun j : ℕ => ‖screenedWaveBlock W (j + 1) s‖) ∧
    (∑' j : ℕ, screenedWaveBlock W (j + 1) s) =
      (∑ j ∈ Finset.range J, screenedWaveBlock W (j + 1) s) +
        (∑' j : ℕ, screenedWaveBlock W (J + j + 1) s) ∧
    Summable (fun j : ℕ => ‖signedLighthouseWaveBlock W (j + 1) χ s‖) ∧
    (∑' j : ℕ, signedLighthouseWaveBlock W (j + 1) χ s) =
      (∑ j ∈ Finset.range J, signedLighthouseWaveBlock W (j + 1) χ s) +
        (∑' j : ℕ, signedLighthouseWaveBlock W (J + j + 1) χ s) ∧
    (p ∣ W → classifyOFMChannelRegime W X_hi p = .LowerLocked) ∧
    (¬ (p ∣ W) → p ≤ isqrtExec X_hi → classifyOFMChannelRegime W X_hi p = .HardMiddlePulse) ∧
    (¬ (p ∣ W) → isqrtExec X_hi < p → classifyOFMChannelRegime W X_hi p = .UpperQuotientShear) := by
  dsimp only
  set W := primorialAnchor.prod m
  have hW3 : 3 ≤ W := three_le_primorialAnchor_prod hm
  have hs_m1 : -1 < s.re := by linarith
  have hsum_scr_norm : Summable (fun j : ℕ => ‖screenedWaveBlock W (j + 1) s‖) :=
    screenedWaveBlock_summable_of_neg_one_lt_re hW3 hs_m1
  have hsum_sig_norm : Summable (fun j : ℕ => ‖signedLighthouseWaveBlock W (j + 1) χ s‖) :=
    signedLighthouseWaveBlock_summable_of_pos_re hW3 h_anti hs
  have hsum_scr : Summable (fun j : ℕ => screenedWaveBlock W (j + 1) s) :=
    hsum_scr_norm.of_norm
  have hsum_sig : Summable (fun j : ℕ => signedLighthouseWaveBlock W (j + 1) χ s) :=
    hsum_sig_norm.of_norm
  refine ⟨hW3, hsum_scr_norm, ?_, hsum_sig_norm, ?_,
    fun hdvd => ?_, fun hnd hp => ?_, fun hnd hp => ?_⟩
  · have hsplit := hsum_scr.sum_add_tsum_nat_add J
    refine hsplit.symm.trans ?_
    congr 1
    refine tsum_congr fun j => ?_
    congr 1; ring
  · have hsplit := hsum_sig.sum_add_tsum_nat_add J
    refine hsplit.symm.trans ?_
    congr 1
    refine tsum_congr fun j => ?_
    congr 1; ring
  · unfold classifyOFMChannelRegime; rw [ite_eq_left hdvd]
  · unfold classifyOFMChannelRegime; rw [ite_eq_right hnd, ite_eq_left hp]
  · unfold classifyOFMChannelRegime; rw [ite_eq_right hnd, ite_eq_right (Nat.not_le_of_gt hp)]

/-- **Complex Transport of 3-Channel `GaussInt` Burau Supercycle, Shadow Bomb `Δ^3 = 0`, & Cassini:** -/
theorem complex_burau_channel3_and_newton_bomb_transport
    {p : ℕ} (hodd : p % 2 = 1) (ds : List (GaussInt × GaussInt × GaussInt))
    (D W r j : ℤ) (n : ℕ) :
    ((burauHead3Channel3 (chi4BurauParam p))^[4] ds).map
      (fun tr => (gaussIntToComplex tr.1, gaussIntToComplex tr.2.1, gaussIntToComplex tr.2.2)) =
    ds.map
      (fun tr => (gaussIntToComplex tr.1, gaussIntToComplex tr.2.1, gaussIntToComplex tr.2.2)) ∧
    ((fwdDiff1 (fwdDiff1 (fwdDiff1 (shadowBombQuad D W r))) j : ℤ) : ℂ) = 0 ∧
    (((fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 : ℤ) : ℂ) =
      (-1 : ℂ) ^ (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [burauHead3Channel3_iter_four_chi4 hodd ds]
  · rw [(shadowBombQuad_finite_differences D W r j).2.2, Int.cast_zero]
  · rw [fibExec_cassini_int n]; push_cast; rfl

end

end ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
