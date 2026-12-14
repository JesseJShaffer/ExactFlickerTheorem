module

public import RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
public import RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
public import RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
public import RiemannHypothesis.Research.NativeSpeciesEulerDecouplingBridge
public import RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
public import RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
public import RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
public import RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
public import RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
public import RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
public import RiemannHypothesis.Research.DeterministicExactSpecies14AndProjectedCircleBridge
public import RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
public import RiemannHypothesis.Research.SmoothFlickerWaveSetPoissonAndSphereBridge
public import RiemannHypothesis.Research.SiegelQuotientZoneRatioAndShiftParityBridge
public import RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.WeightOneComplexGammaAnchorEngine
public import RiemannHypothesis.Research.FlattenedDiskAndGaussianComplexGammaAnchorBridge
public import RiemannHypothesis.Research.ClockToThetaComplexAnchorBridge
public import RiemannHypothesis.Research.UniversalEpsteinComplexGammaAnchorBridge
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ProjectiveHyperbolaAndGaussFoldBridge
public import RiemannHypothesis.Research.ProjectiveCircleLemniscateAndCatalanBridge
public import RiemannHypothesis.Research.RealCharPairedStrip4300AndSiegelEndpointBridge
public import RiemannHypothesis.Research.RealCharConstructiveTailSignAndFeketeBridge
public import RiemannHypothesis.Research.MeromorphicGammaPrimeStepAndTraceBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DeterministicFTDMExactSpeciesRHBridge

@[expose] public section

open Complex Filter
open scoped Classical
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.Topologies.ModularTopologies (unitResidueFinset)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (derivedGeneratorFinset)
open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator (UnifiedPrimeCarrier)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker (offsetFromLPF)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (primorialAnchor)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (PrimorialStageSpec runPrimorialTower)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
  (OFMLighthouseRegime classifyOFMChannelRegime)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (mkTDMBurauWaveShearWitness)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
  (readLPFGPFHistoryAccounting historySurplus_eq_zero_iff_no_alt_history)
open ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules (historySurplus)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules (mobiusUnitDiskU)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  (isSingleSourceFlicker lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber
  (parityThetaKernel parityThetaKernel_principal_eq_jacobiTheta)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
  (globalOddSquareBackbone)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (screenedWaveBlock signedLighthouseWaveBlock)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (RiemannHypothesisTarget GeneralizedRiemannHypothesisTarget
   WeilExplicitPositivityContract completedXiAbsorber_nonzero_on_real_critical_interval)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
  (smoothFlickerDirichletSum smoothFlicker_kPower_dilation_eq
   signedFlickerThetaPartialSum signedFlickerThetaPartialSum_tendsto_ofmSignedThetaWave
   ownerRelativeCompositeFiber smoothFlicker_ownerRelative_exactSpecies_decomp)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge
  (deterministicPseudoSpeciesBundle deterministicPseudoSpeciesBundle_nine_sum_and_euler_limit
   burauPrimorialTower_and_pnPlusOne_squareFrontier_complex_bridge
   ofm_primorial_lighthouse_screened_block)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
  (WaveShearCharCarrier waveShearSignedTotal waveShearBilateralSpine waveShearBilateralErr
   riemannHypothesisTarget_iff_unitDisk_zeroFree generalizedRiemannHypothesisTarget_iff_unitDisk_zeroFree
   fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free)
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeSpeciesEulerDecouplingBridge
  (deterministicPseudoSpecies9_discharge_120_on_halfPlane_gt_one)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKPowerAbsorberEulerAndLogFreeRatioBridge
  (isKPowerFree kFreePart kRootPart allK_powerAbsorber_unique_factorization
   allK_powerAbsorber_euler_decoupling_on_re_gt_one)
open ExactFlickerTheorem.RiemannHypothesis.Research.UnitCircleLiLaguerreAndFlickerBridge
  (TrueWeilExplicitFormulaContract)
open ExactFlickerTheorem.RiemannHypothesis.Research.PolyaHurwitzJensenRHAndGRHBridge
  (jensenLimitFn)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge
  (Family)
open ExactFlickerTheorem.RiemannHypothesis.Research.PhysicalThetaJensenEquivalenceBridge
  (family_integral_and_summability)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllKAbsorberStripContinuationAndRoughTowerBridge
  (kFreeZetaContinuation kFreeLFunctionContinuation
   allK_absorber_strip_holomorphy_and_zero_isolation
   allK_absorber_rightHalfStrip_and_kGe3_criticalLine
   allK_absorber_logDeriv_decoupling_in_strip
   allK_kFreeContinuation_rh_and_grh_iff
   primorial_waveTail_prePower_allK_collapse_and_lighthouse_eq
   rough_singleKPowerShell_tower_and_smoothFlicker_bridge)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (pseudoSpeciesOf)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
  (rawLighthouseWaveBlock)
open ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower
  (SingleKPowerShell zRoughSlice IsKLike peelCofactor dualReciprocalList peelPrime)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge (lcmAnchorNat)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
  (ProjRat)
open ExactFlickerTheorem.RiemannHypothesis.Research.ProjRatHemisphereBridge
  (projRatToCircle)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (hilbert90GridUnit kRootTowerGridLift mobiusUnitInversionInv bangZeroCircleSwitch
   signedHilbert90GridSwitch)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
  (unitaryToeplitzForm shiftedGaussianConv primePowerWeilSum primeLogGaussianWeilKernel)
open ExactFlickerTheorem.RiemannHypothesis.Research.DeterministicExactSpecies14AndProjectedCircleBridge
  (deterministicExactSpecies14Bundle
   deterministicExactSpecies14_euler_limit_and_kFree_squarefree_convergence
   projRat_signedHilbert90_and_plucker_chord_energy_on_circle
   unified_projectedCircle_kRootTower_bangZero_and_allK_bridge)
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
  (primeSideContourFunctional_eq_primePowerWeilSum
   ContourResidueShiftContract
   weilExplicitFormulaIdentity_discharge_of_contour_residue_shift)

/-!
# Deterministic FTDM, Timing Burau & Exact Species Stage 10 Integration Bridge

Clean-room Stage 10 integration hub (`0` forbidden tokens, strictly `< 900` lines) cascading
repaired `#153`–`#159` directly into `RiemannHypothesis/Research`:
1. Smooth Flicker `k`-power dilation + exact `kFreePart`/`kRootPart` absorber factorization +
   Exact Species local universal composite placement relative to deterministic prime owners;
2. Direct `Filter.Tendsto` limit from bilateral ExactFlicker waves to `#122` / `jacobiTheta` and
   `PhysicalThetaJensenEquivalenceBridge`'s Pólya–Jensen generating integral for `ξ`;
3. Non-disruptive split of `TrueWeilExplicitFormulaContract` into its provable explicit-formula
   equality half (`WeilExplicitFormulaIdentityContract`) and RH-equivalent positivity half;
4. Master Deterministic FTDM × Timing Burau × WaveShear × `PseudoSpecies9` RH/GRH bridge.
-/

/-- Pure identity half of `TrueWeilExplicitFormulaContract` (`Q_weil f = zeroSum f`), cleanly
    separated from `0 ≤ Q_weil f` with zero breaking edits to `UnitCircleLiLaguerreAndFlickerBridge`. -/
def WeilExplicitFormulaIdentityContract (Q_weil zeroSum : (ℕ → ℂ) → ℝ) : Prop :=
  ∀ f : ℕ → ℂ, (∀ n, isSingleSourceFlicker n = false → f n = 0) → Q_weil f = zeroSum f

/-- **Theorem 1: Smooth Flicker `k`-Power Dilation × All-`k` Absorber × Owner-Relative Exact Species:**
    Couples `#157` (`smoothFlicker_kPower_dilation_eq`, `smoothFlicker_ownerRelative_exactSpecies_decomp`),
    `GRH43b` (`allK_powerAbsorber_unique_factorization`, `allK_powerAbsorber_euler_decoupling_on_re_gt_one`),
    and `#155` zero-alternate-history conservation across all `[2, U]` integers. -/
theorem smoothFlicker_allKPowerAbsorber_ownerRelative_bridge
    (w : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) (U : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∀ sp, smoothFlickerDirichletSum sp w k U s = smoothFlickerDirichletSum sp w 1 U ((k : ℂ) * s)) ∧
    (∀ n : ℕ, 1 ≤ n →
      kFreePart k n * (kRootPart k n) ^ k = n ∧
      isKPowerFree k (kFreePart k n) ∧
      (historySurplus n = 0 ↔ ∀ p ∈ primeSupportFinset n, sqExp (eDepthExec n p) ≤ 1)) ∧
    (∀ p n : ℕ, n ∈ ownerRelativeCompositeFiber p U →
      p ∈ derivedGeneratorFinset (isqrtExec U) ∧
      p + offsetFromLPF n = n ∧
      p ∣ offsetFromLPF n ∧
      (readLPFGPFHistoryAccounting n).lpf * (readLPFGPFHistoryAccounting n).lpfCof = n) ∧
    (∑ n ∈ Finset.Icc 2 U, w n * ((n ^ k : ℕ) : ℂ) ^ (-s)) =
      (∑ p ∈ derivedGeneratorFinset U, w p * ((p ^ k : ℕ) : ℂ) ^ (-s)) +
      ∑ p ∈ derivedGeneratorFinset (isqrtExec U),
        ∑ n ∈ ownerRelativeCompositeFiber p U,
          w (p + offsetFromLPF n) * ((((p + offsetFromLPF n) ^ k : ℕ) : ℂ)) ^ (-s) ∧
    (LSeries (fun n => if isKPowerFree k n then (1 : ℂ) else 0) s * riemannZeta ((k : ℂ) * s) =
      riemannZeta s) := by
  have hdec := smoothFlicker_ownerRelative_exactSpecies_decomp w k U s
  have heul := (allK_powerAbsorber_euler_decoupling_on_re_gt_one hk hs).2
  refine ⟨fun sp => smoothFlicker_kPower_dilation_eq sp w k U s, fun n hn => ?_,
    hdec.1, hdec.2, heul.1⟩
  have hak := allK_powerAbsorber_unique_factorization hk hn
  exact ⟨hak.1, hak.2.1, historySurplus_eq_zero_iff_no_alt_history hn⟩

/-- **Theorem 2: ExactFlicker Global Theta Limit into Pólya–Jensen Physical `ξ` Bridge:**
    Links `#157`'s `Filter.Tendsto` (`signedFlickerThetaPartialSum 1 (fun _ => 1) N t 0 →
    parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (I * t)`) directly to
    `PhysicalThetaJensenEquivalenceBridge.family_integral_and_summability .xi` and `#123`
    real critical-interval nonvanishing. -/
theorem exactFlicker_thetaLimit_to_physicalPolyaXi_bridge
    {t σ : ℝ} (ht : 0 < t) (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) :
    Filter.Tendsto (fun N : ℕ => signedFlickerThetaPartialSum 1 (fun _ => 1) N t 0) Filter.atTop
      (nhds (parityThetaKernel 1 (fun _ => 1) .even0 t)) ∧
    parityThetaKernel 1 (fun _ => 1) .even0 t = jacobiTheta (Complex.I * (t : ℂ)) ∧
    (∀ w : ℂ, jensenLimitFn Family.xi.gamma (w ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), (Family.xi.kernel u : ℂ) * Complex.cosh (w * u)) ∧
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hlim := signedFlickerThetaPartialSum_tendsto_ofmSignedThetaWave
    (q := 1) le_rfl (χ := fun _ => 1) ht 0 ⟨1, fun _ => by simp⟩
  have hfam := (family_integral_and_summability .xi).1
  exact ⟨hlim.2.1, parityThetaKernel_principal_eq_jacobiTheta ht, hfam,
    completedXiAbsorber_nonzero_on_real_critical_interval hσ_lo hσ_hi⟩

/-- **Theorem 3: Clean Contract Split (`TrueWeilExplicitFormulaContract ↔ Identity ∧ Positivity`):**
    Isolates the provable explicit-formula identity (`Q_weil f = zeroSum f`) from the open
    RH/GRH positivity statement (`0 ≤ Q_weil f`) with zero modifications to downstream importers. -/
theorem trueWeilExplicitFormulaContract_iff_identity_and_positivity
    (Q_weil zeroSum : (ℕ → ℂ) → ℝ) :
    TrueWeilExplicitFormulaContract Q_weil zeroSum ↔
      WeilExplicitFormulaIdentityContract Q_weil zeroSum ∧
      WeilExplicitPositivityContract Q_weil :=
  Iff.rfl

/-- **Theorem 4: Master Deterministic FTDM × Timing Burau × `PseudoSpecies9` × WaveShear RH/GRH Entry:**
    Unifies `#158` (deterministic generator Euler limit, Timing Burau primorial tower + `P_{n+1}`
    square-frontier certification, `#121` screened/signed Wave-Tail decompositions), `#159`
    (concrete `WaveShearCharCarrier` anchored Spine + Wave-Tail `Err` zero exclusion), and `#085`
    unit-disk RH/GRH equivalences into a single Stage 10 theorem. -/
theorem deterministicFTDM_burau_waveShear_grh_master_bridge
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) (B_max : ℕ)
    (E : PnPlusOneEvolutionStep)
    (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
    (tB : ℤ) (stages : List PrimorialStageSpec) (ds : List ℤ) (W : Finset ℕ)
    {m J X_hi p : ℕ} (hm : 2 ≤ m) (χL : ℕ → ℤ)
    (h_antiL : ∀ u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m),
      χL (primorialAnchor.prod m - u) = -χL u)
    {A d Jw : ℕ} (hA3 : 3 ≤ A) (hdvd : d ∣ A)
    (C₁ C₂ : WaveShearCharCarrier A d) (χ₁ χ₂ : ℕ → ℤ)
    (hC₁ : ∀ u : ℕ, C₁.chi (u : ℤ) = (χ₁ u : ℂ))
    (hC₂ : ∀ u : ℕ, C₂.chi (u : ℤ) = (χ₂ u : ℂ))
    (h_anti₁ : ∀ u ∈ lighthouseCoprimeSlots A, χ₁ (A - u) = -χ₁ u)
    (h_anti₂ : ∀ u ∈ lighthouseCoprimeSlots A, χ₂ (A - u) = -χ₂ u)
    (z : ℂ) (hz_pos : 0 < ((1 / 2 : ℂ) + z).re)
    (h_strict : ‖waveShearBilateralErr A χ₁ χ₂ Jw z‖ < ‖waveShearBilateralSpine A χ₁ χ₂ Jw z‖)
    {σ t : ℝ} (hσ_lo : 1 / 2 < σ) (hσ_hi : σ < 1) (ht : 0 < t) :
    (Filter.Tendsto
      (fun cut : ℕ => (deterministicPseudoSpeciesBundle cut (fun q => χ (q : ℕ)) s B_max).totalEuler)
      Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) ∧
      globalOddSquareBackbone s ≠ 0) ∧
    ((∀ u : ℕ, u ∈ unitResidueFinset (E.p_next * E.W_n) → 2 ≤ u → u < E.p_after * E.p_after →
        u ∈ UnifiedPrimeCarrier) ∧
      (((runPrimorialTower tB stages ds).sum : ℤ) : ℂ) =
        ((stages.map (fun st => (st.q : ℤ))).prod : ℂ) * ((ds.sum : ℤ) : ℂ)) ∧
    ((∑' j : ℕ, screenedWaveBlock (primorialAnchor.prod m) (j + 1) s) =
      (∑ j ∈ Finset.range J, screenedWaveBlock (primorialAnchor.prod m) (j + 1) s) +
        (∑' j : ℕ, screenedWaveBlock (primorialAnchor.prod m) (J + j + 1) s) ∧
      (p ∣ primorialAnchor.prod m → classifyOFMChannelRegime (primorialAnchor.prod m) X_hi p = .LowerLocked)) ∧
    (waveShearSignedTotal A χ₁ ((1 / 2 : ℂ) + z) ≠ 0 ∧
      waveShearSignedTotal A χ₂ ((1 / 2 : ℂ) + z) ≠ 0 ∧
      riemannZeta (σ : ℂ) ≠ 0) ∧
    (RiemannHypothesisTarget ↔
      ∀ w : ℂ, riemannZeta w = 0 → 0 < w.re → w.re < 1 → Complex.normSq (mobiusUnitDiskU w) = 1) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M) (w : ℂ),
        DirichletCharacter.LFunction ψ w = 0 → 0 < w.re → w.re < 1 →
          Complex.normSq (mobiusUnitDiskU w) = 1) := by
  have hd := deterministicPseudoSpecies9_discharge_120_on_halfPlane_gt_one χ hs B_max
  have hbu := burauPrimorialTower_and_pnPlusOne_squareFrontier_complex_bridge E h_all_le tB stages ds W
  have hscr := ofm_primorial_lighthouse_screened_block hm J X_hi p χL h_antiL (zero_lt_one.trans hs)
  have hws := fullCarrier_bilateral_zero_exclusion_and_xi_siegel_free hA3 hdvd C₁ C₂ χ₁ χ₂
    hC₁ hC₂ h_anti₁ h_anti₂ z hz_pos h_strict hσ_lo hσ_hi ht
  refine ⟨⟨hd.2.1, hd.2.2.2.1⟩, ⟨fun u hu hu2 hsq => (hbu.1 u hu hu2 hsq).1, hbu.2.1⟩,
    ⟨hscr.2.2.1, hscr.2.2.2.2.2.1⟩, ⟨hws.2.2.1, hws.2.2.2.1, hws.2.2.2.2.2⟩,
    riemannHypothesisTarget_iff_unitDisk_zeroFree,
    generalizedRiemannHypothesisTarget_iff_unitDisk_zeroFree⟩

/-- **Theorem 5: All-`k` Absorber Strip Continuation × Rough `N^k` / `#126` Primorial Wave-Tail Bridge:**
    Unifies:
    1. All-`k` (`k ≥ 2`) meromorphic continuation of `L_{k-free}(s, χ) = L(s, χ) / L(ks, χ^k)`
       across `1/2 < Re(s)` with nonzero `L(ks, χ^k)`, `logDeriv` decoupling, and `RH` / `GRH` equivalences;
    2. Rough `N^k` pre-power collapse (`Ω(n) < k`, `isKPowerFree k n`, `#121` Lighthouse Wave-Block
       filter identity) on `P_m#`-rough Wave-Tail blocks and `#126` `SingleKPowerShell` rough slices. -/
theorem deterministicFTDM_allK_stripContinuation_and_roughWaveTail_master_bridge
    {k N : ℕ} [NeZero N] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs_half : 1 / 2 < s.re) (hs1 : s ≠ 1) (hL_ne : DirichletCharacter.LFunction χ s ≠ 0)
    {m j M z A B : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hpow : (j + 1) * primorialAnchor.prod m ≤ (nativePrimeAt m) ^ k)
    (hshell : SingleKPowerShell k M A B) (hB : B < (z + 1) ^ (k + 1))
    (χL : ℕ → ℤ) (w : ℕ → ℂ) :
    (RiemannHypothesisTarget ↔
      ∀ z' : ℂ, 1 / 2 < z'.re → z'.re < 1 → kFreeZetaContinuation k z' ≠ 0) ∧
    (GeneralizedRiemannHypothesisTarget ↔
      ∀ (Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (z' : ℂ),
        1 / 2 < z'.re → z'.re < 1 → kFreeLFunctionContinuation ψ k z' ≠ 0) ∧
    (DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s) ≠ 0 ∧
      deriv (kFreeLFunctionContinuation χ k) s / kFreeLFunctionContinuation χ k s =
        deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
          (k : ℂ) * (deriv (DirichletCharacter.LFunction (χ ^ k)) ((k : ℂ) * s) /
            DirichletCharacter.LFunction (χ ^ k) ((k : ℂ) * s))) ∧
    (∀ u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m),
      bigOmega (j * primorialAnchor.prod m + u) < k ∧
      isKPowerFree k (j * primorialAnchor.prod m + u) ∧
      (k = 2 → pseudoSpeciesOf (j * primorialAnchor.prod m + u) = .PS_PA)) ∧
    ((∑ u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m),
      (if isKPowerFree k (j * primorialAnchor.prod m + u) then (χL u : ℂ) else 0) *
        ((j * primorialAnchor.prod m + u : ℕ) : ℂ) ^ (-s)) =
      signedLighthouseWaveBlock (primorialAnchor.prod m) j χL s ∧
      (∑ u ∈ lighthouseCoprimeSlots (primorialAnchor.prod m),
        (if isKPowerFree k (j * primorialAnchor.prod m + u) then (1 : ℂ) else 0) *
          ((j * primorialAnchor.prod m + u : ℕ) : ℂ) ^ (-s)) =
        rawLighthouseWaveBlock (primorialAnchor.prod m) j s) ∧
    ((∑ n ∈ zRoughSlice z A B,
      (if isKPowerFree (k + 1) n then w n else 0) * ((n : ℂ) ^ (-s))) =
      ∑ n ∈ zRoughSlice z A B, w n * ((n : ℂ) ^ (-s))) := by
  have heq := allK_kFreeContinuation_rh_and_grh_iff hk
  have hright := (allK_absorber_rightHalfStrip_and_kGe3_criticalLine χ).1 hk hs_half
  have hlogd := (allK_absorber_logDeriv_decoupling_in_strip hk χ hright.1.le hright.2.1).1
    (Or.inl hs1) hL_ne
  have hwt := primorial_waveTail_prePower_allK_collapse_and_lighthouse_eq hm hk hj hpow χL s
  have hsh := rough_singleKPowerShell_tower_and_smoothFlicker_bridge hk hshell hB w s
  refine ⟨heq.1, heq.2, ⟨hright.2.2.2.1, hlogd⟩, fun u hu => ?_, ⟨hwt.2.1, hwt.2.2.1⟩, hsh.2.2.1⟩
  have hslot := hwt.1 u hu
  exact ⟨hslot.1, hslot.2.2.1, fun hk2 => (hslot.2.2.2.2.2.1 hk2).2⟩

/-- **Theorem 6: Deterministic 14-Species × Unified Projected Number Circle × Unconditional Weil Contour:**
    Unifies Upgrades 1 & 2 into a single Stage 10 theorem:
    1. Deterministic 14-species `derivedGeneratorFinset` Euler limits (`H_PQC → L(s, χ)`,
       `H_Q → L(2s, χ^2)`, `H_P → kFreeLFunctionContinuation χ 2 s`);
    2. Unified Projected Number Circle (`ProjRat.ofLcmAnchor`, `signedHilbert90GridSwitch`,
       Hermitian PSD `unitaryToeplitzForm`, `#085` `kRootTowerGridLift`, critical-line
       `s₁.re = 1/2`, and `#085` `bangZeroCircleSwitch` on `IsKLike`);
    3. Unconditional vertical-contour `primePowerWeilSum` identity (`σ > 1`) and
       discharge of `WeilExplicitFormulaIdentityContract` (and `TrueWeilExplicitFormulaContract` +
       `WeilExplicitPositivityContract` on critical-line zeros) from `ContourResidueShiftContract`. -/
theorem deterministicFTDM_exactSpecies14_projectedCircle_and_weilContour_master_bridge
    {N k t_wave r_slot : ℕ} [NeZero N] (hk : 1 ≤ k) (ht : 1 ≤ t_wave)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re)
    (N_cut : ℕ) {α : ℝ} (hα : 0 < α) (t₀ : ℝ) {σ : ℝ} (hσ : 1 < σ)
    (archAndPoleSide : (ℕ → ℂ) → ℝ) (ρ : ℕ → ℂ) (mult : ℕ → ℕ)
    (c : ℕ → ℂ) (r : ℤ) (N_form : ℕ) (m : ℕ) :
    let Q_weil : (ℕ → ℂ) → ℝ := fun f =>
      archAndPoleSide f +
        (primePowerWeilSum (fun n => χ (n : ZMod N))
          (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re
    let zeroSum : (ℕ → ℂ) → ℝ := fun f =>
      ∑' j : ℕ, (mult j : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ j - (1 / 2 : ℂ))).re
    (Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_PQC)
      Filter.atTop (nhds (DirichletCharacter.LFunction χ s)) ∧
     Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_Q)
      Filter.atTop (nhds (DirichletCharacter.LFunction (χ ^ 2) (2 * s))) ∧
     Filter.Tendsto
      (fun cut : ℕ => (deterministicExactSpecies14Bundle cut (fun p => χ (p : ℕ)) s).H_P)
      Filter.atTop (nhds (kFreeLFunctionContinuation χ 2 s))) ∧
    ((signedHilbert90GridSwitch (lcmAnchorNat m : ℤ) (-r) =
        projRatToCircle (ProjRat.ofLcmAnchor m r) ∧
      0 ≤ (unitaryToeplitzForm N_form (projRatToCircle (ProjRat.ofLcmAnchor m r)) c).re) ∧
     (mobiusUnitInversionInv (kRootTowerGridLift k t_wave r_slot) =
        (1 / (2 * (k : ℂ))) + Complex.I * ((r_slot : ℂ) / (2 * (k : ℂ) * (t_wave : ℂ))) ∧
      (∀ {M m' : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M), 3 ≤ m' →
        let s₁ := mobiusUnitInversionInv (kRootTowerGridLift 1 t_wave r_slot)
        s₁.re = 1 / 2 ∧
        DirichletCharacter.LFunction (ψ ^ m') ((m' : ℂ) * s₁) ≠ 0 ∧
        (DirichletCharacter.LFunction ψ s₁ = 0 ↔ kFreeLFunctionContinuation ψ m' s₁ = 0)) ∧
      (∀ r' n : ℕ, 2 ≤ r' → IsKLike r' n →
        bangZeroCircleSwitch (Real.sqrt (n : ℝ)) (peelPrime n 0 : ℂ) =
          -((peelCofactor n 1 : ℕ) : ℂ)))) ∧
    (∀ f : ℕ → ℂ,
      GuinandWeilContourMellinExplicitBridge.primeSideContourFunctional χ N_cut α t₀ σ f =
        (primePowerWeilSum (fun n => χ (n : ZMod N))
          (shiftedGaussianConv (Finset.range N_cut) α t₀ (fun n => Real.log (n : ℝ)) f)).re) ∧
    ((ContourResidueShiftContract χ N_cut α t₀ σ archAndPoleSide zeroSum →
        WeilExplicitFormulaIdentityContract Q_weil zeroSum) ∧
     ((∀ j : ℕ, (ρ j).re = 1 / 2) →
        ContourResidueShiftContract χ N_cut α t₀ σ archAndPoleSide zeroSum →
        TrueWeilExplicitFormulaContract Q_weil zeroSum ∧ WeilExplicitPositivityContract Q_weil)) := by
  dsimp only
  have h14 := deterministicExactSpecies14_euler_limit_and_kFree_squarefree_convergence χ hs
  have hcirc := projRat_signedHilbert90_and_plucker_chord_energy_on_circle.2.1 m N_form r c
  have hktow := unified_projectedCircle_kRootTower_bangZero_and_allK_bridge (r_slot := r_slot) hk ht
  have hweil := weilExplicitFormulaIdentity_discharge_of_contour_residue_shift
    χ N_cut hα t₀ hσ archAndPoleSide ρ mult
  refine ⟨⟨h14.1, h14.2.1, h14.2.2.1⟩,
    ⟨⟨hcirc.1, hcirc.2.2⟩,
      ⟨hktow.2.2.1, hktow.2.2.2.1, fun r' n hr hK => (hktow.2.2.2.2 r' n hr hK).1⟩⟩,
    fun f => primeSideContourFunctional_eq_primePowerWeilSum χ N_cut hα t₀ hσ f,
    ⟨fun hc f hf => hweil.1 hc f hf, fun hcr hc => hweil.2 hcr hc⟩⟩

-- ============================================================================
-- SECTION 7: SMOOTHFLICKER SPHERE, POISSON BANDPASS & SIEGEL SPECIFIC-SOLUTIONS
-- ============================================================================

/-- **Theorem 7 — SmoothFlicker Smooth Sphere, WaveSet Poisson Bandpass, Analytic 5-Marker `Z_EFT`
    & Specific-Solutions Siegel Quotient-Zone Master Bridge:**
    Integrates all formulations from `SmoothFlicker.pdf` and `SpecificSolutions-EF.pdf`:
    1. Group-1b (`PS_SQ`) exact Jacobi-theta law (`smoothFlicker_PS_SQ_jacobiTheta_exact`);
    2. Infinite-scale Even-`Ω` 3-way partition & square-dilated convolution with Model-B `r = -1`
       cancellation (`smoothFlicker_evenOmega_squareDilated_convolution_and_modelB`);
    3. Smooth Newton–Girard `P-2` identity (`smoothFlicker_newtonGirard_P2_identity`);
    4. WaveSet pulse & orthogonal bandpass Poisson smoothing (`waveset_pulse_and_bandpass_poisson_smoothing`);
    5. Analytic 5-marker `Z_EFT` derivative, `W = 1` reconstitutions, `#085` smooth sphere, and
       vertical Guinand–Weil contour (`zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge`);
    6. Unified Specific-Solutions Siegel exclusion (`siegel_specificSolutions_epstein_primeEx_and_quotientRatio_master`). -/
theorem deterministicFTDM_smoothFlicker_sphere_and_siegelSpecificSolutions_master_bridge
    {W N D : ℕ} [NeZero N] [NeZero D] (hW : 1 ≤ W) (hD2 : 2 ≤ D)
    {X : ℝ} (hX : 0 < X)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re)
    (χ_D : DirichletCharacter ℂ D) {χZ : ℤ → ℤ}
    (hprim : χ_D.IsPrimitive) (hodd : χ_D.Odd) (hinv : χ_D⁻¹ = χ_D)
    (hroot : χ_D.rootNumber = 1)
    (hlift : RealThetaKernelAndAntiderivFTC.IsRealCharLift D χ_D χZ)
    {wD : ℝ} (hwD : 0 < wD) (hL1 : 0 < (DirichletCharacter.LFunction χ_D 1).re) :
    (let φ_θ : ℝ → ℂ := fun u => Complex.exp (-(Real.pi : ℂ) * (u : ℂ))
     SmoothFlickerPSJacobiThetaBridge.smoothWaveSetGroupSum W
         EvenOmegaSquareAndPBExactFlicker.isGroup1PseudoSquare X φ_θ =
       ((1 / 2 : ℝ) : ℂ) *
         (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℂ) *
           (jacobiTheta (Complex.I * (((d : ℝ) ^ 2 / X : ℝ) : ℂ)) - 1)) -
         Complex.exp (-(Real.pi : ℂ) / (X : ℂ))) ∧
    (∀ (X' : ℝ) {φ : ℝ → ℂ}, Summable (fun n : ℕ => ‖φ ((n : ℝ) / X')‖) →
      SmoothFlickerPSJacobiThetaBridge.smoothWaveSetGroupSum W
          EvenOmegaSquareAndPBExactFlicker.isGroup2AllEvenOmegaComp X' φ =
        SmoothFlickerPSJacobiThetaBridge.smoothWaveSetGroupSum W
            EvenOmegaSquareAndPBExactFlicker.isGroup1PseudoSquare X' φ +
          SmoothFlickerPSJacobiThetaBridge.smoothWaveSetGroupSum W
            EvenOmegaSquareAndPBExactFlicker.isGroup2EvenOmegaPB X' φ +
          ∑' T : ℕ, (if 2 ≤ T ∧ Nat.Coprime T W then
            SmoothFlickerPSJacobiThetaBridge.smoothWaveSetGroupSum W
              EvenOmegaSquareAndPBExactFlicker.isGroup2EvenOmegaPB (X' / ((T : ℝ) ^ 2)) φ else 0)) ∧
    (∀ {f : ℕ → ℂ}, (∀ a b : ℕ, f (a * b) = f a * f b) →
      Summable (fun p : ℕ => ‖if Nat.Prime p ∧ Nat.Coprime p W then f p else 0‖) →
      (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then f p else 0) ^ 2 -
        (∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧
            EvenOmegaSquareAndPBExactFlicker.isGroup1SQA n then f n else 0) =
      (2 : ℂ) * ∑' n : ℕ, if 2 ≤ n ∧ Nat.Coprime n W ∧
          EvenOmegaSquareAndPBExactFlicker.isGroup2PureP2 n then f n else 0) ∧
    (∀ {A p e r : ℕ}, 1 ≤ A → 2 ≤ p → 1 ≤ e → r < A → Nat.Coprime p A →
      ∀ {φ : ℝ → ℂ} {b : ℝ}, Continuous φ → 1 < b →
      (φ =O[Filter.cocompact ℝ] fun y : ℝ => |y| ^ (-b)) →
      (FourierTransform.fourier φ =O[Filter.cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) →
      (∀ y : ℝ, y ≤ 0 → φ y = 0) →
      let β := FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (p ^ e) (r : ℤ)
      ∑' t : ℕ, (SmoothFlickerWaveSetPoissonAndSphereBridge.wavesetOrthogonalBand A p e t r : ℂ) *
          φ (((A * t + r : ℕ) : ℝ) / X) =
        ((X / ((A * p ^ (e - 1) : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑' k : ℤ, if (p : ℤ) ∣ k then 0 else
            Complex.exp (2 * Real.pi * Complex.I *
              ((k : ℝ) * (((A * β + r : ℕ) : ℝ) / ((A * p ^ e : ℕ) : ℝ)) : ℝ)) *
              FourierTransform.fourier φ ((k : ℝ) * X / ((A * p ^ e : ℕ) : ℝ))) ∧
    (HasDerivAt (fun u : ℂ =>
        SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker χ W s u 0 0 1 1)
      (∑' p : ℕ, if Nat.Prime p ∧ Nat.Coprime p W then χ (p : ZMod N) * ((p : ℂ) ^ (-s)) else 0) 0 ∧
     SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker χ 1 s 1 1 1 1 1 =
       DirichletCharacter.LFunction χ s ∧
     SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker χ 1 s 0 1 0 1 1 =
       DirichletCharacter.LFunction (χ ^ 2) (2 * s) ∧
     SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker χ 1 s 1 0 0 1 1 =
       kFreeLFunctionContinuation χ 2 s ∧
     ‖mobiusUnitDiskU s‖ < 1) ∧
    (ExactFlickerEpsteinSiegelPositivityBridge.QuadMultCharZ χZ →
      (∀ {L U M Y : ℕ}, 1 ≤ M → M ≤ L → L ≤ U → M * U ≤ Y → ∀ β : ℝ,
        (1 + 2 * ∑ p ∈ SiegelQuotientZoneRatioAndShiftParityBridge.splitPrimesInRange χZ L U,
            (p : ℝ) ^ (-β)) *
          SiegelQuotientZoneRatioAndShiftParityBridge.smoothDivisorPrefixSumBeta χZ β M ≤
          SiegelQuotientZoneRatioAndShiftParityBridge.smoothDivisorPrefixSumBeta χZ β Y) ∧
      (∀ {L U M Y : ℕ} {β ε c₀ : ℝ},
        SiegelQuotientZoneRatioAndShiftParityBridge.SiegelContourRatioContract χZ L U M Y β ε →
        c₀ ≤ ∑ p ∈ SiegelQuotientZoneRatioAndShiftParityBridge.splitPrimesInRange χZ L U, (p : ℝ)⁻¹ →
        ε < 2 * c₀ → False)) := by
  have hps := SmoothFlickerPSJacobiThetaBridge.smoothFlicker_PS_SQ_jacobiTheta_exact hW hX
  have hzeft := SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge
    χ W hs
  have hsieg := SiegelQuotientZoneRatioAndShiftParityBridge.siegel_specificSolutions_epstein_primeEx_and_quotientRatio_master
    hD2 hprim hodd hinv hroot hlift hwD hL1
  refine ⟨hps.1,
    fun X' {_} hsum =>
      (SmoothFlickerThetaAndDilatedConvBridge.smoothFlicker_evenOmega_squareDilated_convolution_and_modelB
        hW X' hsum).2.2.1,
    fun hmul hsum => SmoothFlickerThetaAndDilatedConvBridge.smoothFlicker_newtonGirard_P2_identity W hmul hsum,
    fun {_ _ _ _} hA hp he hr hcop {_ _} hcont hb hdec hFdec hsupp =>
      (SmoothFlickerWaveSetPoissonAndSphereBridge.waveset_pulse_and_bandpass_poisson_smoothing
        hA hp he hr hX hcont hb hdec hFdec hsupp).2 hcop,
    ⟨hzeft.1, hzeft.2.1, hzeft.2.2.1, hzeft.2.2.2.1, hzeft.2.2.2.2.2.1⟩,
    hsieg.2.2.2⟩

/-- **Theorem 8 — Imaginary Modular Signatures, Flattened Disk (`Ω = 2` Hinge) & Complex Gamma Anchor Master Bridge:**
    Synthesizes:
    1. Pure-discrete (`LAW-4`, `0` `ℝ`/`ℂ`) rotated Voronoi `GaussQRSignature` (`2 N(r) ≤ N(β)`),
       hexagonal `EisenQRSignature` (`3 N(r) ≤ N(β)`), `Q₁` primary reduction, Mod-12 `(χ₋₄, χ₋₃)` split,
       Gaussian Square Cutoff primality (`N(π)² ≤ N(α)`), `T8` (`Σ₀ = 0 ↔ Ω = 2`), unified `Ω = 2` hinge,
       `D = 23` HNF ideal `QRSignature` non-UFD control (`CGA-GUARD-B1`), and 4D Hurwitz/Lipschitz controls.
    2. Flattened disk `#085` `k ≥ 2` circle placement outside `|u(s)| < 1`, quarter-turn `zEFT5Marker`,
       Gaussian squarefree Catalan link, and branch-cut-free `Θ_{ℤ[i]}(A) = θ(A)²` Complex Gamma Anchor (`0 < Re(A)`).
    3. Full `#122` Complex-`A` (`0 < Re(A)`) absorber lift (`s ↔ 1 - s`, `A ↔ 1/A`, `∂_A ≡ 0`, disk-`u` coupling)
       and universal Epstein Complex Gamma Anchor (`Ξ_D(s; A) = s(s-1)(√D/(2π))^s Γ(s) ζ(s) L(s, χ_D)`). -/
theorem deterministicFTDM_imaginaryModSig_flattenedDisk_complexGammaAnchor_master_bridge
    {W N D : ℕ} [NeZero N] [NeZero D] (hD2 : 2 ≤ D)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re)
    (χ_D : DirichletCharacter ℂ D) {χZ : ℤ → ℤ}
    (hprim : χ_D.IsPrimitive) (hodd : χ_D.Odd) (hinv : χ_D⁻¹ = χ_D)
    (hroot : χ_D.rootNumber = 1)
    (hlift : RealThetaKernelAndAntiderivFTC.IsRealCharLift D χ_D χZ) :
    ((∀ (α β : ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.GaussInt),
        β ≠ 0 →
        (ImaginaryModularSignatureAndSpeciesBridge.gaussQRSignature α β).quotient * β +
          (ImaginaryModularSignatureAndSpeciesBridge.gaussQRSignature α β).remainder = α) ∧
     (∀ (α β : ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.GaussInt),
        2 * ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq
          (ImaginaryModularSignatureAndSpeciesBridge.gaussQRSignature α β).remainder ≤
        ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq β) ∧
     (∀ (α β : ImaginaryModularSignatureAndSpeciesBridge.EisenInt),
        β ≠ 0 →
        (ImaginaryModularSignatureAndSpeciesBridge.eisenQRSignature α β).quotient * β +
          (ImaginaryModularSignatureAndSpeciesBridge.eisenQRSignature α β).remainder = α) ∧
     (∀ (α β : ImaginaryModularSignatureAndSpeciesBridge.EisenInt),
        3 * ImaginaryModularSignatureAndSpeciesBridge.eisenNormSq
          (ImaginaryModularSignatureAndSpeciesBridge.eisenQRSignature α β).remainder ≤
        ImaginaryModularSignatureAndSpeciesBridge.eisenNormSq β) ∧
     (∀ {α : ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.GaussInt},
        ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 α →
        2 ≤ ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq α →
        (GaussianSpeciesRSCAndHNFBridge.isGaussPrimaryPrime α ↔
         ∀ δ : ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.GaussInt,
            ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 δ →
            2 ≤ ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq δ →
            ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq δ *
              ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq δ ≤
              ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains.gaussNormSq α →
            ¬ δ ∣ α))) ∧
    ((∀ {n N_s q_next T : ℕ}, 2 ≤ n → ¬ Nat.Prime n → 1 ≤ T →
        (∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p) →
        Nat.Coprime n
          (FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) →
        n < q_next ^ 3 → T % 2 ≠ 0 → T % 3 ≠ 0 →
        (ExactFlickerTheorem.Topologies.PrimeModularSignatures.fmsPmsZeroSurplus n = 0 ∧
          ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n = 2) ∧
        ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor.omegaQuarterTurnRotor
          (ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n) = ⟨-1, 0⟩ ∧
        GaussianSpeciesRSCAndHNFBridge.evalFullGaussRSC
          (GaussianSpeciesRSCAndHNFBridge.mkCanonicalFullGaussRSC n) = ⟨-(n : ℤ), 0⟩) ∧
     (∀ {D' : ℕ} (A B : GaussianSpeciesRSCAndHNFBridge.IdealHNF D'),
        0 < GaussianSpeciesRSCAndHNFBridge.idealNorm B →
        (GaussianSpeciesRSCAndHNFBridge.idealQRSignature A B).quotientNorm *
          GaussianSpeciesRSCAndHNFBridge.idealNorm B +
          (GaussianSpeciesRSCAndHNFBridge.idealQRSignature A B).remainderNorm =
          GaussianSpeciesRSCAndHNFBridge.idealNorm A)) ∧
    ((∀ {k : ℕ} {z : ℂ}, 2 ≤ k → z ≠ 0 → z.re = 1 / (2 * (k : ℝ)) →
        1 < Complex.normSq (mobiusUnitDiskU z) ∧
        Complex.normSq (FlattenedDiskAndGaussianComplexGammaAnchorBridge.dilatedKRootDiskU k z) = 1) ∧
     SmoothFlickerWaveSetPoissonAndSphereBridge.zEFT5Marker χ W s Complex.I 1 (-Complex.I) 1 (-1) =
       (∑' n : ℕ, if 1 ≤ n ∧ Nat.Coprime n W then
         Complex.I ^ ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP n *
           χ (n : ZMod N) * ((n : ℂ) ^ (-s)) else 0) ∧
     riemannZeta 2 * DirichletCharacter.LFunction RealThetaKernelAndAntiderivFTC.char4C 2 =
       (((Real.pi : ℂ) ^ 2 / 6)) *
         DirichletCharacter.LFunction RealThetaKernelAndAntiderivFTC.char4C 2 ∧
     (∀ s' A : ℂ, 0 < A.re →
        FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor (1 - s') (1 / A) =
          FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s' A ∧
        FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s' A =
          FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s' 1 ∧
        HasDerivAt (fun A' => FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s' A') 0 A)) ∧
    ((∀ s' A : ℂ, 0 < A.re →
        ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber (1 - s') (1 / A) =
          ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber s' A ∧
        ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber s' A =
          ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber s' 1 ∧
        HasDerivAt (fun A' => ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber s' A') 0 A) ∧
     (∀ s' : ℂ,
        ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber s' 1 =
          ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber.completedXiAbsorber
            (s' * (1 - s'))) ∧
     (∀ s' A : ℂ, 0 < A.re →
        UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ (1 - s') (1 / A) =
          UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ s' A ∧
        UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ s' A =
          UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ s' 1 ∧
        HasDerivAt (fun A' => UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ s' A') 0 A) ∧
     (∀ s' A : ℂ, 0 < s'.re → s' ≠ 1 → 0 < A.re →
        UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor D χZ s' A =
          s' * (s' - 1) * (((Real.sqrt (D : ℝ) / (2 * Real.pi) : ℝ) : ℂ) ^ s') *
            Complex.Gamma s' * riemannZeta s' * DirichletCharacter.LFunction χ_D s')) := by
  have hZ := FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor_duality_invariance_and_deriv_zero
  have hA1 := ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber_invariance_and_deriv_zero
  have hEp := UniversalEpsteinComplexGammaAnchorBridge.epsteinComplexAnchor_duality_invariance_and_deriv_zero
    hD2 hprim hodd hinv hroot hlift
  have hEpZ := UniversalEpsteinComplexGammaAnchorBridge.epsteinComplexAnchor_eq_zeta_L_strip_and_rightHalf
    hD2 hprim hodd hinv hroot hlift
  refine ⟨⟨fun _ _ hβ => ImaginaryModularSignatureAndSpeciesBridge.gaussQRSignature_reconstruct hβ,
      ImaginaryModularSignatureAndSpeciesBridge.gaussQRSignature_normSq_bound,
      fun _ _ hβ => ImaginaryModularSignatureAndSpeciesBridge.eisenQRSignature_reconstruct hβ,
      ImaginaryModularSignatureAndSpeciesBridge.eisenQRSignature_normSq_bound,
      fun hQ h2 => GaussianSpeciesRSCAndHNFBridge.gaussPrime_iff_squareCutoff hQ h2⟩,
    ⟨fun hn hnp hT hqmin hcop hsub hT2 hT3 => by
        have hO := GaussianSpeciesRSCAndHNFBridge.omega2_hinge_unified_theorem
          hn hnp hT hqmin hcop hsub hT2 hT3
        exact ⟨hO.1, hO.2.2.1, hO.2.2.2.1⟩,
      fun A B hB => (GaussianSpeciesRSCAndHNFBridge.idealQRSignature_reconstruct A B hB).1⟩,
    ⟨fun hk hz hre => FlattenedDiskAndGaussianComplexGammaAnchorBridge.kRootCircle_outside_unrescaled_unitDisk hk hz hre,
      (FlattenedDiskAndGaussianComplexGammaAnchorBridge.zEFT5Marker_quarterTurn_euler χ W hs).2.1,
      (FlattenedDiskAndGaussianComplexGammaAnchorBridge.gaussian_squarefree_catalan_link hs).2,
      fun s' A hA => ⟨hZ.1 s' A hA, hZ.2.1 s' A hA, hZ.2.2.1 s' A hA⟩⟩,
    ⟨fun s' A hA => ⟨ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber_duality s' hA,
        hA1.2.1 s' A hA, hA1.2.2.1 s' A hA⟩,
      ClockToThetaComplexAnchorBridge.complexAnchorXiAbsorber_one_eq_completedXi,
      fun s' A hA => ⟨hEp.1 s' A hA, hEp.2.1 s' A hA, hEp.2.2.1 s' A hA⟩,
      hEpZ.1⟩⟩

section
open MeasureTheory
open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.SignedModularSignatures
open ExactFlickerTheorem.Topologies.PrimeModularSignatures
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.ExactSpecies.Catalan.CatalanWeightingFunctions
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge

/-- **Theorem 9 (`Run 2` Master Integration Hub):**
Unifies all 6 Run 2 modules:
1. 2D imaginary `(t_wave, r_slot)` grid, `#013` quotient-carry witness, real-axis embedding, and `HNF` lattice tiles;
2. Projective 4-branch hyperbola dual, `norm = 25` refinement witness (`PC-GUARD-2`), discrete Epstein fold, and Gaussian Möbius projection `b * χ₋₄ = μ`;
3. Cayley projective circle, double-cover monodromy, hyperbola-to-lemniscate inversion, and Catalan `G = L(2, χ₋₄)` weld;
4. Drop-in `1/4300` off-real real-character strip widening and `1/1100` single-point Siegel endpoint reduction;
5. Constructive `2q^3` / `8q^4` real-axis tail cutoffs, Fekete Mellin identity & Möbius positivity, and split `1100` real-zero elimination;
6. Meromorphic Gamma prime-step update (`v = -1 ↔ μ`), `S_{Wp}` trace recursion, Mellin formula, sampling radii `R_m`, `|S''(R)| ≤ 3π/R`, and RH-equivalence guardrail. -/
theorem deterministicFTDM_2dGrid_hyperbolaDual_catalan_meromorphicTrace_master_bridge :
    ((∀ {A : GaussInt}, A ≠ 0 → ∀ α,
        ImaginaryCoordinateGridAndWaveShearBridge.ofGaussGridCoord
          (ImaginaryCoordinateGridAndWaveShearBridge.toGaussGridCoord A α) = α) ∧
     (∀ {A : GaussInt}, A ≠ 0 → ∀ t_α r_α t_β r_β : GaussInt,
        let α := A * t_α + r_α; let β := A * t_β + r_β
        let c := ImaginaryCoordinateGridAndWaveShearBridge.toGaussGridCoord A (α * β)
        let c_rem := ImaginaryCoordinateGridAndWaveShearBridge.toGaussGridCoord A (r_α * r_β)
        c.t_wave = (A * t_α * t_β + t_α * r_β + r_α * t_β) + c_rem.t_wave ∧
        c.r_slot = c_rem.r_slot ∧
        α * β = A * ((A * t_α * t_β + t_α * r_β + r_α * t_β) + c_rem.t_wave) + c_rem.r_slot) ∧
     (∀ {A : EisenInt}, A ≠ 0 → ∀ α,
        ImaginaryCoordinateGridAndWaveShearBridge.ofEisenGridCoord
          (ImaginaryCoordinateGridAndWaveShearBridge.toEisenGridCoord A α) = α) ∧
     ((chi4Int 1, chi3Int 1) = (1, 1) ∧
      (∀ a ∈ mod12UnitRailsFinset, ∀ b ∈ mod12UnitRailsFinset,
        (chi4Int (a : ℤ), chi3Int (a : ℤ)) = (chi4Int (b : ℤ), chi3Int (b : ℤ)) → a = b)) ∧
     (∀ {N : ℕ} (hN : 1 ≤ N) (x : ℤ) (n : ℕ),
        let bx := ImaginaryCoordinateGridAndWaveShearBridge.toGaussAxisBoxCoord N ⟨x, 0⟩
        let sx := Topologies.SignedCoordinateGridTopology.toSignedGridCoord N x
        let bn := ImaginaryCoordinateGridAndWaveShearBridge.toGaussAxisBoxCoord N ⟨(n : ℤ), 0⟩
        let gn := Topologies.CoordinateGridTopology.toGridCoord N hN n
        (bx.q = ⟨sx.t_wave, 0⟩ ∧ bx.r = ⟨(sx.r_slot : ℤ), 0⟩) ∧
        (bn.q = ⟨(gn.t_wave : ℤ), 0⟩ ∧ bn.r = ⟨(gn.r_slot : ℤ), 0⟩)) ∧
     (∀ {D : ℕ} (I : IdealHNF D),
        (ImaginaryCoordinateGridAndWaveShearBridge.hnfQuotientTile I).card = idealNorm I)) ∧
    ((∀ (z : GaussInt) (n : ℤ), (z * z).re = n →
        ((1 * z) * (1 * z)).re = n ∧
        ((gaussI * z) * (gaussI * z)).re = -n ∧
        (((-1 : GaussInt) * z) * ((-1 : GaussInt) * z)).re = n ∧
        (((-gaussI) * z) * ((-gaussI) * z)).re = -n) ∧
     (gaussNormSq ⟨3, 4⟩ = 25 ∧ gaussNormSq ⟨5, 0⟩ = 25 ∧
      ((⟨1, 2⟩ : GaussInt) ∣ ⟨5, 0⟩ ∧ ¬ ((⟨1, 2⟩ : GaussInt) ∣ ⟨3, 4⟩))) ∧
     (∀ (χ : ℤ → ℤ) (n : ℕ),
        ∑ a ∈ n.divisorsAntidiagonal, (χ (a.1 : ℤ) + χ (a.2 : ℤ)) =
          2 * ProjectiveHyperbolaAndGaussFoldBridge.epsteinDivisorSumDiscrete χ n) ∧
     ProjectiveHyperbolaAndGaussFoldBridge.gaussIdealMoebiusSum *
       ProjectiveHyperbolaAndGaussFoldBridge.chi4AF = ArithmeticFunction.moebius ∧
     (∀ X : ℕ, ProjectiveHyperbolaAndGaussFoldBridge.mertensSum X =
        ProjectiveHyperbolaAndGaussFoldBridge.primorialHeadSum X -
          2 * ∑ p ∈ ProjectiveHyperbolaAndGaussFoldBridge.splitPrimesAboveSqrt X,
            ProjectiveHyperbolaAndGaussFoldBridge.mertensSum (X / p))) ∧
    ((∀ x : ℝ,
        ‖ProjectiveCircleLemniscateAndCatalanBridge.cayleyProjCircle x‖ = 1 ∧
        ProjectiveCircleLemniscateAndCatalanBridge.cayleyProjCircle (-x) =
          starRingEnd ℂ (ProjectiveCircleLemniscateAndCatalanBridge.cayleyProjCircle x)) ∧
     (∀ θ : ℝ,
        Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) / 2) =
          -Complex.exp (Complex.I * (θ : ℂ) / 2) ∧
        Complex.exp (Complex.I * ((θ + 4 * Real.pi : ℝ) : ℂ) / 2) =
          Complex.exp (Complex.I * (θ : ℂ) / 2) ∧
        (Complex.exp (Complex.I * (θ : ℂ) / 2)) ^ 2 = Complex.exp (Complex.I * (θ : ℂ))) ∧
     (∀ {n : ℝ}, 0 ≤ n → ∀ {z : ℂ}, z ≠ 0 → (z * z).re = n →
        let w := bangZeroCircleSwitch (Real.sqrt n) z
        (w.re ^ 2 + w.im ^ 2) ^ 2 = n * (w.re ^ 2 - w.im ^ 2) ∧
        bangZeroCircleSwitch (Real.sqrt n) 0 = 0) ∧
     (∑' n : ℕ, (catalanWeightQ n : ℂ)) = DirichletCharacter.LFunction char4C 2 ∧
     (∀ A : ℂ, 0 < A.re →
        UniversalEpsteinComplexGammaAnchorBridge.lambdaDedekindComplexAnchor 4 chi4Int 2 A =
          (1 / 6 : ℂ) * DirichletCharacter.LFunction char4C 2 ∧
        UniversalEpsteinComplexGammaAnchorBridge.xiDedekindComplexAnchor 4 chi4Int 2 A =
          (1 / 3 : ℂ) * DirichletCharacter.LFunction char4C 2)) ∧
    ((∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, χ ^ 2 = 1 → χ ≠ 1 → ∀ {s : ℂ},
        s.im ≠ 0 → 1 - 1 / (4300 * Real.log ((N : ℝ) * (|s.im| + 3))) ≤ s.re →
        DirichletCharacter.LFunction χ s ≠ 0) ∧
     (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, χ ^ 2 = 1 → χ ≠ 1 →
        (∀ β : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β →
          DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          analyticOrderAt (DirichletCharacter.LFunction χ) (β : ℂ) = 1) ∧
        (∀ β₁ β₂ : ℝ, 1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₁ →
          1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ β₂ →
          DirichletCharacter.LFunction χ (β₁ : ℂ) = 0 →
          DirichletCharacter.LFunction χ (β₂ : ℂ) = 0 → β₁ = β₂)) ∧
     (∀ {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}, χ ^ 2 = 1 → χ ≠ 1 → ∀ {b : ℝ},
        1 - 1 / (1100 * Real.log (3 * (N : ℝ))) ≤ b → b ≤ 1 →
        ((∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0) ↔
          0 < (DirichletCharacter.LFunction χ (b : ℂ)).re))) ∧
    ((∀ {q : ℕ} {χZ : ℤ → ℤ},
        RealCharConstructiveTailSignAndFeketeBridge.PeriodicZeroMeanChar q χZ → ∀ μ : ℝ,
        μ = (∫ x in (0 : ℝ)..(q : ℝ), RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ x) / (q : ℝ) →
        0 < μ → 1 / (q : ℝ) ≤ μ → ∀ {B : ℝ},
        (∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ),
          -B ≤ RealCharConstructiveTailSignAndFeketeBridge.firstPrimAntideriv χZ μ x) →
        B ≤ 2 * (q : ℝ) ^ 2 → ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        0 ≤ ∫ x in Set.Ioi ((2 * q ^ 3 : ℕ) : ℝ),
          RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ x * x ^ (-s - 1)) ∧
     (∀ {q : ℕ} {χZ : ℤ → ℤ},
        RealCharConstructiveTailSignAndFeketeBridge.PeriodicZeroMeanChar q χZ →
        ∫ x in (0 : ℝ)..(q : ℝ), RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ x = 0 →
        ∀ ν : ℝ, ν = (∫ t in (0 : ℝ)..(q : ℝ),
          RealCharConstructiveTailSignAndFeketeBridge.firstPrimZero χZ t) / (q : ℝ) →
        1 / (2 * (q : ℝ)) ≤ ν → ∀ {B' : ℝ},
        (∀ x ∈ Set.Icc (0 : ℝ) (q : ℝ),
          -B' ≤ RealCharConstructiveTailSignAndFeketeBridge.secondPrimAntideriv χZ ν x) →
        B' ≤ 2 * (q : ℝ) ^ 3 → ∀ {s : ℝ}, 0 < s → s ≤ 1 →
        0 ≤ ∫ x in Set.Ioi ((8 * q ^ 4 : ℕ) : ℝ),
          RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ x * x ^ (-s - 1)) ∧
     (∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 → ∀ {χZ : ℤ → ℤ},
        IsRealCharLift q χ χZ → ∀ {s : ℝ}, 0 < s →
        Real.Gamma s * (DirichletCharacter.LFunction χ (s : ℂ)).re =
          ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) *
            RealCharConstructiveTailSignAndFeketeBridge.feketeMellinKernel q χZ u) ∧
     (∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ≠ 1 → ∀ {χZ : ℤ → ℤ},
        IsRealCharLift q χ χZ → ∀ (r m : ℕ) (Q : Polynomial ℝ),
          RealCharConstructiveTailSignAndFeketeBridge.feketePoly q χZ = (1 - Polynomial.X) ^ r * Q →
          Q.natDegree ≤ m → 0 < Q.eval 0 →
          (∀ k : ℕ, 0 ≤ (∑ j ∈ Finset.range (m + 1),
            Polynomial.C (Q.coeff j) * Polynomial.X ^ j * (1 + Polynomial.X) ^ (m - j)).coeff k) →
          ∀ s : ℝ, 0 < s → 0 < (DirichletCharacter.LFunction χ (s : ℂ)).re) ∧
     (∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, χ ^ 2 = 1 → χ ≠ 1 → ∀ {χZ : ℤ → ℤ},
        IsRealCharLift q χ χZ → ∀ {T b : ℝ}, 1 ≤ T →
        1 - 1 / (1100 * Real.log (3 * (q : ℝ))) ≤ b → b ≤ 1 →
        (0 < ∫ t in (1 : ℝ)..T,
          RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ t * t ^ (-b - 1)) →
        (0 ≤ ∫ t in Set.Ioi T,
          RealCharConstructiveTailSignAndFeketeBridge.charStepSum χZ t * t ^ (-b - 1)) →
        0 < (DirichletCharacter.LFunction χ (b : ℂ)).re ∧
        (∀ x ∈ Set.Icc b 1, DirichletCharacter.LFunction χ (x : ℂ) ≠ 0))) ∧
    ((∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, Nat.Prime p) → ∀ n : ℕ,
        ∑ d ∈ n.divisors.filter (· ∣ ps.prod ^ 2),
          MeromorphicGammaPrimeStepAndTraceBridge.primeStepWeight (-1) d =
          (ArithmeticFunction.moebius (MeromorphicGammaPrimeStepAndTraceBridge.smoothPart ps n) : ℤ)) ∧
     (∀ {W p : ℕ}, Nat.Prime p → ¬ p ∣ W → 1 ≤ W → ∀ R : ℝ,
        MeromorphicGammaPrimeStepAndTraceBridge.stageTraceS (W * p) R =
          MeromorphicGammaPrimeStepAndTraceBridge.stageTraceS W R -
          2 * MeromorphicGammaPrimeStepAndTraceBridge.stageTraceS W (R / (p : ℝ)) +
          MeromorphicGammaPrimeStepAndTraceBridge.stageTraceS W (R / ((p : ℝ) ^ 2))) ∧
     (∀ {s : ℂ}, 1 < s.re → s.re < 2 →
        ∫ R : ℝ in Set.Ioi (0 : ℝ),
          (MeromorphicGammaPrimeStepAndTraceBridge.moebiusRadialTrace R : ℂ) * (R : ℂ) ^ (-s - 1) =
          (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * riemannZeta s)) ∧
     (∀ {m : ℕ}, 1 ≤ m →
        (m : ℝ) ^ 4 / ((m : ℝ) + 1 / 2) ^ 2 ≤ MeromorphicGammaPrimeStepAndTraceBridge.gammaSamplingRadius m ∧
        MeromorphicGammaPrimeStepAndTraceBridge.gammaSamplingRadius m ≤ (m : ℝ) ^ 2) ∧
     (∀ {R : ℝ}, 0 < R →
        |MeromorphicGammaPrimeStepAndTraceBridge.moebiusRadialTrace R| ≤ Real.pi * R / 2 ∧
        |∑' n : ℕ, if 1 ≤ n then
          (ArithmeticFunction.moebius n : ℝ) *
            MeromorphicGammaPrimeStepAndTraceBridge.radialKernelSecondDeriv n R else 0| ≤
          3 * Real.pi / R) ∧
     ((∀ s A : ℂ, 0 < A.re →
        FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor (1 - s) (1 / A) =
          FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s A ∧
        FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s A =
          FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s 1 ∧
        HasDerivAt (fun A' => FlattenedDiskAndGaussianComplexGammaAnchorBridge.xiZiComplexAnchor s A') 0 A) ∧
      (∀ m : ℕ, 1 ≤ m →
        MeromorphicGammaPrimeStepAndTraceBridge.gammaSamplingRadius (m + 1) /
          MeromorphicGammaPrimeStepAndTraceBridge.gammaSamplingRadius m =
          (1 + 1 / (2 * (m : ℝ))) ^ 4))) := by
  have hM := MeromorphicGammaPrimeStepAndTraceBridge.dualAnchor_comparison_and_rh_equiv_guardrail
  refine ⟨⟨fun {A} hA α => ImaginaryCoordinateGridAndWaveShearBridge.ofGaussGridCoord_toGaussGridCoord hA α,
      fun {A} hA t_α r_α t_β r_β =>
        ImaginaryCoordinateGridAndWaveShearBridge.gaussWaveShear_quotient_carry_identity hA t_α r_α t_β r_β,
      fun {A} hA α => ImaginaryCoordinateGridAndWaveShearBridge.ofEisenGridCoord_toEisenGridCoord hA α,
      ⟨ImaginaryCoordinateGridAndWaveShearBridge.eisenGrid_mod12JointCharSplit_compat.1,
       ImaginaryCoordinateGridAndWaveShearBridge.eisenGrid_mod12JointCharSplit_compat.2.2.2.2.1⟩,
      fun {N} hN x n => ImaginaryCoordinateGridAndWaveShearBridge.gaussAxisBoxCoord_realAxis_compat hN x n,
      fun {D} I => ImaginaryCoordinateGridAndWaveShearBridge.hnfQuotientTile_card I⟩,
    ⟨fun z n h => ProjectiveHyperbolaAndGaussFoldBridge.gauss_hyperbola_four_branch_rotation z n h,
      ⟨ProjectiveHyperbolaAndGaussFoldBridge.pc_guard2_norm25_refinement_witness.1,
       ProjectiveHyperbolaAndGaussFoldBridge.pc_guard2_norm25_refinement_witness.2.1,
       ProjectiveHyperbolaAndGaussFoldBridge.pc_guard2_norm25_refinement_witness.2.2.2.2⟩,
      fun χ n => ProjectiveHyperbolaAndGaussFoldBridge.epsteinDivisorSumDiscrete_doubled_fold χ n,
      ProjectiveHyperbolaAndGaussFoldBridge.gaussIdealMoebius_conv_chi4_eq_moebius,
      fun X => ProjectiveHyperbolaAndGaussFoldBridge.mertensSum_eq_primorialHead_sub_two_splitPrimes X⟩,
    ⟨fun x => ProjectiveCircleLemniscateAndCatalanBridge.cayleyProjCircle_norm_and_sign_flip x,
      fun θ => ProjectiveCircleLemniscateAndCatalanBridge.doubleCover_monodromy_and_halfAngle θ,
      fun {n} hn {z} hz hhyp =>
        ProjectiveCircleLemniscateAndCatalanBridge.bangZeroCircleSwitch_hyperbola_lemniscate hn hz hhyp,
      ProjectiveCircleLemniscateAndCatalanBridge.catalanWeightQ_tsum_eq_LFunction_char4C_two,
      fun A hA => ⟨(ProjectiveCircleLemniscateAndCatalanBridge.catalan_epstein_complexAnchor_and_disk_weld.1 A hA).1,
        (ProjectiveCircleLemniscateAndCatalanBridge.catalan_epstein_complexAnchor_and_disk_weld.1 A hA).2.2⟩⟩,
    ⟨fun {N} _ {χ} hχ2 hχ {s} ht hs =>
        RealCharPairedStrip4300AndSiegelEndpointBridge.dirichletL_real_stechkin_zero_free_off_real_4300 hχ2 hχ ht hs,
      fun {N} _ {χ} hχ2 hχ =>
        RealCharPairedStrip4300AndSiegelEndpointBridge.dirichletL_real_siegel_zero_at_most_one_simple_1100 hχ2 hχ,
      fun {N} _ {χ} hχ2 hχ {b} hb hb1 =>
        RealCharPairedStrip4300AndSiegelEndpointBridge.dirichletL_no_real_zero_iff_endpoint_pos_1100 hχ2 hχ hb hb1⟩,
    ⟨fun {q} {χZ} hχ μ hμ hμp hμl {B} hB hBl {s} hs0 hs1 =>
        RealCharConstructiveTailSignAndFeketeBridge.charFirstPrimitive_universal_cutoff_2q3
          hχ μ hμ hμp hμl hB hBl hs0 hs1,
      fun {q} {χZ} hχ hμ0 ν hν hνl {B'} hB' hB'l {s} hs0 hs1 =>
        RealCharConstructiveTailSignAndFeketeBridge.charSecondPrimitive_universal_cutoff_8q4
          hχ hμ0 ν hν hνl hB' hB'l hs0 hs1,
      fun {q} _ {χ} hχ {χZ} hlift {s} hs =>
        RealCharConstructiveTailSignAndFeketeBridge.fekete_mellin_eq_gamma_mul_LFunction hχ hlift hs,
      fun {q} _ {χ} hχ {χZ} hlift r m Q hfac hdeg hQ0 hnn s hs =>
        RealCharConstructiveTailSignAndFeketeBridge.fekete_mobius_nonneg_implies_LFunction_pos
          hχ hlift r m Q hfac hdeg hQ0 hnn s hs,
      fun {q} _ {χ} hχ2 hχ {χZ} hlift {T} {b} hT hb hb1 hpref htail =>
        RealCharConstructiveTailSignAndFeketeBridge.LFunction_re_split_pos_and_no_real_zero_1100
          hχ2 hχ hlift hT hb hb1 hpref htail⟩,
    ⟨fun ps hnd hp n => MeromorphicGammaPrimeStepAndTraceBridge.primeStep_local_order_neg_one_eq_moebius ps hnd hp n,
      fun {W} {p} hp hpW hW R => MeromorphicGammaPrimeStepAndTraceBridge.stageTraceS_mul_prime hp hpW hW R,
      fun {s} hs1 hs2 => MeromorphicGammaPrimeStepAndTraceBridge.moebiusRadialTrace_mellin_eq hs1 hs2,
      fun {m} hm => MeromorphicGammaPrimeStepAndTraceBridge.gammaSamplingRadius_bounds hm,
      fun {R} hR => ⟨(MeromorphicGammaPrimeStepAndTraceBridge.moebiusRadialTrace_second_deriv_bound hR).1,
        (MeromorphicGammaPrimeStepAndTraceBridge.moebiusRadialTrace_second_deriv_bound hR).2.2.2⟩,
      ⟨hM.1, fun m hm => (hM.2.2.1 m hm).2.2⟩⟩⟩

end

end

end ExactFlickerTheorem.RiemannHypothesis.Research.DeterministicFTDMExactSpeciesRHBridge
