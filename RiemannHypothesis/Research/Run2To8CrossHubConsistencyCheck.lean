module

public import RiemannHypothesis.Research.Imaginary2DContinuanceAndGamorialHub
public import RiemannHypothesis.Research.Run3ImaginaryOmegaFlatteningAndBurauHub
public import RiemannHypothesis.Research.Run4FPSKAndPvenClosureHub
public import RiemannHypothesis.Research.Run5Wall1AndHeckeClosureHub
public import RiemannHypothesis.Research.Run6ImaginaryBurauKatzSarnakHub
public import RiemannHypothesis.Research.Run7ComplexSmoothFlickerAndHardeningHub
public import RiemannHypothesis.Research.Run8WaveSumMod12AndEFTNativeHub
public import Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge
public import Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge
public import Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge
public import Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge
public import Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Run2To8CrossHubConsistencyCheck

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussNormSq)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP)

/-!
# Run 2–8 Cross-Hub Consistency Check (`v1.17.0`)

Thin `< 200`-line `module` verifying zero definitional drift across all 7 Stage-10 Run Hubs (`Run2`–`Run8`)
and all 7 Run-8 discrete `Goldbach.Research.PairedContinuation` bridges (`M1`–`M7`):
1. Structural isomorphism between `ImaginaryModularSignatureAndSpeciesBridge.EisenInt` and
   `OddChannelInvarianceMod12AndSquierConeBridge.EisenInt` (complementing `M9`'s `ColumnLatticeClock` equivalence);
2. Definitional equality of `M3.fullMod12Signature` and `M6.fullMod12Sig4`;
3. Unified coherence across `GaussInt`, `EisenInt`, `IndexedRSC5Tuple`, `#013` `WaveShearQuotientWitness`,
   `#067` OMC 6-cardinality conservation, Mod-12 4-rail rank, and Secant–Cayley Square-Cutoff bridges.
-/

abbrev RHEisen :=
  ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.EisenInt

abbrev M2Eisen :=
  ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.EisenInt

def toM2Eisen (z : RHEisen) : M2Eisen := ⟨z.re, z.om⟩

def ofM2Eisen (z : M2Eisen) : RHEisen := ⟨z.re, z.om⟩

theorem eisenInt_cross_module_iso :
    (∀ z : RHEisen, ofM2Eisen (toM2Eisen z) = z) ∧
    (∀ z : M2Eisen, toM2Eisen (ofM2Eisen z) = z) ∧
    (toM2Eisen 0 = 0 ∧ toM2Eisen 1 = 1) ∧
    (toM2Eisen ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.eisenOmega =
      ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.eisenOmega) ∧
    (∀ a b : RHEisen, toM2Eisen (a + b) = toM2Eisen a + toM2Eisen b ∧
      toM2Eisen (-a) = -toM2Eisen a ∧
      toM2Eisen (a * b) = toM2Eisen a * toM2Eisen b) ∧
    (∀ z : RHEisen,
      toM2Eisen (ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.eisenConj z) =
        ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.eisenConj (toM2Eisen z) ∧
      ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.eisenNormSq (toM2Eisen z) =
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.eisenNormSq z ∧
      (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.eisenInPrimaryS6 (toM2Eisen z) ↔
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge.eisenInPrimaryS6 z)) := by
  refine ⟨fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl, ⟨rfl, rfl⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, Iff.rfl⟩⟩

theorem mod12_signature_def_eq :
    ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge.fullMod12Signature =
      ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.fullMod12Sig4 :=
  rfl

theorem run2_to_8_cross_hub_consistency_check :
    -- (1) All 7 Run Hubs (`Run2`–`Run8`) coherent with shared `GaussInt` & `#013` `WaveShearQuotientWitness`
    ((∀ {α : GaussInt},
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 α →
        2 ≤ gaussNormSq α →
        (ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge.isGaussPrimaryPrime α ↔
          ∀ π : GaussInt,
            ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 π →
            2 ≤ gaussNormSq π → gaussNormSq π * gaussNormSq π ≤ gaussNormSq α →
            ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussSquareCutoffPrimaryPulse π α = 0)) ∧
      (∀ {α β : GaussInt},
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 α →
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.gaussInPrimaryQ1 β →
        ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge.gaussBigOmega
          (ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge.gaussPrimaryPart (α * β)) =
          ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge.gaussBigOmega α +
          ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge.gaussBigOmega β) ∧
      (ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat 4 = 12 ∧
        ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat 7 = 420) ∧
      (∀ (clk : ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.ColumnLatticeClock),
        0 < clk.row_step → 0 < clk.period → ∀ x y : ℤ,
        ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.inColumnLattice clk x y ↔
          ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.columnLatticePulse clk x y = 1) ∧
      (ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge.mod210TwinAdmissible.card = 15) ∧
      (∀ {p : ℕ}, Nat.Prime p → ∀ {π : GaussInt},
        ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge.isGaussPrimaryPrime π →
        π ∣ ⟨(p : ℤ), 0⟩ →
        (ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.ofGaussFPSKClock
          (ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge.mkFPSKRowClock π)).period = p) ∧
      (∀ W : WaveShearQuotientWitness, W.isZeroFiberHit →
        4 * (W.cardinal : ℤ) =
          ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge.sHat
            ((W.u_cof : ℤ) - W.d) ((W.u_cof : ℤ) + W.d) - 2 * W.u_cof) ∧
      (∀ (W : WaveShearQuotientWitness) {v₁ v₂ : ℕ}, W.u_cof = v₁ * v₂ → W.d ≤ v₁ → W.d ≤ v₂ →
        W.d * (v₁ + v₂) ≤ W.u_cof + W.d ^ 2)) ∧
    -- (2) `EisenInt` & `ColumnLatticeClock` cross-module coherence (`RH` ↔ `M2` ↔ `M9`)
    ((∀ z : RHEisen, ofM2Eisen (toM2Eisen z) = z) ∧
      (∀ (clk : ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.ColumnLatticeClock) (x y : ℤ),
        ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge.columnLatticePulse clk x y =
          ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge.columnLatticePulse
            (ExactFlickerTheorem.RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge.toM2Clock clk) x y)) ∧
    -- (3) `IndexedRSC5Tuple` & `#067` OMC 6-Card coherence (`M2, M3, M4, M5, M7`)
    ((∀ {n : ℕ}, 1 ≤ n → (indexedRSC5Of n).k + 2 * (indexedRSC5Of n).B + 3 * (indexedRSC5Of n).ell = bigOmega5UP n) ∧
      (∀ {n : ℕ}, bigOmega5UP n = 2 → n % 12 = 11 → exactSpeciesOf n = .P_B) ∧
      (∀ {S n : ℕ}, 1 ≤ S →
        n ∈ ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3.fourthRootCarrier S →
        bigOmega5UP n ≤ 3) ∧
      (∀ {E : ℕ} {W_win : Finset ℕ}, (∀ a ∈ W_win, a + 2 ≤ E) →
        (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore.omcLowerPrimes W_win).card =
          (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore.omcWitnessPA E W_win).card +
          (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore.omcMissSet E W_win).card)) ∧
    -- (4) Mod-12 4-rail rank coherence (`M3.fullMod12Signature = M6.fullMod12Sig4`)
    (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge.fullMod12Signature =
        ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.fullMod12Sig4 ∧
      ∀ {p₁ q₁ p₂ q₂ : ℕ}, Nat.Prime p₁ → Nat.Prime q₁ → 3 < p₁ → 3 < q₁ → 1 ≤ p₂ → 1 ≤ q₂ →
        Nat.Coprime p₂ 6 → Nat.Coprime q₂ 6 → Nat.Prime p₂ → bigOmega5UP q₂ = 2 →
        ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.fullMod12Sig4 (p₁ * q₁) ≠
          ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.fullMod12Sig4 (p₂ * q₂)) ∧
    -- (5) Secant–Cayley & Square-Cutoff coherence (`M5, M6`)
    ((∀ {M r : ℕ} (hM : 0 < M), r ≤ M →
        (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge.ProjRat.ofFrame M hM (r : ℤ)).cayleyCone.norm =
          gaussNormSq ⟨(M : ℤ), (r : ℤ)⟩) ∧
      (∀ {S : ℕ}, 4 ≤ S → ∀ {T : Finset ℕ},
        T ⊆ ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3.fourthRootCarrier S →
        ∀ q ∈ ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge.qHiBand S,
          ∀ n ∈ T, ¬ (q ^ 2 ∣ n))) := by
  have h2 := ExactFlickerTheorem.RiemannHypothesis.Research.Imaginary2DContinuanceAndGamorialHub.imaginary_2d_continuance_and_gamorial_master_hub
  have h3 := ExactFlickerTheorem.RiemannHypothesis.Research.Run3ImaginaryOmegaFlatteningAndBurauHub.run3_imaginary_omega_flattening_and_burau_master_hub
  have h4 := ExactFlickerTheorem.RiemannHypothesis.Research.Run4FPSKAndPvenClosureHub.run4_fpsk_pven_coverage_hecke_lighthouse_master_hub
  have h5 := ExactFlickerTheorem.RiemannHypothesis.Research.Run5Wall1AndHeckeClosureHub.run5_wall1_and_hecke_closure_master_hub.{0}
  have h6 := ExactFlickerTheorem.RiemannHypothesis.Research.Run6ImaginaryBurauKatzSarnakHub.run6_imaginary_burau_katzSarnak_master_hub
  have h7 := ExactFlickerTheorem.RiemannHypothesis.Research.Run7ComplexSmoothFlickerAndHardeningHub.run7_complex_smooth_flicker_and_hardening_master_hub.{0, 0}
  have h8 := ExactFlickerTheorem.RiemannHypothesis.Research.Run8WaveSumMod12AndEFTNativeHub.run8_waveSum_mod12_and_eft_native_master_hub.{0}
  refine ⟨⟨fun hQ h2n => h2.2.2.1.2.1 hQ h2n,
      fun ha hb => (h3.2.1.1 ha hb).1,
      ⟨h4.2.2.2.2.1.1, h4.2.2.2.2.1.2.2⟩,
      fun clk hr hp x y => h5.2.2.1.1 clk hr hp x y,
      h6.2.2.2.2.2.2.2.1.1,
      fun {p} hp {π} hπ hd => ((h7.2.2.2.2.1.2.2.2 hp).1 hπ hd).1,
      fun W hW => h8.2.1.2.2.2.2.2.2.2 W hW,
      fun W {v₁ v₂} hu h1 h2 => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge.waveShear_quadratic_cofactor_bound W hu h1 h2).1⟩,
    ⟨eisenInt_cross_module_iso.1,
      ExactFlickerTheorem.RiemannHypothesis.Research.Matched2DThetaWaxmanBeyondOneBridge.matched_2d_theta_waxman_beyond_one_summary.2.2.2.1.2.2⟩,
    ⟨fun hn => h8.2.2.1.1 hn,
      fun hbo h11 => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreR11Mod12DualRingExclusionBridge.r11_semiprime_excludes_squareful_B_and_forces_PB hbo h11).2.2.2.2,
      fun hS hn => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TwinPolignacCofactorAndCrossOrderingBridge.tz4_bigOmega_le_three_and_species hS hn).1,
      fun hwin => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge.bilateral_omc_ratchet_and_second_composite_summary.1 hwin).1⟩,
    ⟨mod12_signature_def_eq,
      fun hp1 hq1 hp13 hq13 hp2 hq2 hcop1 hcop2 hp2pr hq2bo =>
        (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.goldbach_full_mod12_R1_disjoint_and_r8_2_guard_mod12
          hp1 hq1 hp13 hq13 hp2 hq2 hcop1 hcop2).2.1 hp2pr hq2bo |>.2⟩,
    ⟨fun hM hrM => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge.secantParabola_cayleyCone_five_way_weld hM hrM).2.2.2.2.1,
      fun {S} hS {T} hT => (ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeOSPFtdmParsevalTypeIBridge.qhi_typeI_linear_interface_m1_id7_g263 hS hT).2.2.1⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Run2To8CrossHubConsistencyCheck
