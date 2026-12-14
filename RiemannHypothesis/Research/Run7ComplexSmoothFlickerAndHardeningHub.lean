module

public import RiemannHypothesis.Research.Run6ImaginaryBurauKatzSarnakHub
public import RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
public import RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge
public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.SquierComplexLDLAndFiveUPClockHardeningBridge
public import RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
public import RiemannHypothesis.Research.SmoothedLegendreL4ZetaFourPointBridge
public import RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Run7ComplexSmoothFlickerAndHardeningHub

open Complex Matrix Filter Asymptotics
open scoped Classical BigOperators FourierTransform ComplexOrder
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.Research.Gate4JacobsthalCharacterConservation
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilExplicitFormulaBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilContourMellinExplicitBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GuinandWeilHorizontalCapDecayBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.KatzSarnakGRH8SymplecticFamilyBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryQuarterTurnEulerAndBiasBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.UnifiedColumnLatticeFPSKClockBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeLowWeightThetaKernelPrelims
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOneSidedFourthMomentBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Run6ImaginaryBurauKatzSarnakHub
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ComplexSmoothFlickerAndPseudoAbsorberBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierComplexLDLAndFiveUPClockHardeningBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.Eisenstein6KAndSmoothHannPoissonBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL4ZetaFourPointBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge

@[expose] public section

/-!
# Run-7 Capstone Hub: `ComplexSmoothFlicker`, Complex Hardening, `L⁴` Pairing & `G4-B`

Thin `< 200`-line Stage-10 capstone unifying `Run6ImaginaryBurauKatzSarnakHub` with all seven
Run-7 `RiemannHypothesis.Research` modules (`1A`, `1B`, `2A-Fix`, `2A`, `2B`, `3A`, `3B`).
-/

universe u v

theorem run7_complex_smooth_flicker_and_hardening_master_hub :
    -- (0) Run-6 Upstream Backbone (Wall #1, All-k Hecke Zero-Free, Legendre L4, Twin Gate 4)
    ((∀ {N : ℕ} [NeZero N], 2 ≤ N → ∀ {χ : DirichletCharacter ℂ N}, χ.IsPrimitive →
        ∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
          ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, ContourResidueShiftContract χ N_cut α t₀ σ (dirichletArchAndPoleSide χ N_cut α t₀ σ)
              (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re)) ∧
      (∀ (N_cut : ℕ) {α : ℝ}, 0 < α → ∀ (t₀ : ℝ) {σ : ℝ}, 1 < σ →
        ∃ ρ : ℕ → ℂ, ∃ m : ℕ → ℕ, ContourResidueShiftContract (1 : DirichletCharacter ℂ 1) N_cut α t₀ σ (zetaArchAndPoleSide N_cut α t₀ σ)
            (fun f => ∑' k : ℕ, (m k : ℝ) * (primeLogGaussianWeilKernel N_cut α t₀ f (ρ k - (1 / 2 : ℂ))).re)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k → ∀ {s : ℂ}, 1 - c / Real.log ((k : ℝ) + |s.im| + 3) ≤ s.re → heckeLFunction k s ≠ 0)) ∧
    -- (1A) Pure-Discrete 2D De/Rehydrator, All-k Timing & Walsh-Hadamard Parity (0 ℝ/ℂ, 0 Classical)
    ((∀ a b : GaussInt, ∀ fs₁ fs₂ : List (GaussInt × ℕ), gaussInPrimaryQ1 a → gaussInPrimaryQ1 b →
        a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
        let D := dehydrateGauss (gaussQ1ChiralCarry a b) (fs₁ ++ fs₂)
        (gaussQ1ChiralCarry a b = 1 ∨ gaussQ1ChiralCarry a b = -gaussI) ∧
        rehydrateGauss D = gaussPrimaryPart (a * b) ∧ gaussQ1ChiralCarry a b * (D.aSq * D.tRoot ^ 2) = gaussPrimaryPart (a * b)) ∧
      (∀ a b : EisenInt, ∀ fs₁ fs₂ : List (EisenInt × ℕ), eisenInPrimaryS6 a → eisenInPrimaryS6 b →
        a = listPrimePowProd2D fs₁ → b = listPrimePowProd2D fs₂ →
        let D := dehydrateEisen (eisenS6ChiralCarry a b) (fs₁ ++ fs₂)
        (eisenS6ChiralCarry a b = 1 ∨ eisenS6ChiralCarry a b = -eisenOmega) ∧
        rehydrateEisen D = eisenPrimaryPart (a * b) ∧ eisenS6ChiralCarry a b * (D.aSq * D.tRoot ^ 2) = eisenPrimaryPart (a * b)) ∧
      (∀ {R : Type u} [CommRing R] (k : ℕ) (u_k : R) (fs : List (R × ℕ)), u_k * (kFree2D k fs * kRoot2D k fs ^ k) = u_k * listPrimePowProd2D fs) ∧
      (∀ π : GaussInt, π ≠ 0 → ∀ e : ℕ, (gaussPowClock π e).period * (gaussPowClock π e).row_step = (gaussNormSq π).toNat ^ e ∧
        (1 ≤ e → ∀ x y : ℤ, columnLatticePulse (gaussPowClock π e) x y = 1 → columnLatticePulse (gaussPowClock π (e - 1)) x y = 1)) ∧
      (∀ I : IndexedRSC5Tuple, I.s ≤ I.ell → I.j0 = I.j - I.s → (I.j = 0 ↔ I.B = 0) → ¬ (I.k = 0 ∧ I.j = 0 ∧ I.ell = 0) →
        liouvilleParity2D I * pseudoModelBParity2D I = (if I.B + I.ell = 0 then 1 else -1) ∧
        ((if isGroup2AllEvenOmega_2D I then (1 : ℤ) else 0) =
          (if isGroup1PSSQ_2D I then 1 else 0) + (if isGroup2EvenPB_2D I then 1 else 0) + (if isGroup2MixedEven_2D I then 1 else 0)))) ∧
    -- (1B) ComplexSmoothFlicker: 2D H_{π,e} Poisson, Hecke-Theta PS_SQ, Model-B r=-1, P-2 & Euler Decoupling
    ((∀ {X Y : ℝ} (_ : 0 < X) (_ : 0 < Y) {φ₁ φ₂ : ℝ → ℂ} (_ : Continuous φ₁) (_ : Continuous φ₂) {b : ℝ} (_ : 1 < b),
        (φ₁ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) → (𝓕 φ₁ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) →
        (φ₂ =O[cocompact ℝ] fun y : ℝ => |y| ^ (-b)) → (𝓕 φ₂ =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-b)) →
        ∀ (π : GaussInt) (_hπ : π ≠ 0) {e : ℕ} (_he : 1 ≤ e), let clk_e := gaussPowClock π e; let clk_prev := gaussPowClock π (e - 1)
        (∑' p : ℤ × ℤ, (bandpass2D (gaussNormSq π) clk_e clk_prev p.1 p.2 : ℂ) * φ₁ ((p.1 : ℝ) / X) * φ₂ ((p.2 : ℝ) / Y)) =
          ((X * Y / ((clk_prev.period * clk_prev.row_step : ℕ) : ℝ) : ℝ) : ℂ) * ∑' mn : ℤ × ℤ, if isDualSublatticeMode clk_e clk_prev mn.1 mn.2 then 0 else 𝓕 φ₁ (clockDualFreqX clk_e X mn.1) * 𝓕 φ₂ (clockDualFreqY clk_e Y mn.1 mn.2)) ∧
      (∀ (k : ℕ) {X : ℝ} (_hX : 0 < X), (1 ≤ k → (4 : ℂ) * ∑' α : {α : GaussInt // gaussInPrimaryQ1 α}, (gaussIntToComplex α.1) ^ (4 * k) * Complex.exp (-Real.pi * ((gaussNormSq α.1 : ℝ) : ℂ) / (X : ℂ)) = ((X ^ (4 * k + 1) * heckeTheta4k k X : ℝ) : ℂ)) ∧
        (6 : ℂ) * ∑' β : {β : EisenInt // eisenInPrimaryS6 β}, (if 2 ≤ eisenNormSq β.1 then (eisenIntToComplex (eisenPrimaryPart (β.1 ^ 2))) ^ (6 * k) * Complex.exp (-Real.pi * ((Real.sqrt (eisenNormSq (eisenPrimaryPart (β.1 ^ 2)) : ℝ) : ℝ) : ℂ) / (X : ℂ)) else 0) = ((eisenTheta6k (2 * k) (1 / X) : ℝ) : ℂ) - 6 * Complex.exp (-Real.pi / (X : ℂ))) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∀ (m : ℕ) {s : ℂ}, 1 < s.re →
        ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then heckePsi m a.1 * ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * heckeLFunction (k * m) ((k : ℂ) * s) = heckeLFunction m s) ∧
        ((∑' a : {a : GaussInt // gaussInPrimaryQ1 a}, if ∀ π, isGaussPrimaryPrime π → ¬ (π ^ k ∣ a.1) then ((gaussNormSq a.1 : ℝ) : ℂ) ^ (-s) else 0) * zetaQi ((k : ℂ) * s) = zetaQi s))) ∧
    -- (2A-Fix) Hardened Non-Stub Gaussian Model-A/B & Model-B EvenΩ Cancellation
    ((∀ (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}, (∀ π ∈ S, isGaussPrimaryPrime π) → (∀ π ∈ S, ‖θ π‖ = 1) → 0 < s.re →
        let B := gaussianLocalPseudoSpeciesBundle S θ s; B.modelAEuler 1 = B.totalEuler ∧ B.modelBEuler 1 = B.totalEuler) ∧
      (∀ (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ}, (∀ π ∈ S, isGaussPrimaryPrime π) → (∀ π ∈ S, ‖θ π‖ = 1) → 0 < s.re →
        (gaussianLocalPseudoSpeciesBundle S θ s).totalEuler + (gaussianLocalPseudoSpeciesBundle S (fun π => -θ π) s).modelBEuler (-1) = 2 * ∏ π ∈ S, (1 + θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s)))) ∧
    -- (2A) Squier Complex LDLᴴ Transport, PosDef Spectral Lock & 5UP Clock Trichotomy
    ((∀ {s₁ s₂ : GaussRat}, IsSquierCone3Rat s₁ → IsSquierCone3Rat s₂ →
        (squierComplexTransport s₁ s₂)ᴴ * squierH3InvC s₂ * squierComplexTransport s₁ s₂ = squierH3InvC s₁) ∧
      (∀ {s : GaussRat}, IsSquierCone3Rat s → (squierH3InvC s).PosDef ∧ ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squierH3InvC s *ᵥ v)).re) ∧
      (∀ (p₀ : GaussInt × Fin 3) (rest : List (GaussInt × Fin 3)), (∀ p ∈ p₀ :: rest, InSquierCone3 p.1) →
        let s₁ := squierSplitS p₀.1; let W := closedPrimeChainC s₁ (p₀ :: rest)
        (∀ v : Fin 3 → ℂ, (star (W *ᵥ v) ⬝ᵥ (squierH3InvC s₁ *ᵥ (W *ᵥ v))).re = (star v ⬝ᵥ (squierH3InvC s₁ *ᵥ v)).re) ∧
        (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 → W *ᵥ v = lam • v → ‖lam‖ = 1) ∧
        W.det = (-1 : ℂ) ^ (p₀ :: rest).length * ((p₀ :: rest).map fun p => gaussRatToComplex (gaussAngularRecip 1 (gaussRatOfInt p.1))).prod) ∧
      (∀ {p : ℕ}, Nat.Prime p →
        (∀ {π : GaussInt}, isGaussPrimaryPrime π → π ∣ ⟨(p : ℤ), 0⟩ → (ofGaussFPSKClock (mkFPSKRowClock π)).period = p ∧
          ((ofGaussFPSKClock (mkFPSKRowClock π)).row_step = 1 ↔ p = 2 ∨ p % 4 = 1) ∧ ((ofGaussFPSKClock (mkFPSKRowClock π)).row_step = p ↔ p % 4 = 3)) ∧
        (∀ {π : EisenInt}, isEisenPrimaryPrime π → π ∣ ⟨(p : ℤ), 0⟩ → (mkEisenColumnLatticeClock π).period = p ∧
          ((mkEisenColumnLatticeClock π).row_step = 1 ↔ p = 3 ∨ p % 3 = 1) ∧ ((mkEisenColumnLatticeClock π).row_step = p ↔ p % 3 = 2)))) ∧
    -- (2B) Eisenstein Weight-6k L'/L, Smooth Hann-Gaussian Poisson & R6-GUARD-KS2 Variance
    ((∀ (k : ℕ) {s : ℂ}, 1 < s.re → (-deriv (eisenHeckeLFunction k) s / eisenHeckeLFunction k s = -∑' p : Nat.Primes, eisenHeckeLogTermDeriv k p s) ∧
        -eisenHeckeLogTermDeriv k ⟨2, Nat.prime_two⟩ s = -eisenHeckeLogTermDeriv 0 ⟨2, Nat.prime_two⟩ s) ∧
      (∀ {a N : ℝ}, 0 < a → 0 < N → ∀ φ : ℝ, hannGaussianTest a N φ 0 = 0 ∧
        (∑' k : ℤ, hannGaussianTest a N φ k = ∑' m : ℤ, 𝓕 (hannGaussianTest a N φ) m) ∧
        ‖𝓕 (hannGaussianTest a N 0) 0‖ ≤ 2 * Real.sqrt (Real.pi / a) * (Real.pi ^ 2 / (a * N ^ 2))) ∧
      (∀ {K : ℕ}, 1 ≤ K → ∀ (P : Finset ℕ) (c φ : ℕ → ℝ),
        ∑ k ∈ Finset.Icc 1 K, hannFamilyWeight K k * (splitPrimeCosSum P c φ k) ^ 2 = splitVarianceDiag K P c φ + splitVarianceOffDiag K P c φ)) ∧
    -- (3A & 3B) Smoothed Legendre L⁴ + Gate G6 & GRH61a Twin Gate 4 G4-B / R6-GUARD-T4
    ((∀ {a b : ℝ}, 0 < a → a < b → ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ 1 →
        fejerMellinTransform a b ρ = ((a : ℂ) ^ (ρ + 1) - 2 * (((a + b) / 2 : ℝ) : ℂ) ^ (ρ + 1) + (b : ℂ) ^ (ρ + 1)) / ((((b - a) / 2 : ℝ) : ℂ) * ρ * (ρ + 1)) ∧
        fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) ∧
        ‖fejerMellinTransform a b ρ‖ ≤ 9 * ((b - a) / 2) * a ^ (ρ.re - 1) / (1 + |ρ.im| * (((b - a) / 2) / b)) ^ 2) ∧
      (∀ {ι : Type v} (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ), DyadicFourPointPairingHyp I w γ →
        DyadicFourPointZeroCorrelationContract ∧ LegendreConjectureTarget ∧
        (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
        (∀ S : ℕ, 33 ≤ S → lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1))) ∧
      ((2 * Real.log (3 / 2 : ℝ) < 1 ∧ 0 < Real.log 2 ∧ buchstabCapRatio < 1 ∧ (2 : ℝ) < critBrunTitchmarsh ∧ (2442 / 1000 : ℝ) < critBrunTitchmarsh) ∧
        mod210TwinAdmissible.card = 15 ∧
        (∀ {P_Siegel : Prop}, TwinGate4HeathBrownInterface P_Siegel → (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k)))) := by
  have h6 := run6_imaginary_burau_katzSarnak_master_hub
  have h1a := complex_exact_flicker_derehydrator_and_timing_offsets_summary.{u}
  have h1b := complex_smooth_flicker_and_pseudo_absorber_summary
  have h2a := squier_complex_ldl_and_fiveup_clock_hardening_summary
  have h2b := eisenstein_6k_and_smooth_hann_poisson_summary
  have h3b := grh61a_twin_gate4_envelope_and_guard_t4_summary
  exact ⟨h6.1,
    ⟨h1a.1, h1a.2.1, h1a.2.2.2.1, h1a.2.2.2.2.1, h1a.2.2.2.2.2.2.2.2.2⟩,
    ⟨h1b.1, h1b.2.1, h1b.2.2.2.2.1⟩,
    ⟨fun S θ _ hs hθ hr => gaussianLocalPseudoSpeciesBundle_modelAB_at_one S θ hs hθ hr,
     fun S θ _ hs hθ hr => (gaussianLocalPseudoSpeciesBundle_modelB_evenOmega_cancel S θ hs hθ hr).1⟩,
    ⟨h2a.2.2.2.1, h2a.2.2.2.2.1, h2a.2.2.2.2.2.1, h2a.2.2.2.2.2.2⟩,
    ⟨h2b.2.2.2.2.1, h2b.2.2.2.2.2.2.1, h2b.2.2.2.2.2.2.2.2⟩,
    ⟨(smoothed_legendre_l4_zeta_four_point_summary.{0, 0}).1, (smoothed_legendre_l4_zeta_four_point_summary.{0, v}).2.2, ⟨h3b.1, h3b.2.1.1, h3b.2.1.2.2⟩⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Run7ComplexSmoothFlickerAndHardeningHub
