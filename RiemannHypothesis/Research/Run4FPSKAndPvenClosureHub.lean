module

public import RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import RiemannHypothesis.Research.ImaginaryKernelCoverageAndClippedTransferBridge
public import RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
public import RiemannHypothesis.Research.EuclideanAnchorLighthouseCriticalStripBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Run4FPSKAndPvenClosureHub

open Complex Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.DualChannelSQABackbone
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (lighthouseCoprimeSlots)
open ExactFlickerTheorem.RiemannHypothesis.Research.BetaOctupoleContinuationArchiveImport
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge (gaussFactorList)
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.BilateralBurauMUREnergyBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianFPSKPhaseKeyingBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryKernelCoverageAndClippedTransferBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.EuclideanAnchorLighthouseCriticalStripBridge

@[expose] public section

/-!
# Capstone Hub: Run-4 `FPSK`, Pven Well-Order, Coverage, 9-Channel `H_reg` & Lighthouse (`#13`–`#16`)

Unifies the 5 Run-4 Stage-10 modules (`#13`, `#14a`, `#14b`, `#15`, `#16` Locked Option D2) into one
standard-foundations-clean (`{propext, Classical.choice, Quot.sound}`), `< 200`-line capstone hub.
Preserves `LAW-4` pure-discrete quarantine on `#13`, `#14a`, `#14b` and explicit guardrails
`V4-GUARD-2`, `V4-GUARD-6..9`, `PVEN-GUARD-E1`, `PVEN-GUARD-CONJ`, and `C5-GUARD-1`.
(Option D1 finite-rectangle Cauchy contour shift is explicitly queued for Run 5.)
-/

theorem run4_fpsk_pven_coverage_hecke_lighthouse_master_hub :
    -- (#13) 2D Gaussian FPSK Row-Clock, Conjugate Mirror, Shell Round-Trip & Swap Rejection
    ((∀ d : GaussInt, d ≠ 0 → (mkFPSKRowClock d).period * (mkFPSKRowClock d).row_step = (gaussNormSq d).toNat ∧
        ∀ x y s : ℕ, ((mkFPSKRowClock d).row_step ∣ y → wOrth (mkFPSKRowClock d).period x ((mkFPSKRowClock d).slope * y) =
            ((mkFPSKRowClock d).period : ℤ) * bPulseGauss d ⟨(x : ℤ), (y : ℤ)⟩ - 1) ∧
          wOrth (mkFPSKRowClock d).period (x + s * (mkFPSKRowClock d).period) ((mkFPSKRowClock d).slope * y) =
            wOrth (mkFPSKRowClock d).period x ((mkFPSKRowClock d).slope * y)) ∧
      (∀ π : GaussInt, isGaussPrimaryPrime π → 5 ≤ gaussNormSq π → 0 < π.im → ∀ e : ℕ, 1 ≤ e →
        ((mkFPSKRowClock (π ^ e)).slope : ℤ) + ((mkFPSKRowClock (gaussConj π ^ e)).slope : ℤ) = gaussNormSq π ^ e) ∧
      (∀ π : GaussInt, ∀ e : ℕ, 1 ≤ e → fpskDecodeShell ((e : ℤ) * π.re, (e : ℤ) * π.im, e) (e * e) = (π, e)) ∧
      (fpskSpeciesOrthogonal (fpskSpeciesSignatureOf (gaussFactorList ⟨5, 0⟩)) (fpskSpeciesSignatureOf (gaussFactorList ⟨3, 4⟩)) ∧
       fpskSameWeightArcNumerator 0 2 3 false true = 1) ∧
      (bPulseGauss ⟨1, 2⟩ ⟨5, 0⟩ = 1 ∧ bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨3, 4⟩ = 1 ∧ bPulseGauss (⟨2, 1⟩ ^ 2) ⟨5, 0⟩ = 0) ∧
      (bPulseGauss ⟨1, 2⟩ ⟨3, 1⟩ = 1 ∧ bPulseGauss ⟨2, 1⟩ ⟨3, 1⟩ = 0 ∧ bPulseGauss ⟨1, 2⟩ ⟨2, 1⟩ = 0 ∧ bPulseGauss ⟨2, 1⟩ ⟨2, 1⟩ = 1)) ∧
    -- (#14a) Eisenstein LPF/GPF Well-Order, `PVEN-GUARD-E1`, `D=23` HNF, `PVEN-GUARD-CONJ` & Pven-Gap Collapse
    ((∀ (α : EisenInt) (h2 : 2 ≤ eisenNormSq α), ∃ π : EisenInt, IsEisenLPF π α ∧ IsEisenGPF (Classical.choose (exists_isEisenGPF h2)) α) ∧
      ((⟨4, 2⟩ : EisenInt) = ⟨2, 0⟩ * ⟨2, 1⟩ ∧ IsEisenLPF ⟨2, 1⟩ ⟨4, 2⟩ ∧ ¬ IsEisenLPF ⟨2, 0⟩ ⟨4, 2⟩ ∧ bPulseEisen ⟨2, 0⟩ ⟨4, 2⟩ = 1) ∧
      (IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧ IsValidIdealHNF 23 ⟨2, 1, 1⟩ ∧ idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩) ∧
      (gaussNormConj ⟨1, 2⟩ = ⟨2, 1⟩ ∧ eisenNormConj ⟨3, 1⟩ = ⟨3, 2⟩) ∧
      (∀ lo hi : ℕ, pvenToRunLengthHom (oddPvenLabeledGapPolynomial lo hi) = oddCompositeRunPolynomial lo hi) ∧
      pvenToRunLengthHom (oddPvenLabeledGapPolynomial 56 63) = (Polynomial.X : Polynomial ℚ) ^ 6 ∧
      pvenToRunLengthHom (gaussRowPvenGapPoly 1 20 27) = (Polynomial.X : Polynomial ℚ) ^ 6) ∧
    -- (#14b) Clipped `ℚ` Prime-Step Transfer, `V4-GUARD-7/8`, 2nd-Clock Carry, Hex Rounding & Cyclic Burau
    ((∀ (v : ℤ) {π : GaussInt} (_hπ : isGaussPrimaryPrime π) {ps : List GaussInt} (_hpw : ps.Pairwise (· ≠ ·))
        (_hpr : ∀ q ∈ ps, isGaussPrimaryPrime q) (_hnm : π ∉ ps) (U : ℕ) (R : ℚ),
        gaussLocalOrderTraceQ v (π :: ps) U R =
          gaussLocalOrderTraceQ v ps U R + ((v - 1 : ℤ) : ℚ) * gaussLocalOrderTraceQ v ps (U / (gaussNormSq π).toNat) (R / (gaussNormSq π : ℚ)) -
            (v : ℚ) * gaussLocalOrderTraceQ v ps (U / ((gaussNormSq π).toNat ^ 2)) (R / (gaussNormSq π : ℚ) ^ 2)) ∧
      ((∀ (v : ℤ) (U : ℕ) (R : ℚ), gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨1, 2⟩] U R = gaussLocalOrderTraceQ v [⟨1, 1⟩, ⟨2, 1⟩] U R) ∧
        gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨1, 2⟩] ⟨2, 1⟩ = 1 ∧ gaussLocalOrderSum (-1) [⟨1, 1⟩, ⟨2, 1⟩] ⟨2, 1⟩ = -1) ∧
      (∀ {α π : GaussInt} (_hπ : π ≠ 0), let sig2 := gaussQRSignature α (π * π); let sig1 := gaussQRSignature α π; let r2_div := gaussQRSignature sig2.remainder π
        (sig2.quotient * π + r2_div.quotient) * π + r2_div.remainder = α ∧ (π ∣ α ↔ r2_div.remainder = 0) ∧
        (π ∣ α → sig1.remainder = 0 ∧ sig1.quotient = sig2.quotient * π + r2_div.quotient)) ∧
      (gaussLocalOrderSum (-1) BilateralBurauMUREnergyBridge.ps50 ⟨9, 9⟩ = -1 ∧
        (∀ ps : List GaussInt, ps.Pairwise (· ≠ ·) → (∀ q ∈ ps, isGaussPrimaryPrime q) → (⟨3, 0⟩ : GaussInt) ∈ ps →
          gaussLocalOrderSum (-1) ps ⟨9, 9⟩ = 0)) ∧
      ((∀ α β : EisenInt, 3 * eisenNormSq (eisenQRSignature α β).remainder ≤ eisenNormSq β) ∧
        eisenNormSq (⟨5, 0⟩ : EisenInt) < 3 * eisenNormSq (eisenSquareRoundQR ⟨-3, -2⟩ ⟨5, 0⟩).remainder) ∧
      ((∀ {W : ℕ}, Squarefree W → ∀ E : ℕ, (bilateralPrefixCoset W E).card = ∏ p ∈ W.primeFactors, (p - if p ∣ E then 1 else 2)) ∧
        (bilateralPrefixCoset 30 32).card = 3 ∧ listQuadraticEnergy (cyclicGapsFromIndices 30 [1, 13, 19]) = 324 ∧
        (bilateralPrefixCoset 210 212).card = 15 ∧
        listQuadraticEnergy (cyclicGapsFromIndices 210 [1, 13, 19, 31, 43, 61, 73, 103, 109, 139, 151, 169, 181, 193, 199]) = 3708)) ∧
    -- (#15) 9-Channel FPSK, `H_reg(s)` (`V4-GUARD-2`), Support-Filtered `SQA`, Hecke `ψ_k` & `C5-GUARD-1`
    ((∀ (S : Finset GaussInt) (θ : GaussInt → ℂ) {s : ℂ},
        (∀ π ∈ S, isGaussPrimaryPrime π) → (∀ π ∈ S, ‖θ π‖ = 1) → 1 < s.re →
        let B := gaussianLocalPseudoSpeciesBundle S θ s
        (∑ c : PseudoSpecies9, pseudoSpecies9ChannelValue B c) =
          ∏ π ∈ S, (1 - θ π * ((gaussNormSq π : ℝ) : ℂ) ^ (-s))⁻¹) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖hRegLogLocal z‖ ≤ 2 * ‖z‖ ^ 2) ∧
      (∀ z : ℂ, ‖z‖ < 1 → (1 - Complex.I * z)⁻¹ = (1 - z) ^ (-Complex.I) * hRegLocal z) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        Multipliable (fun π : {π : GaussInt // isGaussPrimaryPrime π} =>
          hRegLocal (((gaussNormSq π.1 : ℝ) : ℂ) ^ (-s))) ∧ hRegEuler s ≠ 0) ∧
      (∀ (S : Finset ℕ) (χ : ℕ → ℤ) (s : ℂ),
        (∀ p ∈ S, 1 ≤ p) → (∀ p ∈ S, χ p = -1 ∨ χ p = 1) → (∀ p ∈ S, 1 - (p : ℂ) ^ (-(2 * s)) ≠ 0) →
        finiteEulerChannel S χ s = squarefreeSpine S χ s * sharedSQABackbone S s) ∧
      (heckePsi 1 ⟨1, 2⟩ ≠ heckePsi 1 ⟨2, 1⟩) ∧
      (∀ k n : ℕ, ∑ α ∈ q1NormFinset n, ((gaussIntToComplex α) ^ (4 * k)).im = 0) ∧
      (∀ k : ℕ, (∀ t : ℝ, 1 ≤ t → 0 < heckeTheta4k k t) →
        ∀ σ : ℝ, 0 < heckeLambdaReal k σ ∧ heckeLambda k (σ : ℂ) ≠ 0)) ∧
    -- (#16) `lcmAnchorNat` Lighthouse Ladder, Octupole Continuation, Pincer Cross-Sep & `10^5` Contraction
    ((lcmAnchorNat 4 = 12 ∧ lcmAnchorNat 5 = 60 ∧ lcmAnchorNat 7 = 420) ∧
      (∀ B : ℕ, 4 ≤ B → 3 ≤ lcmAnchorNat B ∧ 4 ∣ lcmAnchorNat B) ∧
      (∀ B : ℕ, 5 ≤ B → 20 ∣ lcmAnchorNat B) ∧
      (∀ B : ℕ, 4 ≤ B → ∀ s : ℂ, 0 < s.re →
        Summable (fun j : ℕ => ‖signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s‖)) ∧
      (∀ B : ℕ, 4 ≤ B → ∀ s : ℂ, -1 < s.re →
        Summable (fun j : ℕ => ‖screenedWaveBlock (lcmAnchorNat B) (j + 1) s‖)) ∧
      (∀ B : ℕ, 5 ≤ B → ∀ s : ℂ, -2 < s.re →
        Summable (fun j : ℕ => signedLighthouseWaveBlock (lcmAnchorNat B) (j + 1) chi4Z s)) ∧
      ((lighthouseCoprimeSlots 12).card = 4 ∧
        (lighthouseCoprimeSlots 60).card = 16 ∧
        (lighthouseCoprimeSlots 420).card = 96) ∧
      ((∀ u ≤ 60, chi4Z (60 - u) = -chi4Z u) ∧
        (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u) = 0 ∧
        (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60)) = 0 ∧
        (∑ u ∈ lighthouseCoprimeSlots 60, chi4Z u * (2 * (u : ℤ) - 60) ^ 2) = 0) ∧
      ((∀ u ≤ 420, chi4Z (420 - u) = -chi4Z u) ∧
        (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u) = 0 ∧
        (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420)) = 0 ∧
        (∑ u ∈ lighthouseCoprimeSlots 420, chi4Z u * (2 * (u : ℤ) - 420) ^ 2) = 0) ∧
      (c5P4_A60_bilateralErrHi.u * (c5P4_A60_bilateralSpineLo.v : ℤ) <
        c5P4_A60_bilateralSpineLo.u * (c5P4_A60_bilateralErrHi.v : ℤ)) ∧
      ((100000 : ℤ) * (c5P4_A60_errHi.u * (c5P4_A12_errLo.v : ℤ)) <
        c5P4_A12_errLo.u * (c5P4_A60_errHi.v : ℤ))) :=
  ⟨gaussian_fpsk_phase_keying_summary,
   (let hp := imaginary_pven_well_order_and_burau_gap_summary
    ⟨fun α h2 => let ⟨π, hlpf, hgpf⟩ := hp.1 α h2; ⟨π, hlpf, (isEisenGPF_unique hgpf (Classical.choose_spec (exists_isEisenGPF h2))) ▸ hgpf⟩, hp.2⟩),
   imaginary_kernel_coverage_and_clipped_transfer_summary,
   gaussian_nine_channel_fpsk_and_hreg_summary,
   euclidean_anchor_lighthouse_critical_strip_summary⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Run4FPSKAndPvenClosureHub
