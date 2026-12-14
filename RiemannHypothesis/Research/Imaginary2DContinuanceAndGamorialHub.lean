module

public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
public import RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import RiemannHypothesis.Research.AnalyticGamorialContinuanceBridge
public import RiemannHypothesis.Research.GaussianAnchorBisectionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.Imaginary2DContinuanceAndGamorialHub

open Complex Filter Set Topology
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
  (allExactSpecies14)

@[expose] public section

/-!
# Capstone Hub: Run-2 2D Imaginary Continuance, LPF/GPF Ownership, Prime-Pulse & Gamorial Bridge

Unifies the 7 Run-2 modules (`#01`, `#02`, `#03`, `#06`, `#07`, `#08`, `#09`) into one
standard-foundations-clean (`{propext, Classical.choice, Quot.sound}`), `< 350`-line Stage-10 hub.
Guardrails anchored: `IG-LPF-GUARD-1..2`, `IG-GEN-GUARD-1`, `GAM-GUARD-1..3`;
equation `(7)` signed corrected prefix remains honestly framed under standard analytic equivalence.
-/

theorem imaginary_2d_continuance_and_gamorial_master_hub :
    -- (#01) Gaussian/Eisenstein RSC, Omega-2 Hinge & D=23 Non-UFD Ideal HNF Controls
    ((((Finset.univ : Finset (Fin 4 × Fin 4 × Fin 4)).filter (fun t =>
        gaussI ^ t.1.1 * (gaussI ^ t.2.1.1) ^ 2 * (gaussI ^ t.2.2.1) ^ 3 = 1)).card = 16) ∧
      (∀ {D : ℕ} (A B : IdealHNF D), 0 < idealNorm B →
        (idealQRSignature A B).quotientNorm * idealNorm B +
            (idealQRSignature A B).remainderNorm = idealNorm A ∧
          (idealQRSignature A B).remainderNorm < idealNorm B) ∧
      (idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩)
        (idealMul ⟨3, 0, 1⟩ ⟨3, 2, 1⟩) = ⟨6, 0, 6⟩)) ∧
    -- (#02) 2D Grid Coordinates, Wave-Shear Carry & HNF Lattice Tile Reduction
    ((∀ {A q x : GaussInt}, A ≠ 0 →
        gaussQRSignature (A * q + x) A =
          ⟨q + (gaussQRSignature x A).quotient, (gaussQRSignature x A).remainder⟩) ∧
      (∀ {A : GaussInt}, A ≠ 0 → ∀ t_α r_α t_β r_β : GaussInt,
        let α := A * t_α + r_α
        let β := A * t_β + r_β
        let c := ImaginaryCoordinateGridAndWaveShearBridge.toGaussGridCoord A (α * β)
        let c_rem := ImaginaryCoordinateGridAndWaveShearBridge.toGaussGridCoord A (r_α * r_β)
        c.t_wave = (A * t_α * t_β + t_α * r_β + r_α * t_β) + c_rem.t_wave ∧
          c.r_slot = c_rem.r_slot) ∧
      (∀ {D : ℕ} (I : IdealHNF D), 0 < I.a → 0 < I.c → ∀ x y : ℤ,
        let res := ImaginaryCoordinateGridAndWaveShearBridge.hnfLatticeReduce I x y
        (res.2.2.1.toNat, res.2.2.2.toNat) ∈
          ImaginaryCoordinateGridAndWaveShearBridge.hnfQuotientTile I)) ∧
    -- (#03) Pinned Cube-Phase FTDM, Square-Cutoff Exact Flicker & 2D Turnover Conservation
    ((((Finset.univ : Finset (Bool × Bool)).filter (fun p =>
        (ImaginaryCubePhaseFTDMAndExactFlickerBridge.cubePhaseUnit p.1 p.2) ^ 3 = 1)).card = 1) ∧
      (∀ {α : GaussInt}, gaussInPrimaryQ1 α → 2 ≤ gaussNormSq α →
        (isGaussPrimaryPrime α ↔
          ∀ π : GaussInt, gaussInPrimaryQ1 π → 2 ≤ gaussNormSq π →
            gaussNormSq π * gaussNormSq π ≤ gaussNormSq α →
            ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussSquareCutoffPrimaryPulse π α = 0)) ∧
      (∀ sp A t (T_r : Finset GaussInt),
        (∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
          ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussTurnoverReal sp A t T_r sp₁ sp₂) =
          T_r.card ∧
        (∑ sp₁ ∈ allExactSpecies14, ∑ sp₂ ∈ allExactSpecies14,
          ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussTurnoverImag sp A t T_r sp₁ sp₂) =
          T_r.card)) ∧
    -- (#06) 2D LPF/GPF Ownership, Pseudo-History Bounds & IG-LPF-GUARD-1..2
    ((∀ {α π cof : GaussInt}, gaussInPrimaryQ1 α → 2 ≤ gaussNormSq α →
        ¬ isGaussPrimaryPrime α →
        ImaginaryLPFGPFOwnershipRulesBridge.IsGaussLPF π α → α = π * cof →
        gaussNormSq π * gaussNormSq π ≤ gaussNormSq α ∧
        ∀ π', ImaginaryLPFGPFOwnershipRulesBridge.IsGaussLPF π' (gaussPrimaryPart cof) →
          ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussLexLE π π') ∧
      (∀ {α π_g : GaussInt} {fs : List (GaussInt × ℕ)} {U : ℕ},
        ImaginaryLPFGPFOwnershipRulesBridge.IsGaussPrimaryFactorization α fs →
        2 ≤ gaussBigOmegaOf fs → (gaussNormSq α).toNat ≤ U →
        ImaginaryLPFGPFOwnershipRulesBridge.IsGaussGPF π_g α →
        isqrtExec U < (gaussNormSq π_g).toNat →
        let sp := ImaginaryLPFGPFOwnershipRulesBridge.gaussExactSpeciesOf fs
        sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C) ∧
      (ImaginaryLPFGPFOwnershipRulesBridge.IsGaussLPF ⟨1, 2⟩ ⟨5, 0⟩ ∧
        ImaginaryLPFGPFOwnershipRulesBridge.IsGaussGPF ⟨2, 1⟩ ⟨5, 0⟩ ∧
        (∀ I ∈ ImaginaryLPFGPFOwnershipRulesBridge.d23Factors,
          ImaginaryLPFGPFOwnershipRulesBridge.idealLexLE (⟨2, 0, 1⟩ : IdealHNF 23) I ∧
          ImaginaryLPFGPFOwnershipRulesBridge.idealLexLE I ⟨3, 2, 1⟩))) ∧
    -- (#07) Five-Way Single-Carrier Generator Lock, Voronoi Totient & IG-GEN-GUARD-1
    ((ImaginaryPrimePulseGeneratorBridge.GaussArithPulsePrimeSet =
        {α : GaussInt | isGaussPrimaryPrime α} ∧
       ImaginaryPrimePulseGeneratorBridge.GaussFirstOwnerPrimeSet =
        {α : GaussInt | isGaussPrimaryPrime α}) ∧
      (∀ {W π : GaussInt}, W ≠ 0 → isGaussPrimaryPrime π → ¬ (π ∣ W) →
        ImaginaryPrimePulseGeneratorBridge.reduceVoronoiPoly (W * π)
          (ImaginaryPrimePulseGeneratorBridge.voronoiPolyMul
            (ImaginaryPrimePulseGeneratorBridge.voronoiUnitPoly W)
            (ImaginaryPrimePulseGeneratorBridge.voronoiLiftPoly W π) -
            ImaginaryPrimePulseGeneratorBridge.voronoiStrikePoly W π) =
          ImaginaryPrimePulseGeneratorBridge.voronoiUnitPoly (W * π) ∧
        ImaginaryPrimePulseGeneratorBridge.gaussTotient (W * π) =
          (gaussNormSq π - 1).toNat * ImaginaryPrimePulseGeneratorBridge.gaussTotient W) ∧
      ((⟨0, -1⟩ : GaussInt) ∈ ImaginaryPrimePulseGeneratorBridge.voronoiTileFinset ⟨1, 1⟩ ∧
        (gaussQRSignature ((⟨0, -1⟩ : GaussInt) + ⟨1, 1⟩ * ⟨-1, 0⟩) ⟨-1, 3⟩).quotient ≠ 0 ∧
        ImaginaryPrimePulseGeneratorBridge.gaussLocalOrderSum 0 [⟨1, 2⟩] ⟨1, 2⟩ = 0 ∧
        ImaginaryPrimePulseGeneratorBridge.gaussLocalOrderSum 0 [⟨1, 2⟩] ⟨2, 1⟩ = 1)) ∧
    -- (#08) Analytic Gamorial Continuance, Tail Bias Descent & GAM-GUARD-1..3
    ((∀ w : ℂ, 1 + w ≠ 0 →
        AnalyticGamorialContinuanceBridge.gammaAnchorCenter (w + 1) =
          (w + 1) * AnalyticGamorialContinuanceBridge.gammaAnchorCenter w) ∧
      (∀ v : ℤ, ∀ W : ℕ, 1 < W → Squarefree W →
        Tendsto (fun R => AnalyticGamorialContinuanceBridge.stageTraceS_param v W R / R) atTop
          (𝓝 ((Real.pi / 2) *
            ∏ p ∈ W.primeFactors, (1 - 1 / (p : ℝ)) * (1 + (v : ℝ) / (p : ℝ))))) ∧
      (∀ (ps : List ℕ) (q : ℕ), 2 ≤ q → (∀ p ∈ ps, 2 ≤ p) →
        0 < AnalyticGamorialContinuanceBridge.tailBiasD ps -
          AnalyticGamorialContinuanceBridge.tailBiasD (q :: ps)) ∧
      (∀ (P : ℕ) (R : ℝ), 1 ≤ P → 0 ≤ R →
        |(R ^ 4 / 2) * ∑' p : ℕ, (if P < p ∧ Nat.Prime p then
          ∑' m : ℕ, (if 1 ≤ m then (((p : ℝ) * (m : ℝ)) ^ 4)⁻¹ else 0) else 0)| ≤
          (Real.pi ^ 4 / 90) * R ^ 4 / (3 * (P : ℝ) ^ 3)) ∧
      (AnalyticGamorialContinuanceBridge.dirPrefixH ({1 + Complex.I} : Finset ℂ)
        (AnalyticGamorialContinuanceBridge.gammaAnchorCenter (star (0 : ℂ)) + star (-1)) ≠
        star (AnalyticGamorialContinuanceBridge.dirPrefixH ({1 + Complex.I} : Finset ℂ)
          (AnalyticGamorialContinuanceBridge.gammaAnchorCenter 0 + (-1))))) ∧
    -- (#09) Gaussian (1+i) Anchored Bisection, Clip-Pair Conservation & Asymmetric Ledger Witnesses
    ((∀ {W : GaussInt}, W ≠ 0 →
        ImaginaryPrimePulseGeneratorBridge.voronoiTileFinset
          (GaussianAnchorBisectionBridge.gaussAnchorDouble W) =
          ((ImaginaryPrimePulseGeneratorBridge.voronoiTileFinset W) ×ˢ
            ({false, true} : Finset Bool)).image
            (fun p => GaussianAnchorBisectionBridge.gaussDoubleLiftSlot W p.1 p.2)) ∧
      (∀ {W : GaussInt} (P : GaussInt → Prop) [DecidablePred P] (χ : GaussInt → ℤ),
        W ≠ 0 →
        (∀ a ∈ ImaginaryPrimePulseGeneratorBridge.voronoiTileFinset W,
          χ (GaussianAnchorBisectionBridge.gaussDoubleLiftSlot W a true) =
            -χ (GaussianAnchorBisectionBridge.gaussDoubleLiftSlot W a false)) →
        ∑ z ∈ ImaginaryPrimePulseGeneratorBridge.voronoiTileFinset
            (GaussianAnchorBisectionBridge.gaussAnchorDouble W),
          χ z * (if P z then 1 else 0) =
          (GaussianAnchorBisectionBridge.clipPairLedger W P χ).unmatchedClipSum) ∧
      (GaussianAnchorBisectionBridge.clipPairLedger ⟨0, 5⟩ (fun z => gaussNormSq z ≤ 4)
        GaussianAnchorBisectionBridge.gaussCheckerSign = ⟨0, 13, 5⟩ ∧
       GaussianAnchorBisectionBridge.clipPairLedger ⟨0, 5⟩ (fun z => gaussNormSq z ≤ 9)
        GaussianAnchorBisectionBridge.gaussCheckerSign = ⟨4, 21, -3⟩ ∧
       GaussianAnchorBisectionBridge.bilateralBothStrikes ⟨0, 5⟩ ⟨1, 2⟩ ⟨1, 2⟩ = 10 ∧
       GaussianAnchorBisectionBridge.bilateralBothStrikes ⟨0, 5⟩ ⟨2, 1⟩ ⟨1, 2⟩ = 0)) := by
  have h1 := d23_valid_prime_ideals_and_exact_mul
  have h3a := ImaginaryCubePhaseFTDMAndExactFlickerBridge.cubePhasePinned_stabilizer_card_eq_one
  have h6lpf := ImaginaryLPFGPFOwnershipRulesBridge.ig_lpf_guard1_norm5_conjugate_tie_breaking
  have h6d23 := ImaginaryLPFGPFOwnershipRulesBridge.ig_lpf_guard2_d23_ideal_hnf_ownership
  have h7lock := ImaginaryPrimePulseGeneratorBridge.gauss_five_way_law1_single_carrier_lock
  have h7ov := ImaginaryPrimePulseGeneratorBridge.ig_gen_guard_1_overhang_witness
  have h7ord := ImaginaryPrimePulseGeneratorBridge.gaussLocalOrder_1p2i_vs_2pi_witness
  have h8cont := AnalyticGamorialContinuanceBridge.decoupled_w_W_continuance_and_spine
  have h8g1 := AnalyticGamorialContinuanceBridge.gam_guard_1_zero_weight_sum_and_asymptotic_slope
  have h8tb := AnalyticGamorialContinuanceBridge.tailBiasD_euler_descent_and_pos_decrease
  have h8eq7 := AnalyticGamorialContinuanceBridge.eq7_log_tail_remainder_and_honest_rh_boundary
  have h8g3 := AnalyticGamorialContinuanceBridge.gam_guard_3_schwarz_conjugation_scope_and_one_add_I_counterexample
  have h9bi := GaussianAnchorBisectionBridge.a1p2i_bilateral_separation_witness
  refine ⟨⟨fullGaussRSC_unitGaugeStabilizer_card_16,
      fun A B hB => idealQRSignature_reconstruct A B hB, h1.2.2.2.1⟩,
    ⟨fun hA => ImaginaryCoordinateGridAndWaveShearBridge.gaussQRSignature_add_mul hA,
      fun hA tα rα tβ rβ =>
        let hw := ImaginaryCoordinateGridAndWaveShearBridge.gaussWaveShear_quotient_carry_identity hA tα rα tβ rβ
        ⟨hw.1, hw.2.1⟩,
      fun I ha hc x y => (ImaginaryCoordinateGridAndWaveShearBridge.hnfLatticeReduce_spec I ha hc x y).2.2.2.2.2.2⟩,
    ⟨h3a, fun hQ h2 => ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussPrimaryPrime_iff_zero_squareCutoff_pulses hQ h2,
      fun sp A t T_r =>
        let ht := ImaginaryCubePhaseFTDMAndExactFlickerBridge.gaussTurnover_2D_conservation sp A t T_r
        ⟨ht.1, ht.2.2.1⟩⟩,
    ⟨fun hQ h2 hnp hlpf hfac => ImaginaryLPFGPFOwnershipRulesBridge.gaussLPF_square_cutoff hQ h2 hnp hlpf hfac,
      fun hfac hΩ2 hU hgpf hgt => ImaginaryLPFGPFOwnershipRulesBridge.gaussAboveSqrt_k0_species_extinction hfac hΩ2 hU hgpf hgt,
      ⟨h6lpf.2.2.2.2.2.2.2.2.1, h6lpf.2.2.2.2.2.2.2.2.2.1, h6d23.2.2.2.2.2.2.2.2.2.2⟩⟩,
    ⟨⟨h7lock.1, h7lock.2.1⟩,
      fun hW hπ hnd => ImaginaryPrimePulseGeneratorBridge.voronoiPrefixWave_poly_and_totient hW hπ hnd,
      ⟨h7ov.1, h7ov.2.2, h7ord.1, h7ord.2.1⟩⟩,
    ⟨h8cont.1, h8g1.2.2,
      fun ps q hq hps => (h8tb.1 ps q hq hps).2.1,
      h8eq7.2.2.2, h8g3.2.2.2.2⟩,
    ⟨fun hW => GaussianAnchorBisectionBridge.voronoiTileFinset_anchorDouble_eq hW,
      fun P _ χ hW hopp => (GaussianAnchorBisectionBridge.clipPairLedger_conservation hW P χ hopp).1,
      ⟨GaussianAnchorBisectionBridge.v_neg5_5_norm_le_4_ledger_witness,
        GaussianAnchorBisectionBridge.v_neg5_5_norm_le_9_ledger_witness,
        h9bi.2.2.2.2.2.2.1, h9bi.2.2.2.2.2.2.2.2.2.2.1⟩⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.Imaginary2DContinuanceAndGamorialHub
