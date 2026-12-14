module

public import Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine
public import Goldbach.Research.PairedContinuation.OMCPairedPeriodicMaskAndSparseSweepEngine
public import Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
public import Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet
public import Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine
public import Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
public import FTDM_Orthogonal_WaveModulator.FTDMWaveform
public import Topologies.EuclideanFractionSignatures
public import FlickerWaveform.EuclideanAnchorBridge
public import Operations.OMC.SignedOMC5iBER_Arithmetic
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import Operations.OMC.NativeOmegaV4_OSPBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExternalMathDiscreteCrossWiringBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
  (GaussInt gaussI gaussConj gaussNormSq chi4Int)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (FractionPair euclideanFractionSigExec terminalConvergent mixedRadixPlaceExec
   factorialAnchor ef18_anchor_terminates_iff_dvd eulerTailPincer pincerWidthQ
   ef25_factorial_tail_pincer)
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
  (lcmAnchorNat lcmAnchorSeq lcm_ef02_divisibility_hierarchy_and_termination_sandwich)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
  (exactSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP omegaQuarterTurnRotor triadicIndexedRotor)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
  (orthCombWeightInt chi4BurauParam chi4BurauParam_iter_four_eq_id burauStep
   gaussFTDMWeight gaussFTDMWeight_holomorphic_vs_hermitian_energy
   gaussMirror_even_real_and_odd_imag_neg_sq)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMWaveform
  (FTDMWindowDeconstruction buildFTDMWindowDeconstruction
   ftdmWindowDeconstruction_exact_partition
   ftdmWindowDeconstruction_lpfFiber_disjoint_and_sum
   ftdmWindowDeconstruction_nativeOmegaV4_rotor_compat)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic
  (signedOMCComplement bangZeroOMCComplement signedOMCComplement_emod_eq_add_bangZero
   unitCircleRotor unitCircleRotor_quarterTurn_to_bangZero_imag
   unitCircleRotor_halfTurn_switches_bangZero_omc)
open ExactFlickerTheorem.Operations.OMC.NegativePseudoPrimeParityBridge
  (mod30WheelLanes omcUpperSqStruckLanes)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge
  (omc_wheel_three_tier_sq_immunity_and_e66_note)
open ExactFlickerTheorem.TwinPrimes.SignedPolignacTwinBridge
  (IsSignedOMCTargetPair postBangZeroNegSqStruckLanes)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WheelOrthogonalSplitEngine
  (wheelClassSumZ wheelProjZ wheelResidZ finiteConvZ nuAdmWheel
   goldbach_wheel_orthogonal_split_int finiteConvZ_wheelProjZ_mul
   nuAdmWheel_prime_pow nuAdmWheel_mul_of_coprime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPairedPeriodicMaskAndSparseSweepEngine
  (OMCSegment wholeOMCSegment ValidOMCPartition summarizeOMCSegment
   foldOMCSummaries segmented_equals_whole rawPairWeight rawPairWeight_hasPeriod
   windowSum windowCount_div_mod)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
  (ramanujanScaledHyperplaneProj ramanujan_integer_parseval_conservation
   g4_reciprocal_carry_mirror_law wheelResidZ_unit_wave_eq_ramanujan_and_dc_annihilate
   wheelResidZ_full_wave_zero_sum_and_dc_annihilate
   native_omega_v4_rotor_triadic_synthesis
   screened_cube_frontier_prime_iff_unitCircleRotor_im_one
   chi4BurauParam_rotor_and_square_sign_alignment
   chi4BurauParam_prime_square_alignment)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch23GoldbachGeneralGcdF37AndTwoBankRatchet
  (goldbachWheelEta singularSeriesOdd
   goldbach_generalGcd_f37_period_and_waveBorrow_conservation
   goldbach_allM_wheel_cancellation_and_singularSeries_ratio
   goldbach_twoBank_ratchet_coarseReserve_iff_refinement_and_chiralVoid_collapse)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MultiplicativeChebyshevLogFreeEngine
  (primorialUpTo lcmAnchorUpTo multVonMangoldtStep
   speciesProdSQA speciesProdCA speciesProdSQB speciesProdSQACA speciesProdSQBCA
   lcmAnchorUpTo_eq_lcmAnchorNat_and_seq lcmAnchorUpTo_eq_six_singleSource_species_prod
   species_step_classification eulerPincerNum eulerLoDen eulerHiNum eulerHiDen
   eulerPincer_strict_sandwich_nat eulerTailPincer_weld)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
  (ProjRat MobiusZ2 projRat_signedOMCTargetPair_semicircle_and_wheel_immunity
   projRat_gaussInt_sq_eq_cayleyCone projNorm_mod_ne_zero_of_mod4_eq_three)

/-!
# External-Math Discrete Cross-Wiring Bridge (`LAW-4` & `LAW-5` Clean)

Pure discrete (`ℕ / ℤ / ℚ`) cross-wiring bridge with zero `ℝ`/`ℂ`/`Analysis` imports:
1. **`G2.65` ↔ Stage `H3` ↔ `G2.62`:**
   - Wheel-multiple orthogonal convolution split (`wheelProjZ`/`wheelResidZ`), Ramanujan Parseval
     conservation (`ramanujanScaledHyperplaneProj`), `OMCSegmentSummary` partition conservation
     (`segmented_equals_whole`), and `W`-periodic `rawPairWeight` quotient/remainder collapse.
   - `nuAdmWheel` CRT multiplicativity welded directly to `G2.62`'s `goldbachWheelEta` /
     `singularSeriesOdd`, `F37` wave-borrow + `G4` carry mirror conservation, and two-bank
     chiral void collapse.
2. **`G2.66` ↔ Restored `#059` ↔ `#150`/`#151`:**
   - 6-channel ExactSpecies decomposition of `lcmAnchorUpTo` (`lcmAnchorSeq.prod m`), `#150`
     mixed-radix termination transfer to `factorialAnchor`, and `#150` `eulerTailPincer` width/gap
     sandwich.
   - Lossless `#059` `FTDMWindowDeconstruction` (Chain-3 cube absorbers + disjoint LPF fibers +
     Native Rotor compatibility) welded to `G2.66` `multVonMangoldtStep` & `exactSpeciesOf`.
3. **`G2.64` + `#149` ↔ `#136` + `#133` + `#146`/`#147` + Stage `H3-B`:**
   - `ProjRat` Cayley cone & `GaussInt` mirror split welded to `#136` `unitCircleRotor`, `#133`
     `chi4BurauParam` / `gaussFTDMWeight`, `#151` `lcmAnchorNat` pole exclusion, `#149`/`#147`
     Mod-30 wheel immunity, and Stage `H3-B` cube-frontier primality & square-sign alignment.
-/

-- ============================================================================
-- SECTION 1: `G2.65` ↔ STAGE `H3` ↔ `G2.62`
-- ============================================================================

/-- **`G2.65` ↔ Stage `H3` Wheel-Ramanujan Convolution & Segment-Partition Bridge:**
    1. Expands `T^2 * finiteConvZ f f (K * W)` into the exact `G2.65` wheel-multiple closed form
       plus orthogonal cross/residual terms;
    2. Welds `wheelResidZ f 1 W` to Stage `H3` integer Parseval conservation (`W^2 ∑ f^2 - W (∑ f)^2`)
       and lifts zero-sum DC-bias annihilation across full `T * W` waves;
    3. Couples Stage `H3` `OMCSegmentSummary` partition conservation (`segmented_equals_whole`) with
       `O(1)` quotient/remainder counting of `W`-periodic `rawPairWeight`. -/
theorem g265_stageH3_wheel_ramanujan_and_segment_bridge
    (f X : ℕ → ℤ) (W T K M s n : ℕ) (P : Finset ℕ) (segments : List OMCSegment)
    (ps : List ℕ) (x_bias : ℤ)
    (hW : 0 < W) (hpart : ValidOMCPartition M segments) (hd_ps : ∀ p ∈ ps, p ∣ W) :
    (((T : ℤ) ^ 2) * finiteConvZ f f (K * W) =
      (((K : ℤ) + 1) * (wheelClassSumZ f W T 0) ^ 2 +
        (K : ℤ) * ∑ a ∈ Finset.Ico 1 W, wheelClassSumZ f W T a * wheelClassSumZ f W T (W - a)) +
        2 * finiteConvZ (wheelProjZ f W T) (wheelResidZ f W T) (K * W) +
        finiteConvZ (wheelResidZ f W T) (wheelResidZ f W T) (K * W)) ∧
    (∑ r ∈ Finset.range W, (wheelResidZ f 1 W r) ^ 2 =
      (W : ℤ) ^ 2 * (∑ r ∈ Finset.range W, (f r) ^ 2) -
        (W : ℤ) * (∑ r ∈ Finset.range W, f r) ^ 2) ∧
    (∑ x ∈ Finset.range (T * W), wheelResidZ f W T x = 0 ∧
     ∑ x ∈ Finset.range (T * W), (X x + x_bias) * wheelResidZ f W T x =
       ∑ x ∈ Finset.range (T * W), X x * wheelResidZ f W T x) ∧
    foldOMCSummaries M P segments = summarizeOMCSegment M P (wholeOMCSegment M) ∧
    windowSum (rawPairWeight M ps) s n =
      (n / W) * windowSum (rawPairWeight M ps) 0 W +
        windowSum (rawPairWeight M ps) (s % W) (n % W) := by
  have hsplit := goldbach_wheel_orthogonal_split_int f W T (K * W)
  rw [finiteConvZ_wheelProjZ_mul f W T K hW] at hsplit
  have hunit := wheelResidZ_unit_wave_eq_ramanujan_and_dc_annihilate W f X x_bias
  have hparseval : ∑ r ∈ Finset.range W, (wheelResidZ f 1 W r) ^ 2 =
      (W : ℤ) ^ 2 * (∑ r ∈ Finset.range W, (f r) ^ 2) -
        (W : ℤ) * (∑ r ∈ Finset.range W, f r) ^ 2 := by
    have hsq : ∀ r ∈ Finset.range W,
        (wheelResidZ f 1 W r) ^ 2 = (ramanujanScaledHyperplaneProj W f r) ^ 2 := fun r _ =>
      congrArg (· ^ 2) (hunit.1 r)
    rw [Finset.sum_congr rfl hsq]
    exact ramanujan_integer_parseval_conservation W f
  have hfull := wheelResidZ_full_wave_zero_sum_and_dc_annihilate f X W T hW x_bias
  exact ⟨hsplit, hparseval, ⟨hfull.1, hfull.2.2⟩,
    segmented_equals_whole M P segments hpart,
    windowCount_div_mod (rawPairWeight M ps) (rawPairWeight_hasPeriod M ps W hd_ps) s n⟩

private theorem nuAdmWheel_prod_oddPrimes (P : Finset ℕ) (E : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    nuAdmWheel (∏ p ∈ P, p) E = ∏ p ∈ P, nuAdmWheel p E := by
  induction P using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty, Finset.prod_empty]
      unfold nuAdmWheel
      rw [Finset.range_one, Finset.filter_singleton]
      simp
  | @insert q s hqs ih =>
      have hq_pr : Nat.Prime q := hP q (Finset.mem_insert_self q s)
      have hs_pr : ∀ p ∈ s, Nat.Prime p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        exact (Nat.coprime_primes hq_pr (hs_pr p hp)).mpr fun heq => hqs (heq ▸ hp)
      rw [Finset.prod_insert hqs, Finset.prod_insert hqs,
        nuAdmWheel_mul_of_coprime q (∏ p ∈ s, p) E hcop, ih hs_pr]

/-- **`G2.65` ↔ `G2.62` ↔ Stage `H3` Wheel/Singular-Series, `F37` Mirror & Two-Bank Bridge:**
    1. Proves exact CRT product multiplicativity of `nuAdmWheel` over any odd-prime finset `P` and
       identifies its normalized product directly with `G2.62`'s `goldbachWheelEta P M` and
       `singularSeriesOdd P_M` ratio bound;
    2. Pairs `G2.62`'s `#013` reflected wave-borrow identity with Stage `H3` `G4` reciprocal carry
       mirror conservation;
    3. Attaches `G2.62`'s degree-`{0, 1}` chiral void collapse over `P_E`. -/
theorem g265_g262_nuAdmWheel_singularSeries_and_twoBank_bridge
    (P P_M : Finset ℕ) (M : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) (hPM : ∀ p ∈ P_M, 3 ≤ p)
    (hmem : ∀ p ∈ P, p ∈ P_M ↔ p ∣ M) :
    nuAdmWheel (∏ p ∈ P, p) (2 * M) = ∏ p ∈ P, nuAdmWheel p (2 * M) ∧
    (∏ p ∈ P, ((nuAdmWheel p (2 * M) : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) = goldbachWheelEta P M ∧
    (goldbachWheelEta P M / singularSeriesOdd P_M =
      Batch20BucketReserveW10AntiShieldAndLegendreH1.goldbachRailFactor P *
        Batch20BucketReserveW10AntiShieldAndLegendreH1.goldbachRailFactor (P_M \ P) ∧
     0 ≤ goldbachWheelEta P M / singularSeriesOdd P_M ∧
     goldbachWheelEta P M / singularSeriesOdd P_M ≤
       Batch20BucketReserveW10AntiShieldAndLegendreH1.goldbachRailFactor P) ∧
    (∀ (A F a : ℕ), 0 < A → a ≤ F →
      let borrow := if F % A < a % A then 1 else 0
      let rem := if F % A < a % A then A + F % A - a % A else F % A - a % A
      (F - a) / A = F / A - a / A - borrow ∧ (F - a) % A = rem ∧
      F - a = A * (F / A - a / A - borrow) + rem) ∧
    (∀ (E d K x Qx rx : ℤ), E = d * K → x = d * Qx + rx → 0 < rx → rx < d →
      E - x = d * (K - Qx - 1) + (d - rx) ∧ 0 < d - rx ∧ d - rx < d ∧ Qx + (K - Qx - 1) + 1 = K) ∧
    (∀ (E : ℕ) (P_E : Finset ℕ) (u : ℤ), (∀ a ∈ P_E, a ≤ E ∧ 2 ≤ E - a) →
      (∀ a ∈ P_E, Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.upperFirstOwnerCount E a = 0 ∨
        Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.upperFirstOwnerCount E a = 1) ∧
      ∑ a ∈ P_E, Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.chiralSign4Z a *
        u ^ (Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.upperFirstOwnerCount E a) =
        (∑ a ∈ P_E.filter (fun a => Nat.Prime (E - a)),
          Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.chiralSign4Z a) +
        (∑ a ∈ P_E.filter (fun a => ¬ Nat.Prime (E - a)),
          Batch23GoldbachGeneralGcdF37AndTwoBankRatchet.chiralSign4Z a) * u) := by
  have hcrt := nuAdmWheel_prod_oddPrimes P (2 * M) fun p hp => (hP p hp).1
  have heta : (∏ p ∈ P, ((nuAdmWheel p (2 * M) : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) =
      goldbachWheelEta P M := by
    have hfactor : ∀ p ∈ P,
        ((nuAdmWheel p (2 * M) : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ) =
          if p ∣ M then 1 else ((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ) := by
      intro p hp
      obtain ⟨hp_pr, hp3⟩ := hP p hp
      have hpp : nuAdmWheel p (2 * M) = if p ∣ 2 * M then p - 1 else p - 2 := by
        simpa [pow_one, pow_zero, one_mul] using nuAdmWheel_prime_pow p 1 (2 * M) hp_pr le_rfl
      have hnd2 : ¬ (p ∣ 2) := fun hd => by linarith [Nat.le_of_dvd (by norm_num) hd]
      have hdvd_iff : p ∣ 2 * M ↔ p ∣ M :=
        ⟨fun h => (hp_pr.dvd_mul.mp h).resolve_left hnd2, fun h => dvd_mul_of_dvd_right h 2⟩
      have hp1_ne : ((p - 1 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast Nat.sub_ne_zero_of_lt (by linarith : 1 < p)
      rw [hpp]
      by_cases hM : p ∣ M
      · simp [hM, hdvd_iff.mpr hM, div_self hp1_ne]
      · simp [hM, mt hdvd_iff.mp hM]
    rw [Finset.prod_congr rfl hfactor,
      ← Finset.prod_filter_mul_prod_filter_not P (fun p => p ∣ M)]
    have h1 : (∏ p ∈ P.filter (fun p => p ∣ M),
        if p ∣ M then (1 : ℚ) else ((p - 2 : ℕ) : ℚ) / ((p - 1 : ℕ) : ℚ)) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [(Finset.mem_filter.mp hp).2]
    rw [h1, one_mul]
    unfold goldbachWheelEta
    exact Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
  have hrat := (goldbach_allM_wheel_cancellation_and_singularSeries_ratio).2 P P_M M
    (fun p hp => (hP p hp).2) hPM hmem
  exact ⟨hcrt, heta, hrat,
    goldbach_generalGcd_f37_period_and_waveBorrow_conservation.1,
    g4_reciprocal_carry_mirror_law,
    goldbach_twoBank_ratchet_coarseReserve_iff_refinement_and_chiralVoid_collapse.{0, 0, 0}.2.2.2.2.1⟩

-- ============================================================================
-- SECTION 2: `G2.66` ↔ RESTORED `#059` ↔ `#150` / `#151`
-- ============================================================================

/-- **`G2.66` ↔ `#150`/`#151` 6-Species LCM Anchor, Termination Transfer & Euler Pincer Bridge:**
    1. Identifies `#151`'s `lcmAnchorSeq.prod m` with `G2.66`'s 6-channel ExactSpecies product;
    2. Binds `#150` mixed-radix termination along `lcmAnchorSeq` to `cDen ∣ lcmAnchorUpTo m` and
       transfers it unconditionally to `#150`'s `factorialAnchor`;
    3. Welds `#150`'s `eulerTailPincer` rational width `1 / (d * d!)` to `G2.66`'s pure-`ℕ` strict
       sandwich `eulerPincerNum d * eulerHiDen d < eulerHiNum d * eulerLoDen d`. -/
theorem g266_lcmAnchor_sixSpecies_termination_and_eulerPincer_bridge
    (x : FractionPair) (m d : ℕ) (hd : 0 < d) :
    (lcmAnchorSeq.prod m =
      primorialUpTo m * speciesProdSQA m * speciesProdCA m *
        speciesProdSQB m * speciesProdSQACA m * speciesProdSQBCA m) ∧
    ((mixedRadixPlaceExec lcmAnchorSeq x m).rem = 0 ↔
      (terminalConvergent (euclideanFractionSigExec x)).cDen ∣ lcmAnchorUpTo m) ∧
    ((mixedRadixPlaceExec lcmAnchorSeq x m).rem = 0 →
      (mixedRadixPlaceExec factorialAnchor x m).rem = 0) ∧
    (let P := eulerTailPincer (eulerPincerNum d : ℤ) d hd
     P.loNum = (eulerPincerNum d : ℤ) ∧ P.loDen = eulerLoDen d ∧
     P.hiNum = (eulerHiNum d : ℤ) ∧ P.hiDen = eulerHiDen d ∧
     pincerWidthQ P = Rat.divInt 1 (((d * Nat.factorial d : ℕ) : ℤ)) ∧
     eulerPincerNum d * eulerHiDen d < eulerHiNum d * eulerLoDen d) := by
  have hlcm := lcmAnchorUpTo_eq_lcmAnchorNat_and_seq m
  have h6 := lcmAnchorUpTo_eq_six_singleSource_species_prod m
  have hterm : (mixedRadixPlaceExec lcmAnchorSeq x m).rem = 0 ↔
      (terminalConvergent (euclideanFractionSigExec x)).cDen ∣ lcmAnchorUpTo m := by
    rw [ef18_anchor_terminates_iff_dvd, ← hlcm.2]
  have hfac := (lcm_ef02_divisibility_hierarchy_and_termination_sandwich m).2.2 x
  have hweld := eulerTailPincer_weld d hd
  have hwidth := (ef25_factorial_tail_pincer (eulerPincerNum d : ℤ) d hd).2
  have hsnd := eulerPincer_strict_sandwich_nat d hd
  exact ⟨hlcm.2.symm.trans h6, hterm, hfac, hweld.1, hweld.2.1, hweld.2.2.1, hweld.2.2.2,
    hwidth, hsnd⟩

/-- **`G2.66` ↔ `#059` `FTDMWindowDeconstruction` Species, LPF-Fiber & Triadic Rotor Bridge:**
    On any positive window `W` (`D := buildFTDMWindowDeconstruction W`):
    1. Exposes lossless `#059` cardinality conservation (`units + primesPA + chain2PseudoSq + other`),
       pairwise disjoint `lpfChannelFiber q`, and Chain-3 cube-absorber partition;
    2. Identifies `D.primesPA` with `Nat.Prime`, `exactSpeciesOf n = .P_A`, `multVonMangoldtStep n = n`,
       and `#146` `omegaQuarterTurnRotor = gaussI = triadicIndexedRotor I.k I.B I.ell`;
    3. Locks `D.chain2PseudoSq` to `(omegaQuarterTurnRotor (bigOmega5UP n)).im = 0` and non-prime-power
       composites to `multVonMangoldtStep n = 1`. -/
theorem g266_ftdmWindowDeconstruction_species_and_rotor_bridge
    (W : Finset ℕ) (h_pos : ∀ n ∈ W, 1 ≤ n) :
    let D := buildFTDMWindowDeconstruction W
    D.units.card + D.primesPA.card + D.chain2PseudoSq.card + D.otherComposites.card = W.card ∧
    (∀ q₁ q₂ : ℕ, q₁ ≠ q₂ → Disjoint (D.lpfChannelFiber q₁) (D.lpfChannelFiber q₂)) ∧
    (W.filter (fun n => 2 ≤ n ∧ ¬ Nat.Prime n)).card =
      D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card ∧
    (∑ q ∈ (D.chain2PseudoSq ∪ D.otherComposites).image Nat.minFac, (D.lpfChannelFiber q).card =
      D.chain2PseudoSq.card + D.chain3CubeAbsorbers.card + D.lpfResidualComposites.card) ∧
    (∀ n ∈ W, 2 ≤ n →
      (n ∈ D.primesPA ↔ Nat.Prime n ∧ exactSpeciesOf n = .P_A) ∧
      (n ∈ D.primesPA →
        let I := indexedRSC5Of n
        multVonMangoldtStep n = n ∧
        omegaQuarterTurnRotor (bigOmega5UP n) = gaussI ∧
        omegaQuarterTurnRotor (bigOmega5UP n) = triadicIndexedRotor I.k I.B I.ell) ∧
      (n ∈ D.chain2PseudoSq → (omegaQuarterTurnRotor (bigOmega5UP n)).im = 0) ∧
      (¬ Nat.Prime n → ¬ IsPrimePow n → multVonMangoldtStep n = 1)) := by
  dsimp only
  set D := buildFTDMWindowDeconstruction W
  have hpart := ftdmWindowDeconstruction_exact_partition W h_pos
  have hlpf := ftdmWindowDeconstruction_lpfFiber_disjoint_and_sum D
  refine ⟨hpart.2.2.2.2.2, hlpf.1, hlpf.2.1, hlpf.2.2, fun n hnW hn2 => ?_⟩
  have hrot := ftdmWindowDeconstruction_nativeOmegaV4_rotor_compat D (n := n)
  have hsp := species_step_classification n hn2
  have hmem_pa : n ∈ D.primesPA ↔ Nat.Prime n ∧ exactSpeciesOf n = .P_A := by
    rw [hpart.2.1, Finset.mem_filter]
    exact ⟨fun ⟨_, hp⟩ => ⟨hp, hsp.1.mpr hp⟩, fun ⟨hp, _⟩ => ⟨hnW, hp⟩⟩
  refine ⟨hmem_pa, fun hnPA => ?_, hrot.2, fun _ hnpp => ?_⟩
  · have hp : Nat.Prime n := (hmem_pa.mp hnPA).1
    have hmvm : multVonMangoldtStep n = n := by
      have hmf : n.minFac = n :=
        (hp.eq_one_or_self_of_dvd n.minFac (Nat.minFac_dvd n)).resolve_left
          (Nat.minFac_prime hp.ne_one).ne_one
      unfold multVonMangoldtStep
      simp only [hp.isPrimePow, ↓reduceIte, hmf]
    have hrotn := hrot.1 hnPA
    exact ⟨hmvm, hrotn.1, hrotn.2.1⟩
  · unfold multVonMangoldtStep
    simp only [hnpp, ↓reduceIte]

-- ============================================================================
-- SECTION 3: `G2.64` + `#149` ↔ `#136` + `#133` + `#146` / `#147` + STAGE `H3-B`
-- ============================================================================

/-- **`G2.64` ↔ `#136` ↔ `#133` ↔ `#151` Cayley-`GaussInt`, Rotor & Inert-Pole Bridge:**
    1. Welds `ProjRat.ofLcmAnchor m r` squaring in `GaussInt` directly to `#133` mirror real/imag
       negative-square energy (`z^2 - conj(z^2)`) and `#136` `unitCircleRotor 1, 2` `!0` axes;
    2. For any inert prime `q ≡ 3 (mod 4)` coprime to `lcmAnchorNat m`, proves pole exclusion
       `¬ q ∣ projNorm`, `chi4BurauParam q = unitCircleRotor 1`, 4-beat Burau supercycle closure,
       and holomorphic negative-square `-(orthCombWeightInt q r r0)^2` on `gaussFTDMWeight`. -/
theorem g264_cayley_unitCircleRotor_burau_and_lcmPole_bridge
    (m q : ℕ) (r r0 : ℤ) (d : GaussInt × GaussInt × GaussInt) :
    let u := ProjRat.ofLcmAnchor m r
    let z : GaussInt := ⟨u.q, u.p⟩
    ((z * z).re = u.cayleyCone.xNum ∧ (z * z).im = u.cayleyCone.yNum ∧
      gaussNormSq z = u.cayleyCone.norm ∧
      z * z + gaussConj (z * z) = ⟨2 * u.cayleyCone.xNum, 0⟩ ∧
      (z * z - gaussConj (z * z)) ^ 2 = ⟨-(4 * u.cayleyCone.yNum ^ 2), 0⟩ ∧
      (unitCircleRotor 1 * ⟨u.cayleyCone.norm, 0⟩) ^ 2 =
        ⟨-(u.cayleyCone.norm * u.cayleyCone.norm), 0⟩ ∧
      unitCircleRotor 2 * ⟨u.cayleyCone.norm, 0⟩ =
        ⟨bangZeroOMCComplement u.cayleyCone.norm, 0⟩) ∧
    (Nat.Prime q → q % 4 = 3 → ¬ (q ∣ lcmAnchorNat m) →
      ¬ ((q : ℤ) ∣ u.projNorm) ∧
      chi4BurauParam q = unitCircleRotor 1 ∧
      chi4BurauParam q ^ 2 = unitCircleRotor 2 ∧
      chi4Int (q : ℤ) = -1 ∧
      (burauStep (chi4BurauParam q))^[4] d = d ∧
      (gaussFTDMWeight q r r0) ^ 2 = ⟨-((orthCombWeightInt q r r0) ^ 2), 0⟩) := by
  dsimp only
  set u := ProjRat.ofLcmAnchor m r
  set z : GaussInt := ⟨u.q, u.p⟩
  have hsq := projRat_gaussInt_sq_eq_cayleyCone u
  have hmir := gaussMirror_even_real_and_odd_imag_neg_sq (z * z)
  rw [hsq.1, hsq.2.1] at hmir
  have hrot1 := (unitCircleRotor_quarterTurn_to_bangZero_imag u.cayleyCone.norm).2
  have hrot2 := (unitCircleRotor_halfTurn_switches_bangZero_omc u.cayleyCone.norm).1
  refine ⟨⟨hsq.1, hsq.2.1, hsq.2.2, hmir.1, hmir.2.2.2, hrot1, hrot2⟩, fun hq_pr hq4 hndvd => ?_⟩
  have hq2 : q % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd q (by norm_num : 2 ∣ 4), hq4]
  have hpole : ¬ ((q : ℤ) ∣ u.projNorm) :=
    projNorm_mod_ne_zero_of_mod4_eq_three q (lcmAnchorNat m)
      (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat_pos m) r
      hq_pr hq4 hndvd
  have halign := (chi4BurauParam_rotor_and_square_sign_alignment hq2).2.2.2 hq4
  have hburau := chi4BurauParam_iter_four_eq_id hq2 d
  have hftdm := (gaussFTDMWeight_holomorphic_vs_hermitian_energy hq2 r r0).1
  rw [halign.2.2] at hftdm
  have hneg : (-1 : ℤ) * (orthCombWeightInt q r r0) ^ 2 = -((orthCombWeightInt q r r0) ^ 2) := by ring
  rw [hneg] at hftdm
  exact ⟨hpole, halign.1, halign.2.1, halign.2.2, hburau, hftdm⟩

/-- **`G2.64` + `#149` ↔ `#136` + `#133` + `#146`/`#147` + Stage `H3-B` Unified Synthesis:**
    1. Connects `MobiusZ2.reflM E` on `ProjRat.ofInt p₁` (`IsSignedOMCTargetPair E p₁`) with
       `#136` `signedOMCComplement` modular decomposition and `unitCircleRotor 2` `!0` flip;
    2. Unifies `#149` (`E % 6 = 2`, `8/8` wheel immunity) and `#147` (`E % 6 = 4`, `8/8` immunity +
       universal `≥ 6/8` floor);
    3. Welds Stage `H3-B` cube-frontier primality (`unitCircleRotor` / `triadicIndexedRotor`) and
       odd prime-square `chi4BurauParam` vs. `omegaQuarterTurnRotor` alignment. -/
theorem g264_jEsc_mod30_immunity_and_stageH3B_rotor_synthesis
    (E : ℤ) (p₁ W : ℕ) (hW : 1 ≤ W) (hpair : IsSignedOMCTargetPair E p₁) :
    let v := (MobiusZ2.reflM E).act (ProjRat.ofInt (p₁ : ℤ))
    (v.p = signedOMCComplement E (p₁ : ℤ) ∧
     v.cayleyCone.yNum ≠ 0 ∧
     signedOMCComplement E (p₁ : ℤ) % (W : ℤ) =
       (E % (W : ℤ) + bangZeroOMCComplement (p₁ : ℤ) % (W : ℤ)) % (W : ℤ) ∧
     unitCircleRotor 2 * ⟨(p₁ : ℤ), 0⟩ = ⟨bangZeroOMCComplement (p₁ : ℤ), 0⟩ ∧
     ((0 < v.cayleyCone.yNum ∧ 0 < signedOMCComplement E (p₁ : ℤ) ∧
        ∃ p₂ : ℕ, Nat.Prime p₂ ∧ 0 < p₂ ∧ E = (p₁ : ℤ) + (p₂ : ℤ)) ∨
      (v.cayleyCone.yNum < 0 ∧ signedOMCComplement E (p₁ : ℤ) < 0 ∧
        ∃ p₂ : ℕ, Nat.Prime p₂ ∧ 0 < p₂ ∧ E = (p₁ : ℤ) - (p₂ : ℤ)))) ∧
    (6 ≤ (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card ∧
     (E % 6 = 2 → (sdiff mod30WheelLanes (postBangZeroNegSqStruckLanes E)).card = 8) ∧
     (E % 6 = 4 → (sdiff mod30WheelLanes (omcUpperSqStruckLanes E)).card = 8)) ∧
    (2 ≤ p₁ → bigOmega5UP p₁ ≤ 2 →
      (Nat.Prime p₁ ↔ (unitCircleRotor (bigOmega5UP p₁)).im = 1) ∧
      (Nat.Prime p₁ ↔
        (triadicIndexedRotor (indexedRSC5Of p₁).k
          (indexedRSC5Of p₁).B (indexedRSC5Of p₁).ell).im = 1)) ∧
    (Nat.Prime p₁ → p₁ % 2 = 1 →
      chi4BurauParam (p₁ * p₁) = unitCircleRotor 0 ∧
      chi4Int ((p₁ * p₁ : ℕ) : ℤ) = 1 ∧
      omegaQuarterTurnRotor (bigOmega5UP (p₁ * p₁)) = unitCircleRotor 2) := by
  have h149 := projRat_signedOMCTargetPair_semicircle_and_wheel_immunity E p₁ W hW hpair
  have h147 := omc_wheel_three_tier_sq_immunity_and_e66_note E
  refine ⟨⟨h149.1, h149.2.1, signedOMCComplement_emod_eq_add_bangZero E (p₁ : ℤ) W,
      (unitCircleRotor_halfTurn_switches_bangZero_omc (p₁ : ℤ)).1, ?_⟩,
    ⟨h147.1, fun h2 => (h149.2.2.2 h2).1, h147.2.1⟩, fun hp2 hle2 => ?_, fun hp hodd => ?_⟩
  · rcases h149.2.2.1 with ⟨hy, hc, _, hw⟩ | ⟨hy, hc, _, hw⟩
    · exact Or.inl ⟨hy, hc, hw⟩
    · exact Or.inr ⟨hy, hc, hw⟩
  · have hcf := screened_cube_frontier_prime_iff_unitCircleRotor_im_one hp2 hle2
    have htri := (native_omega_v4_rotor_triadic_synthesis (by linarith : 1 ≤ p₁)).2.1
    exact ⟨hcf.1, by rw [← htri]; exact hcf.2⟩
  · have hsq := chi4BurauParam_prime_square_alignment hp hodd
    exact ⟨hsq.2.1, hsq.2.2.2.1, hsq.2.2.2.2.1⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExternalMathDiscreteCrossWiringBridge
