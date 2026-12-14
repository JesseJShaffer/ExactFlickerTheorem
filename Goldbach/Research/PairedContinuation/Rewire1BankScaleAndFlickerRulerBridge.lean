module

public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
public import FlickerWaveform.ExactFlicker
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Topologies.PureBaseN
public import Topologies.EuclideanFractionSignatures
public import Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.PvenDomains (IsFirstOwner)
open ExactFlickerTheorem.Topologies.PureBaseN (scaleInvariantProcessionChart)
open ExactFlickerTheorem.Topologies.ModularTopologies (unitResidueFinset)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (AnchorSeq radixAnchor radixAnchor_prod)
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource
  (P_poly R_poly Z_poly)
open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator (UnifiedPrimeCarrier)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (genPrimeAt genPrimorial genPrimeAt_zero genPrimorial_zero genPrimorial_succ
   genPrimeAt_and_genPrimorial_spec genPrimeAt_prime genPrimeAt_step_lt genPrimorial_two_le
   genPrimeAt_strictMono genPrimorial_next_lt_sq extendBankLead
   generatedStage generatedBank_square_extension_exact
   generatedStage_invariant generatedStage_step_fields primorialPromotion_with_old_complete_bank)
open ExactFlickerTheorem.FlickerWaveform.VariableAnchor
  (AnchorRefinement anchor_refinement_phase_window_partition)
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition
  (ConsecutivePrimeSegmentAnchor squareHorizonSegment)
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions (wavesetExactSelector)
open ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge (windowPrimeWaveHitMass)
open ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge (affineExactSpeciesQuota)
open ExactFlickerTheorem.FlickerWaveform.ExactFlicker
  (ExactFlickerCertificate pulseGridFlickerPoly quotientZoneFlickerPoly
   waveset_chi4_sign_transport pulseGridFlickerPoly_eq_quotientZoneFlickerPoly
   exactFlicker_master_conservation exactFlicker_square_horizon_pure_PA)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep uniqueStruckCopyIndex pnPlusOne_unique_struck_copy_iff
   pnPlusOne_survivor_card_evolution pnPlusOne_square_onset_lucas_jump
   pnPlusOne_square_frontier_certifies_primes)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
  (ProperFlicker)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
  (properWindowPrimeWaveHitMass properWindowPrimeWaveHitMass_le_windowPrimeWaveHitMass
   zero_properWindowPrimeWaveHitMass_imp_all_prime Z_proper_poly P_proper_poly
   P_proper_poly_eq_recurrence Z_proper_poly_eval_one primorial_proper_strike_is_properFlicker
   variableAnchor_positional_transport_and_depth primorial_first_owner_minFac_eq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
  (korial fwdDiff iterFwdDiff iterFwdDiff_succ_right iterFwdDiff_succ_shift)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GCircuitDiodeAndRationalWeierstrassBridge
  (anchorLog flexp anchorProcessionChart anchorScaleMantissaQ
   flexp_korial_absorption_and_scaleInvariantProcession)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (kFlexp kFlexp_zero kFlexp_factorial_eq_flexp kFlexp_fwd_diff sum_kFlexp_telescope)

@[expose] public section

/-!
# Rewire 1 — Recursive Bank Promotion, Scale Invariance & Flicker Ruler Bridge

Pure discrete `ℕ / ℤ / ℚ` consolidation bridge connecting:
1. Recursive primorial stage promotion (`#171` `GeneratedStageState`) directly into variable-anchor
   refinement (`#039` `AnchorRefinement`) and `P_{n+1}` evolution (`#048` `PnPlusOneEvolutionStep`);
2. Wave-shear positional transport, chiral mod-4 sign flipping on every primorial wave, exact
   proper-strike polynomial recurrence (`P_proper_poly` / `Z_proper_poly`), and complete-bank
   resolution of the pure `P_A` square-horizon flicker window (`#043`, `#048`, `#166`, `#171`);
3. Pure-`ℕ`/`ℚ` scale invariance across all radix bases `B ≥ 2` (recovering `#005` dyadic
   procession and exact mantissa invariance under `2 * N ↦ N` and `B^k * N ↦ N`), a primorial-stage
   anchor sequence driven by `#171`, and falling-factorial `flexp`/`kFlexp` forward-difference laws.
-/

-- ============================================================================
-- Section 1: Stage-to-Anchor Refinement & `P_{n+1}` Evolution Wiring
-- ============================================================================

theorem genPrimeAt_not_dvd_stage_primorial (n : ℕ) :
    ¬ (genPrimeAt (n + 1) ∣ (generatedStage n).primorial) := by
  intro hd
  rw [(generatedStage_invariant n).2.2.1] at hd
  exact Nat.not_lt_of_ge
    (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ (genPrimeAt_prime (n + 1))).mp hd)
    (genPrimeAt_step_lt n)

private theorem all_primes_le_next_dvd_next_primorial (n : ℕ) :
    ∀ q : ℕ, Nat.Prime q → q ≤ genPrimeAt (n + 1) → q ∣ (generatedStage (n + 1)).primorial := by
  intro q hq hle
  rw [(generatedStage_invariant (n + 1)).2.2.1]
  exact ((genPrimeAt_and_genPrimorial_spec (n + 1)).2.2.2.1 q hq).mpr hle

private theorem all_primes_lt_next_dvd_stage_primorial (n : ℕ) :
    ∀ q : ℕ, Nat.Prime q → q < genPrimeAt (n + 1) → q ∣ (generatedStage n).primorial := by
  intro q hq hlt
  rw [(generatedStage_invariant n).2.2.1]
  have hle : q ≤ genPrimeAt n := by
    rcases le_or_gt q (genPrimeAt n) with h | h
    · exact h
    · exact False.elim ((genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2 q h hlt hq)
  exact ((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 q hq).mpr hle

/-- Canonical anchor refinement lifting `(generatedStage n).primorial` by `genPrimeAt (n + 1)`
    to `(generatedStage (n + 1)).primorial`. -/
def stageToAnchorRefinement (n : ℕ) :
    AnchorRefinement (generatedStage n).primorial (generatedStage (n + 1)).primorial where
  kappa := genPrimeAt (n + 1)
  hA₁ := by
    rw [(generatedStage_invariant n).2.2.1]
    exact le_trans (by norm_num : 1 ≤ 2) (genPrimorial_two_le n)
  h_kappa := (genPrimeAt_prime (n + 1)).pos
  h_mul := (generatedStage_step_fields n).2.2.1.symm

/-- Canonical `#048` `P_{n+1}` evolution step directly induced by `#171` stage `n`. -/
def stageToPnPlusOneEvolutionStep (n : ℕ) : PnPlusOneEvolutionStep where
  W_n := (generatedStage n).primorial
  p_next := genPrimeAt (n + 1)
  p_after := genPrimeAt (n + 2)
  hW_pos := by
    rw [(generatedStage_invariant n).2.2.1]
    exact genPrimorial_two_le n
  hp_next := genPrimeAt_prime (n + 1)
  hp_after := genPrimeAt_prime (n + 2)
  h_not_dvd := genPrimeAt_not_dvd_stage_primorial n
  h_primes_lt := fun q hq hqd => by
    rw [(generatedStage_invariant n).2.2.1] at hqd
    exact lt_of_le_of_lt (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 q hq).mp hqd)
      (genPrimeAt_step_lt n)
  h_lt := genPrimeAt_step_lt (n + 1)
  h_adj := (genPrimeAt_and_genPrimorial_spec (n + 1)).2.2.2.2.2

/-- Consecutive-prime segment anchor `[p_{n+1}^2, p_{n+2}^2)` induced by `#171` stage `n`. -/
def stageToSegmentAnchor (n : ℕ) : ConsecutivePrimeSegmentAnchor where
  p_curr := genPrimeAt (n + 1)
  p_next := genPrimeAt (n + 2)
  h_curr_prime := genPrimeAt_prime (n + 1)
  h_next_prime := genPrimeAt_prime (n + 2)
  h_lt := genPrimeAt_step_lt (n + 1)
  h_adjacent := (genPrimeAt_and_genPrimorial_spec (n + 1)).2.2.2.2.2

/-- Stage-to-anchor refinement and `#048` evolution laws: exact kappa binding, survivor cardinality
    scaling, square-onset jump, and unique struck-copy membership characterization. -/
theorem stageToAnchorRefinement_and_evolution_laws (n : ℕ) :
    let R := stageToAnchorRefinement n
    let E := stageToPnPlusOneEvolutionStep n
    R.kappa = (generatedStage (n + 1)).current ∧
    E.p_next * E.W_n = (generatedStage (n + 1)).primorial ∧
    (generatedStage (n + 1)).rawUnitCoset.card =
      (genPrimeAt (n + 1) - 1) * (generatedStage n).rawUnitCoset.card ∧
    E.p_after * E.p_after - E.p_next * E.p_next =
      (genPrimeAt (n + 2) - genPrimeAt (n + 1)) * (genPrimeAt (n + 1) + genPrimeAt (n + 2)) ∧
    (∀ a j : ℕ, a ∈ (generatedStage n).rawUnitCoset → j < genPrimeAt (n + 1) →
      (a + j * (generatedStage n).primorial ∈ (generatedStage (n + 1)).rawUnitCoset ↔
        j ≠ uniqueStruckCopyIndex (generatedStage n).primorial (genPrimeAt (n + 1)) a)) := by
  dsimp only
  have hInv0 := generatedStage_invariant n
  have hInv1 := generatedStage_invariant (n + 1)
  have hStep := generatedStage_step_fields n
  have hCoset0 : (generatedStage n).rawUnitCoset = unitResidueFinset (generatedStage n).primorial := by
    rw [hInv0.2.2.2.1, hInv0.2.2.1]
  have hCoset1 : (generatedStage (n + 1)).rawUnitCoset =
      unitResidueFinset (genPrimeAt (n + 1) * (generatedStage n).primorial) := by
    rw [hInv1.2.2.2.1, ← hInv1.2.2.1, hStep.2.2.1]
  refine ⟨hStep.1.symm, hStep.2.2.1.symm, ?_,
    pnPlusOne_square_onset_lucas_jump (stageToPnPlusOneEvolutionStep n), ?_⟩
  · rw [hCoset1, hCoset0]
    exact pnPlusOne_survivor_card_evolution (stageToPnPlusOneEvolutionStep n)
  · intro a j ha hj
    rw [hCoset0] at ha
    rw [hCoset1]
    exact pnPlusOne_unique_struck_copy_iff (stageToPnPlusOneEvolutionStep n) ha hj

/-- Exact phase-window partition across `j ∈ Finset.range (genPrimeAt (n + 1))` under stage promotion. -/
theorem stageToAnchorRefinement_phase_partition (n : ℕ) (S : Finset ℕ) {a : ℕ}
    (ha : a < (generatedStage n).primorial) :
    (S.filter (fun x => x % (generatedStage n).primorial = a)).card =
      ∑ j ∈ Finset.range (genPrimeAt (n + 1)),
        (S.filter (fun x =>
          x % (generatedStage (n + 1)).primorial = j * (generatedStage n).primorial + a)).card := by
  rw [(generatedStage_step_fields n).2.2.1]
  exact anchor_refinement_phase_window_partition S
    (stageToAnchorRefinement n).hA₁ (genPrimeAt_prime (n + 1)).pos ha

-- ============================================================================
-- Section 2: Wave-Shear Transport, Proper Recurrence & Square-Horizon Resolution
-- ============================================================================

/-- Every constructively generated primorial is congruent to `2` modulo `4`. -/
theorem genPrimorial_mod_four_eq_two (n : ℕ) : genPrimorial n % 4 = 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [genPrimorial_succ, Nat.mul_mod, ih]
    have hgt2 : 2 < genPrimeAt (m + 1) := by
      rw [← genPrimeAt_zero]; exact genPrimeAt_strictMono (Nat.succ_pos m)
    have hodd : genPrimeAt (m + 1) % 2 = 1 :=
      (genPrimeAt_prime (m + 1)).eq_two_or_odd.resolve_left (Nat.ne_of_gt hgt2)
    have hlt4 : genPrimeAt (m + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hm2 : (genPrimeAt (m + 1) % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (⟨2, rfl⟩ : 2 ∣ 4)]; exact hodd
    match hq4 : genPrimeAt (m + 1) % 4 with
    | 0 => rw [hq4] at hm2; norm_num at hm2
    | 1 => rfl
    | 2 => rw [hq4] at hm2; norm_num at hm2
    | 3 => rfl
    | k + 4 => rw [hq4] at hlt4; linarith

/-- Wave-shear positional transport, exact depth-selector invariance, and chiral mod-4 sign
    transport across every primorial stage promotion `W_n ↦ p_{n+1} * W_n`. -/
theorem generatedStage_waveShear_transport (n t r p e : ℕ) (M : Finset ℕ)
    (hr : r < (generatedStage n).primorial) (hp : 1 ≤ p) :
    let W := (generatedStage n).primorial
    let W' := (generatedStage (n + 1)).primorial
    let q := genPrimeAt (n + 1)
    let t' := t / q
    let r' := W * (t % q) + r
    r' < W' ∧ W' * t' + r' = W * t + r ∧ (W * t + r) / W = q * t' + r' / W ∧
    (W' * t' + r' ∈ M ↔ W * t + r ∈ M) ∧
    wavesetExactSelector W' p e t' r' = wavesetExactSelector W p e t r ∧
    W % 4 = 2 ∧
    chi4Nat (W * t + r) = (-1 : ℤ) ^ t * chi4Nat r ∧
    chi4Nat (W' * t' + r') = (-1 : ℤ) ^ t * chi4Nat r := by
  dsimp only
  have htr := variableAnchor_positional_transport_and_depth
    (stageToAnchorRefinement n) t r p e M hr hp
  dsimp only [stageToAnchorRefinement] at htr
  have hmod4 : (generatedStage n).primorial % 4 = 2 := by
    rw [(generatedStage_invariant n).2.2.1]; exact genPrimorial_mod_four_eq_two n
  have hmod2 : (generatedStage n).primorial % 2 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (⟨2, rfl⟩ : 2 ∣ 4), hmod4]
  have hchi : chi4Nat ((generatedStage n).primorial * t + r) = (-1 : ℤ) ^ t * chi4Nat r := by
    have h := waveset_chi4_sign_transport (A := (generatedStage n).primorial) (t := t) (r := r) hmod2
    rw [hmod4] at h
    simpa only [beq_self_eq_true, ↓reduceIte] using h
  exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2, hmod4, hchi, htr.2.1.symm ▸ hchi⟩

/-- Exact proper-strike polynomial recurrence linking `#171` stage promotion directly to `#166`'s
    `P_proper_poly`, `Z_proper_poly`, totient evaluation, and pointwise `ProperFlicker` strikes. -/
theorem generatedStage_P_proper_poly_recurrence (n : ℕ) :
    let S := generatedStage n
    let S' := generatedStage (n + 1)
    let q := genPrimeAt (n + 1)
    P_proper_poly S.primorial q = P_poly S.primorial * R_poly S.primorial q - Z_proper_poly S.primorial q ∧
    P_poly S'.primorial = P_poly S.primorial * R_poly S.primorial q - Z_poly S.primorial q ∧
    (Z_proper_poly S.primorial q).eval 1 = (Nat.totient S.primorial : ℤ) - 1 ∧
    Z_poly S.primorial q = (P_poly S.primorial).comp ((Polynomial.X : Polynomial ℤ) ^ q) ∧
    (∀ a ∈ S.rawUnitCoset, 1 < a → q ≤ a ∧ ProperFlicker q (q * a) ∧ ¬ (q * a).Prime) := by
  dsimp only
  have hWpos : 0 < (generatedStage n).primorial := (stageToAnchorRefinement n).hA₁
  have hq : Nat.Prime (genPrimeAt (n + 1)) := genPrimeAt_prime (n + 1)
  have hqnd : ¬ (genPrimeAt (n + 1) ∣ (generatedStage n).primorial) :=
    genPrimeAt_not_dvd_stage_primorial n
  have hprom := primorialPromotion_with_old_complete_bank n
  dsimp only at hprom
  refine ⟨P_proper_poly_eq_recurrence hWpos hq hqnd, hprom.2.2.2.2.1.2,
    Z_proper_poly_eval_one hWpos hq hqnd, hprom.2.2.2.2.1.1, ?_⟩
  · intro a ha ha1
    have ha_cop : Nat.Coprime a (generatedStage n).primorial := by
      rw [(generatedStage_invariant n).2.2.2.1, ← (generatedStage_invariant n).2.2.1] at ha
      exact (Finset.mem_filter.mp ha).2
    exact primorial_proper_strike_is_properFlicker hq
      (all_primes_lt_next_dvd_stage_primorial n) ha1 ha_cop

/-- Complete-bank resolution of the pure `P_A` square-horizon flicker window: connects `#171`
    complete-bank promotion directly to `#048` frontier certification, `#043` pure `P_A` quota,
    `#166` native first-owner locking, and the exact bank-extension boundary. -/
theorem generatedStage_bank_resolves_flicker_square_horizon (n : ℕ) :
    let S := generatedStage n
    let S' := generatedStage (n + 1)
    let q := genPrimeAt (n + 1)
    let q_next := genPrimeAt (n + 2)
    (∀ u ∈ S'.rawUnitCoset, 2 ≤ u → u < q_next * q_next → u ∈ UnifiedPrimeCarrier ∧ u ∈ S'.bank) ∧
    (∀ t_0 J r : ℕ, Nat.Coprime r S'.primorial →
      (∀ t ∈ Finset.Ico t_0 (t_0 + J), S'.primorial * t + r ∈ squareHorizonSegment (stageToSegmentAnchor n)) →
      affineExactSpeciesQuota .P_A S'.primorial t_0 J r = J) ∧
    (∀ t r : ℕ, Nat.Coprime r S.primorial → q ∣ S.primorial * t + r → 2 ≤ S.primorial * t + r →
      (S.primorial * t + r).minFac = q) ∧
    (∀ x ∈ Finset.Ioc S.bankLead S'.bankLead,
      x ∉ S'.bank ↔ ∃ p ∈ S.bank, IsFirstOwner x p ∧ p * p ≤ x) := by
  dsimp only
  have hInv0 := generatedStage_invariant n
  have hInv1 := generatedStage_invariant (n + 1)
  have hStep := generatedStage_step_fields n
  have hW1_two : 2 ≤ (generatedStage (n + 1)).primorial := by
    rw [hInv1.2.2.1]; exact genPrimorial_two_le (n + 1)
  have hCoset1 : (generatedStage (n + 1)).rawUnitCoset =
      unitResidueFinset (genPrimeAt (n + 1) * (generatedStage n).primorial) := by
    rw [hInv1.2.2.2.1, ← hInv1.2.2.1, hStep.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu hu2 hu_sq
    have hu_unit : u ∈ unitResidueFinset (genPrimeAt (n + 1) * (generatedStage n).primorial) :=
      hCoset1 ▸ hu
    have hprime : u ∈ UnifiedPrimeCarrier :=
      pnPlusOne_square_frontier_certifies_primes (stageToPnPlusOneEvolutionStep n)
        (fun p hp hle => hStep.2.2.1 ▸ all_primes_le_next_dvd_next_primorial n p hp hle)
        hu_unit hu2 hu_sq
    have hu_lt_W' : u < (generatedStage (n + 1)).primorial := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hu_unit).1
      rwa [← hStep.2.2.1] at h
    have hu_bank : u ∈ (generatedStage (n + 1)).bank :=
      (hInv1.2.2.2.2.2.2.2.2 u).mpr ⟨hu2, le_trans (Nat.le_of_lt hu_lt_W') hInv1.2.2.2.2.2.2.2.1, hprime⟩
    exact ⟨hprime, hu_bank⟩
  · intro t_0 J r hcop hseg
    exact exactFlicker_square_horizon_pure_PA (stageToSegmentAnchor n) hW1_two
      (all_primes_le_next_dvd_next_primorial n) hcop hseg
  · intro t r hcop hdvd h2
    exact primorial_first_owner_minFac_eq (dvd_refl _)
      (all_primes_lt_next_dvd_stage_primorial n) hcop (genPrimeAt_prime (n + 1)) hdvd h2
  · have hM2 : 2 ≤ (generatedStage n).bankLead := by
      have hW2 : 2 ≤ (generatedStage n).primorial := by rw [hInv0.2.2.1]; exact genPrimorial_two_le n
      exact le_trans hW2 hInv0.2.2.2.2.2.2.2.1
    have hle_lead : (generatedStage n).bankLead ≤ (generatedStage (n + 1)).bankLead := by
      rw [hStep.2.2.2.1]; exact le_max_left _ _
    have hlt_sq : (generatedStage (n + 1)).bankLead <
        ((generatedStage n).bankLead + 1) * ((generatedStage n).bankLead + 1) := by
      rw [hStep.2.2.2.1]
      rcases Nat.lt_or_ge (generatedStage n).bankLead (generatedStage (n + 1)).primorial with hlt | hge
      · rw [max_eq_right (Nat.le_of_lt hlt)]
        have hWM : genPrimorial n ≤ (generatedStage n).bankLead := hInv0.2.2.1 ▸ hInv0.2.2.2.2.2.2.2.1
        rw [hInv1.2.2.1]
        exact lt_of_lt_of_le (genPrimorial_next_lt_sq n)
          (Nat.mul_le_mul (Nat.succ_le_succ hWM) (Nat.succ_le_succ hWM))
      · rw [max_eq_left hge]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hbank_eq : (generatedStage (n + 1)).bank =
        extendBankLead (generatedStage n).bank (generatedStage n).bankLead (generatedStage (n + 1)).bankLead := rfl
    intro x hx
    rw [hbank_eq]
    exact ((generatedBank_square_extension_exact hM2 hInv0.2.2.2.2.2.2.2.2 hle_lead hlt_sq).2 x hx).1

/-- Master flicker-ruler conservation at any primorial stage `n`: pairs `#043` 14-species window
    conservation and dual positional-polynomial equivalence with `#166` proper-hit domination. -/
theorem generatedStage_flicker_ruler_conservation (n t_0 J r U : ℕ)
    (sp : ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14) (hsp : sp ≠ .UNIT)
    (w : ℕ → ℚ) (hr_pos : 1 ≤ (generatedStage n).primorial * t_0 + r) :
    let A := (generatedStage n).primorial
    (∃ C : ExactFlickerCertificate A t_0 J r,
      C.primePAQuota = affineExactSpeciesQuota .P_A A t_0 J r ∧ C.windowCard = J) ∧
    pulseGridFlickerPoly sp w A A U = quotientZoneFlickerPoly sp w A A U ∧
    properWindowPrimeWaveHitMass A t_0 J r U ≤ windowPrimeWaveHitMass A t_0 J r U ∧
    (2 ≤ A * t_0 + r →
      properWindowPrimeWaveHitMass A t_0 J r (A * (t_0 + J) + r) = 0 →
      ∀ t ∈ Finset.Ico t_0 (t_0 + J), A * t + r ∈ UnifiedPrimeCarrier) := by
  dsimp only
  have hA1 : 1 ≤ (generatedStage n).primorial := (stageToAnchorRefinement n).hA₁
  obtain ⟨C, hPA, _⟩ := exactFlicker_master_conservation
    (A := (generatedStage n).primorial) (t_0 := t_0) (J := J) (r := r) hA1 hr_pos
  exact ⟨⟨C, hPA, C.h_card_eq⟩,
    pulseGridFlickerPoly_eq_quotientZoneFlickerPoly sp hsp w hA1 hA1 (dvd_refl _),
    properWindowPrimeWaveHitMass_le_windowPrimeWaveHitMass _ t_0 J r U,
    fun h2 hzero => zero_properWindowPrimeWaveHitMass_imp_all_prime hA1 h2 hzero⟩

-- ============================================================================
-- Section 3: Pure-`ℕ`/`ℚ` Scale Invariance & `flexp`/`kFlexp` Calculus Ruler
-- ============================================================================

/-- `#150` `AnchorSeq` directly generated by `#171`'s constructive prime stream `genPrimeAt`. -/
def stagePrimorialAnchorSeq : AnchorSeq where
  factor m := if m = 0 then 1 else genPrimeAt (m - 1)
  hpos m := by
    cases m with
    | zero => exact le_rfl
    | succ k => exact (genPrimeAt_prime k).pos

/-- The `(n + 1)`-th product of `stagePrimorialAnchorSeq` equals `(generatedStage n).primorial`. -/
theorem stagePrimorialAnchorSeq_prod_eq_stage (n : ℕ) :
    stagePrimorialAnchorSeq.prod (n + 1) = (generatedStage n).primorial := by
  rw [(generatedStage_invariant n).2.2.1]
  induction n with
  | zero =>
    change 1 * (if (1 : ℕ) = 0 then 1 else genPrimeAt 0) = genPrimorial 0
    simp only [Nat.one_ne_zero, ↓reduceIte, genPrimeAt_zero, genPrimorial_zero, one_mul]
  | succ m ih =>
    rw [AnchorSeq.prod, ih, genPrimorial_succ, mul_comm]
    rfl

private theorem anchorSeq_prod_mono_local (A : AnchorSeq) : ∀ {m n : ℕ}, m ≤ n → A.prod m ≤ A.prod n := by
  intro m n hle
  induction hle with
  | refl => exact le_rfl
  | @step k _ ih =>
    calc A.prod m ≤ A.prod k := ih
      _ = A.prod k * 1 := (Nat.mul_one _).symm
      _ ≤ A.prod k * A.factor (k + 1) := Nat.mul_le_mul_left _ (A.hpos (k + 1))

private theorem anchorLog_eq_of_bracket_local (A : AnchorSeq) {N m : ℕ} (hN : 1 ≤ N)
    (htop : N < A.prod (N + 1)) (hlo : A.prod m ≤ N) (hhi : N < A.prod (m + 1)) :
    anchorLog A N = m := by
  unfold anchorLog
  simp only [show N ≠ 0 by linarith, ↓reduceIte]
  set S := (Finset.range (N + 2)).filter (fun k => A.prod k ≤ N)
  have hm_lt : m < N + 2 := by
    by_contra hge
    linarith [anchorSeq_prod_mono_local A (by linarith : N + 1 ≤ m)]
  have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hlo⟩
  have hne : S.Nonempty := ⟨m, hm_mem⟩
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.max'_le S hne m fun k hk => ?_) (Finset.le_max' S m hm_mem)
  by_contra hgt
  linarith [(Finset.mem_filter.mp hk).2,
    anchorSeq_prod_mono_local A (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))]

private theorem anchorLog_spec_of_top_local (A : AnchorSeq) {N : ℕ} (hN : 1 ≤ N)
    (htop : N < A.prod (N + 1)) :
    A.prod (anchorLog A N) ≤ N ∧ N < A.prod (anchorLog A N + 1) := by
  unfold anchorLog
  simp only [show N ≠ 0 by linarith, ↓reduceIte]
  set S := (Finset.range (N + 2)).filter (fun k => A.prod k ≤ N)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by linarith), by simpa [AnchorSeq.prod] using hN⟩⟩
  simp only [hne, ↓reduceDIte]
  set m := S.max' hne
  have hm_le : A.prod m ≤ N := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  have hm_lt : m < N + 1 := by
    by_contra hge
    linarith [anchorSeq_prod_mono_local A (Nat.le_of_not_lt hge)]
  refine ⟨hm_le, ?_⟩
  by_contra hle
  linarith [Finset.le_max' S (m + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), Nat.le_of_not_gt hle⟩)]

private theorem lt_base_pow_of_ge_two {B : ℕ} (hB : 2 ≤ B) : ∀ n : ℕ, n < B ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := lt_base_pow_of_ge_two hB n
    have h1 : 1 ≤ B ^ n := Nat.one_le_pow n B (by linarith)
    have hmul : 2 * B ^ n ≤ B * B ^ n := Nat.mul_le_mul_right (B ^ n) hB
    rw [pow_succ']
    linarith

/-- All-base pure-`ℕ`/`ℚ` scale invariance for `radixAnchor B` (`B ≥ 2`): exact log shift `+k`,
    exact rational mantissa invariance under `B^k * N ↦ N`, and sharp `[0, B - 1)` range lock. -/
theorem radixAnchor_all_base_scale_invariance {B : ℕ} (hB : 2 ≤ B) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    let R := radixAnchor B (le_trans (by norm_num : 1 ≤ 2) hB)
    B ^ anchorLog R N ≤ N ∧ N < B ^ (anchorLog R N + 1) ∧
    anchorLog R (B ^ k * N) = anchorLog R N + k ∧
    anchorScaleMantissaQ R (B ^ k * N) = anchorScaleMantissaQ R N ∧
    0 ≤ anchorScaleMantissaQ R N ∧ anchorScaleMantissaQ R N < (B : ℚ) - 1 := by
  dsimp only
  set hB1 : 1 ≤ B := le_trans (by norm_num : 1 ≤ 2) hB
  set R := radixAnchor B hB1
  have htop : ∀ X : ℕ, X < R.prod (X + 1) := fun X => by
    rw [radixAnchor_prod]; exact lt_trans (Nat.lt_succ_self X) (lt_base_pow_of_ge_two hB (X + 1))
  obtain ⟨hlo, hhi⟩ := anchorLog_spec_of_top_local R hN (htop N)
  rw [radixAnchor_prod] at hlo hhi
  set m := anchorLog R N
  have hBk_pos : 0 < B ^ k := pow_pos (by linarith) k
  have hBkN1 : 1 ≤ B ^ k * N := Nat.mul_pos hBk_pos hN
  have hlo_k : R.prod (m + k) ≤ B ^ k * N := by
    rw [radixAnchor_prod, pow_add, mul_comm (B ^ m) (B ^ k)]
    exact Nat.mul_le_mul_left (B ^ k) hlo
  have hhi_k : B ^ k * N < R.prod (m + k + 1) := by
    rw [radixAnchor_prod, show m + k + 1 = k + (m + 1) by ring, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi hBk_pos
  have hlog_k : anchorLog R (B ^ k * N) = m + k :=
    anchorLog_eq_of_bracket_local R hBkN1 (htop (B ^ k * N)) hlo_k hhi_k
  have hmant : anchorScaleMantissaQ R (B ^ k * N) = anchorScaleMantissaQ R N := by
    unfold anchorScaleMantissaQ
    rw [hlog_k, radixAnchor_prod, radixAnchor_prod, pow_add, mul_comm (B ^ m) (B ^ k),
      ← Nat.mul_sub_left_distrib]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hBk0 : ((B : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by exact_mod_cast (by linarith : B ≠ 0))
    exact mul_div_mul_left ((N - B ^ m : ℕ) : ℚ) ((B : ℚ) ^ m) hBk0
  have hnn : 0 ≤ anchorScaleMantissaQ R N := by
    unfold anchorScaleMantissaQ; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hlt_B : anchorScaleMantissaQ R N < (B : ℚ) - 1 := by
    unfold anchorScaleMantissaQ
    rw [radixAnchor_prod]
    have hBm_pos : (0 : ℚ) < ((B ^ m : ℕ) : ℚ) := by
      exact_mod_cast (pow_pos (by linarith : 0 < B) m)
    rw [div_lt_iff₀ hBm_pos, Nat.cast_sub hlo]
    have hhiQ : (N : ℚ) < ((B ^ (m + 1) : ℕ) : ℚ) := by exact_mod_cast hhi
    rw [Nat.cast_pow] at hhiQ ⊢
    rw [pow_succ'] at hhiQ
    rw [sub_mul, one_mul]
    linarith
  exact ⟨hlo, hhi, hlog_k, hmant, hnn, hlt_B⟩

/-- Dyadic scale-invariance specialization recovering `#005` `scaleInvariantProcessionChart`,
    exact `2 * N ↦ N` and `2 ^ k * N ↦ N` mantissa invariance, and `[0, 1)` mantissa confinement. -/
theorem dyadic_anchorProcessionChart_and_mantissa_invariance (N k : ℕ) :
    let R2 := radixAnchor 2 (by norm_num)
    anchorProcessionChart R2 N = scaleInvariantProcessionChart N ∧
    (1 ≤ N →
      anchorLog R2 (2 * N) = anchorLog R2 N + 1 ∧
      anchorScaleMantissaQ R2 (2 * N) = anchorScaleMantissaQ R2 N ∧
      anchorScaleMantissaQ R2 (2 ^ k * N) = anchorScaleMantissaQ R2 N ∧
      0 ≤ anchorScaleMantissaQ R2 N ∧ anchorScaleMantissaQ R2 N < 1) := by
  dsimp only
  have hbase := flexp_korial_absorption_and_scaleInvariantProcession
  refine ⟨(hbase.1 N).1, fun hN => ?_⟩
  have hall := radixAnchor_all_base_scale_invariance (B := 2) le_rfl hN k
  dsimp only at hall
  have hlt1 : anchorScaleMantissaQ (radixAnchor 2 (by norm_num)) N < 1 := by
    have h := hall.2.2.2.2.2
    rw [Nat.cast_ofNat] at h
    linarith
  exact ⟨(hbase.2.1 N hN).1, (hbase.2.1 N hN).2.2, hall.2.2.2.1, hall.2.2.2.2.1, hlt1⟩

private theorem iterFwdDiff_congr_window {f g : ℕ → ℤ} :
    ∀ (k n : ℕ), (∀ m : ℕ, n ≤ m → m ≤ n + k → f m = g m) →
      iterFwdDiff k f n = iterFwdDiff k g n
  | 0, n, h => h n le_rfl (by rw [Nat.add_zero])
  | k + 1, n, h => by
    rw [iterFwdDiff_succ_right, iterFwdDiff_succ_right]
    rw [iterFwdDiff_congr_window k (n + 1) (fun m h1 h2 => h m (le_trans (Nat.le_succ n) h1) (by linarith)),
        iterFwdDiff_congr_window k n (fun m h1 h2 => h m h1 (by linarith))]

private theorem iterFwdDiff_const_mul (c : ℤ) (f : ℕ → ℤ) :
    ∀ (k n : ℕ), iterFwdDiff k (fun m => c * f m) n = c * iterFwdDiff k f n
  | 0, _ => rfl
  | k + 1, n => by
    rw [iterFwdDiff_succ_right, iterFwdDiff_succ_right,
      iterFwdDiff_const_mul c f k (n + 1), iterFwdDiff_const_mul c f k n]
    ring

private theorem kFlexp_mono_step {m k : ℕ} : kFlexp m k ≤ kFlexp (m + 1) k := by
  unfold kFlexp korial
  exact Finset.prod_le_prod fun j _ => Nat.add_le_add_right (Nat.sub_le_sub_right (Nat.le_succ m) k) j

private theorem iterFwdDiff_kFlexp_eq_factorial :
    ∀ (k X : ℕ), k ≤ X →
      iterFwdDiff (k + 1) (fun m => (kFlexp m k : ℤ)) X = (Nat.factorial (k + 1) : ℤ)
  | 0, X, _ => by
    rw [iterFwdDiff_succ_right]
    change (kFlexp (X + 1) 0 : ℤ) - (kFlexp X 0 : ℤ) = (Nat.factorial 1 : ℤ)
    rw [kFlexp_zero, kFlexp_zero, Nat.factorial_one]
    push_cast
    ring
  | k + 1, X, hk => by
    rw [iterFwdDiff_succ_shift]
    have hcongr :
        iterFwdDiff (k + 1) (fwdDiff (fun m => (kFlexp m (k + 1) : ℤ))) X =
          iterFwdDiff (k + 1) (fun m => ((k + 2 : ℕ) : ℤ) * (kFlexp m k : ℤ)) X := by
      refine iterFwdDiff_congr_window (k + 1) X fun m hm _ => ?_
      have hkm : k + 1 ≤ m := le_trans hk hm
      have hsub := (kFlexp_fwd_diff (X := m) (k := k + 1) hkm).2 (Nat.succ_pos k)
      rw [Nat.add_sub_cancel] at hsub
      have hadd : kFlexp (m + 1) (k + 1) = kFlexp m (k + 1) + (k + 2) * kFlexp m k := by
        rw [← hsub, Nat.add_sub_cancel' kFlexp_mono_step]
      have haddZ : (kFlexp (m + 1) (k + 1) : ℤ) =
          (kFlexp m (k + 1) : ℤ) + ((k + 2 : ℕ) : ℤ) * (kFlexp m k : ℤ) := by
        exact_mod_cast hadd
      unfold fwdDiff
      linarith
    rw [hcongr, iterFwdDiff_const_mul,
      iterFwdDiff_kFlexp_eq_factorial k X (le_trans (Nat.le_succ k) hk)]
    rw [Nat.factorial_succ (k + 1)]
    push_cast
    ring

/-- Unified `flexp` / `kFlexp` falling-factorial forward-difference, telescoping sum, and
    exact `(k + 1)`-th order factorial derivative / `(k + 2)`-th order annihilation laws. -/
theorem flexp_kFlexp_falling_factorial_fwd_diff_laws :
    (∀ n : ℕ, flexp (n + 1) - flexp n = n * flexp n) ∧
    (∀ n : ℕ, 1 ≤ n → kFlexp n (n - 1) = flexp n) ∧
    (∀ X k : ℕ, k ≤ X → kFlexp (X + 1) k - kFlexp X k = (k + 1) * korial (X + 1 - k) k) ∧
    (∀ X k : ℕ, 1 ≤ k → k ≤ X → kFlexp (X + 1) k - kFlexp X k = (k + 1) * kFlexp X (k - 1)) ∧
    (∀ k N : ℕ, (k + 2) * (∑ j ∈ Finset.Icc k N, kFlexp j k) = kFlexp (N + 1) (k + 1)) ∧
    (∀ k X : ℕ, k ≤ X →
      iterFwdDiff (k + 1) (fun m => (kFlexp m k : ℤ)) X = (Nat.factorial (k + 1) : ℤ) ∧
      iterFwdDiff (k + 2) (fun m => (kFlexp m k : ℤ)) X = 0) := by
  refine ⟨flexp_korial_absorption_and_scaleInvariantProcession.2.2.2.2,
    fun _ hn => kFlexp_factorial_eq_flexp hn,
    fun _ _ hk => (kFlexp_fwd_diff hk).1,
    fun _ _ hk1 hk => (kFlexp_fwd_diff hk).2 hk1,
    sum_kFlexp_telescope, fun k X hk => ?_⟩
  have h1 := iterFwdDiff_kFlexp_eq_factorial k X hk
  have h2 := iterFwdDiff_kFlexp_eq_factorial k (X + 1) (le_trans hk (Nat.le_succ X))
  refine ⟨h1, ?_⟩
  rw [iterFwdDiff_succ_right, h2, h1, sub_self]

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge
