module

public import Topologies.Domains.NaturalNumbers
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import FlickerWaveform.WaveSegmentDefinition
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.ExactFlickerGeneralizedGoldbachBinary
public import LegendreClosure.LegendreSingleSquareShellCapstone
public import TwinPrimes.TwinSegmentRelayAndBisection
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (ilog2Exec ilog2Exec_spec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (GridCoord ofGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness mkWaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition (ConsecutivePrimeSegmentAnchor)
open ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator (UnifiedPrimeCarrier)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (genPrimeAt genPrimorial generatedStage StageInvariant generatedStage_invariant
   genPrimeAt_and_genPrimorial_spec genPrimeAt_prime genPrimeAt_step_lt genPrimeAt_strictMono
   genPrimeAt_small_values genPrimorial_two_le genPrimorial_succ
   genPrimeAt_le_genPrimorial_add_one genPrimeAt_le_pred_of_gt_two
   IsCompleteBank extendBankLead generatedBank_square_extension_exact minDiv minDiv_spec)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet
  (decodeFTDMSample decodeFTDMSample_reconstruct_and_rsc_sound)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_remainder_identity lifted_quotient_eq lifted_remainder_eq)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (mirroredGram mirroredJointPulse mirroredGram_eq_jointPulse_expansion)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (waveIsDead live_frame_to_legendre source_multiplicity_balance)
open ExactFlickerTheorem.Goldbach.ExactFlickerGeneralizedGoldbachBinary
  (FTDMFlickerSelectorMarginAbove FiveTermMURMarginAbove buildGoldbachModulatedCarrier
   binary_goldbach_from_ftdm_flicker_selector_deconstruction
   binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery)
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove ThreeBandCapacityCert SingleSquareShell
   bp1RoughSurvivors bp2ClosedSlots legendre_conjecture_of_threeBandMargin)
open ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower (SingleKPowerShell)
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
  (BilateralTwinBisectionLedger unbounded_twin_primes_from_bisected_collimation)

@[expose] public section

/-! # `RW-4` Discrete Capstone Consumers, Bidirectional Prime Gaps & `#171` Coset/Prefix Resolution

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero real/complex imports, fully constructive, `LAW-4`/`LAW-5` clean) module:
1. **Section 1 (`RW-4` Direct Discrete Capstone Consumer Contracts):**
   wires `#171` recursive stage banks + `#013/#163` full `(t_wave, r_slot, u_cof, rem)` carriers +
   `#167` mirrored valuation Gram directly into compiled capstone hooks of `#113` (Goldbach FTDM selector
   and 5-term MUR), `#172`/`#128` (Legendre live frame and 3-band capacity capstone), and `#118` (Twin Primes);
2. **Section 2 (Bidirectional Prime Gaps `v3.22–v3.24`):**
   exact Goldbach bilateral radius blackout floor `max t (g - t) ≥ (g + 1) / 2`, Script 12 log-free rational
   dyadic gap envelope (`123/256`, `19/8`, `S_tilde(g)` in pure `ℚ`) with positivity/ordering/monotonicity,
   and exact Redundant `C_3` Prefix Shear balance (`raw - distinct = redundant ≥ 0` on single-shell cube regime);
3. **Section 3 (Anti-1D-CRT Refutation & `#171` Coset/Prefix Resolution `v3.22`):**
   exact `(P_n#)^2` coset/prefix horizon lemma (`P_{n+1} * P_n# < (P_n# + 1)^2`), proving Wave-0 Prefix
   already resolves all integers through `(P_n#)^2` while promotion only needs through `P_{n+1}#`. -/

/-! ## Section 1: `RW-4` Direct Discrete Capstone Consumer Contracts -/

private theorem stage_primorial_pos (n : ℕ) : 1 ≤ (generatedStage n).primorial := by
  rw [(generatedStage_invariant n).2.2.1]; exact le_trans (by norm_num : 1 ≤ 2) (genPrimorial_two_le n)

/-- **[Exact mathematical identity]** Shared `#171` stage + `#013/#163` lifted quotient-remainder
    carrier + `#167` mirrored valuation Gram bundle. -/
theorem rw4_stage_carrier_lifted_and_mirrored_gram (n X p : ℕ) (hp : 0 < p) (S : Finset ℤ) (E : ℤ) (k l : ℕ) :
    let st := generatedStage n; let A := st.primorial
    StageInvariant n st ∧
    (∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = p ∧ W.cardinal = X ∧ W.A * W.t_wave + W.r_slot = X ∧
      (p * A) * ((X / A) / p) + (X % A + A * ((X / A) % p)) = X ∧
      X / (p * A) = (X / A) / p ∧ X % (p * A) = X % A + A * ((X / A) % p)) ∧
    mirroredGram S E p k l =
      (p : ℤ) ^ 2 * mirroredJointPulse S E p (k + 1) (l + 1) - (p : ℤ) * mirroredJointPulse S E p (k + 1) l -
      (p : ℤ) * mirroredJointPulse S E p k (l + 1) + mirroredJointPulse S E p k l := by
  dsimp only; have hA1 := stage_primorial_pos n
  obtain ⟨W, hWA, hWd, hWcard, _⟩ := mkWaveShearQuotientWitness (generatedStage n).primorial hA1 p hp X
  exact ⟨generatedStage_invariant n,
    ⟨W, hWA, hWd, hWcard, hWcard, (lifted_quotient_remainder_identity X _ p hA1 hp).1,
     lifted_quotient_eq X _ p hA1 hp, lifted_remainder_eq X _ p hA1 hp⟩,
    mirroredGram_eq_jointPulse_expansion S E p k l⟩

/-- **[RW-4 Goldbach Consumer 1]** Wires `#171` stage primorial + `#013/#163/#167` carrier witness family
    directly into `#113.FTDMFlickerSelectorMarginAbove` and `#113.binary_goldbach_from_ftdm_flicker_selector_deconstruction`. -/
theorem rw4_goldbach_ftdm_selector_consumer {n M_prefix : ℕ}
    (h_prefix : ∀ M : ℕ, 2 ≤ M → M ≤ M_prefix →
      Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_stage_wit : ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∃ p ∈ (Finset.Icc 3 M).filter Nat.Prime, Nat.Prime (2 * M - p)) :
    let A := (generatedStage n).primorial
    StageInvariant n (generatedStage n) ∧ FTDMFlickerSelectorMarginAbove A M_prefix ∧
    (∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = genPrimeAt (n + 1) ∧ W.cardinal = 2 * M ∧
        mirroredGram (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) (genPrimeAt (n + 1)) 0 0 =
          ((genPrimeAt (n + 1) : ℤ) ^ 2 * mirroredJointPulse (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) (genPrimeAt (n + 1)) 1 1 -
           (genPrimeAt (n + 1) : ℤ) * mirroredJointPulse (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) (genPrimeAt (n + 1)) 1 0 -
           (genPrimeAt (n + 1) : ℤ) * mirroredJointPulse (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) (genPrimeAt (n + 1)) 0 1 +
           mirroredJointPulse (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) (genPrimeAt (n + 1)) 0 0)) ∧
    (∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ, p₁ ∈ UnifiedPrimeCarrier ∧ p₂ ∈ UnifiedPrimeCarrier ∧ p₁ ≤ p₂ ∧ p₁ + p₂ = E) := by
  dsimp only; set A := (generatedStage n).primorial; have hA1 : 1 ≤ A := stage_primorial_pos n
  have hsel : FTDMFlickerSelectorMarginAbove A M_prefix := by
    intro M hgt hres; dsimp only
    set S_comp := Operations.MUR.MURsummation.nonUnitExactSpecies13.erase .P_A
    set C := buildGoldbachModulatedCarrier A 1 M Nat.one_pos; set P := (Finset.Icc 3 M).filter Nat.Prime
    obtain ⟨p, hpP, hp_hi⟩ := h_stage_wit M hgt hres; obtain ⟨hp3, hpM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1
    have hmir : M + (M - p) = 2 * M - p := (Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hpM])).symm
    have h2_le : 2 ≤ M + (M - p) := by linarith
    have hs_hi := (decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA1 h2_le).2.2.2.2.2.2.2.2.2.1.1
    have hpa : (C.pairSampleAt (M - p)).2.species14 = .P_A := by
      change (decodeFTDMSample A (M + (M - p))).species14 = .P_A; exact hs_hi.mpr (hmir.symm ▸ hp_hi)
    have hpw : Set.PairwiseDisjoint (↑S_comp : Set _)
        (fun sp => P.filter (fun q => (C.pairSampleAt (M - q)).2.species14 = sp)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsub : S_comp.biUnion (fun sp => P.filter (fun q => (C.pairSampleAt (M - q)).2.species14 = sp)) ⊆ P.erase p := by
      intro q hq; obtain ⟨sp, hspS, hqf⟩ := Finset.mem_biUnion.mp hq; obtain ⟨hqP, hqsp⟩ := Finset.mem_filter.mp hqf
      exact Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp hspS).1 (hqsp.symm.trans (heq ▸ hpa)), hqP⟩
    have hcard_lt : (P.erase p).card < P.card := by linarith [Finset.card_erase_add_one hpP]
    exact lt_of_le_of_lt (by rw [← Finset.card_biUnion hpw]; exact Finset.card_le_card hsub) hcard_lt
  refine ⟨generatedStage_invariant n, hsel, fun M _ _ => ?_,
    binary_goldbach_from_ftdm_flicker_selector_deconstruction hA1 Nat.one_pos h_prefix hsel⟩
  obtain ⟨_, ⟨W, hWA, hWd, hWcard, _, _, _, _⟩, hgram⟩ :=
    rw4_stage_carrier_lifted_and_mirrored_gram n (2 * M) (genPrimeAt (n + 1)) (genPrimeAt_prime (n + 1)).pos
      (Finset.Icc (3 : ℤ) (M : ℤ)) (2 * (M : ℤ)) 0 0
  exact ⟨W, hWA, hWd, hWcard, hgram⟩

/-- **[RW-4 Goldbach Consumer 2]** Wires `#171` stage carrier + admissible radius witnesses directly into
    `#113.FiveTermMURMarginAbove` and `#113.binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery`. -/
theorem rw4_goldbach_fiveTerm_mur_consumer {n M_prefix : ℕ} (hM_pref : 13 ≤ M_prefix)
    (h_mid_prefix : ∀ M : ℕ, 14 ≤ M → M ≤ M_prefix →
      Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)))
    (h_adm_wit : ∀ M : ℕ, M_prefix < M →
      LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∃ r ∈ Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M,
        (M - r) ∈ UnifiedPrimeCarrier ∧ (M + r) ∈ UnifiedPrimeCarrier) :
    StageInvariant n (generatedStage n) ∧ FiveTermMURMarginAbove M_prefix ∧
    (∀ E : ℕ, 4 ≤ E → E % 2 = 0 →
      ∃ p₁ p₂ : ℕ, p₁ ∈ UnifiedPrimeCarrier ∧ p₂ ∈ UnifiedPrimeCarrier ∧ p₁ ≤ p₂ ∧ p₁ + p₂ = E) := by
  have hmur : FiveTermMURMarginAbove M_prefix := fun M hgt hres L _ hG h5 => by
    obtain ⟨r, hr_adm, hp_lo, hp_hi⟩ := h_adm_wit M hgt hres
    have : 0 < L.G_ge7 := by
      rw [hG]
      refine Finset.card_pos.mpr ⟨r, ?_⟩
      have hmem : ∀ (inst : DecidablePred
          (fun r => (M - r) ∈ UnifiedPrimeCarrier ∧ (M + r) ∈ UnifiedPrimeCarrier)),
          r ∈ @Finset.filter ℕ _ inst (Operations.MUR.MURsummation.murAdmissibleRadiiGe7 M) := by
        intro inst
        let _ := inst
        exact Finset.mem_filter.mpr ⟨hr_adm, hp_lo, hp_hi⟩
      exact hmem _
    linarith
  exact ⟨generatedStage_invariant n, hmur, binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery hM_pref h_mid_prefix hmur⟩

/-- **[RW-4 Legendre Consumer 1 (`#172` Live Frame)]** Connects `#171` stage primorial + `#013/#163`
    carrier + live frame `¬ waveIsDead A δ j` directly into `#172.live_frame_to_legendre`. -/
theorem rw4_legendre_live_frame_consumer {n N δ j : ℕ}
    (hlo : N * N < j * (generatedStage n).primorial + δ)
    (hhi : (j + 1) * (generatedStage n).primorial + δ ≤ (N + 1) * (N + 1))
    (hlive : ¬ waveIsDead (generatedStage n).primorial δ j) :
    let A := (generatedStage n).primorial
    StageInvariant n (generatedStage n) ∧
    (∃ p : ℕ, Nat.Prime p ∧ N * N < p ∧ p < (N + 1) * (N + 1) ∧
      ∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = genPrimeAt (n + 1) ∧ W.cardinal = p ∧
        (genPrimeAt (n + 1) * A) * ((p / A) / genPrimeAt (n + 1)) +
          (p % A + A * ((p / A) % genPrimeAt (n + 1))) = p) := by
  dsimp only; obtain ⟨p, hp_pr, hp_lo, hp_hi⟩ := live_frame_to_legendre hlo hhi hlive
  obtain ⟨hinv, ⟨W, hWA, hWd, hWcard, _, hlifted, _, _⟩, _⟩ :=
    rw4_stage_carrier_lifted_and_mirrored_gram n p (genPrimeAt (n + 1)) (genPrimeAt_prime (n + 1)).pos ∅ 0 0 0
  exact ⟨hinv, ⟨p, hp_pr, hp_lo, hp_hi, W, hWA, hWd, hWcard, hlifted⟩⟩

/-- **[RW-4 Legendre Consumer 2 (`#128` Three-Band Capstone)]** Builds `#128.ThreeBandCapacityCert`
    from `#171` stage primorial wheels `W_s = (generatedStage (stageIdx S)).primorial` and wires into
    `#128.LegendreThreeBandMarginAbove` and `#128.legendre_conjecture_of_threeBandMargin`. -/
theorem rw4_legendre_threeBand_capstone_consumer {S₀ : ℕ} (hS₀_lo : 1 ≤ S₀) (hS₀_hi : S₀ ≤ 33)
    (stageIdx z₃ : ℕ → ℕ)
    (hz_ge : ∀ S : ℕ, S₀ ≤ S → genPrimeAt (stageIdx S) ≤ z₃ S)
    (hcube : ∀ S : ℕ, S₀ ≤ S → (S + 1) * (S + 1) - 1 < (z₃ S + 1) ^ 3)
    (hcap : ∀ S : ℕ, S₀ ≤ S →
      (bp2ClosedSlots (generatedStage (stageIdx S)).primorial (z₃ S) S (S * S + 1) ((S + 1) * (S + 1) - 1)).card <
        (bp1RoughSurvivors (generatedStage (stageIdx S)).primorial (z₃ S) (S * S + 1) ((S + 1) * (S + 1) - 1)).card) :
    LegendreThreeBandMarginAbove S₀ ∧ LegendreConjectureTarget := by
  have hmargin : LegendreThreeBandMarginAbove S₀ := by
    intro S hS; have hS1 : 1 ≤ S := le_trans hS₀_lo hS
    set k := stageIdx S; set W_s := (generatedStage k).primorial
    have hW_eq : W_s = genPrimorial k := (generatedStage_invariant k).2.2.1
    have hshell : SingleSquareShell S (S * S + 1) ((S + 1) * (S + 1) - 1) := by
      unfold SingleSquareShell SingleKPowerShell
      have := Nat.sub_add_cancel (by nlinarith : 1 ≤ (S + 1) * (S + 1)); exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hEvenW : 2 ∣ W_s := hW_eq ▸
      ((genPrimeAt_and_genPrimorial_spec k).2.2.2.1 2 (by norm_num)).mpr (genPrimeAt_prime k).two_le
    have hWheelLe : ∀ p, Nat.Prime p → p ∣ W_s → p ≤ z₃ S := fun p hp hd =>
      le_trans (((genPrimeAt_and_genPrimorial_spec k).2.2.2.1 p hp).mp (hW_eq ▸ hd)) (hz_ge S hS)
    exact ⟨W_s, z₃ S, ⟨⟨hshell, hcube S hS, hEvenW, hWheelLe, hcap S hS⟩⟩⟩
  exact ⟨hmargin, legendre_conjecture_of_threeBandMargin hS₀_hi hmargin⟩

/-- Stage-`n` consecutive prime segment anchor constructed directly from `#171.genPrimeAt`. -/
def stageSegmentAnchor (n : ℕ) : ConsecutivePrimeSegmentAnchor where
  p_curr := genPrimeAt n; p_next := genPrimeAt (n + 1)
  h_curr_prime := genPrimeAt_prime n; h_next_prime := genPrimeAt_prime (n + 1)
  h_lt := genPrimeAt_step_lt n; h_adjacent := (genPrimeAt_and_genPrimorial_spec n).2.2.2.2.2

/-- **[Exact mathematical identity]** For `2 ≤ n`, `(stageSegmentAnchor n).p_curr ≥ 5`. -/
theorem stageSegmentAnchor_five_le {n : ℕ} (hn : 2 ≤ n) : 5 ≤ (stageSegmentAnchor n).p_curr := by
  change 5 ≤ genPrimeAt n
  exact (eq_or_lt_of_le hn).elim (fun h => h ▸ le_of_eq genPrimeAt_small_values.2.1.symm)
    (fun hgt => le_trans (le_of_eq genPrimeAt_small_values.2.1.symm) (le_of_lt (genPrimeAt_strictMono hgt)))

/-- **[RW-4 Twin Consumer (`#118`)]** Wires `#171` `stageSegmentAnchor` + `#013/#163` carrier +
    `BilateralTwinBisectionLedger` margin directly into `#118.unbounded_twin_primes_from_bisected_collimation`. -/
theorem rw4_twin_bisected_collimation_consumer
    (h_stage_ledger : ∀ K0 : ℕ, ∃ (n s : ℕ) (_hn2 : 2 ≤ n)
      (L : BilateralTwinBisectionLedger (stageSegmentAnchor n) K0 s),
      L.rawActiveStrikes < L.supply_As + L.wastedOnWheel_s + L.J_both + L.higherOmegaOverlap) :
    (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ TwinPrimes.TwinWaveFunctions.IsTwinPrimeSlot k) ∧
    (∀ K0 : ℕ, ∃ n : ℕ, 2 ≤ n ∧ StageInvariant n (generatedStage n) ∧
      ∃ W : WaveShearQuotientWitness, W.A = (generatedStage n).primorial ∧
        W.d = genPrimeAt (n + 1) ∧ W.cardinal = 6 * K0) := by
  refine ⟨unbounded_twin_primes_from_bisected_collimation fun K0 => ?_, fun K0 => ?_⟩
  · obtain ⟨n, s, hn2, L, hcol⟩ := h_stage_ledger K0; exact ⟨stageSegmentAnchor n, stageSegmentAnchor_five_le hn2, s, L, hcol⟩
  · obtain ⟨n, _, hn2, _, _⟩ := h_stage_ledger K0
    obtain ⟨hinv, ⟨W, hWA, hWd, hWcard, _, _, _, _⟩, _⟩ :=
      rw4_stage_carrier_lifted_and_mirrored_gram n (6 * K0) (genPrimeAt (n + 1)) (genPrimeAt_prime (n + 1)).pos ∅ 0 0 0
    exact ⟨n, hn2, hinv, W, hWA, hWd, hWcard⟩

/-! ## Section 2: Bidirectional Prime Gaps (`v3.22–v3.24`) -/

/-- **[Exact mathematical identity]** Goldbach bilateral radius blackout theorem:
    if `(p, p + g)` contains no interior primes and `E = 2 * (p + t)` (`0 < t < g`), then every
    Goldbach prime pair `(x, y)` (`x + y = E`, `x ≤ y`) satisfies `E / 2 - x ≥ max t (g - t) ≥ (g + 1) / 2`. -/
theorem goldbach_bilateral_radius_blackout {p g t x y : ℕ}
    (hgap : ∀ m : ℕ, p < m → m < p + g → ¬ Nat.Prime m)
    (ht0 : 0 < t) (htg : t < g) (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hle : x ≤ y) (hsum : x + y = 2 * (p + t)) :
    x ≤ p ∧ p + g ≤ y ∧ max t (g - t) ≤ (2 * (p + t)) / 2 - x ∧ (g + 1) / 2 ≤ (2 * (p + t)) / 2 - x := by
  have hmid : (2 * (p + t)) / 2 = p + t := Nat.mul_div_cancel_left (p + t) (by norm_num)
  have hx_le_mid : x ≤ p + t := by linarith
  have hxp : x ≤ p := (lt_or_ge p x).elim (fun hpx => False.elim (hgap x hpx (by linarith) hx)) id
  have hpgy : p + g ≤ y := (lt_or_ge y (p + g)).elim (fun hypg => False.elim (hgap y (by linarith) hypg hy)) id
  have := Nat.sub_add_cancel hx_le_mid; have := Nat.sub_add_cancel (le_of_lt htg)
  have hmax : max t (g - t) ≤ p + t - x := max_le (by linarith) (by linarith)
  have h2max : g ≤ 2 * max t (g - t) := by linarith [le_max_left t (g - t), le_max_right t (g - t)]
  have hceil : (g + 1) / 2 ≤ max t (g - t) :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr (by linarith))
  rw [hmid]; exact ⟨hxp, hpgy, hmax, le_trans hceil hmax⟩

/-- Script 12 pure-`ℚ` log-free rational dyadic constants (`123/256`, `19/8`), `S_tilde(g)`, and envelopes. -/
def ratLn2Sq : ℚ := 123 / 256
def ratCDyadic : ℚ := 19 / 8
def oddPrimeDivisors (g : ℕ) : Finset ℕ := (primeDivisorSupport g).filter (fun p => 3 ≤ p)
def sTildeNum (g : ℕ) : ℕ := ∏ p ∈ oddPrimeDivisors g, (p - 1)
def sTildeDen (g : ℕ) : ℕ := ∏ p ∈ oddPrimeDivisors g, (p - 2)
def sTildeQ (g : ℕ) : ℚ := (sTildeNum g : ℚ) / (sTildeDen g : ℚ)
def dyadicB2Nat (n : ℕ) : ℚ := let k := ilog2Exec n; (k : ℚ) + ((n - 2 ^ k : ℕ) : ℚ) / ((2 ^ k : ℕ) : ℚ)
def dyadicB2Frac (num den : ℕ) : ℚ := dyadicB2Nat num - dyadicB2Nat den
def dyadicB1 (p₁ g : ℕ) : ℚ :=
  dyadicB2Nat p₁ - dyadicB2Nat (ilog2Exec p₁ + 1) + (1 / 2 : ℚ) * dyadicB2Frac (sTildeNum g) (sTildeDen g)
def dyadicPosSq (x : ℚ) : ℚ := if 0 < x then ratLn2Sq * x ^ 2 else 0
def dyadicGapPredictQ (p₁ g : ℕ) : ℚ := dyadicPosSq (dyadicB1 p₁ g - ratCDyadic)
def dyadicGapLoEnvQ (p₁ g : ℕ) : ℚ := dyadicPosSq (dyadicB1 p₁ g - 5)
def dyadicGapHiTightEnvQ (p₁ g : ℕ) : ℚ := ratLn2Sq * (dyadicB1 p₁ g + 2) ^ 2
def dyadicGapHiEnvQ (p₁ g : ℕ) : ℚ := ratLn2Sq * (dyadicB1 p₁ g + 4) ^ 2

/-- **[Exact mathematical identity]** Script 12 dyadic logarithm `dyadicB2Nat`: octave bracket & monotonicity. -/
theorem dyadicB2Nat_bounds_and_mono :
    (∀ n : ℕ, 1 ≤ n → (ilog2Exec n : ℚ) ≤ dyadicB2Nat n ∧ dyadicB2Nat n < (ilog2Exec n : ℚ) + 1 ∧ 0 ≤ dyadicB2Nat n) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → dyadicB2Nat a ≤ dyadicB2Nat b) ∧
    (∀ a b : ℕ, 1 ≤ a → a < b → dyadicB2Nat a < dyadicB2Nat b) := by
  have hbnd : ∀ n : ℕ, 1 ≤ n → (ilog2Exec n : ℚ) ≤ dyadicB2Nat n ∧ dyadicB2Nat n < (ilog2Exec n : ℚ) + 1 ∧ 0 ≤ dyadicB2Nat n := by
    intro n hn; obtain ⟨hlo, hhi⟩ := ilog2Exec_spec hn; unfold dyadicB2Nat; dsimp only
    have hpow_pos : (0 : ℚ) < ((2 ^ ilog2Exec n : ℕ) : ℚ) := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
    have hfrac_nonneg : (0 : ℚ) ≤ ((n - 2 ^ ilog2Exec n : ℕ) : ℚ) / ((2 ^ ilog2Exec n : ℕ) : ℚ) :=
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hpow_pos)
    have hdiff_lt : n - 2 ^ ilog2Exec n < 2 ^ ilog2Exec n := by
      have := Nat.sub_add_cancel hlo; have : 2 ^ (ilog2Exec n + 1) = 2 ^ ilog2Exec n + 2 ^ ilog2Exec n := by rw [pow_succ]; ring
      linarith
    have hfrac_lt := (div_lt_one hpow_pos).mpr (Nat.cast_lt.mpr hdiff_lt)
    exact ⟨by linarith, by linarith, by linarith [Nat.cast_nonneg (α := ℚ) (ilog2Exec n)]⟩
  have hstrict : ∀ a b : ℕ, 1 ≤ a → a < b → dyadicB2Nat a < dyadicB2Nat b := by
    intro a b ha hab; have hb : 1 ≤ b := by linarith
    obtain ⟨ha_lo, ha_hi⟩ := ilog2Exec_spec ha; obtain ⟨hb_lo, hb_hi⟩ := ilog2Exec_spec hb
    rcases lt_trichotomy (ilog2Exec a) (ilog2Exec b) with hlt | heq | hgt
    · have h1 := (hbnd a ha).2.1; have h2 := (hbnd b hb).1
      have : (ilog2Exec a : ℚ) + 1 ≤ (ilog2Exec b : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · unfold dyadicB2Nat; dsimp only; rw [← heq]
      have hpow_pos : (0 : ℚ) < ((2 ^ ilog2Exec a : ℕ) : ℚ) := Nat.cast_pos.mpr (pow_pos (by norm_num) _)
      have hsub_lt : a - 2 ^ ilog2Exec a < b - 2 ^ ilog2Exec a := by
        have := Nat.sub_add_cancel ha_lo; have := Nat.sub_add_cancel (le_trans ha_lo (le_of_lt hab)); linarith
      have := div_lt_div_of_pos_right (Nat.cast_lt.mpr hsub_lt) hpow_pos; linarith
    · have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt)
      exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hb_hi hpow) ha_lo) (not_lt_of_ge (le_of_lt hab))
  exact ⟨hbnd, fun a b ha hab => (eq_or_lt_of_le hab).elim (fun h => h ▸ le_rfl) (fun h => le_of_lt (hstrict a b ha h)), hstrict⟩

/-- **[Exact mathematical identity]** Script 12 rational singular factor `S_tilde(g)`: positivity, `≥ 1`,
    `2 * g` invariance, divisibility monotonicity, and concrete `S_tilde(6) = 2`, `S_tilde(30) = 8/3`. -/
theorem sTilde_pos_ge_one_twoMul_and_dvd_mono :
    (∀ g : ℕ, 1 ≤ sTildeDen g ∧ sTildeDen g ≤ sTildeNum g ∧ 1 ≤ sTildeQ g) ∧
    (∀ g : ℕ, 1 ≤ g → oddPrimeDivisors (2 * g) = oddPrimeDivisors g ∧ sTildeQ (2 * g) = sTildeQ g) ∧
    (∀ g₁ g₂ : ℕ, 1 ≤ g₁ → 1 ≤ g₂ → g₁ ∣ g₂ → oddPrimeDivisors g₁ ⊆ oddPrimeDivisors g₂ ∧ sTildeQ g₁ ≤ sTildeQ g₂) ∧
    (sTildeQ 6 = 2 ∧ sTildeQ 30 = (8 : ℚ) / 3) := by
  have hbase : ∀ g : ℕ, 1 ≤ sTildeDen g ∧ sTildeDen g ≤ sTildeNum g ∧ 1 ≤ sTildeQ g := fun g => by
    have hden : 1 ≤ sTildeDen g := Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
      Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num : 2 < 3) (Finset.mem_filter.mp hp).2))
    have hle : sTildeDen g ≤ sTildeNum g := Finset.prod_le_prod fun p _ => Nat.sub_le_sub_left (by norm_num) p
    exact ⟨hden, hle, by unfold sTildeQ; exact (one_le_div (Nat.cast_pos.mpr hden)).mpr (Nat.cast_le.mpr hle)⟩
  have htwo : ∀ g : ℕ, 1 ≤ g → oddPrimeDivisors (2 * g) = oddPrimeDivisors g ∧ sTildeQ (2 * g) = sTildeQ g := fun g hg => by
    have hset : oddPrimeDivisors (2 * g) = oddPrimeDivisors g := by
      ext p; unfold oddPrimeDivisors
      rw [Finset.mem_filter, Finset.mem_filter, mem_primeDivisorSupport_iff (by linarith), mem_primeDivisorSupport_iff hg]
      exact ⟨fun ⟨⟨hp, hd2g⟩, hp3⟩ => ⟨⟨hp, (hp.dvd_mul.mp hd2g).elim (fun h2 => by have := Nat.le_of_dvd (by norm_num) h2; linarith) id⟩, hp3⟩,
        fun ⟨⟨hp, hdg⟩, hp3⟩ => ⟨⟨hp, dvd_mul_of_dvd_right hdg 2⟩, hp3⟩⟩
    exact ⟨hset, by unfold sTildeQ sTildeNum sTildeDen; rw [hset]⟩
  have hdvd : ∀ g₁ g₂ : ℕ, 1 ≤ g₁ → 1 ≤ g₂ → g₁ ∣ g₂ → oddPrimeDivisors g₁ ⊆ oddPrimeDivisors g₂ ∧ sTildeQ g₁ ≤ sTildeQ g₂ := by
    intro g₁ g₂ hg₁ hg₂ hdiv
    have hsub : oddPrimeDivisors g₁ ⊆ oddPrimeDivisors g₂ := fun p hp => by
      unfold oddPrimeDivisors at hp ⊢; obtain ⟨hsupp, hp3⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hpg₁⟩ := (mem_primeDivisorSupport_iff hg₁).mp hsupp
      exact Finset.mem_filter.mpr ⟨(mem_primeDivisorSupport_iff hg₂).mpr ⟨hpr, dvd_trans hpg₁ hdiv⟩, hp3⟩
    have hnum := (Finset.prod_sdiff hsub (f := fun p => p - 1)).symm
    have hden := (Finset.prod_sdiff hsub (f := fun p => p - 2)).symm
    have hdiff_le : (∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 2)) ≤
        ∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 1) :=
      Finset.prod_le_prod fun p _ => Nat.sub_le_sub_left (by norm_num) p
    refine ⟨hsub, ?_⟩
    unfold sTildeQ; rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hbase g₁).1) (Nat.cast_pos.mpr (hbase g₂).1)]
    exact_mod_cast (show sTildeNum g₁ * sTildeDen g₂ ≤ sTildeNum g₂ * sTildeDen g₁ by
      unfold sTildeNum sTildeDen; rw [hnum, hden]
      calc (∏ p ∈ oddPrimeDivisors g₁, (p - 1)) * ((∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 2)) * ∏ p ∈ oddPrimeDivisors g₁, (p - 2))
          = (∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 2)) * ((∏ p ∈ oddPrimeDivisors g₁, (p - 1)) * ∏ p ∈ oddPrimeDivisors g₁, (p - 2)) := by ring
        _ ≤ (∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 1)) * ((∏ p ∈ oddPrimeDivisors g₁, (p - 1)) * ∏ p ∈ oddPrimeDivisors g₁, (p - 2)) :=
            Nat.mul_le_mul_right _ hdiff_le
        _ = (∏ p ∈ oddPrimeDivisors g₂ \ oddPrimeDivisors g₁, (p - 1)) * (∏ p ∈ oddPrimeDivisors g₁, (p - 1)) * ∏ p ∈ oddPrimeDivisors g₁, (p - 2) := by ring)
  have h6 : oddPrimeDivisors 6 = {3} := by
    ext p; unfold oddPrimeDivisors; rw [Finset.mem_filter, mem_primeDivisorSupport_iff (by norm_num), Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp, hd⟩, hp3⟩ => ?_, fun e => by subst e; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
    rw [show (6 : ℕ) = 2 * 3 by norm_num] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h2 => by have := Nat.le_of_dvd (by norm_num) h2; linarith)
      (fun h3 => (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3)
  have h30 : oddPrimeDivisors 30 = {3, 5} := by
    ext p; unfold oddPrimeDivisors; rw [Finset.mem_filter, mem_primeDivisorSupport_iff (by norm_num), Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hp, hd⟩, hp3⟩ => ?_, fun e => by rcases e with rfl | rfl <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
    rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num] at hd
    exact (hp.dvd_mul.mp hd).elim (fun h2 => by have := Nat.le_of_dvd (by norm_num) h2; linarith)
      (fun h15 => (hp.dvd_mul.mp h15).elim (fun h3 => Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3))
        (fun h5 => Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)))
  exact ⟨hbase, htwo, hdvd,
    ⟨by unfold sTildeQ sTildeNum sTildeDen; rw [h6, Finset.prod_singleton, Finset.prod_singleton]; norm_num,
     by unfold sTildeQ sTildeNum sTildeDen; rw [h30, Finset.prod_insert (by simp), Finset.prod_singleton, Finset.prod_insert (by simp), Finset.prod_singleton]; norm_num⟩⟩

/-- **[Exact mathematical identity]** Script 12 dyadic gap envelope positivity, nested ordering
    `0 ≤ LoEnv ≤ Predict ≤ HiTightEnv ≤ HiEnv`, and monotonicity in the dyadic scale `B`. -/
theorem dyadicGapEnvelope_positivity_ordering_and_mono :
    (∀ p₁ g : ℕ, 1 ≤ p₁ → 0 ≤ dyadicB1 p₁ g ∧ 0 ≤ dyadicGapLoEnvQ p₁ g ∧
      dyadicGapLoEnvQ p₁ g ≤ dyadicGapPredictQ p₁ g ∧ dyadicGapPredictQ p₁ g ≤ dyadicGapHiTightEnvQ p₁ g ∧
      dyadicGapHiTightEnvQ p₁ g ≤ dyadicGapHiEnvQ p₁ g) ∧
    (∀ x y : ℚ, x ≤ y → 0 ≤ dyadicPosSq x ∧ dyadicPosSq x ≤ dyadicPosSq y) ∧
    (∀ x y : ℚ, 0 ≤ x → x ≤ y → ratLn2Sq * (x + 2) ^ 2 ≤ ratLn2Sq * (y + 2) ^ 2 ∧
      ratLn2Sq * (x + 4) ^ 2 ≤ ratLn2Sq * (y + 4) ^ 2) := by
  have hln_pos : (0 : ℚ) < ratLn2Sq := by unfold ratLn2Sq; norm_num
  have hposSq : ∀ x y : ℚ, x ≤ y → 0 ≤ dyadicPosSq x ∧ dyadicPosSq x ≤ dyadicPosSq y := fun x y hxy => by
    unfold dyadicPosSq; by_cases hx : 0 < x
    · have hy : 0 < y := lt_of_lt_of_le hx hxy; simp only [hx, hy, ↓reduceIte]
      exact ⟨by positivity, mul_le_mul_of_nonneg_left (by nlinarith : x ^ 2 ≤ y ^ 2) hln_pos.le⟩
    · simp only [hx, ↓reduceIte]; refine ⟨le_rfl, ?_⟩
      by_cases hy : 0 < y
      · simp only [hy, ↓reduceIte]; positivity
      · simp only [hy, ↓reduceIte]; exact le_rfl
  have hk_le_pow : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => intro h; linarith
    | succ m ih => intro _; cases m with | zero => norm_num | succ m' => have := ih (Nat.succ_pos m'); rw [pow_succ]; linarith
  have hord : ∀ p₁ g : ℕ, 1 ≤ p₁ → 0 ≤ dyadicB1 p₁ g ∧ 0 ≤ dyadicGapLoEnvQ p₁ g ∧
      dyadicGapLoEnvQ p₁ g ≤ dyadicGapPredictQ p₁ g ∧ dyadicGapPredictQ p₁ g ≤ dyadicGapHiTightEnvQ p₁ g ∧
      dyadicGapHiTightEnvQ p₁ g ≤ dyadicGapHiEnvQ p₁ g := by
    intro p₁ g hp₁
    have hbit_le : ilog2Exec p₁ + 1 ≤ p₁ := by
      cases hk : ilog2Exec p₁ with
      | zero => simpa using hp₁
      | succ m => exact le_trans (hk_le_pow (m + 1) (Nat.succ_pos m)) (hk ▸ (ilog2Exec_spec hp₁).1)
    have h1 := dyadicB2Nat_bounds_and_mono.2.1 (ilog2Exec p₁ + 1) p₁ (Nat.succ_pos _) hbit_le
    obtain ⟨hden, hle_num, _⟩ := sTilde_pos_ge_one_twoMul_and_dvd_mono.1 g
    have h2 : 0 ≤ dyadicB2Frac (sTildeNum g) (sTildeDen g) := by
      unfold dyadicB2Frac; linarith [dyadicB2Nat_bounds_and_mono.2.1 (sTildeDen g) (sTildeNum g) hden hle_num]
    have hB0 : 0 ≤ dyadicB1 p₁ g := by unfold dyadicB1; linarith
    have h_lo_pred := hposSq (dyadicB1 p₁ g - 5) (dyadicB1 p₁ g - ratCDyadic) (by unfold ratCDyadic; linarith)
    have h_pred_hi : dyadicGapPredictQ p₁ g ≤ dyadicGapHiTightEnvQ p₁ g := by
      unfold dyadicGapPredictQ dyadicGapHiTightEnvQ
      have hcmp := (hposSq (dyadicB1 p₁ g - ratCDyadic) (dyadicB1 p₁ g + 2) (by unfold ratCDyadic; linarith)).2
      have hpos2 : 0 < dyadicB1 p₁ g + 2 := by linarith
      simpa [dyadicPosSq, hpos2] using hcmp
    exact ⟨hB0, h_lo_pred.1, h_lo_pred.2, h_pred_hi, by unfold dyadicGapHiTightEnvQ dyadicGapHiEnvQ; nlinarith⟩
  exact ⟨hord, hposSq, fun x y hx hxy =>
    ⟨mul_le_mul_of_nonneg_left (by nlinarith : (x + 2) ^ 2 ≤ (y + 2) ^ 2) hln_pos.le,
     mul_le_mul_of_nonneg_left (by nlinarith : (x + 4) ^ 2 ≤ (y + 4) ^ 2) hln_pos.le⟩⟩

/-- Redundant `C_3` Prefix Shear Finset carriers on an interval `I` and post-`C_3` prime bank `Q`. -/
def c3PrefixPrimes (C₃ : ℕ) : Finset ℕ := (Finset.Icc 2 C₃).filter Nat.Prime
def rawPostC3Strikes (I Q : Finset ℕ) : Finset (ℕ × ℕ) := (Q ×ˢ I).filter (fun qp => qp.1 ∣ qp.2)
def redundantC3PrefixShear (I Q : Finset ℕ) (C₃ : ℕ) : Finset (ℕ × ℕ) :=
  (rawPostC3Strikes I Q).filter (fun qp => ∃ p ∈ c3PrefixPrimes C₃, p ∣ qp.2)
def activePostC3Strikes (I Q : Finset ℕ) (C₃ : ℕ) : Finset (ℕ × ℕ) :=
  (rawPostC3Strikes I Q).filter (fun qp => ∀ p ∈ c3PrefixPrimes C₃, ¬ (p ∣ qp.2))
def c3ClearedDistinct (I Q : Finset ℕ) (C₃ : ℕ) : Finset ℕ := (activePostC3Strikes I Q C₃).image Prod.snd

/-- **[Exact mathematical identity]** General Redundant `C_3` Prefix Shear balance via `#172.source_multiplicity_balance`. -/
theorem redundant_c3_prefix_shear_exact_identity (I Q : Finset ℕ) (C₃ : ℕ) :
    let raw := rawPostC3Strikes I Q; let red := redundantC3PrefixShear I Q C₃
    let act := activePostC3Strikes I Q C₃; let dist := c3ClearedDistinct I Q C₃
    raw.card = red.card + dist.card + ∑ x ∈ dist, ((act.filter (fun qp => qp.2 = x)).card - 1) ∧
    dist.card ≤ raw.card ∧ red.card ≤ raw.card - dist.card := by
  dsimp only
  have hact_eq : activePostC3Strikes I Q C₃ =
      (rawPostC3Strikes I Q).filter (fun qp => ¬ ∃ p ∈ c3PrefixPrimes C₃, p ∣ qp.2) := by
    ext qp; unfold activePostC3Strikes; simp only [Finset.mem_filter, not_exists, not_and]
  have hpart : (redundantC3PrefixShear I Q C₃).card + (activePostC3Strikes I Q C₃).card = (rawPostC3Strikes I Q).card := by
    rw [hact_eq]; exact Finset.card_filter_add_card_filter_not (s := rawPostC3Strikes I Q) _
  have hfib : (activePostC3Strikes I Q C₃).card =
      ∑ x ∈ (activePostC3Strikes I Q C₃).image Prod.snd, ((activePostC3Strikes I Q C₃).filter (fun qp => qp.2 = x)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ hqp => Finset.mem_image_of_mem Prod.snd hqp
  have hbal := (source_multiplicity_balance (activePostC3Strikes I Q C₃) Prod.snd).2
  have htot : (rawPostC3Strikes I Q).card = (redundantC3PrefixShear I Q C₃).card + (c3ClearedDistinct I Q C₃).card +
      ∑ x ∈ c3ClearedDistinct I Q C₃, (((activePostC3Strikes I Q C₃).filter (fun qp => qp.2 = x)).card - 1) := by
    unfold c3ClearedDistinct; rw [← hpart, hfib, hbal, ← add_assoc]
  have hsum_nn : 0 ≤ ∑ x ∈ c3ClearedDistinct I Q C₃, (((activePostC3Strikes I Q C₃).filter (fun qp => qp.2 = x)).card - 1) := Nat.zero_le _
  exact ⟨htot, by linarith, Nat.le_sub_of_add_le (by linarith)⟩

/-- **[Exact mathematical identity]** Single-shell cube-root zero-overlap theorem (`S^2 < x < (C₃ + 1)^3`,
    `Q ⊆ (C₃, S]` primes): `|raw_post_C3_strikes| - |C3_cleared_distinct| = |redundant_C3_prefix_shear| ≥ 0`. -/
theorem redundant_c3_prefix_shear_exact_cube_cutoff {I Q : Finset ℕ} {S C₃ : ℕ}
    (hI : ∀ x ∈ I, S * S < x ∧ x < (C₃ + 1) ^ 3) (hQ : ∀ q ∈ Q, Nat.Prime q ∧ C₃ < q ∧ q ≤ S) :
    (rawPostC3Strikes I Q).card = (redundantC3PrefixShear I Q C₃).card + (c3ClearedDistinct I Q C₃).card ∧
    (rawPostC3Strikes I Q).card - (c3ClearedDistinct I Q C₃).card = (redundantC3PrefixShear I Q C₃).card ∧
    ((rawPostC3Strikes I Q).card : ℤ) - ((c3ClearedDistinct I Q C₃).card : ℤ) = ((redundantC3PrefixShear I Q C₃).card : ℤ) ∧
    (0 : ℤ) ≤ ((redundantC3PrefixShear I Q C₃).card : ℤ) := by
  have hact_eq : activePostC3Strikes I Q C₃ =
      (rawPostC3Strikes I Q).filter (fun qp => ¬ ∃ p ∈ c3PrefixPrimes C₃, p ∣ qp.2) := by
    ext qp; unfold activePostC3Strikes; simp only [Finset.mem_filter, not_exists, not_and]
  have hpart : (redundantC3PrefixShear I Q C₃).card + (activePostC3Strikes I Q C₃).card = (rawPostC3Strikes I Q).card := by
    rw [hact_eq]; exact Finset.card_filter_add_card_filter_not (s := rawPostC3Strikes I Q) _
  have hinj : Set.InjOn Prod.snd (↑(activePostC3Strikes I Q C₃) : Set (ℕ × ℕ)) := by
    rintro ⟨q₁, x₁⟩ h₁ ⟨q₂, x₂⟩ h₂ hx_eq; dsimp only at hx_eq; subst hx_eq
    obtain ⟨hraw₁, hrough⟩ := Finset.mem_filter.mp h₁; obtain ⟨hprod₁, hq1_dvd⟩ := Finset.mem_filter.mp hraw₁
    obtain ⟨hq1Q, hxI⟩ := Finset.mem_product.mp hprod₁
    obtain ⟨hraw₂, _⟩ := Finset.mem_filter.mp h₂; obtain ⟨hprod₂, hq2_dvd⟩ := Finset.mem_filter.mp hraw₂
    obtain ⟨hq2Q, _⟩ := Finset.mem_product.mp hprod₂
    obtain ⟨hq1_pr, hq1_lo, hq1_hi⟩ := hQ q₁ hq1Q; obtain ⟨hq2_pr, hq2_lo, hq2_hi⟩ := hQ q₂ hq2Q
    obtain ⟨hx_lo, hx_hi⟩ := hI x₁ hxI
    dsimp only at hq1_dvd hq2_dvd hrough
    have hq_eq : q₁ = q₂ := (eq_or_ne q₁ q₂).elim id fun hne => False.elim <| by
      obtain ⟨m, hm⟩ := ((Nat.coprime_primes hq1_pr hq2_pr).mpr hne).mul_dvd_of_dvd_of_dvd hq1_dvd hq2_dvd
      cases m with
      | zero => rw [mul_zero] at hm; rw [hm] at hx_lo; exact absurd hx_lo (by norm_num)
      | succ m' =>
        cases m' with
        | zero => rw [show (0 : ℕ) + 1 = 1 from rfl, mul_one] at hm; have := Nat.mul_le_mul hq1_hi hq2_hi; linarith
        | succ m'' =>
          obtain ⟨hd2, hdle, hddvd, hdpr, _⟩ := minDiv_spec (by linarith : 2 ≤ m'' + 2)
          have hC3_lt_d : C₃ < minDiv (m'' + 2) := (lt_or_ge C₃ (minDiv (m'' + 2))).elim id fun hle =>
            False.elim (hrough (minDiv (m'' + 2)) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd2, hle⟩, hdpr⟩)
              (hm.symm ▸ dvd_mul_of_dvd_right hddvd (q₁ * q₂)))
          have hcub : (C₃ + 1) ^ 3 ≤ q₁ * q₂ * (m'' + 2) := by
            rw [show (C₃ + 1) ^ 3 = (C₃ + 1) * (C₃ + 1) * (C₃ + 1) by ring]
            exact Nat.mul_le_mul (Nat.mul_le_mul hq1_lo hq2_lo) (le_trans hC3_lt_d hdle)
          linarith
    exact Prod.ext hq_eq rfl
  have hsum : (rawPostC3Strikes I Q).card = (redundantC3PrefixShear I Q C₃).card + (c3ClearedDistinct I Q C₃).card := by
    rw [← hpart, show (c3ClearedDistinct I Q C₃).card = (activePostC3Strikes I Q C₃).card from Finset.card_image_of_injOn hinj]
  have hZ : ((rawPostC3Strikes I Q).card : ℤ) =
      ((redundantC3PrefixShear I Q C₃).card : ℤ) + ((c3ClearedDistinct I Q C₃).card : ℤ) := by exact_mod_cast hsum
  exact ⟨hsum, by rw [hsum, Nat.add_sub_cancel], by linarith, Nat.cast_nonneg _⟩

/-! ## Section 3: Anti-1D-CRT Refutation & `#171` Coset/Prefix Resolution (`v3.22`) -/

/-- **[Exact mathematical identity]** `#171` `(P_n#)^2` Coset/Prefix horizon lemma:
    `P_{n+1} ≤ W + 1 → P_{n+1} * W < (W + 1)^2` and (`2 < W`, `P_{n+1} ≤ W - 1`) `→ P_{n+1} * W < W^2`. -/
theorem coset_prefix_promotion_lt_sq_horizon {W P_next : ℕ} :
    (P_next ≤ W + 1 → P_next * W < (W + 1) ^ 2) ∧ (2 < W → P_next ≤ W - 1 → P_next * W < W ^ 2) := by
  refine ⟨fun hle => ?_, fun hW2 hle => ?_⟩
  · rw [sq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right W hle) (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self W) (Nat.succ_pos W))
  · rw [sq]; have := Nat.sub_add_cancel (by linarith : 1 ≤ W); exact Nat.mul_lt_mul_of_pos_right (by linarith) (by linarith)

private theorem genPrimorial_ge_six_of_one_le : ∀ {n : ℕ}, 1 ≤ n → 6 ≤ genPrimorial n
  | 0, h => absurd h (by norm_num)
  | 1, _ => le_of_eq genPrimeAt_small_values.2.2.2.1.symm
  | k + 2, _ => by
      rw [genPrimorial_succ]; have := genPrimorial_ge_six_of_one_le (Nat.succ_pos k)
      have := (genPrimeAt_prime (k + 2)).two_le; nlinarith

/-- **[Exact mathematical identity]** Wave-0 Prefix resolution through `(P_n#)^2` and strict inclusion
    of recursive promotion `P_{n+1}#` inside Wave-0's exact square horizon, with `#013` zero-fiber ownership. -/
theorem prefix_wave0_resolves_through_primorial_sq_and_promotion (n : ℕ) :
    let st := generatedStage n; let W := genPrimorial n; let H := (st.bankLead + 1) ^ 2 - 1
    genPrimorial (n + 1) < (W + 1) ^ 2 ∧ (1 ≤ n → genPrimorial (n + 1) < W ^ 2) ∧
    genPrimorial (n + 1) ≤ H ∧ IsCompleteBank (extendBankLead st.bank st.bankLead H) H ∧
    (∀ x ∈ Finset.Ioc st.bankLead H, ¬ Nat.Prime x →
      minDiv x ∈ st.bank ∧ minDiv x * minDiv x ≤ x ∧
      ∃ Wit : WaveShearQuotientWitness, Wit.A = st.primorial ∧ Wit.d = minDiv x ∧
        Wit.cardinal = x ∧ Wit.isZeroFiberHit) := by
  dsimp only; obtain ⟨_, _, hW_eq, _, _, _, _, hlead, hbank⟩ := generatedStage_invariant n
  set M := (generatedStage n).bankLead; set H := (M + 1) ^ 2 - 1
  have hW_le_M : genPrimorial n ≤ M := hW_eq ▸ hlead; have hM2 : 2 ≤ M := le_trans (genPrimorial_two_le n) hW_le_M
  have hnext_sq : genPrimorial (n + 1) < (genPrimorial n + 1) ^ 2 :=
    coset_prefix_promotion_lt_sq_horizon.1 (genPrimeAt_le_genPrimorial_add_one n)
  have hnext_sq1 : 1 ≤ n → genPrimorial (n + 1) < genPrimorial n ^ 2 := fun hn1 =>
    have hgt2 : 2 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_ge_six_of_one_le hn1)
    coset_prefix_promotion_lt_sq_horizon.2 hgt2 (genPrimeAt_le_pred_of_gt_two hgt2)
  have hsub := Nat.sub_add_cancel (by nlinarith : 1 ≤ (M + 1) ^ 2)
  have hMH : M ≤ H := by dsimp only [H]; nlinarith
  have hH_lt : H < (M + 1) * (M + 1) := by dsimp only [H]; nlinarith
  have hnext_le_H : genPrimorial (n + 1) ≤ H :=
    Nat.le_sub_one_of_lt (lt_of_lt_of_le hnext_sq (Nat.pow_le_pow_left (Nat.succ_le_succ hW_le_M) 2))
  obtain ⟨hcomp, hown⟩ := generatedBank_square_extension_exact hM2 hbank hMH hH_lt
  refine ⟨hnext_sq, hnext_sq1, hnext_le_H, hcomp, fun x hx hnp => ?_⟩
  obtain ⟨hd_mem, hd_sq⟩ := (hown x hx).2 hnp
  obtain ⟨hd2, _, hd_dvd, _, _⟩ := minDiv_spec (le_trans hM2 (le_of_lt (Finset.mem_Ioc.mp hx).1))
  obtain ⟨Wit, hWA, hWd, hWcard, _⟩ := mkWaveShearQuotientWitness (generatedStage n).primorial
    (stage_primorial_pos n) (minDiv x) (by linarith) x
  exact ⟨hd_mem, hd_sq, Wit, hWA, hWd, hWcard, (zeroFiberHit_iff_dvd Wit).mpr (by rw [hWd, hWcard]; exact hd_dvd)⟩

/-- **[Exact mathematical identity]** Anti-1D-CRT Refutation & `#171` Wave-Shear Resolution:
    bare 1D congruence `x % W` is blind to arbitrarily large wave shifts, whereas `#010/#013` wave-shear
    distinguishes waves (`t₁ ≠ t₂ → n₁ / W ≠ n₂ / W`) and `#171` Wave-0 resolves through `(P_n#)^2 > P_{n+1}#`. -/
theorem anti_1d_crt_wave_shear_refutation (n : ℕ) :
    let W := genPrimorial n
    (∀ X₀ k : ℕ, (X₀ + k * W) % W = X₀ % W) ∧
    (∀ (t₁ t₂ r : ℕ) (hr : r < W), t₁ ≠ t₂ →
      let c₁ : GridCoord W := ⟨t₁, r, hr⟩; let c₂ : GridCoord W := ⟨t₂, r, hr⟩
      ofGridCoord c₁ % W = ofGridCoord c₂ % W ∧ ofGridCoord c₁ ≠ ofGridCoord c₂ ∧
      ofGridCoord c₁ / W ≠ ofGridCoord c₂ / W) ∧
    genPrimorial (n + 1) < (W + 1) ^ 2 ∧ (1 ≤ n → genPrimorial (n + 1) < W ^ 2) := by
  dsimp only; have hW_pos : 0 < genPrimorial n := lt_of_lt_of_le (by norm_num) (genPrimorial_two_le n)
  refine ⟨fun X₀ k => Nat.add_mul_mod_self_right X₀ k (genPrimorial n), fun t₁ t₂ r hr hne => ?_,
    (prefix_wave0_resolves_through_primorial_sq_and_promotion n).1,
    (prefix_wave0_resolves_through_primorial_sq_and_promotion n).2.1⟩
  dsimp only [ofGridCoord]
  have hm₁ : (genPrimorial n * t₁ + r) % genPrimorial n = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hm₂ : (genPrimorial n * t₂ + r) % genPrimorial n = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hd₁ : (genPrimorial n * t₁ + r) / genPrimorial n = t₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_left r t₁ hW_pos, Nat.div_eq_of_lt hr, zero_add]
  have hd₂ : (genPrimorial n * t₂ + r) / genPrimorial n = t₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_left r t₂ hW_pos, Nat.div_eq_of_lt hr, zero_add]
  exact ⟨hm₁.trans hm₂.symm, fun heq => hne (hd₁.symm.trans ((congrArg (· / genPrimorial n) heq).trans hd₂)),
    by rw [hd₁, hd₂]; exact hne⟩

/-- Compact summary bundle for Phase 2 capstone integration. -/
def Rewire4ConsumersAndPrimeGapsBundle : Prop :=
  (∀ p g t x y : ℕ, (∀ m, p < m → m < p + g → ¬ Nat.Prime m) → 0 < t → t < g →
    Nat.Prime x → Nat.Prime y → x ≤ y → x + y = 2 * (p + t) → (g + 1) / 2 ≤ (2 * (p + t)) / 2 - x) ∧
  (sTildeQ 6 = 2 ∧ sTildeQ 30 = (8 : ℚ) / 3) ∧
  (∀ n : ℕ, genPrimorial (n + 1) < (genPrimorial n + 1) ^ 2)

theorem rewire4_consumers_and_primeGaps_bundle : Rewire4ConsumersAndPrimeGapsBundle :=
  ⟨fun _ _ _ _ _ hgap ht0 htg hx hy hle hsum => (goldbach_bilateral_radius_blackout hgap ht0 htg hx hy hle hsum).2.2.2,
   sTilde_pos_ge_one_twoMul_and_dvd_mono.2.2.2,
   fun n => (prefix_wave0_resolves_through_primorial_sq_and_promotion n).1⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire4DiscreteCapstoneConsumersAndPrimeGapsBridge
