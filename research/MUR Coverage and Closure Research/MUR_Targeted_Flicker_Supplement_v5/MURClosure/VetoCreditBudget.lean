import MURClosure.VetoOwnerLedger

/-!
# Grouped veto credit in the native promotion budget

The fixed source bank retains every previous credit floor. Joint treatment
of a chosen earlier-source block improves individual floors and shrinks the
pair-overlap ceilings. The resulting full owner cap still bounds actual
physical losses and feeds the existing selected-stage promotion receiver.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- First-source credit with jointly cleared veto blocks and tighter physical overlaps. -/
def blockCreditFirstSourceFloor (E L U p : ℕ) (Q B : Finset ℕ) : ℕ :=
  ∑ ell ∈ Q, (shortBlockLowerBound E L U p ell B -
    ∑ t ∈ Q.filter (fun t => t < ell),
      (shortBlockRaw E L U p ell B ∩ shortBlockRaw E L U p t B).card)

/-- Retain the prior fixed-bank estimate and both grouped estimates. -/
def blockCreditCombinedFloor (E L U p : ℕ) (Q B : Finset ℕ) : ℕ :=
  max (shortCreditCombinedFloor E L U p Q)
    (max (Q.sup (fun ell => shortBlockLowerBound E L U p ell B))
      (blockCreditFirstSourceFloor E L U p Q B))

/-- Grouped rows give valid pair ceilings on the actual owned credits. -/
theorem blockCreditFirstSourceFloor_le_union (E L U p : ℕ) (Q B : Finset ℕ)
    (hp5 : 5 ≤ p) (hQ : ∀ ell ∈ Q, 0 < ell) :
    blockCreditFirstSourceFloor E L U p Q B ≤ (jointCreditUnion E L U p Q).card := by
  apply jointCreditUnion_card_ge_firstSourceFloor
  · intro ell hell
    exact shortBlockLowerBound_le_jointProperCredit E L U p ell B hp5 (hQ ell hell)
  · intro ell hell t ht _
    apply Finset.card_le_card
    exact Finset.inter_subset_inter
      (jointProperCredit_subset_shortBlockRaw E L U p ell B hp5 (hQ ell hell))
      (jointProperCredit_subset_shortBlockRaw E L U p t B hp5 (hQ t ht))

/-- Both changes improve the preceding additive floor: larger individual
lower bounds and smaller pair ceilings, for the same physical source bank. -/
theorem shortCreditFirstSourceFloor_le_blockCreditFirstSourceFloor
    (E L U p : ℕ) (Q B : Finset ℕ) :
    shortCreditFirstSourceFloor E L U p Q ≤ blockCreditFirstSourceFloor E L U p Q B := by
  apply Finset.sum_le_sum
  intro ell _
  have hpair :
      (∑ t ∈ Q.filter (fun t => t < ell),
        (shortBlockRaw E L U p ell B ∩ shortBlockRaw E L U p t B).card) ≤
      ∑ t ∈ Q.filter (fun t => t < ell),
        (shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t).card := by
    apply Finset.sum_le_sum
    intro t _
    exact Finset.card_le_card (Finset.inter_subset_inter
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  exact (Nat.sub_le_sub_right
    (shortCreditLowerBound_le_shortBlockLowerBound E L U p ell B) _).trans
      (Nat.sub_le_sub_left hpair _)

/-- Every retained component bounds the same actual credit union. -/
theorem blockCreditCombinedFloor_le_union (E L U p : ℕ) (Q B : Finset ℕ)
    (hp5 : 5 ≤ p) (hQ : ∀ ell ∈ Q, 0 < ell) :
    blockCreditCombinedFloor E L U p Q B ≤ (jointCreditUnion E L U p Q).card := by
  apply max_le (shortCreditCombinedFloor_le_union E L U p Q hp5 hQ)
  apply max_le
  · apply Finset.sup_le
    intro ell hell
    apply (shortBlockLowerBound_le_jointProperCredit E L U p ell B hp5 (hQ ell hell)).trans
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨ell, hell, hk⟩
  · exact blockCreditFirstSourceFloor_le_union E L U p Q B hp5 hQ

/-- Keep the exact low-owner branch and every preceding fixed-bank row cap. -/
def murUpperBlockCreditRowCap (A M : ℕ) (hM : 6 ≤ M) (p : ℕ)
    (Q B : Finset ℕ) : ℕ :=
  if p < 5 then murUpperShortCreditRowCap A M hM p Q else
    min (murUpperShortCreditRowCap A M hM p Q)
      ((jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
        blockCreditCombinedFloor (2 * M) 3 (M - 1) p Q B)

/-- All-rank owner losses through the unchanged square cutoff. -/
def murUpperBlockCreditCap (A M : ℕ) (hM : 6 ≤ M) (Q B : Finset ℕ) : ℕ :=
  ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
    murUpperBlockCreditRowCap A M hM p Q B

/-- Earlier-owner part of the same physical ledger, before the final source. -/
def promotionEarlierBlockCreditCap (A M q : ℕ) (hM : 6 ≤ M)
    (Q B : Finset ℕ) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q, murUpperBlockCreditRowCap A M hM p Q B

/-- Actual aligned losses remain bounded, while no preceding short-credit
row cap is weakened. Selected credit sources must be prime. -/
theorem murUpperBlockCreditRowCap_bounds (A M : ℕ) (hM : 6 ≤ M) (p : ℕ)
    (hp : p.Prime) (Q B : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
      3 (M - 1) p).card ≤ murUpperBlockCreditRowCap A M hM p Q B ∧
      murUpperBlockCreditRowCap A M hM p Q B ≤ murUpperShortCreditRowCap A M hM p Q := by
  unfold murUpperBlockCreditRowCap
  split_ifs with hsmall
  · exact ⟨(murUpperShortCreditRowCap_bounds A M hM p hp Q hQ).1, le_refl _⟩
  · have hp5 := le_of_not_gt hsmall
    have hfloor := blockCreditCombinedFloor_le_union (2 * M) 3 (M - 1) p Q B hp5
      (fun ell hell => (hQ ell hell).pos)
    have hcredit := hfloor.trans (Finset.card_le_card
      (jointCreditUnion_subset_rejected (2 * M) 3 (M - 1) p Q hQ))
    have hb := murUpper_joint_row_balance A M p hM hp
    refine ⟨le_min (murUpperShortCreditRowCap_bounds A M hM p hp Q hQ).1 ?_,
      min_le_left _ _⟩
    apply Nat.le_sub_of_add_le
    linarith

/-- The complete physical loss sum is bounded by a nonregressing cap. -/
theorem murUpperBlockCreditCap_bounds (A M : ℕ) (hM : 6 ≤ M)
    (Q B : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ murUpperBlockCreditCap A M hM Q B ∧
      murUpperBlockCreditCap A M hM Q B ≤ murUpperShortCreditCap A M hM Q := by
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    exact (murUpperBlockCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q B hQ).1
  · apply Finset.sum_le_sum
    intro p hp
    exact (murUpperBlockCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q B hQ).2

/-- Earlier-clear candidate mass receives the improved grouped-veto floor. -/
theorem native_promotion_blockCredit_floor (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) (Q B : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      promotionEarlierBlockCreditCap A M s.p_next hM Q B ≤
        (nativePromotionUpperCandidates s A M hM).card := by
  have hc : (∑ p ∈ promotionEarlierOwners M s.p_next,
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ promotionEarlierBlockCreditCap A M s.p_next hM Q B := by
    apply Finset.sum_le_sum
    intro p hp
    exact (murUpperBlockCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q B hQ).1
  have hb := native_promotion_candidates_balance s A M hM
  apply Nat.sub_le_of_le_add
  linarith

/-- The same canonical native stage now accepts the stronger grouped budget.
Its strict prescribed-target margin is an explicit remaining obligation. -/
theorem square_horizon_blockCredit_budget_winner (A M : ℕ) (hA : 0 < A)
    (hM : 26 ≤ M) (Q B : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime)
    (hmargin : promotionEarlierBlockCreditCap A M (squareHorizonLastPrime M)
      (by linarith) Q B +
      (if squareHorizonLastPrime M ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
          Nat.primeCounting (squareHorizonLastPrime M - 1)) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_square_horizon_stage M hM
  apply native_promoted_upper_winner_of_guarded_last_source_capacity s hA (by linarith) hq5 hstop
  have hf := native_promotion_blockCredit_floor s A M (by linarith) Q B hQ
  rw [hq] at hf ⊢
  have hless :
      (if squareHorizonLastPrime M ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
          Nat.primeCounting (squareHorizonLastPrime M - 1)) <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
        promotionEarlierBlockCreditCap A M (squareHorizonLastPrime M) (by linarith) Q B := by
    exact (Nat.lt_sub_iff_add_lt).mpr (by simpa only [add_comm] using hmargin)
  exact hless.trans_le hf

end FiveUP.MUR.ReciprocalCofactor

