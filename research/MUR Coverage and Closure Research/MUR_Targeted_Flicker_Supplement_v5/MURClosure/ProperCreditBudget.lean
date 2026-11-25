import MURClosure.ProperCreditClock
import MURClosure.PromotionOwnerLedger

/-!
# Whole-period proper-credit budgets on the native upper raster

Each source supplies its guarded complete-period floor. The largest such
floor is a lower bound on the physical credit union, including overlapping
source rows. Subtracting that floor from the existing joint row gives a
valid loss bound, retained together with the previous collision cap. The
full square-cutoff ledger and the earlier-owner promotion ledger use the
same row bound. Short clips may contribute zero floor credit; strict
global margins remain separate quantitative obligations.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)

/-- Only an active later prime source contributes a proved whole-period floor. -/
def properCreditFloor (E L U p r : ℕ) : ℕ :=
  if 5 ≤ p ∧ p < r ∧ r.Prime ∧ r * r ≤ E then
    (properCreditClipLength E L U p r / (properCreditJointPeriod p * r)) *
      (properCreditJointPattern E p).card
  else 0

/-- The strongest single-source floor avoids adding overlapping credit rows. -/
def maxProperCreditFloor (E L U p : ℕ) (Q : Finset ℕ) : ℕ :=
  Q.sup (properCreditFloor E L U p)

/-- Preserve the existing collision cap while subtracting certified joint credit. -/
def murUpperProperCreditFloorRowCap (A M : ℕ) (hM : 6 ≤ M) (p : ℕ)
    (Q : Finset ℕ) : ℕ :=
  min (murUpperCollisionRowCap A M hM p)
    ((jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
      maxProperCreditFloor (2 * M) 3 (M - 1) p Q)

/-- All proper nonresonant owners through the full square cutoff remain present. -/
def murUpperProperCreditFloorCap (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
    murUpperProperCreditFloorRowCap A M hM p Q

/-- The same row arithmetic on only those owners removed before promotion. -/
def promotionEarlierProperCreditFloorCap (A M q : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q,
    murUpperProperCreditFloorRowCap A M hM p Q

/-- Arbitrary source banks are allowed: unsupported source entries have zero floor. -/
theorem maxProperCreditFloor_le_jointCreditUnion (E L U p : ℕ) (Q : Finset ℕ) :
    maxProperCreditFloor E L U p Q ≤ (jointCreditUnion E L U p Q).card := by
  apply Finset.sup_le
  intro r hr
  unfold properCreditFloor
  split_ifs with h
  · have hf := (jointProperCredit_floor_bounds E L U h.1 h.2.2.1 h.2.1 h.2.2.2).1
    apply hf.trans
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨r, hr, hk⟩
  · exact Nat.zero_le _

private theorem maxProperCreditFloor_le_rejected (E L U p : ℕ) (Q : Finset ℕ) :
    maxProperCreditFloor E L U p Q ≤ (jointRejectedCofactors E L U p).card := by
  apply Finset.sup_le
  intro r _
  unfold properCreditFloor
  split_ifs with h
  · exact (jointProperCredit_floor_bounds E L U h.1 h.2.2.1 h.2.1 h.2.2.2).1.trans
      (Finset.card_le_card (jointProperCredit_subset_rejected E L U p r h.2.2.1))
  · exact Nat.zero_le _

/-- Actual prime-donor-aligned losses obey the arithmetic row cap on the same carrier. -/
theorem murUpperAligned_card_le_properCreditFloorRowCap (A M : ℕ) (hM : 6 ≤ M)
    (p : ℕ) (hp : p.Prime) (Q : Finset ℕ) :
    (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
      3 (M - 1) p).card ≤ murUpperProperCreditFloorRowCap A M hM p Q := by
  apply le_min (card_murUpperAlignedOwned_le_collisionRowCap A M hM p hp)
  have hcredit := maxProperCreditFloor_le_rejected (2 * M) 3 (M - 1) p Q
  have hbalance := murUpper_joint_row_balance A M p hM hp
  apply Nat.le_sub_of_add_le
  linarith

/-- The full arithmetic cap bounds actual losses and preserves the earlier collision bound. -/
theorem murUpperProperCreditFloorCap_bounds (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) :
    (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ murUpperProperCreditFloorCap A M hM Q ∧
      murUpperProperCreditFloorCap A M hM Q ≤ murUpperCollisionCap A M hM := by
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    exact murUpperAligned_card_le_properCreditFloorRowCap A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q
  · exact Finset.sum_le_sum fun p _ => min_le_left _ _

/-- Quantitative native off-midpoint survivors from the whole-period credit arithmetic. -/
theorem murUpperStrictWinners_ge_supply_sub_properCreditFloorCap (A M : ℕ)
    (hA : 0 < A) (hM : 6 ≤ M) (Q : Finset ℕ) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      murUpperProperCreditFloorCap A M hM Q ≤
        ((frameWinners A (2 * M)).filter (fun a => a < M)).card := by
  have hb := murUpperPrimeBank_fullPven_balance A M hA (by linarith : 3 ≤ M)
  dsimp only at hb
  have hc := (murUpperProperCreditFloorCap_bounds A M hM Q).1
  apply Nat.sub_le_of_le_add
  linarith

/-- The promotion ledger uses the same proved row bound, excluding the final source. -/
theorem native_promotion_earlier_loss_le_properCreditFloorCap
    (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) :
    (∑ p ∈ promotionEarlierOwners M q,
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ promotionEarlierProperCreditFloorCap A M q hM Q := by
  apply Finset.sum_le_sum
  intro p hp
  exact murUpperAligned_card_le_properCreditFloorRowCap A M hM p
    (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q

/-- An arithmetic lower bound on the actual native earlier-clear candidate bank. -/
theorem native_promotion_candidate_properCreditFloor (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      promotionEarlierProperCreditFloorCap A M s.p_next hM Q ≤
        (nativePromotionUpperCandidates s A M hM).card := by
  have hb := native_promotion_candidates_balance s A M hM
  have hc := native_promotion_earlier_loss_le_properCreditFloorCap A M s.p_next hM Q
  apply Nat.sub_le_of_le_add
  linarith

/-- The explicit arithmetic margin supplies a native winner after guarded final-source promotion. -/
theorem native_promotion_winner_of_properCreditFloor_and_guarded_last_capacity
    (s : PnPlusOneEvolutionStep) (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hq : 5 ≤ s.p_next) (hstop : M - 1 < s.p_after ^ 2) (Q : Finset ℕ)
    (hmargin : promotionEarlierProperCreditFloorCap A M s.p_next hM Q +
      (if s.p_next ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)) <
          Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  apply native_promoted_upper_winner_of_guarded_last_source_capacity s hA hM hq hstop
  have hb := native_promotion_candidates_balance s A M hM
  have hc := native_promotion_earlier_loss_le_properCreditFloorCap A M s.p_next hM Q
  linarith

end FiveUP.MUR.ReciprocalCofactor
