import MURClosure.ShortWindowCredit
import MURClosure.SquareHorizonStage
import MURClosure.IncorporatedCreditClock

/-!
# First-source credit partition and overlap-safe short-window accumulation

Each physical credit is assigned to its least source in the chosen finite
bank. This is an exact partition even when the source bank is sparse.
Lower bounds for individual credits and upper bounds for pair intersections
then produce an additive union floor with a separate truncated subtraction
in every first-source row. No positive all-target margin is asserted.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Credit addresses assigned to their first selected source, with all earlier
selected strikes removed before cardinality is taken. -/
def firstSelectedCreditRow (E L U p : ℕ) (Q : Finset ℕ) (ell : ℕ) : Finset ℕ :=
  jointProperCredit E L U p ell \
    (Q.filter (fun t => t < ell)).biUnion (jointProperCredit E L U p)

/-- Distinct selected sources own disjoint credit rows. -/
theorem firstSelectedCreditRows_disjoint (E L U p : ℕ) (Q : Finset ℕ)
    {ell t : ℕ} (hell : ell ∈ Q) (ht : t ∈ Q) (hne : ell ≠ t) :
    Disjoint (firstSelectedCreditRow E L U p Q ell)
      (firstSelectedCreditRow E L U p Q t) := by
  apply Finset.disjoint_left.mpr
  intro k hkell hkt
  obtain ⟨hkellC, hnotell⟩ := Finset.mem_sdiff.mp hkell
  obtain ⟨hktC, hnott⟩ := Finset.mem_sdiff.mp hkt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnott (Finset.mem_biUnion.mpr
      ⟨ell, Finset.mem_filter.mpr ⟨hell, hlt⟩, hkellC⟩)
  · exact hnotell (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, hgt⟩, hktC⟩)

/-- Choosing the least selected source loses no physical credit. -/
theorem jointCreditUnion_eq_firstSelectedRows (E L U p : ℕ) (Q : Finset ℕ) :
    jointCreditUnion E L U p Q = Q.biUnion (firstSelectedCreditRow E L U p Q) := by
  ext k
  constructor
  · intro hk
    obtain ⟨ell, hell, hkell⟩ := Finset.mem_biUnion.mp hk
    let H := Q.filter (fun t => k ∈ jointProperCredit E L U p t)
    have hH : H.Nonempty := ⟨ell, Finset.mem_filter.mpr ⟨hell, hkell⟩⟩
    let t := H.min' hH
    have htH : t ∈ H := Finset.min'_mem H hH
    obtain ⟨htQ, hkt⟩ := Finset.mem_filter.mp htH
    refine Finset.mem_biUnion.mpr ⟨t, htQ, Finset.mem_sdiff.mpr ⟨hkt, ?_⟩⟩
    intro hearlier
    obtain ⟨r, hr, hkr⟩ := Finset.mem_biUnion.mp hearlier
    obtain ⟨hrQ, hrt⟩ := Finset.mem_filter.mp hr
    have hrH : r ∈ H := Finset.mem_filter.mpr ⟨hrQ, hkr⟩
    have htr : t ≤ r := Finset.min'_le H r hrH
    exact hrt.not_ge htr
  · intro hk
    obtain ⟨ell, hell, hkell⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨ell, hell, (Finset.mem_sdiff.mp hkell).1⟩

/-- Exact disjoint credit conservation, valid for an arbitrary finite source bank. -/
theorem card_jointCreditUnion_eq_sum_firstSelectedRows (E L U p : ℕ) (Q : Finset ℕ) :
    (jointCreditUnion E L U p Q).card =
      ∑ ell ∈ Q, (firstSelectedCreditRow E L U p Q ell).card := by
  rw [jointCreditUnion_eq_firstSelectedRows]
  exact Finset.card_biUnion (fun ell hell t ht hne =>
    firstSelectedCreditRows_disjoint E L U p Q hell ht hne)

/-- Individual credit floors and pair-intersection ceilings bound each
first-source row. The subtraction is truncated separately for that row. -/
theorem firstSelectedCreditRow_card_ge (E L U p : ℕ) (Q : Finset ℕ)
    (ell : ℕ) (lower : ℕ) (overlap : ℕ → ℕ)
    (hlower : lower ≤ (jointProperCredit E L U p ell).card)
    (hoverlap : ∀ t ∈ Q, t < ell →
      (jointProperCredit E L U p ell ∩ jointProperCredit E L U p t).card ≤ overlap t) :
    lower - ∑ t ∈ Q.filter (fun t => t < ell), overlap t ≤
      (firstSelectedCreditRow E L U p Q ell).card := by
  have hcount :
      (jointProperCredit E L U p ell ∩
        (Q.filter (fun t => t < ell)).biUnion (jointProperCredit E L U p)).card ≤
      ∑ t ∈ Q.filter (fun t => t < ell), overlap t := by
    rw [Finset.inter_biUnion]
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨htQ, htell⟩ := Finset.mem_filter.mp ht
    exact hoverlap t htQ htell
  have hb := Finset.card_sdiff_add_card_inter (jointProperCredit E L U p ell)
    ((Q.filter (fun t => t < ell)).biUnion (jointProperCredit E L U p))
  apply Nat.sub_le_of_le_add
  change lower ≤ (jointProperCredit E L U p ell \
    (Q.filter (fun t => t < ell)).biUnion (jointProperCredit E L U p)).card + _
  linarith

/-- An overlap-safe additive union floor from the actual first-source partition. -/
theorem jointCreditUnion_card_ge_firstSourceFloor (E L U p : ℕ) (Q : Finset ℕ)
    (lower : ℕ → ℕ) (overlap : ℕ → ℕ → ℕ)
    (hlower : ∀ ell ∈ Q, lower ell ≤ (jointProperCredit E L U p ell).card)
    (hoverlap : ∀ ell ∈ Q, ∀ t ∈ Q, t < ell →
      (jointProperCredit E L U p ell ∩ jointProperCredit E L U p t).card ≤ overlap ell t) :
    (∑ ell ∈ Q, (lower ell - ∑ t ∈ Q.filter (fun t => t < ell), overlap ell t)) ≤
      (jointCreditUnion E L U p Q).card := by
  rw [card_jointCreditUnion_eq_sum_firstSelectedRows]
  apply Finset.sum_le_sum
  intro ell hell
  exact firstSelectedCreditRow_card_ge E L U p Q ell (lower ell) (overlap ell)
    (hlower ell hell) (hoverlap ell hell)

/-- Additive short-window credit after subtracting conservative raw overlaps
only from the later source's row. -/
def shortCreditFirstSourceFloor (E L U p : ℕ) (Q : Finset ℕ) : ℕ :=
  ∑ ell ∈ Q, (shortCreditLowerBound E L U p ell -
    ∑ t ∈ Q.filter (fun t => t < ell),
      (shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t).card)

/-- An incorporated prime contributes at the original joint period, with
its exact filtered-pattern coefficient and proper square clip. -/
def incorporatedWholeCreditFloor (E L U p ell : ℕ) : ℕ :=
  if p.Prime ∧ ell.Prime ∧ 5 ≤ ell ∧ ell < p ∧ ell * ell ≤ E then
    (properCreditClipLength E L U p ell / properCreditJointPeriod p) *
      (incorporatedCreditPattern E p ell).card
  else 0

/-- Preserve the prior complete-period floor and the strongest single-source
short-window floor while adding the first-source union estimate. -/
def shortCreditCombinedFloor (E L U p : ℕ) (Q : Finset ℕ) : ℕ :=
  max (max (maxProperCreditFloor E L U p Q)
      (Q.sup (incorporatedWholeCreditFloor E L U p)))
    (max (Q.sup (shortCreditLowerBound E L U p))
      (shortCreditFirstSourceFloor E L U p Q))

/-- The first-source arithmetic floor uses lower bounds for actual credits
and upper bounds for their physical pair intersections. -/
theorem shortCreditFirstSourceFloor_le_union (E L U p : ℕ) (Q : Finset ℕ)
    (hp5 : 5 ≤ p) (hQ : ∀ ell ∈ Q, 0 < ell) :
    shortCreditFirstSourceFloor E L U p Q ≤ (jointCreditUnion E L U p Q).card := by
  apply jointCreditUnion_card_ge_firstSourceFloor
  · intro ell hell
    exact shortCreditLowerBound_le_jointProperCredit E L U p ell hp5 (hQ ell hell)
  · intro ell _ t _ _
    apply Finset.card_le_card
    exact Finset.inter_subset_inter
      (jointProperCredit_subset_shortCreditRaw E L U p ell hp5)
      (jointProperCredit_subset_shortCreditRaw E L U p t hp5)

/-- The incorporated-period maximum is also a certified lower union credit. -/
theorem incorporatedWholeCreditFloor_sup_le_union (E L U p : ℕ) (Q : Finset ℕ) :
    Q.sup (incorporatedWholeCreditFloor E L U p) ≤ (jointCreditUnion E L U p Q).card := by
  apply Finset.sup_le
  intro ell hellQ
  unfold incorporatedWholeCreditFloor
  split_ifs with h
  · apply (jointProperCredit_incorporated_floor_bounds E L U
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1.trans
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨ell, hellQ, hk⟩
  · exact Nat.zero_le _

/-- Every component of the combined floor is below the same actual credit
union; taking maxima therefore preserves all of them without double credit. -/
theorem shortCreditCombinedFloor_le_union (E L U p : ℕ) (Q : Finset ℕ)
    (hp5 : 5 ≤ p) (hQ : ∀ ell ∈ Q, 0 < ell) :
    shortCreditCombinedFloor E L U p Q ≤ (jointCreditUnion E L U p Q).card := by
  apply max_le (max_le (maxProperCreditFloor_le_jointCreditUnion E L U p Q)
    (incorporatedWholeCreditFloor_sup_le_union E L U p Q))
  apply max_le
  · apply Finset.sup_le
    intro ell hell
    apply (shortCreditLowerBound_le_jointProperCredit E L U p ell hp5 (hQ ell hell)).trans
    apply Finset.card_le_card
    intro k hk
    exact Finset.mem_biUnion.mpr ⟨ell, hell, hk⟩
  · exact shortCreditFirstSourceFloor_le_union E L U p Q hp5 hQ

/-- Keep the previously certified row cap, including the exact low-source
branch, while adding overlap-safe short-window credit on high-owner rows. -/
def murUpperShortCreditRowCap (A M : ℕ) (hM : 6 ≤ M) (p : ℕ) (Q : Finset ℕ) : ℕ :=
  if p < 5 then murUpperProperCreditFloorRowCap A M hM p Q else
    min (murUpperProperCreditFloorRowCap A M hM p Q)
      ((jointOwnedCofactors (2 * M) 3 (M - 1) p).card -
        shortCreditCombinedFloor (2 * M) 3 (M - 1) p Q)

/-- Full all-rank loss cap through the original square cutoff. -/
def murUpperShortCreditCap (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
    murUpperShortCreditRowCap A M hM p Q

/-- The same row cap before the final prime source is applied. -/
def promotionEarlierShortCreditCap (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q, murUpperShortCreditRowCap A M hM p Q

/-- Every actual aligned loss is still bounded, and no prior period-floor
row cap is weakened by the new short-window estimate. -/
theorem murUpperShortCreditRowCap_bounds (A M : ℕ) (hM : 6 ≤ M) (p : ℕ)
    (hp : p.Prime) (Q : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
      3 (M - 1) p).card ≤ murUpperShortCreditRowCap A M hM p Q ∧
      murUpperShortCreditRowCap A M hM p Q ≤ murUpperProperCreditFloorRowCap A M hM p Q := by
  unfold murUpperShortCreditRowCap
  split_ifs with hsmall
  · exact ⟨murUpperAligned_card_le_properCreditFloorRowCap A M hM p hp Q, le_refl _⟩
  · have hp5 := le_of_not_gt hsmall
    have hfloor := shortCreditCombinedFloor_le_union (2 * M) 3 (M - 1) p Q hp5
      (fun ell hell => (hQ ell hell).pos)
    have hcredit := hfloor.trans (Finset.card_le_card
      (jointCreditUnion_subset_rejected (2 * M) 3 (M - 1) p Q hQ))
    have hb := murUpper_joint_row_balance A M p hM hp
    refine ⟨le_min (murUpperAligned_card_le_properCreditFloorRowCap A M hM p hp Q) ?_,
      min_le_left _ _⟩
    apply Nat.le_sub_of_add_le
    linarith

/-- Full-loss conservation and the previous cap remain intact. -/
theorem murUpperShortCreditCap_bounds (A M : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    (∑ p ∈ (fullPvenOwnerPrimes (M - 1)).filter (fun p => ¬ p ∣ 2 * M),
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ murUpperShortCreditCap A M hM Q ∧
      murUpperShortCreditCap A M hM Q ≤ murUpperProperCreditFloorCap A M hM Q := by
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    exact (murUpperShortCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q hQ).1
  · apply Finset.sum_le_sum
    intro p hp
    exact (murUpperShortCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q hQ).2

/-- The actual promotion candidate bank has a quantitative short-window floor. -/
theorem native_promotion_shortCredit_floor (s : PnPlusOneEvolutionStep)
    (A M : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime) :
    Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
      promotionEarlierShortCreditCap A M s.p_next hM Q ≤
        (nativePromotionUpperCandidates s A M hM).card := by
  have hc : (∑ p ∈ promotionEarlierOwners M s.p_next,
      (alignedOwnedPvenCofactors (2 * M) (murUpperPrimeBank A M (by linarith))
        3 (M - 1) p).card) ≤ promotionEarlierShortCreditCap A M s.p_next hM Q := by
    apply Finset.sum_le_sum
    intro p hp
    exact (murUpperShortCreditRowCap_bounds A M hM p
      (mem_fullPvenOwnerPrimes.mp (Finset.mem_filter.mp hp).1).1 Q hQ).1
  have hb := native_promotion_candidates_balance s A M hM
  apply Nat.sub_le_of_le_add
  linarith

/-- End-to-end selected-stage receiver. All local counts are supplied by the
short-window arithmetic; a strict target budget is the remaining hypothesis. -/
theorem square_horizon_shortCredit_budget_winner (A M : ℕ) (hA : 0 < A)
    (hM : 26 ≤ M) (Q : Finset ℕ) (hQ : ∀ ell ∈ Q, ell.Prime)
    (hmargin : promotionEarlierShortCreditCap A M (squareHorizonLastPrime M)
      (by linarith) Q +
      (if squareHorizonLastPrime M ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
          Nat.primeCounting (squareHorizonLastPrime M - 1)) <
        Nat.primeCounting (2 * M - 3) - Nat.primeCounting M) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  obtain ⟨s, hq, _, hq5, _, _, _, hstop⟩ := exists_square_horizon_stage M hM
  apply native_promoted_upper_winner_of_guarded_last_source_capacity s hA (by linarith) hq5 hstop
  have hf := native_promotion_shortCredit_floor s A M (by linarith) Q hQ
  rw [hq] at hf ⊢
  have hless :
      (if squareHorizonLastPrime M ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / squareHorizonLastPrime M) -
          Nat.primeCounting (squareHorizonLastPrime M - 1)) <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M -
        promotionEarlierShortCreditCap A M (squareHorizonLastPrime M) (by linarith) Q := by
    exact (Nat.lt_sub_iff_add_lt).mpr (by simpa only [add_comm] using hmargin)
  exact hless.trans_le hf

end FiveUP.MUR.ReciprocalCofactor
