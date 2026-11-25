import MURClosure.PromotionOwnerLedger

/-!
# Exact credit admission and usable capacity gain

New credit is the physical proper-strike row after removing all credit
already present.  Insertion has an exact cardinal balance.  The inherited
row cap is retained, so only novelty exceeding its existing headroom lowers
that cap.  The earlier-owner sum inherits an exact additive recurrence.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep)
open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)

/-- Admit only proper credits that the preceding source bank has not already supplied. -/
def jointNovelCredit (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) : Finset ℕ :=
  jointProperCredit E L U p r \ jointCreditUnion E L U p Q

/-- The physical owner row left after the current source bank has been credited. -/
def jointUncreditedCofactors (E L U p : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  jointOwnedCofactors E L U p \ jointCreditUnion E L U p Q

/-- Existing collision caps create headroom that must be exhausted before a
new physical credit lowers the retained minimum cap. -/
def jointCreditAdmissionGain (E L U p b : ℕ) (Q : Finset ℕ) (r : ℕ) : ℕ :=
  (jointNovelCredit E L U p Q r).card -
    ((jointUncreditedCofactors E L U p Q).card - b)

theorem jointCreditUnion_subset_joint (E L U p : ℕ) (Q : Finset ℕ) :
    jointCreditUnion E L U p Q ⊆ jointOwnedCofactors E L U p := by
  intro k hk
  obtain ⟨r, _, hkr⟩ := Finset.mem_biUnion.mp hk
  exact (Finset.mem_filter.mp hkr).1

theorem jointNovelCredit_disjoint_old (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) :
    Disjoint (jointNovelCredit E L U p Q r) (jointCreditUnion E L U p Q) := by
  exact Finset.disjoint_left.mpr fun _ hk ho => (Finset.mem_sdiff.mp hk).2 ho

/-- Source insertion preserves the old union and adds just its disjoint novelty. -/
theorem jointCreditUnion_insert_eq (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) :
    jointCreditUnion E L U p (insert r Q) =
      jointNovelCredit E L U p Q r ∪ jointCreditUnion E L U p Q := by
  classical
  rw [jointCreditUnion, Finset.biUnion_insert]
  ext k
  simp only [jointNovelCredit, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem jointCreditUnion_insert_card (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) :
    (jointCreditUnion E L U p (insert r Q)).card =
      (jointNovelCredit E L U p Q r).card + (jointCreditUnion E L U p Q).card := by
  rw [jointCreditUnion_insert_eq, Finset.card_union_of_disjoint
    (jointNovelCredit_disjoint_old E L U p Q r)]

theorem jointNovelCredit_subset_uncredited (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) :
    jointNovelCredit E L U p Q r ⊆ jointUncreditedCofactors E L U p Q := by
  intro k hk
  obtain ⟨hkr, hnot⟩ := Finset.mem_sdiff.mp hk
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hkr).1, hnot⟩

theorem jointNovelCredit_eq_empty_of_mem (E L U p : ℕ) (Q : Finset ℕ) {r : ℕ}
    (hr : r ∈ Q) : jointNovelCredit E L U p Q r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkr, hnot⟩ := Finset.mem_sdiff.mp hk
  exact hnot (Finset.mem_biUnion.mpr ⟨r, hr, hkr⟩)

theorem jointUncreditedCofactors_card (E L U p : ℕ) (Q : Finset ℕ) :
    (jointUncreditedCofactors E L U p Q).card =
      (jointOwnedCofactors E L U p).card - (jointCreditUnion E L U p Q).card := by
  exact Finset.card_sdiff_of_subset (jointCreditUnion_subset_joint E L U p Q)

/-- Every newly admitted credit is removed from the old residual carrier exactly once. -/
theorem jointUncreditedCofactors_insert_eq (E L U p : ℕ) (Q : Finset ℕ) (r : ℕ) :
    jointUncreditedCofactors E L U p (insert r Q) =
      jointUncreditedCofactors E L U p Q \ jointNovelCredit E L U p Q r := by
  rw [jointUncreditedCofactors, jointCreditUnion_insert_eq]
  ext k
  simp only [jointUncreditedCofactors, jointNovelCredit, Finset.mem_sdiff,
    Finset.mem_union]
  tauto

theorem jointUncreditedCofactors_admission_balance (E L U p : ℕ)
    (Q : Finset ℕ) (r : ℕ) :
    (jointUncreditedCofactors E L U p (insert r Q)).card +
      (jointNovelCredit E L U p Q r).card =
        (jointUncreditedCofactors E L U p Q).card := by
  rw [jointUncreditedCofactors_insert_eq]
  exact Finset.card_sdiff_add_card_eq_card
    (jointNovelCredit_subset_uncredited E L U p Q r)

private theorem min_sub_admission_balance (b n d : ℕ) (hd : d ≤ n) :
    min b (n - d) + (d - (n - b)) = min b n := by
  by_cases hnb : n ≤ b
  · have hnew : n - d ≤ b := (Nat.sub_le n d).trans hnb
    rw [min_eq_right hnew, min_eq_right hnb, Nat.sub_eq_zero_of_le hnb,
      Nat.sub_zero, Nat.sub_add_cancel hd]
  · have hbn : b ≤ n := le_of_lt (lt_of_not_ge hnb)
    have hnbal := Nat.sub_add_cancel hbn
    have hdbal := Nat.sub_add_cancel hd
    by_cases hhead : d ≤ n - b
    · have hnew : b ≤ n - d := by linarith
      rw [min_eq_left hnew, min_eq_left hbn, Nat.sub_eq_zero_of_le hhead,
        Nat.add_zero]
    · have hheadle : n - b ≤ d := le_of_lt (lt_of_not_ge hhead)
      have hgain := Nat.sub_add_cancel hheadle
      have hnew : n - d ≤ b := by linarith
      rw [min_eq_right hnew, min_eq_left hbn]
      linarith

/-- The exact retained-cap recurrence, including existing headroom. -/
theorem jointCreditAdmissionGain_row_balance (E L U p b : ℕ)
    (Q : Finset ℕ) (r : ℕ) :
    min b ((jointOwnedCofactors E L U p).card -
        (jointCreditUnion E L U p (insert r Q)).card) +
      jointCreditAdmissionGain E L U p b Q r =
    min b ((jointOwnedCofactors E L U p).card -
        (jointCreditUnion E L U p Q).card) := by
  rw [← jointUncreditedCofactors_card, ← jointUncreditedCofactors_card]
  have hbalance := jointUncreditedCofactors_admission_balance E L U p Q r
  have hle := Finset.card_le_card (jointNovelCredit_subset_uncredited E L U p Q r)
  have hnew : (jointUncreditedCofactors E L U p (insert r Q)).card =
      (jointUncreditedCofactors E L U p Q).card -
        (jointNovelCredit E L U p Q r).card := by
    rw [← hbalance, Nat.add_sub_cancel]
  rw [hnew]
  exact min_sub_admission_balance b _ _ hle

theorem jointCreditAdmissionGain_le_novel (E L U p b : ℕ)
    (Q : Finset ℕ) (r : ℕ) :
    jointCreditAdmissionGain E L U p b Q r ≤ (jointNovelCredit E L U p Q r).card := by
  exact Nat.sub_le _ _

/-- A new source lowers the retained cap exactly when its novelty exceeds
the old cap's headroom. -/
theorem jointCreditAdmissionGain_pos_iff (E L U p b : ℕ)
    (Q : Finset ℕ) (r : ℕ) :
    0 < jointCreditAdmissionGain E L U p b Q r ↔
      (jointUncreditedCofactors E L U p Q).card - b <
        (jointNovelCredit E L U p Q r).card := by
  exact Nat.sub_pos_iff_lt

/-- Usable gain is summed on precisely the earlier owners in the native receiver. -/
def promotionCreditAdmissionGain (A M q : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (r : ℕ) : ℕ :=
  ∑ p ∈ promotionEarlierOwners M q,
    jointCreditAdmissionGain (2 * M) 3 (M - 1) p
      (murUpperCollisionRowCap A M hM p) Q r

theorem promotionEarlierCreditCap_admission_balance (A M q : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (r : ℕ) :
    promotionEarlierCreditCap A M q hM (insert r Q) +
      promotionCreditAdmissionGain A M q hM Q r =
        promotionEarlierCreditCap A M q hM Q := by
  unfold promotionEarlierCreditCap promotionCreditAdmissionGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  exact jointCreditAdmissionGain_row_balance (2 * M) 3 (M - 1) p _ Q r

/-- Exact subtraction form of native earlier-cap source admission. -/
theorem promotionEarlierCreditCap_insert_eq_sub_gain (A M q : ℕ) (hM : 6 ≤ M)
    (Q : Finset ℕ) (r : ℕ) :
    promotionEarlierCreditCap A M q hM (insert r Q) =
      promotionEarlierCreditCap A M q hM Q -
        promotionCreditAdmissionGain A M q hM Q r := by
  rw [← promotionEarlierCreditCap_admission_balance A M q hM Q r,
    Nat.add_sub_cancel]

/-- Successive admissions accumulate their usable gain against the bank
that exists at that step. Repeated sources automatically add zero. -/
def promotionCreditAdmissionTotal (A M q : ℕ) (hM : 6 ≤ M) :
    Finset ℕ → List ℕ → ℕ
  | _, [] => 0
  | Q, r :: rs => promotionCreditAdmissionGain A M q hM Q r +
      promotionCreditAdmissionTotal A M q hM (insert r Q) rs

/-- Exact telescoping for any finite admission path, with all inherited
row-cap headroom accounted for at its own stage. -/
theorem promotionEarlierCreditCap_admission_path_balance
    (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) (rs : List ℕ) :
    promotionEarlierCreditCap A M q hM (Q ∪ rs.toFinset) +
      promotionCreditAdmissionTotal A M q hM Q rs =
        promotionEarlierCreditCap A M q hM Q := by
  induction rs generalizing Q with
  | nil => simp [promotionCreditAdmissionTotal]
  | cons r rs ih =>
      have hbank : Q ∪ (r :: rs).toFinset = insert r Q ∪ rs.toFinset := by
        ext t
        simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons,
          Finset.mem_insert]
        tauto
      rw [hbank]
      dsimp only [promotionCreditAdmissionTotal]
      have htail := ih (insert r Q)
      have hstep := promotionEarlierCreditCap_admission_balance A M q hM Q r
      linarith

/-- Telescoping cannot spend more capacity than was present at the start. -/
theorem promotionCreditAdmissionTotal_le_initial_cap
    (A M q : ℕ) (hM : 6 ≤ M) (Q : Finset ℕ) (rs : List ℕ) :
    promotionCreditAdmissionTotal A M q hM Q rs ≤
      promotionEarlierCreditCap A M q hM Q := by
  have h := promotionEarlierCreditCap_admission_path_balance A M q hM Q rs
  linarith

/-- A measured admission gain can discharge the existing capacity receiver.
Its quantitative premise remains explicit and is not inferred from bank growth. -/
theorem native_promotion_winner_of_admission_gain
    (s : PnPlusOneEvolutionStep) (A M : ℕ) (hA : 0 < A) (hM : 6 ≤ M)
    (hq : 5 ≤ s.p_next) (hstop : M - 1 < s.p_after ^ 2)
    (Q : Finset ℕ) (hQ : ∀ r ∈ Q, r.Prime) (r : ℕ) (hr : r.Prime)
    (hgain : promotionEarlierCreditCap A M s.p_next hM Q +
      (if s.p_next ∣ 2 * M then 0 else
        Nat.primeCounting ((M - 1) / s.p_next) - Nat.primeCounting (s.p_next - 1)) <
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting M +
        promotionCreditAdmissionGain A M s.p_next hM Q r) :
    ∃ a, a ∈ frameWinners A (2 * M) ∧ a < M := by
  apply native_promotion_winner_of_guarded_credit_capacity s A M hA hM hq hstop
    (insert r Q) (by
      intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · exact h ▸ hr
      · exact hQ t h)
  have hbalance := promotionEarlierCreditCap_admission_balance A M s.p_next hM Q r
  linarith

end FiveUP.MUR.ReciprocalCofactor
