import Goldbach.Research.PairedContinuation.FirstIncidence
import Goldbach.Research.ForwardBitmapStepping

/-! Use pairs on the smaller even E/q to certify same-row overlaps in the
two-sided MUR count on a specified finite set of physical FTDM rows. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open Goldbach.Research.FlickerFTDMTransmission (frameWinners frameWinners_nonempty_iff_goldbach)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open LimitsAndBounds.GPFownershipRules (minFac_and_gpfOf_semiprime)
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- Scale actual smaller-frame pairs by q, keeping the lower square onset and
the requested physical rows C. Both coordinates can coincide at the midpoint. -/
def liftedRows (A E q : ℕ) (C : Finset ℕ) : Finset ℕ :=
  ((frameWinners A (E / q)).filter (fun k => q ≤ k ∧ q * k ∈ C)).image (q * ·)

/-- Every lifted address on a divisor of E supplies two proper owners.
This direction works at every height. -/
theorem liftedRow_owners {A E q a : ℕ} {C : Finset ℕ} (hA : 0 < A)
    (hq : q.Prime) (hd : q ∣ E) (h : a ∈ liftedRows A E q C) :
    a ∈ C ∧ ProperOwner q a ∧ ProperOwner q (E - a) := by
  obtain ⟨k, hh, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hw, hqk, hC⟩ := Finset.mem_filter.mp hh
  obtain ⟨⟨_, hm⟩, hk, hl⟩ := (mem_frameWinners hA).mp hw
  have hkl : k ≤ E / q - k := by lia
  have hg : E - q * k = q * (E / q - k) := by rw [Nat.mul_sub, Nat.mul_div_cancel' hd]
  rw [hg]
  exact ⟨hC, ⟨(minFac_and_gpfOf_semiprime hq hk hqk).1, Nat.not_prime_mul hq.ne_one hk.ne_one⟩,
    (minFac_and_gpfOf_semiprime hq hl (hqk.trans hkl)).1, Nat.not_prime_mul hq.ne_one hl.ne_one⟩

/-- With the cube head passed, the smaller-frame list exhausts every
same-source double charge, including the diagonal. -/
theorem liftedRows_eq_same_owner {A E q z : ℕ} (C : Finset ℕ) (hA : 0 < A)
    (hq : q.Prime) (hd : q ∣ E) (hz : z < q) (hwin : C ⊆ Finset.Icc 2 (E / 2))
    (hc : ∀ a ∈ C, E - a < (z + 1) ^ 3) :
    liftedRows A E q C = C.filter (fun a => ProperOwner q a ∧ ProperOwner q (E - a)) := by
  ext a
  constructor
  · exact fun ha => Finset.mem_filter.mpr (liftedRow_owners hA hq hd ha)
  · intro ha
    obtain ⟨hC, hown⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp (hwin hC)
    obtain ⟨_, k, l, hk, hl, hqk, hkl, hx, hs⟩ :=
      (same_row_iff hq hz (by lia : a ≤ E) h₂ (by lia) (hc a hC)).mp hown
    have hcom : E / q - k = l := by rw [← hs, Nat.add_sub_cancel_left]
    have hw := (mem_frameWinners (a := k) (E := E / q) hA).mpr
      ⟨⟨hk.two_le, by lia⟩, hk, hcom ▸ hl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hw, hqk, hx ▸ hC⟩, hx.symm⟩

def lowerCharges (C : Finset ℕ) : Finset ℕ := C.filter fun a => ¬ a.Prime

def upperCharges (E : ℕ) (C : Finset ℕ) : Finset ℕ := C.filter fun a => ¬ (E - a).Prime

/-- The exact two-sided count on C, in subtraction-free natural arithmetic. -/
theorem tile_balance {A E : ℕ} (hA : 0 < A) (C : Finset ℕ)
    (hwin : C ⊆ Finset.Icc 2 (E / 2)) :
    (C ∩ frameWinners A E).card + (lowerCharges C).card + (upperCharges E C).card =
      C.card + (lowerCharges C ∩ upperCharges E C).card := by
  have sub : lowerCharges C ∪ upperCharges E C ⊆ C :=
    Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have heq : C ∩ frameWinners A E = C \ (lowerCharges C ∪ upperCharges E C) := by
    ext a
    simp only [lowerCharges, upperCharges, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
      Finset.mem_filter, mem_frameWinners hA]
    by_cases ha : a ∈ C
    · have hbound := Finset.mem_Icc.mp (hwin ha)
      simp [ha, hbound]
    · simp [ha]
  rw [heq]
  have hdiff := Finset.card_sdiff_add_card_eq_card sub
  have hunion := Finset.card_union_add_card_inter (lowerCharges C) (upperCharges E C)
  lia

/-- Lower/upper overlap credits from distinct LPFs are disjoint, so their
sum can be added to the actual physical supply before comparing charges. -/
theorem lifted_credit_bound {A E : ℕ} (hA : 0 < A) (C Q : Finset ℕ)
    (hdiv : ∀ q ∈ Q, q.Prime ∧ q ∣ E) :
    ∑ q ∈ Q, (liftedRows A E q C).card ≤ (lowerCharges C ∩ upperCharges E C).card := by
  have hdis : (↑Q : Set ℕ).PairwiseDisjoint (fun q => liftedRows A E q C) := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro a haQ haR
    obtain ⟨pq, dq⟩ := hdiv q hq
    obtain ⟨pr, dr⟩ := hdiv r hr
    exact hne ((liftedRow_owners hA pq dq haQ).2.1.1.symm.trans
      (liftedRow_owners hA pr dr haR).2.1.1)
  rw [← Finset.card_biUnion hdis]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨q, hq, hrow⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨pq, dq⟩ := hdiv q hq
  obtain ⟨hC, hl, hu⟩ := liftedRow_owners hA pq dq hrow
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hC, hl.2⟩, Finset.mem_filter.mpr ⟨hC, hu.2⟩⟩

/-- A strict comparison gives a received Goldbach pair on this target. -/
theorem goldbach_of_lifted_credit {A E : ℕ} (hA : 0 < A) (C Q : Finset ℕ)
    (hwin : C ⊆ Finset.Icc 2 (E / 2)) (hdiv : ∀ q ∈ Q, q.Prime ∧ q ∣ E)
    (hbudget : (lowerCharges C).card + (upperCharges E C).card <
      C.card + ∑ q ∈ Q, (liftedRows A E q C).card) :
    (C ∩ frameWinners A E).Nonempty ∧ Nonempty (GoldbachPrimePair E) := by
  have hbalance := tile_balance hA C hwin
  have hcredit := lifted_credit_bound hA C Q hdiv
  have hn : (C ∩ frameWinners A E).Nonempty := Finset.card_pos.mp (by lia)
  exact ⟨hn, (frameWinners_nonempty_iff_goldbach hA E).mp (hn.mono Finset.inter_subset_right)⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
