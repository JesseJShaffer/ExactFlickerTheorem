import ReciprocalTensorClip
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

variable {A B : Finset ℕ} {L U p : ℕ}

def supportSignal (A : Finset ℕ) (u : ℕ) : ℚ := ∏ p ∈ A, -(wOrthZ p u : ℚ)
def supportCost (A : Finset ℕ) : ℚ := ∏ p ∈ A, (1 + (p:ℚ))
def pairAmplitude (A B : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∈ A ∩ B then (p:ℚ)^2-2*p else -(p:ℚ)

theorem support_gram_read (A B : Finset ℕ) (u : ℕ) :
    supportSignal A u * supportSignal B u =
      pulseTensor (A ∪ B) (pairAmplitude A B) u := by
  let f := fun p => -(wOrthZ p u:ℚ)
  have hs : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have hr : (∏ p ∈ A ∩ B, f p) = ∏ p ∈ A ∪ B, if p ∈ A ∩ B then f p else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  unfold supportSignal
  rw [← prod_union_inter,hr,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  unfold f pairAmplitude
  rw [wOrthZ_eq_ite_dvd]
  by_cases h : p ∣ u <;> by_cases k : p ∈ A ∩ B <;> simp [h,k] <;> ring

theorem gram_coefficient (ha : ∀ p ∈ A, p.Prime) (hb : ∀ p ∈ B, p.Prime) :
    tensorDC (A ∪ B) (pairAmplitude A B) = if B = A then phiProd A else 0 := by
  by_cases e : B = A
  · subst B
    rw [ite_eq_left rfl,union_self]
    apply prod_congr rfl
    intro p hp
    have h := ha p hp
    rw [pairAmplitude,ite_eq_left (mem_inter.mpr ⟨hp,hp⟩),Nat.cast_sub h.one_le,Nat.cast_one]
    have h0 : 0 < p := h.pos
    field_simp
    ring
  rw [ite_eq_right e]
  have he : ¬ A ∪ B ⊆ A ∩ B := fun h => e (Subset.antisymm
    (subset_union_right.trans (h.trans inter_subset_left))
    (subset_union_left.trans (h.trans inter_subset_right)))
  obtain ⟨p,hp,he⟩ := not_subset.mp he
  have h : 0 < p := ((mem_union.mp hp).elim (ha p) (hb p)).pos
  exact prod_eq_zero hp (by rw [pairAmplitude,ite_eq_right he,neg_div,
    div_self (by positivity : (p:ℚ) ≠ 0)]; ring)

theorem support_bill_pair (ha : ∀ p ∈ A, p.Prime) (B : Finset ℕ) :
    tensorBill (A ∪ B) (pairAmplitude A B) ≤ supportCost A * supportCost B := by
  have hs : A ∩ B ⊆ A ∪ B := inter_subset_left.trans subset_union_left
  have hr : supportCost (A ∩ B) =
      ∏ p ∈ A ∪ B, if p ∈ A ∩ B then 1 + (p:ℚ) else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs];rfl
  rw [show supportCost A * supportCost B = supportCost (A ∪ B) * supportCost (A ∩ B)
      from prod_union_inter.symm,hr,supportCost,← prod_mul_distrib]
  unfold tensorBill
  gcongr with p hp
  rw [pairAmplitude]
  by_cases h : p ∈ A ∩ B
  · have h2 : (2:ℚ) ≤ p := by exact_mod_cast (ha p (mem_inter.mp h).1).two_le
    rw [ite_eq_left h,ite_eq_left h,abs_of_nonneg (by nlinarith : 0 ≤ (p:ℚ)^2-2*p)]
    nlinarith
  rw [ite_eq_right h,ite_eq_right h,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),mul_one]

theorem support_gram_cap (hl : L ≤ U) (ha : ∀ p ∈ A, p.Prime) (hb : ∀ p ∈ B, p.Prime) :
    ∑ u ∈ Ioc L U, supportSignal A u * supportSignal B u ≤
      ((U:ℚ)-L)*(if B = A then phiProd A else 0) + supportCost A * supportCost B := by
  have he := tensor_clip_bound hl (fun p hp => (mem_union.mp hp).elim (ha p) (hb p))
    (pairAmplitude A B)
  rw [gram_coefficient ha hb] at he
  simp only [support_gram_read]
  have ho := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans he)
  apply sub_le_iff_le_add'.mp
  refine ho.trans ?_
  exact support_bill_pair ha B

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
