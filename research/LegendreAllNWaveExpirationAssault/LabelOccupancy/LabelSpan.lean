import LabelTicks
import EvenLabelEnergy
import ComplementMatching
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {N b H t : ℕ} {i j : Contact}

/-- Compare endpoints in physical coordinates before rounding to half labels. -/
theorem label_span_product (h2 : 2 ≤ b)
    (hi : i ∈ labelSlice N b t) (hj : j ∈ labelSlice N b t) :
    (t+1)*halfLabel i < (t+1)*halfLabel j + N := by
  obtain ⟨hi,hti⟩ := mem_filter.mp hi
  obtain ⟨hj,htj⟩ := mem_filter.mp hj
  have hr := (mem_Ioc.mp (contact_coordinates h2 hi).2.2.2.2.2).2
  have hl := (mem_Ioc.mp (contact_coordinates h2 hj).2.2.2.2.2).1
  have he := congrArg (fun k => (t+1)*k) (double_label h2 hi)
  have hf := congrArg (fun k => (t+1)*k) (double_label h2 hj)
  simp only [evenLabel,hti,htj] at hr hl he hf
  nlinarith only [hr,hl,he,hf]

theorem tick_span_bound (h2 : 2 ≤ b) :
    t * (occupiedTicks H (labelSlice N b t)).card ≤ N + H*gridRoot N := by
  let S := occupiedTicks H (labelSlice N b t)
  rcases S.eq_empty_or_nonempty with h|h
  · change t*S.card ≤ _
    rw [h,card_empty,mul_zero]
    exact Nat.zero_le _
  let a := S.min' h
  let c := S.max' h
  have ha : a ∈ S := S.min'_mem h
  have hc : c ∈ S := S.max'_mem h
  have he : S ⊆ Ico a (c+1) := fun k hk => mem_Ico.mpr
    ⟨S.min'_le k hk,Nat.lt_succ_of_le (S.le_max' k hk)⟩
  have hcard := card_le_card he
  rw [Nat.card_Ico] at hcard
  have hcount : S.card + a ≤ c+1 := by
    have hh := Nat.sub_add_cancel (show a ≤ c+1 from (mem_Ico.mp (he hc)).1.trans c.le_succ)
    linarith
  obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hc
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp ha
  have hu := label_span_product h2 hi hj
  have ht := (contact_coordinates h2 (mem_filter.mp hi).1).2.1
  rw [(mem_filter.mp hi).2] at ht
  have hsum : S.card + halfLabel j ≤ halfLabel i + H := by
    have h1 : c < halfLabel i + H := (mem_Ico.mp hi').2
    have h2' : halfLabel j ≤ a := (mem_Ico.mp hj').1
    linarith
  change t*S.card ≤ _
  nlinarith only [Nat.mul_le_mul_left (t+1) hsum,hu,Nat.mul_le_mul_left H ht,Nat.zero_le S.card]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
