import Goldbach.Research.LegendreContactSweep.QuietSlope
import Goldbach.Research.LegendreContactSweep.ResonantSpan

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {X d e s S A B k j i H K : ℕ}

theorem packed_slope_card (hd : 0 < d) (hs : 0 < S) (hB : 0 < B) (ha : 0 < A)
    (hk : k ∈ Icc 1 B) (hH : H ≤ S) (hlo : d*A*S^2 ≤ 2*X) (hscale : A*B^3 ≤ S) :
    B^2 * ((Icc 1 (k*A)).biUnion (resonantStarts X d S H B k)).card ≤ 33*S := by
  have hm := (mem_Icc.mp hk).1
  have hc := card_biUnion_le (s := Icc 1 (k*A)) (t := resonantStarts X d S H B k)
  refine (Nat.mul_le_mul_left _ (hc.trans
    (sum_le_sum fun j _ => resonant_card hd hs hB ha hm hH hlo j))).trans ?_
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,mul_add,mul_one]
  have hq : B^2*(k*A) ≤ S := le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right A (mem_Icc.mp hk).2)) (by rw [show B^2*(B*A)=A*B^3 by ring]; exact hscale)
  linarith only [hq,Nat.mul_div_le (32*S) (B^2*(k*A))]

theorem sweep_exceptions (hd : 0 < d) (hs : 0 < S) (hB : 0 < B) (ha : 0 < A)
    (hH : H ≤ S) (hlo : d*A*S^2 ≤ 2*X) (hscale : A*B^3 ≤ S) :
    B * ((Ico S (S+H)).filter fun s => ¬quietSlope X d s B A).card ≤ 33*S := by
  let T := fun k => (Icc 1 (k*A)).biUnion (resonantStarts X d S H B k)
  have ht : ((Ico S (S+H)).filter fun s => ¬quietSlope X d s B A) ⊆
      (Icc 1 B).biUnion T := by
    intro s h
    obtain ⟨hi,hq⟩ := mem_filter.mp h
    unfold quietSlope at hq
    push Not at hq
    obtain ⟨k,hk,j,hj,hg⟩ := hq
    exact mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,hg⟩⟩⟩
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [← mul_assoc,← sq]
  refine (Nat.mul_le_mul_left _ ((card_le_card ht).trans card_biUnion_le)).trans ?_
  rw [mul_sum]
  exact (sum_le_sum fun k hk => packed_slope_card hd hs hB ha hk hH hlo hscale).trans
    (by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel])

theorem sweep_scales (ha : 0 < A) (he : 0 < e) (hB : 0 < B) (h : 4*A*e*B^7 ≤ S) :
    A*B^3 ≤ S ∧ e*B^4*B ≤ S := by
  constructor
  · refine le_trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hB (by norm_num : 3 ≤ 7))) h
    exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 4)) (Nat.le_mul_of_pos_right _ he)
  · rw [mul_assoc,← pow_succ]
    exact le_trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*A))
      (Nat.pow_le_pow_right hB (by norm_num : 4+1 ≤ 7))) h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
