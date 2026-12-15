import SupportCombs
import CombClipPrice

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

theorem quotient_square_tail (D m : ℕ) :
    (∑ j ∈ range m, (D/(j+2))^2) + D^2/(m+1) ≤ D^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_assoc]
    apply le_trans _ ih
    apply Nat.add_le_add_left
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m+2 by positivity)
    have hh := Nat.mul_div_le D (m+2)
    have hu := Nat.mul_div_le (D^2) (m+2)
    have ht := Nat.mul_le_mul_left (m+1) hu
    have hs := Nat.pow_le_pow_left hh 2
    change (m+2)*(((D/(m+2))^2 + D^2/(m+2))*(m+1)) ≤ (m+2)*D^2
    linarith only [hs,ht,Nat.mul_le_mul_right ((D/(m+2))^2)
      (show (m+2)*(m+1) ≤ (m+2)*(m+2) from Nat.mul_le_mul_left _ (by linarith))]

theorem track_clip_price (D : ℕ) :
    (∑ i ∈ range D, D/(i+1)*combLength (i+1).primeFactors) ≤ 2*D^2 := by
  apply (sum_le_sum fun _ hi => comb_divisor_price (mem_range.mp hi)).trans
  rw [sum_comm]
  apply (sum_le_sum fun j _ => comb_price_transpose D j).trans
  apply le_trans (b:=∑ i ∈ range (D+1), (D/(i+1))^2)
  · exact sum_le_sum_of_subset (range_mono (Nat.le_succ _))
  rw [sum_range_succ',Nat.zero_add,Nat.div_one,two_mul]
  exact Nat.add_le_add_right ((Nat.le_add_right ..).trans (quotient_square_tail D D)) _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
