import ClippedLabelWave
import OwnerTurnoverRead
import EarlierLabelCells
import AddressTent
import CofactorPrefix
import ChargedColumns
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem band_floor_pair {N J p x : ℕ} (hp : p ∈ Ioc N (bandTop N J))
    (hj : 2*J ≤ N) (hx : N*N ≤ x) (hy : x ≤ N*N+2*N) :
    J ≤ x/p ∧ x/p ≤ N := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hp
  have h3 : 0 < p := (Nat.zero_le N).trans_lt h1
  constructor
  · rw [Nat.le_div_iff_mul_le h3]
    have ht := (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mp h2
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos J)
    calc
      J*p*(J+1) = J*(p*(J+1)) := by ring
      _ ≤ J*(N*N+2*N) := Nat.mul_le_mul_left J ht
      _ ≤ N*N*(J+1) := by linarith only [Nat.mul_le_mul_right N hj]
      _ ≤ x*(J+1) := Nat.mul_le_mul_right _ hx
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h3]
  exact lt_of_lt_of_le (by nlinarith : x < (N+1)*(N+1)) (Nat.mul_le_mul_left _ h1)

theorem band_crest_sum {N J p x H : ℕ} (hp : p ∈ Ioc N (bandTop N J))
    (hl : 5 ≤ J) (hj : 2*J ≤ N) (hx : N*N ≤ x) (hy : x+H ≤ N*N+2*N) :
    (∑ i ∈ range (N-J), if p ∈ markedColumn x H (J+i+1) then levelMark (J+i) else 0) =
      crest30 ((x+H)/p) - crest30 (x/p) := by
  have hp' := (Nat.zero_le N).trans_lt (mem_Ioc.mp hp).1
  obtain ⟨ha,hb⟩ := band_floor_pair hp hj hx ((Nat.le_add_right x H).trans hy)
  obtain ⟨hc,hd⟩ := band_floor_pair hp hj (hx.trans (Nat.le_add_right ..)) hy
  have lo := marked_cut hp' J x H
  rw [min_eq_left ha,min_eq_left hc,sub_self] at lo
  have up := marked_cut hp' N x H
  rw [min_eq_right hb,min_eq_right hd,max_eq_right (hl.trans ha),max_eq_right (hl.trans hc),
    sub_sub_sub_cancel_right] at up
  have ht := sum_range_add (fun i => if p ∈ markedColumn x H (i+1) then levelMark i else 0) J (N-J)
  rw [Nat.add_sub_of_le (by linarith : J ≤ N),←lo,zero_add] at ht
  exact ht.symm.trans up.symm

theorem band_integral {N J p : ℕ} (hp : p ∈ Ioc N (bandTop N J))
    (hl : 5 ≤ J) (hj : 2*J ≤ N) :
    bandSignal N J p = 2 * ∑ s ∈ range (N/3),
      (crest30 ((N*N+(2*N-N/3)+s)/p) - crest30 ((N*N+s)/p)) := by
  have hu := Nat.sub_add_cancel (show N/3 ≤ 2*N by linarith [Nat.div_le_self N 3])
  trans ∑ i ∈ range (N-J), ∑ s ∈ range (N/3),
    2*(if p ∈ markedColumn (N*N+s) (2*N-N/3) (J+i+1) then levelMark (J+i) else 0)
  · refine sum_congr rfl fun i _ => ?_
    rw [←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,heldTime,
      levelMark,ite_eq_left (by linarith),markStep,crestSign,crestSign,
      show J+1+i+1+29 = J+i+1+30 by ring,show J+1+i+29 = J+i+30 by ring,
      crest_period,crest_period]
    ring
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [←mul_sum,band_crest_sum hp hl hj (Nat.le_add_right ..) (by linarith [mem_range.mp hs]),
    add_right_comm (N*N) s]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
