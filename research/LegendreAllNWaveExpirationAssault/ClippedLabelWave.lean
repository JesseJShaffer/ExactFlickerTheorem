import EarlierLabelCells
import ChargedColumns
import PricedCrestTurns
import WeightedQuotientWindow
import OwnerTurnoverRead
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def bandTop (N J : ℕ) := (N*N+2*N)/(J+1)

/-- Two times the signed mark at the visited column, integrated over the actual shifts. -/
def bandSignal (N J p : ℕ) :=
  ∑ i ∈ range (N-J), (crestSign (J+1+i+1) - crestSign (J+1+i)) *
    (heldTime N p (J+i):ℤ)

theorem band_contains {N J i s p : ℕ} (hi : i ∈ range (N-J)) (hs : s ∈ range (N/3))
    (hp : p ∈ markedColumn (N*N+s) (2*N-N/3) (J+1+i)) :
    p ∈ Ioc N (bandTop N J) := by
  have hu : J+1+i ≤ N := by
    have h := mem_range.mp hi
    have hJ : J ≤ N := by
      by_contra! h'
      rw [Nat.sub_eq_zero_of_le h'.le] at h
      exact Nat.not_lt_zero _ h
    linarith [Nat.add_sub_of_le hJ]
  have hj : 0 < J+1+i := by linarith
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  have hx := (Nat.div_lt_iff_lt_mul hj).mp ha
  have hy := (Nat.le_div_iff_mul_le hj).mp hb
  refine mem_Ioc.mpr ⟨lt_of_not_ge fun h => hx.not_ge
    ((Nat.mul_le_mul h hu).trans (Nat.le_add_right ..)),?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos J)).mpr
  apply ((Nat.mul_le_mul_left p (Nat.le_add_right (J+1) i)).trans hy).trans
  linarith only [mem_range.mp hs,Nat.sub_add_cancel
    (show N/3 ≤ 2*N by linarith [Nat.div_le_self N 3])]

theorem band_transpose (f : ℕ → ℤ) (N J : ℕ) :
    paidChunk crestSign f N (J+1) (N-J) =
      ∑ p ∈ Ioc N (bandTop N J), f p * bandSignal N J p := by
  unfold paidChunk bandSignal
  simp only [mul_sum]
  rw [sum_comm (s := Ioc N _)]
  refine sum_congr rfl fun i hi => ?_
  rw [paidRim,paidArea]
  simp_rw [mul_left_comm (f _) (crestSign _ - _)]
  rw [←mul_sum]
  refine congrArg ((crestSign (J+1+i+1)-crestSign (J+1+i)) * ·) ?_
  symm
  trans ∑ p ∈ Ioc N (bandTop N J), ∑ s ∈ range (N/3),
    if p ∈ markedColumn (N*N+s) (2*N-N/3) (J+1+i) then f p else 0
  · refine sum_congr rfl fun p _ => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm,heldTime,show J+i+1=J+1+i by linarith]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [←sum_filter]
  congr 1
  ext p
  rw [mem_filter]
  exact and_iff_right_of_imp (band_contains hi hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
