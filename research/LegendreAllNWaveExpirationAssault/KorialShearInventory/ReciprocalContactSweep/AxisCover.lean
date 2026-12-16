import AxisScale
import AxisBound

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {W L U V A R P T g k : ℕ}

theorem axis_timestep (hP : P ≤ T) (hV : T ≤ V) (W L U : ℕ) :
    axialContacts W L U P V = axialContacts W L U P T + axialContacts W L U T V := by
  have h1 : (Ioc P V).filter (· ≤ T) = Ioc P T := by
    ext p
    rw [mem_filter,mem_Ioc,mem_Ioc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hV⟩,h.2⟩⟩
  have h2 : (Ioc P V).filter (fun p => ¬p ≤ T) = Ioc T V := by
    ext p
    rw [mem_filter,mem_Ioc,mem_Ioc,not_le]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hP.trans_lt h.1,h.2⟩,h.1⟩⟩
  unfold axialContacts
  rw [sum_filter Nat.Prime,← sum_filter_add_sum_filter_not (Ioc P V) (· ≤ T),
    h1,h2,sum_filter Nat.Prime,sum_filter Nat.Prime]

theorem axis_consecutive (ha : 3 ≤ A) (hg : 1 ≤ g) (hr : 4^g = R)
    (hf : Squarefree W) (hw0 : 0 < W) (hc : 16*W.divisors.card ≤ A^2)
    (hw : A^102*R^18 ≤ W) (ht : W ≤ W.totient*A)
    (hx : V^2 ≤ L) (hu : U ≤ (A*W)^2) (hsize : L+2*W = U)
    (hl : W ≤ P*A^3) (hk : V ≤ P*2^k) :
    axialContacts W L U P V ≤ k*(2*(W.totient:ℚ)*((16/15)/g + 3/A)) := by
  induction k generalizing P with
  | zero =>
    rw [pow_zero,mul_one] at hk
    simp [axialContacts,Ioc_eq_empty_of_le hk]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    rcases le_total V P with h|h
    · rw [axialContacts,Ioc_eq_empty_of_le h,filter_empty,sum_empty]
      positivity
    rcases le_total V (2*P) with h'|h'
    · exact (axis_band_price ha hg hr hf hw0 hc hw ht hl h h' hx hu hsize).trans
        (le_add_of_nonneg_right (by positivity))
    have he : P ≤ 2*P := by linarith
    rw [axis_timestep he h']
    rw [pow_succ',← mul_assoc,mul_comm P 2] at hk
    exact add_le_add (axis_band_price ha hg hr hf hw0 hc hw ht hl he le_rfl
      ((Nat.pow_le_pow_left h' 2).trans hx) hu hsize)
      (ih (hl.trans (Nat.mul_le_mul_right _ he)) hk)

theorem axis_start (ha : 2 ≤ A) (hw : A^2 ≤ W) :
    W ≤ W/A^2*A^3 := by
  have h : 0 < A^2 := pow_pos (by linarith) _
  have h1 := (Nat.le_div_iff_mul_le h).mpr (show 1*A^2 ≤ W by simpa using hw)
  calc
    _ ≤ A^2*(W/A^2+1) := (Nat.lt_mul_div_succ _ h).le
    _ ≤ A^2*(W/A^2*A) := Nat.mul_le_mul_left _
      ((show W/A^2+1 ≤ W/A^2*2 by linarith only [h1]).trans (Nat.mul_le_mul_left _ ha))
    _ = _ := by ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
