import Goldbach.Research.LegendreContactSweep.RectangleCarry
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import RiemannHypothesis.Research.DirectRHMabsFiberSawtooth.FlickerSawtoothCycleIdentity

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open DirectRHMabsFiberSawtooth
variable {L U P T d e R B : ℕ}

def axisCells (L U P T d e : ℕ) : ℚ :=
  ∑ p ∈ Ioc P T with d ∣ p, ∑ x ∈ Ioc L U, divPulseQ (p*e) x

def axisDC (L U P T d e : ℕ) : ℚ :=
  ∑ p ∈ Ioc P T with d ∣ p, ((U-L:ℕ):ℚ) / ((p*e:ℕ):ℚ)

theorem axis_recut (a b : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Ioc a b, f i = ∑ j ∈ range (b-a), f (a+1+j) := by
  have h : Ioc a b = Ico (a+1) (b+1) := by
    ext i
    simp only [mem_Ioc,mem_Ico,Nat.lt_succ_iff,Nat.succ_le_iff]
  rw [h,sum_Ico_eq_sum_range,Nat.add_sub_add_right]

theorem axis_rectangle (hd : 0 < d) (L U P T e : ℕ) :
    axisCells L U P T d e - axisDC L U P T d e =
      rectangleContacts L U d e (P/d+1) (T/d-P/d) -
      rectangleMean L U d e (P/d+1) (T/d-P/d) := by
  rw [axisCells,axisDC,shear_sum P T hd,shear_sum P T hd,axis_recut,axis_recut,
    rectangleContacts,rectangleMean]
  simp only [mul_right_comm d _ e]

theorem axis_uniform (hd : 0 < d) (he : 0 < e) (hB : 2 ≤ B)
    (hP : P ≤ T) (hT : T ≤ 2*P) (hl : L ≤ U) (hx : T^2 ≤ L)
    (hspace : 8*e*B^7*d^2*U ≤ P^3) :
    B * |axisCells L U P T d e - axisDC L U P T d e| ≤ (74:ℚ)*P := by
  rw [axis_rectangle hd]
  rcases (Nat.div_le_div_right (c := d) hP).eq_or_lt with h|h
  · rw [h,Nat.sub_self,rectangleContacts,rectangleMean]
    simp
  let S := P/d+1
  have hs : 0 < S := Nat.succ_pos _
  have hg : P < d*S := Nat.lt_mul_div_succ _ hd
  have hst : S ≤ T/d := h
  have hu : S ≤ 2*P := hst.trans ((Nat.div_le_self _ _).trans hT)
  have hc (s : ℕ) (hs' : s ≤ T/d) : d*s^2 ≤ L := by
    have hm : d*s ≤ T := (Nat.mul_le_mul_left _ hs').trans (Nat.mul_div_le _ _)
    refine le_trans ?_ ((Nat.pow_le_pow_left hm 2).trans hx)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) d)
  have hlen : T/d-P/d ≤ S := by
    have ha : T/d < 2*S := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith only [hg,hT])
    unfold S at *
    exact Nat.sub_le_iff_le_add.mpr (by linarith only [ha])
  have hsq : ∀ s ∈ Ico S (S+(T/d-P/d)), d*s^2 ≤ L := by
    intro s hi
    apply hc
    have h1 := (mem_Ico.mp hi).2
    unfold S at h1
    linarith only [h1,Nat.add_sub_of_le h.le]
  have ha : 8*e*B^7*U ≤ d*S^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d^2 by positivity)
    linarith only [hspace,Nat.pow_le_pow_left hg.le 3]
  refine (rectangle_uniform hd he hs hB hlen hl (hc _ hst) hsq ha).trans ?_
  change 37*(S:ℚ) ≤ _
  have hq : (S:ℚ) ≤ 2*P := by exact_mod_cast hu
  linarith only [hq]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
