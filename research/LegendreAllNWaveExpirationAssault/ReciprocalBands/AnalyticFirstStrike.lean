import AnalyticSignedHead
import AnalyticHeadGain
import ReciprocalTensorClip
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

noncomputable section

variable {L U b p : ℕ}

def cleanClip (b L U : ℕ) : ℕ :=
  ((Ioc L U).filter (isZRough b)).card

def cutError (b L U : ℕ) (w : ℝ) : ℝ := (cleanClip b L U : ℝ) - w / headGain b

theorem prime_clear_transfer (hp : p.Prime) (h : b < p) (u : ℕ) :
    isZRough b (p*u) ↔ isZRough b u := by
  have hc : isZRough b p := above_bank_iff.mpr fun q hq hd =>
    (Nat.prime_dvd_prime_iff_eq hq hp).mp hd ▸ h
  rw [bilateral_read,and_iff_right hc]

theorem clean_column_card (hp : p.Prime) (h : b < p) (L U : ℕ) :
    ((Ioc L U).filter (fun x => p ∣ x ∧ isZRough b x)).card =
      cleanClip b (L/p) (U/p) := by
  apply Nat.cast_injective (R := ℚ)
  rw [←filter_filter,card_filter,Nat.cast_sum]
  rw [shear_sum L U hp.pos (fun x => ((if isZRough b x then 1 else 0 : ℕ):ℚ))]
  simp only [prime_clear_transfer hp h,cleanClip,card_filter,Nat.cast_sum]

theorem clean_head_tick (b L U : ℕ) :
    cleanClip (b+1) L U +
      (if (b+1).Prime then cleanClip b (L/(b+1)) (U/(b+1)) else 0) =
      cleanClip b L U := by
  by_cases hp : (b+1).Prime
  · have e1 : (Ioc L U).filter (isZRough (b+1)) =
        ((Ioc L U).filter (isZRough b)).filter (fun x => ¬(b+1) ∣ x) := by
      ext x
      simp only [mem_filter,isZRough,head_step,ite_eq_left hp,forall_mem_insert]
      tauto
    have e2 : (Ioc L U).filter (fun x => (b+1) ∣ x ∧ isZRough b x) =
        ((Ioc L U).filter (isZRough b)).filter ((b+1) ∣ ·) := by
      ext; simp only [mem_filter]; tauto
    rw [ite_eq_left hp,←clean_column_card hp (Nat.lt_succ_self b),e2]
    unfold cleanClip
    rw [e1,add_comm,card_filter_add_card_filter_not]
  rw [ite_eq_right hp,add_zero]
  exact congrArg Finset.card (filter_congr (by intro i _; simp only [isZRough,head_step,ite_eq_right hp]))

/-- A real reference width, carried unchanged except for the exact scaling by p.
    The endpoint remainder is paid only at the leaves of the recursion. -/
theorem first_strike_discrepancy (b L U : ℕ) (w : ℝ) :
    cutError b L U w + (∑ p ∈ pulseBank b,
      cutError (p-1) (L/p) (U/p) (w/p)) = (U-L:ℕ) - w := by
  induction b with
  | zero =>
    have h : pulseBank 0 = ∅ := by simp [pulseBank]
    have hc : cleanClip 0 L U = U-L := by
      rw [cleanClip,filter_true_of_mem (by intro x _; simp [isZRough,h]),Nat.card_Ioc]
    simp [h,cutError,hc,headGain]
  | succ b ih =>
    have e := congrArg (Nat.cast (R := ℝ)) (clean_head_tick b L U)
    have hw : b+1 ∉ pulseBank b := fun m =>
      (Nat.lt_succ_self b).not_ge (mem_Icc.mp (mem_filter.mp m).1).2
    rw [head_step]
    by_cases hp : (b+1).Prime
    · rw [ite_eq_left hp,sum_insert hw,Nat.add_sub_cancel]
      rw [ite_eq_left hp,Nat.cast_add] at e
      have h0 : 0 < b := Nat.lt_of_succ_lt_succ hp.one_lt
      have hs : w/headGain (b+1) + w/((b+1:ℕ):ℝ)/headGain b = w/headGain b := by
        rw [gain_tick,ite_eq_left hp]
        have hg := gain_pos b
        push_cast
        field_simp
      unfold cutError at ih ⊢
      linarith only [hs,e,ih]
    rw [ite_eq_right hp]
    rw [ite_eq_right hp,add_zero] at e
    unfold cutError at ih ⊢
    rw [gain_tick,ite_eq_right hp,one_mul,e]
    exact ih

theorem inherited_width (hp : 0 < p) {w : ℝ}
    (h : |(U:ℝ)-L-w| ≤ 1) :
    |((U/p:ℕ):ℝ) - ((L/p:ℕ):ℝ) - w/p| ≤ 1 := by
  have hi := two_end_shear_error L U hp
  have hh := (Rat.cast_le (K := ℝ)).mpr hi
  push_cast at hh
  have ha := div_le_div_of_nonneg_right h (Nat.cast_nonneg p : 0 ≤ (p:ℝ))
  rw [←abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p:ℝ)),←abs_div,
    abs_of_nonneg (Nat.cast_nonneg p : 0 ≤ (p:ℝ)),sub_div] at ha
  have ht := (abs_add_le _ _).trans (add_le_add hh ha)
  simpa only [sub_add_sub_cancel,sub_add_cancel] using ht

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
