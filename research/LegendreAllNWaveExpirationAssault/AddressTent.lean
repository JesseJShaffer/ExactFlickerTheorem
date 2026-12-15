import FrozenTrace
import CofactorPrefix
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

/-- First backward shift that omits the address p*(i+1), with zero
when that address lies above Y. -/
def markEnd (Y p i : ℕ) := Y+1-p*(i+1)

def levelMark (i : ℕ) : ℤ :=
  if 5 ≤ i then markStep i else 0

theorem mark_inside {Y p i s : ℕ} (hp : 0 < p) :
    s < markEnd Y p i ↔ i < (Y-s)/p := by
  rw [markEnd,Nat.lt_sub_iff_add_lt,Nat.lt_iff_add_one_le (m := i),
    Nat.le_div_iff_mul_le hp]
  by_cases h : s ≤ Y
  · rw [Nat.le_sub_iff_add_le h,mul_comm (i+1)]
    exact ⟨fun hh => by linarith,fun hh => by linarith⟩
  have ha := Nat.mul_pos hp (Nat.succ_pos i)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),mul_comm (i+1)]
  exact iff_of_false (by linarith) ha.not_ge

theorem crest_profile (N Y s : ℕ) {p : ℕ} (hp : 0 < p) :
    crest30 (max 5 (min N ((Y-s)/p))) - 1 =
      ∑ i ∈ range N, (if s < markEnd Y p i then levelMark i else 0) := by
  let t := (Y-s)/p
  have h : crest30 (max 5 (min N t)) - 1 =
      crest30 (min t N) - crest30 (min (min t 5) N) := by
    rw [min_comm N t,min_right_comm]
    rcases le_total 5 (min t N) with hh|hh
    · rw [max_eq_right hh,min_eq_right hh];norm_num [crest30]
    rw [max_eq_left hh,min_eq_left hh];norm_num [crest30]
  rw [h,clipped_crest,clipped_crest,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mark_inside hp,levelMark,lt_min_iff]
  change (if i<t then _ else _) - (if i<t ∧ i<5 then _ else _) =
    if i<t then _ else _
  by_cases hi : i < 5
  · simp [hi,hi.not_ge]
  simp [hi,le_of_not_gt hi]

def shiftTent (m r : ℕ) := min r (2*m-r)

theorem shift_tent_value (m r : ℕ) :
    2*(min m r : ℕ) - (↑(min (2*m) r):ℤ) = (shiftTent m r : ℤ) := by
  unfold shiftTent
  rcases le_total r m with h|h
  · rw [min_eq_right h,min_eq_right (show r ≤ 2*m by linarith),
        min_eq_left (Nat.le_sub_of_add_le (by linarith))]
    ring
  rw [min_eq_left h,min_eq_right (Nat.sub_le_iff_le_add.mpr (by linarith))]
  rcases le_total r (2*m) with ht|ht
  · rw [min_eq_right ht,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_ofNat]
  rw [min_eq_left ht,Nat.sub_eq_zero_of_le ht]
  push_cast
  ring

theorem tent_count (m r : ℕ) :
    (∑ s ∈ range m, if s < r then (1:ℤ) else 0) = (↑(min m r):ℤ) := by
  have h : ((range m).filter (· < r)) = range (min m r) := by
    ext i
    simp [lt_min_iff]
  rw [sum_boole,h,card_range]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
