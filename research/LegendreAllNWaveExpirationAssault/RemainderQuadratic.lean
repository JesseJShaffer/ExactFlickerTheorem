import ExactCarryArea
import PairedAreaTransport
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence


/-- Twice the integrated remainder, with its affine trend removed. -/
def slotCurve (d z : ℕ) : ℤ := (z%d:ℕ)*((d:ℤ) - (z%d:ℕ))

theorem slot_curve_step {d : ℕ} (hd : 0 < d) (z : ℕ) :
    slotCurve d (z+1) = slotCurve d z + (d:ℤ)-2*(z%d:ℕ)-1 := by
  have hu := Nat.mod_lt z hd
  have he : (z+1)%d = (z%d+1)%d := by rw [Nat.mod_add_mod]
  unfold slotCurve
  rw [he]
  rcases lt_or_eq_of_le (show z%d+1≤d from hu) with h|h
  · rw [Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
    ring
  rw [h,Nat.mod_self,Nat.cast_zero]
  have hc : ((z%d:ℕ):ℤ)+1=d := by exact_mod_cast h
  linarith only [congrArg (fun a : ℤ => ((z%d:ℕ):ℤ)*a) hc,hc]

theorem slot_curve_integral {d : ℕ} (hd : 0 < d) (a L : ℕ) :
    2*(d:ℤ)*quotientWindow a L d =
    ((a:ℤ)+L)^2-(a:ℤ)^2 - d*L + slotCurve d (a+L) - slotCurve d a := by
  induction L with
  | zero => simp [quotientWindow,windowSum]
  | succ L ih =>
    have hw : quotientWindow a (L+1) d = quotientWindow a L d + (a+L)/d := by
      simp [quotientWindow,windowSum,sum_range_succ]
    have he : (d:ℤ)*((a+L)/d:ℕ)+((a+L)%d:ℕ) = (a:ℤ)+L := by
      exact_mod_cast Nat.div_add_mod (a+L) d
    rw [hw,Nat.cast_add,mul_add,ih,←Nat.add_assoc,slot_curve_step hd,Nat.cast_succ]
    linarith only [he]

theorem slot_curve_area {d : ℕ} (hd : 0 < d) (a H L : ℕ) :
    2*((d:ℤ)*phaseArea a H L d - (L:ℤ)*H) =
      (slotCurve d (a+H+L)-slotCurve d (a+H))-(slotCurve d (a+L)-slotCurve d a) := by
  have hh : (phaseArea a H L d:ℤ) + quotientWindow a L d = quotientWindow (a+H) L d :=
    by exact_mod_cast area_by_windows hd a L H
  have hu := slot_curve_integral hd (a+H) L
  rw [Nat.cast_add] at hu
  linarith only [hu,slot_curve_integral hd a L,congrArg (fun t : ℤ => 2*d*t) hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
