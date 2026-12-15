import PairedAreaTransport
import ExactCarryArea
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

def liftRemainders (a L d v : ℕ) := windowSum (fun x => (x/v)%d) a L

theorem quotient_window_lift {d v : ℕ} (hd : 0 < d) (hv : 0 < v) (a L : ℕ) :
    d*quotientWindow a L (d*v) + liftRemainders a L d v = quotientWindow a L v ∧
    liftRemainders a L d v ≤ (d-1)*L := by
  unfold quotientWindow liftRemainders windowSum
  constructor
  · rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    dsimp only
    rw [lifted_quotient_eq _ v d hv hd,Nat.div_add_mod]
  rw [mul_comm (d-1),show L*(d-1) = ∑ _ ∈ range L, (d-1) by simp]
  exact sum_le_sum fun _ _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)

theorem power_lift_carry {d v : ℕ} (hd : 0 < d) (hv : 0 < v) (a H L : ℕ) :
    (d:ℤ)*phaseArea a H L (d*v) - phaseArea a H L v =
      (liftRemainders a L d v:ℤ)-liftRemainders (a+H) L d v ∧
    |(d:ℤ)*phaseArea a H L (d*v) - phaseArea a H L v| ≤ (↑((d-1)*L) : ℤ) := by
  obtain ⟨h1,h2⟩ := quotient_window_lift hd hv a L
  obtain ⟨h3,h4⟩ := quotient_window_lift hd hv (a+H) L
  have hc := congrArg (fun t : ℕ => d*t) (area_by_windows (Nat.mul_pos hd hv) a L H)
  have hq := area_by_windows hv a L H
  have he : (d:ℤ)*phaseArea a H L (d*v) - phaseArea a H L v =
      (liftRemainders a L d v:ℤ)-liftRemainders (a+H) L d v := by
    linarith only [hc,hq,h1,h3]
  rw [he]
  exact ⟨rfl,abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans (Int.ofNat_le.mpr h2),
    (sub_le_self _ (by positivity)).trans (Int.ofNat_le.mpr h4)⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
