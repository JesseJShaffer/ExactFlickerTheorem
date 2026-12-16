import Goldbach.Research.LegendreFirstOwner.HarmonicJump
import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

def liveRung (M a : ℕ) := 4*M + 65536*a
def liveWeight (M a d : ℕ) : ℚ :=
  65536^2 / ((liveRung M a:ℚ) * liveRung M d)

theorem live_weight_nn (M a d : ℕ) : 0 ≤ liveWeight M a d := by
  unfold liveWeight
  positivity

theorem live_rung_pos (hm : 0<M) (a : ℕ) : (0:ℚ) < liveRung M a :=
  Nat.cast_pos.mpr (by unfold liveRung; positivity)

/-- The squared reciprocal scale has an exact linear cost for a
single strike. All rows in the same column use the same two cuts. -/
theorem live_cost_tick (hm : 0<M) (hd : d+k=a) :
    liveWeight M a d * k =
      65536*(1/(liveRung M d:ℚ)-1/(liveRung M a:ℚ)) := by
  have ha := live_rung_pos hm a
  have hp := live_rung_pos hm d
  unfold liveWeight
  field_simp
  rw [←hd,liveRung,liveRung]
  push_cast
  ring

theorem live_square_tick (hm : 0<M) (hd : d+k=a) :
    (harmonicQ (liveRung M a)-harmonicQ (liveRung M d))^2 ≤
      liveWeight M a d * k^2 := by
  have hr : liveRung M d + 65536*k = liveRung M a := by unfold liveRung; linarith
  apply (jump_square (Nat.cast_pos.mp (live_rung_pos hm d))
    ((Nat.le_add_right _ _).trans_eq hr)).trans
  have h : (liveRung M a:ℚ)-liveRung M d=65536*k := by
    rw [←hr]; push_cast; ring
  rw [h,show liveWeight M a d * (k:ℚ)^2 = k * (liveWeight M a d * k) by ring,
    live_cost_tick hm hd]
  exact le_of_eq (by ring)

theorem live_energy_tick (hm : 0<M) (hd : d+k=a) (hp : 0<p) :
    14*(harmonicQ (liveRung M a)-harmonicQ (liveRung M d)) ≤
      p*(liveWeight M a d * k^2)+49*(1/(p:ℚ)) := by
  let u := harmonicQ (liveRung M a)-harmonicQ (liveRung M d)
  have ht : 14*u ≤ p*u^2+49*(1/(p:ℚ)) := by
    field_simp
    linarith only [sq_nonneg ((p:ℚ)*u-7)]
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (live_square_tick hm hd)
    (Nat.cast_nonneg _)) le_rfl)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
