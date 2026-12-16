import Goldbach.Research.LegendreCubicShear.CubeTick
import Goldbach.Research.LegendreCubicShear.CubicColumnSpan
import Goldbach.Research.LegendreCubicShear.CrossingBalance
import Goldbach.Research.LegendreCubicShear.MovingDigitRead
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.NearSqrtSliceWidening
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N x t d : ℕ}

/-- Physical rows in the column at the fixed square-root screen. -/
def screenedColumn (N d : ℕ) := (headRows N N.sqrt).filter (d ∣ ·)

def crossingDebit (N t : ℕ) : ℤ :=
  (crossingRows N t 0).card - ((crossingRows N t 2).card : ℤ)

theorem digit_tick (hs : x ∈ shellSet N) (hu : t+1 ≤ N) :
    ((placedDigits N x t N).card : ℤ) = ((placedDigits N x (t+1) N).card : ℤ) +
      (if t+1 ∣ x then 1 else 0) := by
  have he : (placedDigits N x t N).erase (t+1) = placedDigits N x (t+1) N := by
    ext a
    rw [mem_erase,placed_digit_iff hs,placed_digit_iff hs]
    exact ⟨fun h => ⟨lt_of_le_of_ne h.2.1 h.1.symm,h.2.2⟩,
      fun h => ⟨h.1.ne', (Nat.lt_succ_self _).trans h.1,h.2⟩⟩
  rw [← he]
  split
  · rename_i hd
    have hh := card_erase_add_one ((placed_digit_iff hs).mpr ⟨Nat.lt_succ_self t,hu,hd⟩)
    exact_mod_cast hh.symm
  · rename_i hd
    rw [erase_eq_of_notMem (fun h => hd ((placed_digit_iff hs).mp h).2.2),add_zero]

theorem column_compensation (ht : N.sqrt ≤ t) (hu : t+1 ≤ N) :
    movingRead N (t+1) + crossingDebit N (t+1) =
      movingRead N t + crossingDebit N t + (screenedColumn N (t+1)).card := by
  have he := sum_congr (s₁ := headRows N N.sqrt) rfl
    (fun x h => digit_tick (mem_filter.mp h).1 hu)
  rw [sum_add_distrib,sum_boole] at he
  rw [joint_crossing_read (ht.trans t.le_succ),joint_crossing_read ht,he]
  unfold crossingDebit screenedColumn
  ring

theorem screened_column_bound (hn : 4 ≤ N) (hd : 0 < d) :
    (screenedColumn N d).card ≤ (oddColumn N d).card := by
  have hr {x : ℕ} (h : x ∈ screenedColumn N d) := Nat.mul_div_cancel' (mem_filter.mp h).2
  apply card_le_card_of_injOn (fun x => x / d)
  · intro x hx
    have ha := (mem_filter.mp (mem_filter.mp hx).1)
    have ho : Odd x := Nat.not_even_iff_odd.mp fun h =>
      (above_bank_iff.mp ha.2 _ Nat.prime_two (even_iff_two_dvd.mp h)).not_ge (Nat.le_sqrt.mpr hn)
    refine (column_endpoints hd).mpr ⟨by rw [hr hx]; exact ha.1,?_⟩
    exact (Nat.odd_mul.mp (show Odd (d*(x/d)) by rw [hr hx]; exact ho)).2
  · intro x hx y hy h
    exact (hr hx).symm.trans ((congrArg (d * ·) h).trans (hr hy))

/-- All transfers, including those on old owners, exactly match the lost column. -/
theorem cube_column_compensation (hp : 5 ≤ t+1) (hx : (t+1)^3 ∈ shellSet N) :
    crossingDebit N (t+1) = crossingDebit N t + (screenedColumn N (t+1)).card ∧
    (screenedColumn N (t+1)).card ≤ (t+1).sqrt+1 := by
  obtain ⟨_,hs,_,hu⟩ := cube_tick_bounds hp hx
  have h := column_compensation (Nat.le_of_lt_succ hs) hu
  rw [cube_tick_unchanged hp hx,add_assoc] at h
  exact ⟨add_left_cancel h, (screened_column_bound (by linarith) (Nat.succ_pos t)).trans
    (cube_crossing_column_cap (Nat.succ_pos _) (mem_Ioc.mp hx).1)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
