import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N x t a b d : ℕ}

/-- On the same physical shell both the head and the open grid threshold move. -/
def movingRead (N t : ℕ) : ℤ :=
  ∑ x ∈ headRows N t, (1 - ((placedDigits N x t N).card : ℤ))

theorem row_iff_min (hx : x ∈ shellSet N) : x ∈ headRows N t ↔ t < x.minFac := by
  have hl := (shell_bounds hx).1
  rw [headRows,mem_filter,and_iff_right hx]
  exact ⟨above_head hl, fun h => above_bank_iff.mpr fun _ hp hd =>
    h.trans_le (Nat.minFac_le_of_dvd hp.two_le hd)⟩

theorem row_subset (h : a ≤ b) : headRows N b ⊆ headRows N a := by
  intro x hx
  have hs := (mem_filter.mp hx).1
  exact (row_iff_min hs).mpr (h.trans_lt ((row_iff_min hs).mp hx))

theorem row_exit_iff :
    x ∈ headRows N a \ headRows N b ↔ x ∈ shellSet N ∧ a < x.minFac ∧ x.minFac ≤ b := by
  rw [mem_sdiff]
  constructor
  · rintro ⟨ha,hb⟩
    have h := (mem_filter.mp ha).1
    exact ⟨h,(row_iff_min h).mp ha,le_of_not_gt (mt (row_iff_min h).mpr hb)⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨(row_iff_min h).mpr ha, mt (row_iff_min h).mp hb.not_gt⟩

theorem direct_cut_on_clear (ha : 1 ≤ a) (hab : a ≤ b) (hx : x ∈ headRows N b) :
    placedDigits N x a N = placedDigits N x b N := by
  have hs := (mem_filter.mp hx).1
  ext d
  rw [placed_digit_iff hs,placed_digit_iff hs]
  exact ⟨fun h => ⟨((row_iff_min hs).mp hx).trans_le
    (Nat.minFac_le_of_dvd (ha.trans_lt h.1) h.2.2),h.2⟩,fun h => ⟨hab.trans_lt h.1,h.2⟩⟩

/-- The increase is exactly the extra placements on exiting rows, with the owner removed once. -/
theorem moving_read_gain (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    movingRead N b = movingRead N a +
      ∑ x ∈ headRows N a \ headRows N b,
        (((placedDigits N x a N).erase x.minFac).card : ℤ) := by
  have hsub := row_subset (N:=N) hab
  unfold movingRead
  rw [← sum_sdiff hsub (f:=fun x => (1 : ℤ) - (placedDigits N x a N).card)]
  rw [add_right_comm, ← sum_add_distrib]
  have hzero : ∑ x ∈ headRows N a \ headRows N b,
      ((1 : ℤ) - (placedDigits N x a N).card + ((placedDigits N x a N).erase x.minFac).card) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hs,h1,h2⟩ := row_exit_iff.mp hx
    have hm := (placed_digit_iff hs).mpr ⟨h1,h2.trans hb,Nat.minFac_dvd x⟩
    rw [card_erase_of_mem hm, Nat.cast_sub (card_pos.mpr ⟨_,hm⟩)]
    simp
  rw [hzero,zero_add]
  exact sum_congr rfl fun x hx => by rw [direct_cut_on_clear ha hab hx]

theorem moving_read_mono (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    movingRead N a ≤ movingRead N b := by
  rw [moving_read_gain ha hab hb]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Int.natCast_nonneg _)

theorem moving_grid_terminal (N : ℕ) :
    movingRead N (gridRoot N) = (((shellSet N).filter Nat.Prime).card : ℤ) := by
  rw [movingRead,sum_sub_distrib]
  change _ - (∑ x ∈ headRows N (gridRoot N), gridLoad N N x) = _
  rw [grid_load_read, sum_const,terminal_grid]
  simp

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
