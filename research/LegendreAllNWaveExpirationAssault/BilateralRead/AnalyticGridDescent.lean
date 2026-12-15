import GridTurnCells
import BilateralDigits
import AnalyticGridTurn
import AnalyticGridReserve
import AnalyticSignedHead
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open FirstWave
noncomputable section

/-- Every step is priced only after both signed channels have been added. -/
def gridFalls (N : ℕ) := ∑ t ∈ range (gridRoot N), max 0 (-gridTurn N N t)

theorem grid_terminal_weight (N : ℕ) :
    gridMargin N N (gridRoot N) =
      headGain (gridRoot N)^2 * ((shellSet N).filter Nat.Prime).card := by
  rw [gridMargin, terminal_grid,Nat.cast_add]
  ring

theorem signed_grid_account (N : ℕ) :
    gridMargin N N 0 + (∑ t ∈ range (gridRoot N), gridTurn N N t) =
      headGain (gridRoot N)^2 * ((shellSet N).filter Nat.Prime).card := by
  rw [←grid_terminal_weight]
  have he (t : ℕ) : gridTurn N N t = gridMargin N N (t+1) - gridMargin N N t := by
    rw [joint_grid_step,add_sub_cancel_left]
  simp only [he,sum_range_sub]
  ring

theorem turn_variation_floor (hn : 30 ≤ N) :
    7 * (N:ℝ) * headGain (gridRoot N) <
      10 * (headGain (gridRoot N)^2 * ((shellSet N).filter Nat.Prime).card + gridFalls N) := by
  have h : 0 ≤ (∑ t ∈ range (gridRoot N), gridTurn N N t) + gridFalls N := by
    rw [gridFalls,←sum_add_distrib]
    apply sum_nonneg
    intro t _
    linarith [le_max_right (0:ℝ) (-gridTurn N N t)]
  rw [←signed_grid_account]
  linarith only [h, grid_opening_reserve hn]

theorem missed_grid_turns (hn : 1 ≤ N) (hm : ¬ShellPrime N) :
    7 * (N:ℝ) * headGain (gridRoot N) < 10 * gridFalls N := by
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨p,hp,hl,by nlinarith⟩
  have hu := turn_variation_floor (le_of_not_gt fun h => hm (first_thirty_shells hn h))
  simpa only [he,card_empty,Nat.cast_zero,mul_zero,zero_add] using hu

end

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
