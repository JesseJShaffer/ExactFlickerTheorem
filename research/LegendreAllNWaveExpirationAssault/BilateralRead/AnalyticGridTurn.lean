import GridTurnCells
import TurnCompensation
import BilateralGrid
import BilateralDigits
import AnalyticSignedHead
import AnalyticHeadGain
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

open LegendreClosure.KorialFTDMFilterBank
noncomputable section

/-- One gain on shell addresses. Two gains on product cells. -/
def gridMargin (N c t : ℕ) :=
  headGain t * (headGain (gridRoot N) * (headRows N t).card -
    headGain t * bilateralGrid N t c)

/-- Simultaneous removal uses one LPF event, even if p divides both axes.
    The last term subtracts the second copy of the expected grid loss. -/
def gridTurn (N c t : ℕ) :=
  if (t+1).Prime then
    headGain t / t * (
      headGain (gridRoot N) * compensation (fun _ => 1) (headRows N t) (t+1) -
      headGain (t+1) * compensation (gridLoad N c) (headRows N t) (t+1) -
      headGain t * bilateralGrid N t c)
  else 0

theorem grid_turn_channel (N c t : ℕ) (hp : (t+1).Prime) :
    gridTurn N c t = headGain t / t *
      (∑ x ∈ headRows N t,
        (-(wOrthZ (t+1) x : ℝ) *
          (headGain (gridRoot N) - headGain (t+1) * gridLoad N c x) -
         headGain t * gridLoad N c x)) := by
  rw [gridTurn,ite_eq_left hp,compensation_channel,compensation_channel]
  have he := congrArg (Int.cast (R:=ℝ)) (grid_load_read N c t)
  simp only [Int.cast_sum,Int.cast_natCast] at he
  rw [←he]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_neg,Int.cast_one,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  ring

theorem joint_grid_step (N c t : ℕ) :
    gridMargin N c (t+1) = gridMargin N c t + gridTurn N c t := by
  have hs := grid_load_read N c (t+1)
  by_cases hp : (t+1).Prime
  · rw [head_rows_step,ite_eq_left hp] at hs
    have ha := strike_partition (fun _ => 1) (headRows N t) (t+1)
    have hg := strike_partition (gridLoad N c) (headRows N t) (t+1)
    rw [hs,grid_load_read] at hg
    simp only [sum_const,nsmul_eq_mul,mul_one] at ha
    have har := congrArg (Int.cast (R:=ℝ)) ha
    have hgr := congrArg (Int.cast (R:=ℝ)) hg
    simp only [Int.cast_add,Int.cast_natCast] at har hgr
    have ht : 0 < (t:ℝ) := by exact_mod_cast Nat.lt_of_succ_lt_succ hp.one_lt
    rw [gridMargin,gridMargin,gridTurn,ite_eq_left hp,head_rows_step,ite_eq_left hp,
        compensation,compensation,grid_load_read]
    simp only [sum_const,nsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      Nat.cast_add,Nat.cast_one]
    rw [show ((afterStrike (headRows N t) (t+1)).card:ℝ) = _ from
          eq_sub_of_add_eq' har, show (bilateralGrid N (t+1) c:ℝ) = _ from eq_sub_of_add_eq' hgr,
        gain_tick,ite_eq_left hp,Nat.cast_add,Nat.cast_one]
    simp only [Int.cast_add, Int.cast_one, Int.cast_natCast]
    field_simp
    ring
  have he : headRows N (t+1) = headRows N t := by rw [head_rows_step,ite_eq_right hp]
  rw [he,grid_load_read] at hs
  rw [gridMargin,gridMargin,gridTurn,ite_eq_right hp,add_zero,he,
    show bilateralGrid N (t+1) c = bilateralGrid N t c by exact_mod_cast hs.symm,
    gain_tick,ite_eq_right hp,one_mul]

end

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
