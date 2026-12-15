import AnalyticBilateralStop
import AnalyticGridScale
import AnalyticGridTurn
import AnalyticSignedHead
import GridTurnCells
import BilateralDigits
import BilateralSuffix
import LagScale
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}


open FirstWave
noncomputable section
variable {k : ℕ}

def middleGridLoss (N k : ℕ) :=
  -(∑ t ∈ Ico (innerGridHead N k) (gridRoot N), gridTurn N (gridStop N k) t)

theorem telescoped_grid_cut (hb : b ≤ gridRoot N) (hz : gridRoot N ≤ c) (hc : c ≤ N) :
    gridMargin N c b + (∑ t ∈ Ico b (gridRoot N), gridTurn N c t) =
      headGain (gridRoot N)^2 * (headRows N c).card := by
  have he (t : ℕ) : gridTurn N c t = gridMargin N c (t+1) - gridMargin N c t := by
    rw [joint_grid_step,add_sub_cancel_left]
  simp only [he,sum_Ico_sub _ hb,add_sub_cancel]
  rw [gridMargin,terminal_clip hc hz,Nat.cast_add]
  ring

theorem middle_boundary_bill {Z : ℝ} (hp : 0 < Z)
    (h : 1000 * Z ≤ 983 * (lagScale N:ℝ)) (hr : k*lagScale N * x < N) :
    1000 * (k:ℝ) * Z^2 * x < 983 * N * Z := by
  have ha : (k:ℝ) * lagScale N * x < N := by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ) * Z * x),
    mul_lt_mul_of_pos_right ha hp]

/-- The first bank and the omitted upper strip are paid independently.
    Only the joint, signed interior update remains. -/
theorem middle_grid_floor (hk : 1 ≤ k) (hl : 200000*k*(4500+k) ≤ Nat.log 2 N) :
    (1367 * (k:ℝ) - 983) * N * headGain (gridRoot N) <
      1000 * k * (headGain (gridRoot N)^2 * ((shellSet N).filter Nat.Prime).card +
        middleGridLoss N k) := by
  obtain ⟨hb,hg,h0⟩ := interior_costs hk hl
  have hu : 200000*k*(128+k) ≤ Nat.log 2 N := le_trans
    (Nat.mul_le_mul_left _ (show 128+k ≤ 4500+k by linarith)) hl
  obtain ⟨hz,he⟩ := grid_suffix_small hk hu
  have ht := telescoped_grid_cut hb hz (Nat.div_le_self ..)
  have hh := middle_boundary_bill (gain_pos _) hg he
  have hs : ((headRows N (gridStop N k)).card:ℝ) ≤
      ((shellSet N).filter Nat.Prime).card + (gridRemainder N (gridStop N k):ℝ) := by
    exact_mod_cast grid_cut_bound N hz
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold middleGridLoss
  linarith only [mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ (k:ℝ) * headGain (gridRoot N)^2),
    hh,congrArg (fun u => (k:ℝ)*u) ht, mul_lt_mul_of_pos_left h0 hp]

theorem missed_middle_grid (hk : 1 ≤ k) (hl : 200000*k*(4500+k) ≤ Nat.log 2 N)
    (hm : ¬ ShellPrime N) :
    (1367 * (k:ℝ) - 983) * N * headGain (gridRoot N) <
      1000 * k * middleGridLoss N k := by
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨p,hp,hl,by nlinarith⟩
  simpa only [he,card_empty,Nat.cast_zero,mul_zero,zero_add] using middle_grid_floor hk hl

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
