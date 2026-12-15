import AnalyticSignedCrossingBound
import AnalyticWheelReserve
import AnalyticCrossingPotential
import AnalyticGridDescent
import AnalyticGridTurn
import AnalyticSignedHead
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
noncomputable section

variable {N t b : ℕ}

/-- Sum the column and the two signed owner counts before clipping a fall. -/
def pendingPrice (N t : ℕ) :=
  crossingMass N t + columnPotential N t - lowerHalf N t

def jointPrice (N b : ℕ) := initialFalls N b +
  ∑ t ∈ Ico b (gridRoot N), max 0 (pendingPrice N t - pendingPrice N (t+1))

theorem pending_read (ht : N.sqrt ≤ t) (hz : t ≤ gridRoot N) :
    gridMargin N N t = pendingPrice N t +
      headGain (gridRoot N) * headGain t * ((shellSet N).filter Nat.Prime).card := by
  unfold pendingPrice
  linarith only [crossing_margin ht hz]

theorem pending_final (N : ℕ) : pendingPrice N (gridRoot N) = 0 := by
  have h := pending_read (t:=gridRoot N) (outer_cut_ge N) le_rfl
  rw [grid_terminal_weight,sq] at h
  linarith

theorem joint_step (ht : N.sqrt ≤ t) (hz : t < gridRoot N) :
    max 0 (-gridTurn N N t) ≤ max 0 (pendingPrice N t - pendingPrice N (t+1)) ∧
    max 0 (pendingPrice N t - pendingPrice N (t+1)) ≤
      columnPotential N t - columnPotential N (t+1) +
        max 0 (crossingMass N t - crossingMass N (t+1)) := by
  have hm := pending_read ht hz.le
  have hn := pending_read (ht.trans t.le_succ) (Nat.succ_le_of_lt hz)
  rw [joint_grid_step] at hn
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bank_gain_order t.le_succ) (gain_pos (gridRoot N)).le)
    (Nat.cast_nonneg (((shellSet N).filter Nat.Prime).card) : (0:ℝ) ≤ _)
  refine ⟨max_le_max le_rfl (by linarith only [hm,hn,hg]), ?_⟩
  apply max_le (add_nonneg (sub_nonneg.mpr (potential_order t.le_succ hz)) (le_max_left ..))
  unfold pendingPrice
  linarith only [lower_half_order (N:=N) t.le_succ,
    le_max_right (0:ℝ) (crossingMass N t - crossingMass N (t+1))]

theorem tail_discharge (f : ℕ → ℝ) (hz : b ≤ gridRoot N) (hend : f (gridRoot N) = 0) :
    ∑ t ∈ Ico b (gridRoot N), (f t - f (t+1)) = f b := by
  have h := sum_Ico_sub f hz
  rw [sum_sub_distrib,hend] at h
  rw [sum_sub_distrib]
  linarith

theorem joint_price_sandwich (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    gridFalls N ≤ jointPrice N b ∧ jointPrice N b ≤ crossingPrice N b := by
  have h (t) (ht : t ∈ Ico b (gridRoot N)) :=
    joint_step (hb.trans (mem_Ico.mp ht).1) (mem_Ico.mp ht).2
  constructor
  · unfold gridFalls jointPrice initialFalls
    rw [← sum_range_add_sum_Ico _ hz]
    exact add_le_add le_rfl (sum_le_sum fun t ht => (h t ht).1)
  have hu := sum_le_sum (s:=Ico b (gridRoot N)) fun t ht => (h t ht).2
  rw [sum_add_distrib, tail_discharge _ hz (potential_terminal N)] at hu
  unfold jointPrice crossingPrice ownerFalls
  rw [add_assoc]
  exact add_le_add le_rfl hu

/-- Using all signs after the split allows the net bill to be negative. -/
theorem net_price_bounds (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) (hn : 30 ≤ N) :
    (N:ℝ)*(headGain (gridRoot N)+2/9) + gridRoot N ≤
      initialFalls N b + pendingPrice N b +
        headGain (gridRoot N)*headGain b*((shellSet N).filter Nat.Prime).card ∧
    initialFalls N b + pendingPrice N b ≤ jointPrice N b := by
  constructor
  · have h := sum_le_sum (s:=range b) (f:=fun t => gridMargin N N t - gridMargin N N (t+1))
      (g:=fun t => max 0 (-gridTurn N N t)) fun t _ => by
        rw [joint_grid_step,sub_add_cancel_left]
        exact le_max_right ..
    rw [sum_range_sub'] at h
    change _ ≤ initialFalls N b at h
    linarith only [wheel_opening_floor hn,pending_read hb hz,h]
  have ht := sum_le_sum (s:=Ico b (gridRoot N))
    (fun t _ => le_max_right (0:ℝ) (pendingPrice N t - pendingPrice N (t+1)))
  rw [tail_discharge _ hz (pending_final N)] at ht
  exact add_le_add le_rfl ht

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
