import AnalyticCrossingPotential
import AnalyticWheelReserve
import AnalyticGridDescent
import AnalyticGridTurn
import AnalyticSignedHead
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.JhObstruction.JhRelayAnchors

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar FirstWave
noncomputable section

variable {N t b : ℕ}

def initialFalls (N b : ℕ) := ∑ t ∈ range b, max 0 (-gridTurn N N t)

def ownerFalls (N b : ℕ) :=
  ∑ t ∈ Ico b (gridRoot N), max 0 (crossingMass N t - crossingMass N (t+1))

def crossingPrice (N b : ℕ) := initialFalls N b + columnPotential N b + ownerFalls N b

theorem single_signed_bound (ht : N.sqrt ≤ t) (hz : t < gridRoot N) :
    max 0 (-gridTurn N N t) ≤ columnPotential N t - columnPotential N (t+1) +
      max 0 (crossingMass N t - crossingMass N (t+1)) := by
  have hm := crossing_margin ht hz.le
  have hm' := crossing_margin (ht.trans t.le_succ) (Nat.succ_le_of_lt hz)
  rw [joint_grid_step] at hm'
  have hL := gain_pos (gridRoot N)
  have hg := mul_nonneg (mul_nonneg hL.le
    (sub_nonneg.mpr (bank_gain_order t.le_succ)))
    (Nat.cast_nonneg (((shellSet N).filter Nat.Prime).card) : (0:ℝ) ≤ _)
  refine max_le (add_nonneg (sub_nonneg.mpr (potential_order t.le_succ hz)) (le_max_left ..)) ?_
  linarith only [hm,hm',hg,lower_half_order (N:=N) t.le_succ,
    le_max_right (0:ℝ) (crossingMass N t - crossingMass N (t+1))]

/-- For every split from the short square screen through the shell cube root,
    charge the common grid once and take the adverse part only after signing the owner columns. -/
theorem signed_crossing_cap (hb : N.sqrt ≤ b) (hz : b ≤ gridRoot N) :
    gridFalls N ≤ crossingPrice N b := by
  have hh := sum_le_sum (s:=Ico b (gridRoot N)) (fun t ht =>
    single_signed_bound (hb.trans (mem_Ico.mp ht).1) (mem_Ico.mp ht).2)
  have hdiff : ∑ t ∈ Ico b (gridRoot N), (columnPotential N t - columnPotential N (t+1)) =
      columnPotential N b := by
    have h := sum_Ico_sub (columnPotential N) hz
    rw [potential_terminal, sum_sub_distrib] at h
    rw [sum_sub_distrib]
    linarith
  rw [sum_add_distrib,hdiff] at hh
  unfold gridFalls crossingPrice initialFalls ownerFalls
  rw [←sum_range_add_sum_Ico _ hz,add_assoc]
  exact add_le_add le_rfl hh

theorem short_screen_cap (N : ℕ) : gridFalls N ≤ crossingPrice N N.sqrt :=
  signed_crossing_cap le_rfl (outer_cut_ge N)

theorem wheel_falls_floor (hn : 30 ≤ N) :
    (N:ℝ)*(headGain (gridRoot N)+2/9) + gridRoot N ≤
      headGain (gridRoot N)^2 * ((shellSet N).filter Nat.Prime).card + gridFalls N := by
  have h : 0 ≤ (∑ t ∈ range (gridRoot N), gridTurn N N t) + gridFalls N := by
    rw [gridFalls,←sum_add_distrib]
    exact sum_nonneg fun t _ => by linarith only [le_max_right (0:ℝ) (-gridTurn N N t)]
  rw [←signed_grid_account]
  linarith only [h,wheel_opening_floor hn]

/-- Empty shells would have to spend the full new allowance, at every split. -/
theorem missed_wheel_price (hn : 1 ≤ N) (hm : ¬ShellPrime N) (hb : N.sqrt ≤ b)
    (hz : b ≤ gridRoot N) :
    (N:ℝ)*(headGain (gridRoot N)+2/9) + gridRoot N ≤ gridFalls N ∧
      gridFalls N ≤ crossingPrice N b := by
  have he : ((shellSet N).filter Nat.Prime) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hx,hp⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact hm ⟨p,hp,hl,by nlinarith⟩
  have hu := wheel_falls_floor (le_of_not_gt fun h => hm (first_thirty_shells hn h))
  refine ⟨?_, signed_crossing_cap hb hz⟩
  simpa only [he,card_empty,Nat.cast_zero,mul_zero,zero_add] using hu

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
