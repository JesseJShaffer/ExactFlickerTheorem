import AnalyticRayDiagonal
import AnalyticTerminalColumns
import AnalyticNearScale
import AnalyticLateCost
import AnalyticSurvivingOwners
import TerminalRays
import RemoteColumns
import RankRulerSchedule
import ShiftedCrestBudget
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem crowded_column {N D j : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40)
    (hj : j ∈ remoteColumns N (rankRuler N) (rimCut N D))
    (h : (rimArea N j:ℝ) < terminalWeight N (rankRuler N) D j) :
    6144*rankRuler N < (liveRays N (rankRuler N) D j).card := by
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have ht : 2 ≤ D := ((rank_ruler_under hh).1.trans (Nat.le_self_pow
    (by norm_num : 2 ≠ 0) _)).trans hd
  have hu := (near_axis_cap hl hc).1.trans (near_axis_cap hl hc).2.1
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (16*(Nat.log 2 N+2)))
  apply lt_of_le_of_lt _ (active_ray_floor hn ht hu hj h)
  apply le_trans _ hd
  linarith only [Nat.mul_le_mul_right (rankRuler N) (rank_ruler_dilution hl)]

noncomputable def rayPairs (N z D j : ℕ) :=
  ∑ v ∈ terminalRays N z D j, ∑ w ∈ (terminalRays N z D j).erase v,
    logHold N v * logHold N w / (rimArea N j:ℝ)

theorem ray_pair_read (N z D j : ℕ) :
    rayPairs N z D j + rayDiagonal N z D j =
      terminalWeight N z D j ^ 2 / (rimArea N j:ℝ) := by
  rw [rayPairs,rayDiagonal,←sum_add_distrib,terminalWeight,sq,sum_mul,sum_div]
  refine sum_congr rfl fun v hv => ?_
  rw [mul_sum,sum_div,←sum_erase_add _ _ hv,sq]

noncomputable def rayVariance (N z D j : ℕ) :=
  (terminalWeight N z D j - rimArea N j)^2 / (rimArea N j:ℝ)

theorem centered_ray_pair {N z D j : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N)
    (hj : j ∈ remoteColumns N z (rimCut N D)) :
    rayPairs N z D j - (rimArea N j:ℝ) + rayDiagonal N z D j =
      2*(terminalWeight N z D j - rimArea N j) + rayVariance N z D j := by
  have he := (ray_grid_pos hn hd hu hj).ne'
  rw [sub_add_eq_add_sub,ray_pair_read,rayVariance]
  field_simp
  ring
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
