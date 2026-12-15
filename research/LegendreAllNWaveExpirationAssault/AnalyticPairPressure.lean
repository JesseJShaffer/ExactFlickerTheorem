import AnalyticRayPair
import AnalyticRayDiagonal
import AnalyticTerminalColumns
import AnalyticRemoteBalance
import AnalyticRemoteGrid
import AnalyticPurePressure
import AnalyticNearScale
import AnalyticReferenceHead
import TerminalRays
import RemoteColumns
import RankRulerSchedule
import ShiftedCrestBudget
import ExactCarryArea
import RimCut
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open FirstWave

noncomputable def rayPairExcess (N z D : ℕ) :=
  (∑ j ∈ remoteColumns N z (rimCut N D), rayPairs N z D j) - remoteGrid N z (rimCut N D)

theorem pair_pressure_exact {N z D : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N) :
    let S := remoteColumns N z (rimCut N D)
    rayPairExcess N z D + (∑ j ∈ S, rayDiagonal N z D j) =
      2*remotePressure N z D + ∑ j ∈ S, rayVariance N z D j := by
  intro S
  have h := sum_congr rfl (s₁:=S) fun j hj => centered_ray_pair hn hd hu hj
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib] at h
  simp only [terminalWeight] at h
  unfold S at h
  rw [terminal_ray_partition (le_trans (by norm_num) hd)] at h
  exact h

theorem pair_pressure_of_miss {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40) (hm : ¬ShellPrime N) :
    let z := rankRuler N
    1793*(heldVolume N:ℝ) +
      1000*(∑ j ∈ remoteColumns N z (rimCut N D), rayVariance N z D j) <
      1000*rayPairExcess N z D := by
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have ht : 2 ≤ D := ((rank_ruler_under hh).1.trans (Nat.le_self_pow
    (by norm_num : 2 ≠ 0) _)).trans hd
  have hu := (near_axis_cap hl hc).1.trans (near_axis_cap hl hc).2.1
  have hp := pair_pressure_exact (z:=rankRuler N) hn ht hu
  have hc' := diagonal_paid hl hd hc
  dsimp only at hp hc' ⊢
  linarith only [hp,hc',pure_pressure_of_miss hl hm,remote_pressure_bound hl ht hc,
    Nat.cast_nonneg (α:=ℝ) (heldVolume N)]

theorem pair_only_pressure {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40) (hm : ¬ShellPrime N) :
    1793*(heldVolume N:ℝ) < 1000*rayPairExcess N (rankRuler N) D := by
  have hp := pair_pressure_of_miss hl hd hc hm
  dsimp only at hp
  refine lt_of_le_of_lt (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1000) (sum_nonneg ?_))) hp
  intro j _
  rw [rayVariance,rimArea,Int.cast_natCast]
  positivity
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
