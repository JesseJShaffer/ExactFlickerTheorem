import AnalyticRayRemoval
import AnalyticPairPressure
import AnalyticRayPair
import AnalyticPurePressure
import AnalyticReferenceHead
import AnalyticSurvivingOwners
import AnalyticRemoteGrid
import RayPowerShape
import RemoteColumns
import TerminalRays
import ShiftedCrestBudget
import RimCut
import RankRulerSchedule
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open FirstWave

noncomputable def retainedPairMass (N z D j : ℕ) :=
  ∑ v ∈ terminalRays N z D j, ∑ w ∈ retainedRays N z D j v,
    logHold N v * logHold N w / (rimArea N j:ℝ)

theorem ordered_pair_separation (N z D j : ℕ) :
    (∑ v ∈ terminalRays N z D j, gapPayment N z D j v) + retainedPairMass N z D j =
      rayPairs N z D j := by
  rw [retainedPairMass,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_filter_add_sum_filter_not _ _ _

theorem gap_charge_total {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N) (hd : 1 ≤ D) :
    let z := rankRuler N
    16384*∑ j ∈ remoteColumns N z (rimCut N D),
      (rayPairs N z D j - retainedPairMass N z D j) ≤ heldVolume N := by
  intro z
  let f := fun v : ℕ × ℕ => gapPayment N z D (v.2+1) v
  have he (j) : rayPairs N z D j - retainedPairMass N z D j =
      ∑ v ∈ terminalRays N z D j, f v := by
    rw [←ordered_pair_separation,add_sub_cancel_right]
    refine sum_congr rfl fun _ hv => ?_
    simp only [f,(mem_filter.mp hv).2]
  simp_rw [he]
  rw [terminal_ray_partition hd]
  have h (v) (hv : v ∈ remoteOwners N z D) : 65536*f v ≤ (N:ℝ) :=
    payment_per_ray hl (terminal_mark_mem hd hv) (mem_filter.mpr ⟨hv,rfl⟩)
  have h₁ := sum_le_sum h
  rw [←mul_sum,sum_const,nsmul_eq_mul] at h₁
  have h₂ : ((remoteOwners N z D).card:ℝ) ≤ 2*N := by exact_mod_cast remote_card N z D
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have h₃ : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) N),h₃]

theorem displacement_pressure_of_miss {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40) (hm : ¬ShellPrime N) :
    let z := rankRuler N
    let S := remoteColumns N z (rimCut N D)
    1792*(heldVolume N:ℝ) + 1000*(∑ j ∈ S, rayVariance N z D j) <
      1000*((∑ j ∈ S, retainedPairMass N z D j) - remoteGrid N z (rimCut N D)) := by
  have hu : 1 ≤ D := (Nat.one_le_pow _ _ (by unfold rankRuler; positivity)).trans hd
  have he := pair_pressure_of_miss hl hd hc hm
  have ha := gap_charge_total hl hu
  dsimp only [rayPairExcess] at he ha ⊢
  rw [sum_sub_distrib] at ha
  linarith only [he,ha,Nat.cast_nonneg (α:=ℝ) (heldVolume N)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
