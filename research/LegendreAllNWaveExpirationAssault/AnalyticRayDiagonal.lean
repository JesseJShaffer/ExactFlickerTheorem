import TerminalRays
import AnalyticTerminalColumns
import AnalyticNearScale
import AnalyticPurePressure
import AnalyticReferenceHead
import AnalyticLateCost
import AnalyticSurvivingOwners
import RemoteColumns
import StablePrimeRanks
import RankRulerSchedule
import ShiftedCrestBudget
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def rayDiagonal (N z D j : ℕ) :=
  ∑ v ∈ terminalRays N z D j, logHold N v ^ 2 / (rimArea N j:ℝ)

theorem diagonal_price {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40)
    {v : ℕ × ℕ} (hv : v ∈ remoteOwners N (rankRuler N) D) :
    65536*(logHold N v ^ 2 / (rimArea N (v.2+1):ℝ)) ≤ N := by
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have ht : 2 ≤ D := ((rank_ruler_under hh).1.trans (Nat.le_self_pow
    (by norm_num : 2 ≠ 0) _)).trans hd
  have hu := (near_axis_cap hl hc).1.trans (near_axis_cap hl hc).2.1
  have hm := terminal_mark_mem (le_trans (by norm_num) ht) hv
  have ha := ray_floor hn ht hu hm
  have h0 := ray_grid_pos hn ht hu hm
  have hu' := Nat.pow_le_pow_left (rank_ruler_dilution hl) 2
  have hb : (98304*((Nat.log 2 N:ℝ)+2))^2 ≤ D := by exact_mod_cast hu'.trans hd
  have hx := log_hold_bound (le_trans (by norm_num) hn)
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
  have hy := pow_le_pow_left₀ (log_hold_nonneg N v) hx 2
  rw [←mul_div_assoc,div_le_iff₀ h0]
  have hn' := Nat.cast_nonneg (α:=ℝ) N
  linarith only [hy,mul_le_mul_of_nonneg_left hb (sq_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left ha hn',sq_nonneg (logHold N v)]

theorem diagonal_paid {N D : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hd : rankRuler N^2 ≤ D) (hc : D ≤ rankRuler N^40) :
    let z := rankRuler N
    16384*(∑ j ∈ remoteColumns N z (rimCut N D), rayDiagonal N z D j) ≤ heldVolume N := by
  intro z
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hh : 568000 ≤ Nat.log 2 N := le_trans (by norm_num) hl
  have ht : 1 ≤ D := (Nat.one_le_pow _ _ (lt_of_lt_of_le (by norm_num : 0 < 2)
    (rank_ruler_under hh).1)).trans hd
  let f := fun v : ℕ × ℕ => logHold N v ^ 2 / (rimArea N (v.2+1):ℝ)
  have he (j) : rayDiagonal N z D j = ∑ v ∈ terminalRays N z D j, f v := by
    refine sum_congr rfl fun v hv => ?_
    simp only [f,(mem_filter.mp hv).2]
  simp_rw [he]
  rw [terminal_ray_partition ht]
  have h := sum_le_sum (s:=remoteOwners N z D) fun _ hv => diagonal_price hl hd hc hv
  rw [←mul_sum,sum_const,nsmul_eq_mul] at h
  have hv : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  have hh' : ((remoteOwners N z D).card:ℝ) ≤ 2*N := by exact_mod_cast remote_card N z D
  unfold f
  linarith only [h,hv,mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg (α:=ℝ) N)]
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
