import TerminalRays
import RemoteColumns
import OwnerDividendColumns
import OwnerPairs
import StablePrimeRanks
import AnalyticPurePressure
import AnalyticReferenceHead
import AnalyticLateCost
import AnalyticSurvivingOwners
import EarlierLabelCells
import ShiftedCrestBudget
import ExactCarryArea
import RimCut
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def terminalWeight (N z D j : ℕ) :=
  ∑ v ∈ terminalRays N z D j, logHold N v

theorem ray_floor {N z D j : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N)
    (hj : j ∈ remoteColumns N z (rimCut N D)) :
    (N:ℝ)*D ≤ 8*(rimArea N j:ℝ) := by
  obtain ⟨hi,hh⟩ := mem_filter.mp hj
  obtain ⟨ht,hj'⟩ := mem_Icc.mp (mem_filter.mp hi).1
  have hp : 0 < j := by linarith only [ht]
  have h : 4*|(j:ℝ)*(rimArea N j:ℝ) - heldVolume N| ≤ (j:ℝ)*j := by
    unfold heldVolume rimArea
    rw [Nat.cast_mul,Int.cast_natCast]
    exact_mod_cast phase_area_residual hp (2*N-N/3) (N*N) (N/3)
  have h1 : (j:ℝ)*j ≤ (N:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hj' hj'
  have h2 : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  have h3 : (D:ℝ)*j ≤ 2*N := by
    exact_mod_cast (Nat.mul_le_mul_left D hh).trans (rim_cut_bracket hd hu).2.2.1
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<j by exact_mod_cast hp)
  linarith only [h,h1,h2,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) N),
    neg_le_abs ((j:ℝ)*(rimArea N j:ℝ) - heldVolume N)]

theorem ray_grid_pos {N z D j : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N)
    (hj : j ∈ remoteColumns N z (rimCut N D)) : 0 < (rimArea N j:ℝ) := by
  have h : (0:ℝ)<N*D := by positivity
  linarith only [h,ray_floor hn hd hu hj]

theorem terminal_weight_cap {N : ℕ} (hn : 2 ≤ N) (z D j : ℕ) :
    terminalWeight N z D j ≤ (liveRays N z D j).card * (2*(N:ℝ)*(Nat.log 2 N+2)) := by
  have h : terminalWeight N z D j = ∑ v ∈ liveRays N z D j, logHold N v := by
    rw [terminalWeight,liveRays,sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    simp [logHold,Nat.eq_zero_of_not_pos h]
  rw [h,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun v hv => log_hold_bound hn ?_
  exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).1).1).1

/-- A positive self-column needs many distinct live primes at once. -/
theorem active_ray_floor {N z D j : ℕ} (hn : 30 ≤ N) (hd : 2 ≤ D) (hu : D ≤ N)
    (hj : j ∈ remoteColumns N z (rimCut N D))
    (h : (rimArea N j:ℝ) < terminalWeight N z D j) :
    D < 16*(Nat.log 2 N+2)*(liveRays N z D j).card := by
  have ha := ray_floor hn hd hu hj
  have hb := terminal_weight_cap (le_trans (by norm_num) hn) z D j
  have hc : (D:ℝ) < 16*(Nat.log 2 N+2)*(liveRays N z D j).card := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) N)
    linarith only [ha,h,hb]
  exact_mod_cast hc
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
