import AnalyticPurePressure
import AnalyticReferenceHead
import AnalyticLateCost
import AnalyticSurvivingOwners
import TerminalRays
import ShiftedCrestBudget
import ExactCarryArea
import OwnerPairs
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem ray_area_product {N j : ℕ} (hn : 30 ≤ N) (hj : 0 < j) (hu : j ≤ N) :
    (N:ℝ)^2 ≤ 4*j*(rimArea N j:ℝ) := by
  have he : 4*|(j:ℝ)*(rimArea N j:ℝ) - heldVolume N| ≤ (j:ℝ)*j := by
    unfold heldVolume rimArea
    rw [Nat.cast_mul,Int.cast_natCast]
    exact_mod_cast phase_area_residual hj (2*N-N/3) (N*N) (N/3)
  have hx : (j:ℝ)*j ≤ (N:ℝ)^2 := by rw [sq];exact_mod_cast Nat.mul_le_mul hu hu
  have hy : (N:ℝ)^2 ≤ 2*heldVolume N := by exact_mod_cast half_rim_volume hn
  linarith only [he,hx,hy,neg_le_abs ((j:ℝ)*(rimArea N j:ℝ) - heldVolume N)]

theorem terminal_pair_cap {N z D j : ℕ} {v w : ℕ × ℕ} (hn : 30 ≤ N)
    (hv : v ∈ terminalRays N z D j) (hw : w ∈ terminalRays N z D j) :
    logHold N v * logHold N w / (rimArea N j:ℝ) ≤ 16*j*(Nat.log 2 N+2)^2 := by
  have hh {u : ℕ × ℕ} (h : u ∈ terminalRays N z D j) : u ∈ ownerPairs N :=
    (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp h).1).1).1).1
  have ha := (paid_pair_spec (hh hv)).2.2
  rw [(mem_filter.mp hv).2] at ha
  have ht : 0 < j := by linarith only [ha.1]
  have hm := ray_area_product hn ht ha.2.1
  have h0 : 0 < (rimArea N j:ℝ) := by
    have hp : (0:ℝ)<N := by exact_mod_cast (show 0<N by linarith)
    by_contra! h
    linarith only [hm,sq_pos_of_pos hp,mul_nonpos_of_nonneg_of_nonpos
      (by positivity : (0:ℝ) ≤ 4*j) h]
  have hn' : 2 ≤ N := by linarith
  have hc := mul_le_mul (log_hold_bound hn' (hh hv)) (log_hold_bound hn' (hh hw))
    (log_hold_nonneg N w) (by positivity)
  apply (div_le_iff₀ h0).mpr
  linarith only [hc,mul_le_mul_of_nonneg_right hm (sq_nonneg ((Nat.log 2 N:ℝ)+2))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
