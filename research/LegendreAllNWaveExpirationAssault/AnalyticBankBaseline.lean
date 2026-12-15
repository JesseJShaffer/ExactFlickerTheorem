import AnalyticUnitReserve
import AnalyticRungCost
import AnalyticRungLog
import AnalyticCenteredRead
import AnalyticGateOrder
import AnalyticExteriorLift
import AnalyticFactorialShift
import AnalyticOwnerFunctional
import QuotientFactorialTower
import Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge

theorem log_price_octave {N : ℕ} (hn : 1 ≤ N) :
    Real.log N ≤ (Nat.log 2 N:ℝ)+1 := by
  have hh : (N:ℝ) ≤ (2:ℝ)^((Nat.log 2 N)+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le
  have h := Real.log_le_log (show (0:ℝ)<N by exact_mod_cast hn) hh
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N)),h2]

theorem unmasked_center_bound {N : ℕ} (hn : 2 ≤ N) :
    |centeredPulse N 1| ≤ 24*(N:ℝ)^2*(Nat.log 2 N+1) := by
  have h1 : 1 ≤ N := by linarith only [hn]
  have h2 : (0:ℝ) ≤ (N:ℝ)^2 * Nat.log 2 N := by positivity
  rw [abs_le]
  refine ⟨by linarith only [h2,centered_reserve hn],?_⟩
  let L := N/3
  let H := 2*N-L
  have hh : H+L ≤ 2*N := le_of_eq (Nat.sub_add_cancel
    ((Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left N (by norm_num))))
  have hv := scaled_factorial_cost h1 (le_refl 1) (le_refl 1)
    (by simpa using h1) hh
  simp only [Nat.cast_one,one_pow,one_mul,logAtBase,Real.log_one,sub_zero] at hv
  have hw : outsideLog N H L 1 ≤ projectedLog N H L 1 := by
    rw [outside_log_balance h1 (Nat.succ_pos 0) hh (shell_levels_suffice hn)
      (by unfold shellLevels;linarith [Nat.zero_le (Nat.log 2 N)])]
    refine le_add_of_nonneg_left (sum_nonneg fun p _ => ?_)
    unfold priceTower
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  have ht : (L:ℝ)*H ≤ (N:ℝ)^2 := by
    have hu : ((L:ℝ)+H)^2 ≤ (2*(N:ℝ))^2 := by exact_mod_cast Nat.pow_le_pow_left (show L+H ≤ 2*N by linarith) 2
    linarith only [hu,sq_nonneg ((L:ℝ)-H)]
  have hg := grid_monotone (f:=0) (g:=fun j => b_pulse_z j 1)
    (by
      intro i hi
      change (0:ℤ) ≤ b_pulse_z i 1
      rw [(b_pulse_z_eq_one_iff_dvd hi (show 0 < 1 by norm_num)).mpr (one_dvd i)]
      norm_num) N
  rw [map_zero] at hg
  rw [centeredPulse,centeredRead,AddMonoidHom.sub_apply,owner_at_pulse _ _ _ (Nat.succ_pos 0)]
  change outsideLog N H L 1 - _ ≤ _
  linarith only [(abs_le.mp hv).2,hw,hg,h2,sq_nonneg (N:ℝ),
    mul_le_mul_of_nonneg_right ht (Real.log_natCast_nonneg N),
    mul_le_mul_of_nonneg_left (log_price_octave h1) (sq_nonneg (N:ℝ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
