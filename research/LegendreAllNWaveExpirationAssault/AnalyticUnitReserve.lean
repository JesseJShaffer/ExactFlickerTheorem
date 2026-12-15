import AnalyticRimFloor
import AnalyticReferenceHead
import AnalyticReciprocalRise
import AnalyticCenteredRead
import AnalyticOwnerFunctional
import ReferenceSubrulers
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem rim_grid_ceiling {N : ℕ} (hn : 1 ≤ N) :
    (referenceLine N N 1:ℝ) ≤ (heldVolume N:ℝ)*Real.log N + 3*(N:ℝ)^2 := by
  have hp := (abs_le.mp (reference_rungs (le_refl 1) N N)).2
  rw [one_mul,Nat.cast_one,one_mul,one_mul] at hp
  have h := (abs_le.mp (reciprocal_log_between (le_refl 1) hn)).2
  have h1 : reciprocalSum 1 = 1 := by simp [reciprocalSum]
  rw [h1,Nat.cast_one,Real.log_one,div_one] at h
  have h2 : (heldVolume N:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast held_volume_cap N
  linarith only [hp,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (heldVolume N)),h2]

theorem centered_reserve {N : ℕ} (hn : 2 ≤ N) :
    -(24*(N:ℝ)^2) ≤ centeredPulse N 1 := by
  have hh : 2*N-N/3+N/3 ≤ 2*N := le_of_eq (Nat.sub_add_cancel
    ((Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left N (by norm_num))))
  have hs : (↑(N/3):ℝ)*3 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 3
  have ht := outside_log_floor hn hh
  have hb := rim_grid_ceiling (show 1 ≤ N by linarith)
  rw [heldVolume,Nat.cast_mul] at hb
  rw [centeredPulse,centeredRead,AddMonoidHom.sub_apply,owner_at_pulse _ _ _ (Nat.succ_pos 0)]
  change -(24*(N:ℝ)^2) ≤ _ - (referenceLine N N 1:ℝ)
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) N)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
