import AnalyticExteriorLift
import AnalyticRungCost
import AnalyticRungLog
import AnalyticTowerDrift
import QuotientFactorialTower
import AnalyticPivotRates
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def transferCost (N : ℕ) :=
  12*(N:ℝ)^2 + 160*((Nat.log 2 N:ℝ)+2)*N*sourceRate N

theorem exterior_log_lift {F N e d H L : ℕ} (hf : 2 ≤ F)
    (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (hh : H+L ≤ 2*N) :
    (F:ℝ)^2 * |outsideLog N H L 1 - d*outsideLog N H L d - L*H*Real.log d| ≤
      transferCost N := by
  have hn := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hf4 := (Nat.pow_le_pow_right (hd.trans hd') (by linarith only [he] : 4 ≤ e)).trans hs
  have hn' : 1 ≤ N := by linarith
  have h1 := scaled_factorial_cost hn' (le_refl 1) (hd.trans hd') hf4 hh
  have h2 := scaled_factorial_cost hn' hd hd' hf4 hh
  have h3 := tower_drift_bound hf he hs hd hd' hh (k:=shellLevels N) le_rfl
  have hk : 1 ≤ shellLevels N := by unfold shellLevels; linarith [Nat.zero_le (Nat.log 2 N)]
  rw [outside_log_transfer hn' hd hh (shell_levels_suffice hn) hk,transferCost]
  simp only [logAtBase,Nat.cast_one,one_mul,Real.log_one,sub_zero] at h1 h2
  have eq (t : ℝ) : (F:ℝ)^2 * |t| = |(F:ℝ)^2*t| := by rw [abs_mul,abs_of_nonneg (sq_nonneg (F:ℝ))]
  rw [eq,abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
