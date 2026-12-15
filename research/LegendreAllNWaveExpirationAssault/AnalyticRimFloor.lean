import AnalyticRimClock
import AnalyticRungLog
import AnalyticExteriorLift
import AnalyticFactorialShift
import QuotientFactorialTower
import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


theorem factorial_floor {N : ℕ} (hn : 1 ≤ N) (H L : ℕ) :
    (L:ℝ)*H*(2*Real.log N) ≤ projectedLog N H L 1 := by
  rw [projected_columns]
  have h (s : ℕ) : (H:ℝ)*(2*Real.log N) ≤
      ∑ v ∈ markedColumn (N*N+s) H 1, Real.log (v:ℝ) := by
    let S := markedColumn (N*N+s) H 1
    have hc : S.card = H := by simp [S,markedColumn]
    have hx : ∑ _v ∈ S, 2*Real.log N = (H:ℝ)*(2*Real.log N) := by
      rw [sum_const,hc,nsmul_eq_mul]
    rw [←hx]
    refine sum_le_sum fun v hv => ?_
    have hu : N*N ≤ v := le_trans (Nat.le_add_right _ s)
      (by simpa using (mem_Ioc.mp hv).1.le)
    have hn' : (0:ℝ)<N := by exact_mod_cast hn
    rw [two_mul,←Real.log_mul hn'.ne' hn'.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast hu)
  have hr := sum_le_sum (s:=range L) fun s _ => h s
  rwa [sum_const,card_range,nsmul_eq_mul,←mul_assoc] at hr

theorem outside_log_floor {N H L : ℕ} (hn : 2 ≤ N) (hh : H+L ≤ 2*N) :
    (L:ℝ)*H*Real.log N - 63*L*N ≤ outsideLog N H L 1 := by
  have hx : 1 ≤ N := by linarith only [hn]
  have hk := shell_levels_suffice hn
  have hh' : 1 ≤ shellLevels N := by unfold shellLevels;linarith [Nat.zero_le (Nat.log 2 N)]
  have h0 := Nat.log_mono_right (b:=2)
    (show N ≤ N*N+2*N by linarith [Nat.zero_le (N*N)])
  have hp := factorial_floor hx H L
  rw [outside_log_balance hx (Nat.succ_pos 0) hh hk hh'] at hp
  linarith only [hp,clock_charge_bound hx (h0.trans hk) hh]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
