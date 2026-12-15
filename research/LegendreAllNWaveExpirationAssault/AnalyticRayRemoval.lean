import RayCleanup
import RayDisplacements
import RayPowerRoom
import TerminalRays
import RemoteColumns
import AnalyticGapCharge
import AnalyticSurvivingOwners
import RankRulerSchedule
import ShiftedCrestBudget
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


noncomputable def gapPayment (N z D j : ℕ) (v : ℕ × ℕ) :=
  ∑ w ∈ excessGaps N z D j v (setAside (rayRange N j) z j),
    logHold N v * logHold N w / (rimArea N j:ℝ)

theorem payment_per_ray {N D j J : ℕ} (hl : 9306112000 ≤ Nat.log 2 N)
    (hj : j ∈ remoteColumns N (rankRuler N) J)
    {v : ℕ × ℕ} (hv : v ∈ terminalRays N (rankRuler N) D j) :
    65536*gapPayment N (rankRuler N) D j v ≤ N := by
  let z := rankRuler N
  let C := excessGaps N z D j v (setAside (rayRange N j) z j)
  have hn : 30 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hh : 10^10*(Nat.log 2 N+2)^2 ≤ z.sqrt := gap_horizon hl
  have ht : Nat.log 2 N ≤ z.sqrt := by
    linarith only [hh,Nat.zero_le (Nat.log 2 N),Nat.zero_le ((Nat.log 2 N)^2)]
  have hm : z.sqrt*C.card*j ≤ 20*N := gap_budget_per_owner hj (by linarith) ht v
  have hcap : 65536*(C.card*(16*j*(Nat.log 2 N+2)^2)) ≤ N := by
    linarith only [hm,Nat.mul_le_mul_right (C.card*j) hh,Nat.zero_le N]
  have hu : (65536:ℝ)*(C.card*(16*j*(Nat.log 2 N+2)^2)) ≤ N := by exact_mod_cast hcap
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 65536)) hu
  rw [← nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ h => terminal_pair_cap hn hv (mem_of_mem_erase (mem_filter.mp h).1)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
