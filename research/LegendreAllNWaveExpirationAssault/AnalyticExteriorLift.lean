import AnalyticFactorialShift
import AnalyticPowerCarry
import AnalyticDriftSplit
import ChargedColumns
import ExactCarryArea
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource

noncomputable def outsideLog (N H L d : ℕ) :=
  ∑ p ∈ (Ioc N (N*N+2*N)).filter Nat.Prime,
    (phaseArea (N*N) H L (d*p):ℝ)*Real.log p

theorem outside_rung {N H L d k p : ℕ} (hd : 0 < d) (hl : H+L ≤ 2*N)
    (hk : 1 ≤ k) (hp : N < p) :
    priceTower (N*N) H L d k p = (phaseArea (N*N) H L (d*p):ℝ)*Real.log p := by
  rw [priceTower,sum_eq_single_of_mem 1 (mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le hk⟩)]
  · rw [pow_one]
  intro i hi ht
  have h0 : 0 < p := (Nat.zero_le _).trans_lt hp
  have hu : N*N+2*N < d*p^i := calc
    _ < p^2 := by nlinarith only [Nat.pow_le_pow_left (show N+1 ≤ p from hp) 2]
    _ ≤ p^i := Nat.pow_le_pow_right h0 (lt_of_le_of_ne (mem_Ico.mp hi).1 (Ne.symm ht))
    _ ≤ d*p^i := Nat.le_mul_of_pos_left _ hd
  rw [←marked_area (Nat.mul_pos hd (pow_pos h0 i))]
  suffices hh : ∑ s ∈ range L, (markedColumn (N*N+s) H (d*p^i)).card = 0 by
    rw [hh,Nat.cast_zero]
  apply sum_eq_zero
  intro s hs
  rw [markedColumn,Nat.card_Ioc,Nat.div_eq_of_lt (show N*N+s+H < d*p^i
    by linarith only [mem_range.mp hs,hl,hu]),Nat.zero_sub]

theorem outside_log_balance {N H L d k : ℕ} (hn : 1 ≤ N)
    (hd : 0 < d) (hl : H+L ≤ 2*N) (hk : Nat.log 2 (N*N+2*N) ≤ k)
    (hk' : 1 ≤ k) :
    projectedLog N H L d = (∑ p ∈ derivedGeneratorFinset N, priceTower (N*N) H L d k p) +
      outsideLog N H L d := by
  have hz : N ≤ N*N+2*N := by linarith only [hn,Nat.zero_le (N*N)]
  rw [projected_log_read hd hl hk,prime_window_split _ hz]
  exact congrArg (_+·) (sum_congr rfl fun p hp =>
    outside_rung hd hl hk' (mem_Ioc.mp (mem_filter.mp hp).1).1)

theorem outside_log_transfer {N H L d k : ℕ} (hn : 1 ≤ N)
    (hd : 0 < d) (hl : H+L ≤ 2*N) (hk : Nat.log 2 (N*N+2*N) ≤ k)
    (hk' : 1 ≤ k) :
    outsideLog N H L 1 - d*outsideLog N H L d =
      projectedLog N H L 1 - d*projectedLog N H L d + towerDrift N H L d k := by
  rw [outside_log_balance hn hd hl hk hk',outside_log_balance hn (le_refl 1) hl hk hk']
  have hh : towerDrift N H L d k =
      d*(∑ p ∈ derivedGeneratorFinset N, priceTower (N*N) H L d k p) -
        ∑ p ∈ derivedGeneratorFinset N, priceTower (N*N) H L 1 k p := by
    rw [towerDrift,sum_comm]
    simp only [liftSwing,priceTower,mul_sum,sum_mul,←sum_sub_distrib,one_mul]
    exact sum_congr rfl fun p _ => sum_congr rfl fun i _ => by ring
  rw [hh]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
