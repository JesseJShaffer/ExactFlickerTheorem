import ChargedColumns
import AddressTent
import GridCharge
import CenteredPressure
import OrderedPayments
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem column_prime_test {N x H j p : ℕ} (hx : N*N ≤ x) (hy : x+H ≤ shellTop N)
    (hl : 6 ≤ j) (hu : j ≤ N) (hp : p ∈ markedColumn x H j) :
    N < p ∧ p ≤ shellTop N/6 ∧ (p ∈ oldExterior N ↔ p.Prime) := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hp
  have hj : 0 < j := by linarith
  have h : N < p := by
    by_contra! hh
    exact (Nat.div_lt_iff_lt_mul hj |>.mp ha).not_ge ((Nat.mul_le_mul hh hu).trans hx)
  have h' : p ≤ shellTop N/6 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr
      ((Nat.mul_le_mul_left p hl).trans (((Nat.le_div_iff_mul_le hj).mp hb).trans hy))
  exact ⟨h,h',by rw [oldExterior,mem_filter,mem_derivedGeneratorFinset_iff_prime];simp [h,h']⟩

def columnExcess (N a H m : ℕ) : ℤ :=
  ∑ i ∈ range N, levelMark i * ∑ s ∈ range m, ∑ p ∈ markedColumn (a+s) H (i+1),
    (exteriorWeight N p - 29)

theorem centered_columns (N a H m : ℕ) :
    traceGrid N a H m - flatGrid N a H m = columnExcess N a H m := by
  simp only [traceGrid,weighted_marked_column,flatGrid,columnExcess]
  rw [sum_comm,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←Nat.cast_sum,
    marked_area (Nat.succ_pos i),←mul_sum]
  ring

theorem column_pressure {N : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N) :
    5*(N:ℤ)*↑(N/3) < columnExcess N (N*N) (2*N-N/3) (N/3) := by
  rw [←centered_columns]
  exact centered_pressure hn hd


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
