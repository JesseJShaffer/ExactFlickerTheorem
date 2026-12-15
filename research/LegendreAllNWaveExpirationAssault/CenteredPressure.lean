import RootBudget
import ReversePrices
import PriceShift
import GridCharge
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def traceGrid (N a H m : ℕ) : ℤ :=
  ∑ s ∈ range m, (priceTrace N (a+s+H)-priceTrace N (a+s))

theorem broad_movement {N s : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hs : s ≤ N/3) :
    8*(N:ℤ) < priceTrace N (N*N+s+(2*N-N/3)) - priceTrace N (N*N+s) := by
  let H := 2*N-N/3
  have hl := Nat.mul_div_le N 3
  have hh : H+N/3 = 2*N := Nat.sub_add_cancel (by linarith)
  have ht := shell_top_eval N
  have hx : N*N ≤ N*N+s := Nat.le_add_right _ _
  have hy : N*N+s+H ≤ shellTop N := by linarith
  have hp := bank_price (by linarith) hd hx hy (.inr ⟨hn,by linarith⟩)
  rw [Nat.add_sub_cancel_left] at hp
  have hm : 3*H ≤ 5*N+2 := by
    linarith [Nat.div_add_mod N 3,Nat.mod_lt N (by norm_num : 0<3)]
  rw [price_trace_position (by linarith) (hx.trans (Nat.le_add_right _ H)) hy,
    price_trace_position (by linarith) hx (by linarith)]
  linarith only [hp,hm,hn]

theorem centered_pressure {N : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N) :
    5*(N:ℤ)*↑(N/3) <
      traceGrid N (N*N) (2*N-N/3) (N/3) - flatGrid N (N*N) (2*N-N/3) (N/3) := by
  have hp : (range (N/3)).Nonempty :=
    ⟨0,mem_range.mpr ((Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by linarith))⟩
  have hh : (∑ _s ∈ range (N/3), 8*(N:ℤ)) < traceGrid N (N*N) (2*N-N/3) (N/3) :=
    sum_lt_sum_of_nonempty hp fun _ hs => broad_movement hn hd (mem_range.mp hs).le
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh,grid_cap (show 2^25 ≤ N by linarith) (N*N)]


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
