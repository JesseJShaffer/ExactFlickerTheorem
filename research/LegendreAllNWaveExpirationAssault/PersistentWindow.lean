import FrozenTrace
import TracePeriod
import BalancedPrefix
import PowerChange
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave

/-- Repeat the same frozen-bank comparison on a translate of the physical window.
No fresh prime test is made at either endpoint. -/
def windowTrace (N K z : ℕ) : ℤ :=
  frozenTrace N K (z+2*N) - frozenTrace N K z +
    (frozenTrace N N (z+2*N) - frozenTrace N N z)

theorem window_step {N K : ℕ} (hn : 30 ≤ N) (hk : K ≤ N) (z : ℕ) :
    |windowTrace N K (z+30) - windowTrace N K z| ≤ 32 := by
  have h := abs_le.mp (trace_period hn hk z)
  have ha := abs_le.mp (trace_period hn hk (z+2*N))
  have b := abs_le.mp (trace_period hn (le_refl N) z)
  have ba := abs_le.mp (trace_period hn (le_refl N) (z+2*N))
  unfold windowTrace
  rw [show z+30+2*N=z+2*N+30 by ring]
  exact abs_le.mpr ⟨by linarith only [h,ha,b,ba],by linarith only [h,ha,b,ba]⟩

theorem window_decay {N K : ℕ} (hn : 30 ≤ N) (hk : K ≤ N) (z i : ℕ) :
    |windowTrace N K (z + 30*i) - windowTrace N K z| ≤ 32*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := abs_le.mp (window_step hn hk (z+30*i))
    rw [Nat.mul_succ,← add_assoc,Nat.cast_succ]
    exact abs_le.mpr ⟨by linarith only [abs_le.mp ih,h],by linarith only [abs_le.mp ih,h]⟩

/-- An empty square shell forces a ramp across an entire progression of translates,
with the *same* cofactor cut and the same earlier sources throughout. -/
theorem missed_ramp {N : ℕ} (hn : 2^25 ≤ N) (hd : ¬ ShellPrime N) :
    ∃ K ∈ Icc 5 N, ∀ i : ℕ,
      (balanceRoom N : ℤ) < windowTrace N K (N*N+30*i) + 32*i ∧
      (30*i ≤ N*N → (balanceRoom N : ℤ) < windowTrace N K (N*N-30*i) + 32*i) := by
  obtain ⟨K,hk,h⟩ := missed_balance hn hd
  have hl := mem_Icc.mp hk
  have hs : (balanceRoom N : ℤ) < windowTrace N K (N*N) := by
    rw [windowTrace,← shell_top_eval,trace_shell (by linarith) hl.1,
      trace_shell (by linarith) (show 5 ≤ N by linarith),add_comm]
    exact h
  refine ⟨K,hk,fun i => ⟨?_,?_⟩⟩
  · have ha := abs_le.mp (window_decay (show 30 ≤ N by linarith) hl.2 (N*N) i)
    linarith only [hs,ha]
  · intro hc
    have ha := abs_le.mp (window_decay (show 30 ≤ N by linarith) hl.2 (N*N-30*i) i)
    rw [Nat.sub_add_cancel hc] at ha
    linarith only [hs,ha]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
