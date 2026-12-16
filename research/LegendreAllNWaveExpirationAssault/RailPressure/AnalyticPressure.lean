import AnalyticChartRate
import SignedPressure
import PairReceiver
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
noncomputable section
open Finset

/-- The finite range keeps the actual three chart sums. -/
def pressureCut (N : ℕ) : ℚ := if 2^2048 ≤ N then 3/4 else largestRate N

theorem pressure_reduction
    (h : ∀ N : ℕ, 30 ≤ N →
      signedPressure N < (1-pressureCut N)*referenceCells N) :
    ∀ N : ℕ, 1 ≤ N → FirstWave.ShellPrime N := by
  refine signed_pressure_receiver pressureCut ?_ h
  intro N _ t ht
  rw [pressureCut]
  split
  · exact chart_rate_three_quarters ht ‹_›
  exact chart_rate_max N ht

theorem pressure_large_window {N : ℕ} (hn : 2^2048 ≤ N) :
    (referenceCells N:ℚ)/4 ≤
      (conicFirst N N.sqrt:ℚ) - conicBill N N.sqrt + signedPressure N := by
  have ht : 3 ≤ N.sqrt := by
    apply Nat.le_sqrt.mpr
    have h (j : ℕ) (hj : 4 ≤ j) (h : 2^j ≤ N) : 3*3 ≤ N :=
      (show 3*3 ≤ (2:ℕ)^4 by norm_num).trans ((Nat.pow_le_pow_right Nat.two_pos hj).trans h)
    exact h 2048 (by norm_num) hn
  linarith only [signed_pressure_floor ht (fun _ h => chart_rate_three_quarters h hn)]

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
