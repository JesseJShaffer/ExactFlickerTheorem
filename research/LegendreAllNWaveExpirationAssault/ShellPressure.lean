import SignedCrest
import SourceExchange
import PowerChange
import VerticalCrest
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem top_bounds {N : ℕ} (hn : 2 ≤ N) :
    N*N ≤ shellTop N ∧ shellTop N ≤ 2*(N*N) := by
  rw [shell_top_eval]; constructor <;> nlinarith

theorem shell_iff_new (N : ℕ) : ShellPrime N ↔ 1 < newSources (N*N) (shellTop N) := by
  rw [newSources_gt_one_iff,shell_top_eval,ShellPrime]
  apply exists_congr
  intro p
  rw [show (N+1)*(N+1) = N*N + 2*N + 1 by ring,Nat.lt_succ_iff]

/-- Only the earlier quotient phases and the two factorial endpoints enter
this strict comparison. It is exact, including all repeated sources. -/
theorem shell_pressure_iff {N : ℕ} (hn : 2 ≤ N) :
    ShellPrime N ↔ crestValue (N*N) * recycled (shellTop N) (shellTop N) <
      crestValue (shellTop N) * recycled (N*N) (shellTop N) := by
  rw [shell_iff_new,source_exchange (top_bounds hn).1 (top_bounds hn).2]
  exact ⟨fun h => by simpa using
    Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (crest_pos (N*N)) (recycled_pos (shellTop N) (shellTop N))),
    fun h => Nat.lt_of_mul_lt_mul_left (by simpa only [mul_one] using h)⟩

/-- Only first-power marks remain on the right. Any empty shell would
force a net rise of the earlier signed product, up to the proven height cost. -/
theorem empty_forces_pressure {N b : ℕ} (hn : 2 ≤ N)
    (hcut : shellTop N < (b+1)^3) (hd : ¬ShellPrime N) :
    crestValue (shellTop N) * depthProduct (shellTop N/6) (firstMark (N*N)) ≤
    crestValue (N*N) * depthProduct (shellTop N/6) (firstMark (shellTop N)) *
      (shellTop N*N)^b := by
  have he := le_of_not_gt (mt (shell_pressure_iff hn).mpr hd)
  have hv := power_change_bound (show 0 < N by linarith) hcut
    (x := N*N) (y := shellTop N) (Or.inl ⟨rfl,rfl⟩)
  rw [recycled,recycled,shell_top_root,← mul_assoc,← mul_assoc] at he
  apply Nat.le_of_mul_le_mul_right _ (depth_pos N (aboveMark (N*N)))
  refine he.trans ?_
  rw [mul_assoc _ ((shellTop N * N)^b), mul_comm ((shellTop N * N)^b)]
  exact Nat.mul_le_mul_left _ hv

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
