module

public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
public import FlickerWaveform.Evolution.LucasLimiters

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate

@[expose] public section

open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions (fibExec fibExec_pos_of_pos)
open ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters (lucasExec lucasExec_eq_fib_add)

theorem prime_gap_square_onset_wave_sum_identity
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor) :
    A.p_next * A.p_next - A.p_curr * A.p_curr =
      (A.p_next - A.p_curr) * (A.p_curr + A.p_next) := by
  have hle : A.p_curr ≤ A.p_next := A.h_lt.le
  conv_lhs => rw [← Nat.add_sub_of_le hle]
  rw [ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters.add_sq_sub_sq_eq_mul,
    Nat.add_sub_of_le hle]

theorem gap_ge_four_expands_square_segment
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    (h_gap : 4 ≤ A.p_next - A.p_curr) :
    4 * (A.p_curr + A.p_next) ≤ A.p_next * A.p_next - A.p_curr * A.p_curr := by
  rw [prime_gap_square_onset_wave_sum_identity]
  exact Nat.mul_le_mul_right _ h_gap

/-- **Clamped Fibonacci–Lucas Pocket Interleaving (`F_n < L_{n-1} < F_{n+1} < L_n` for `4 ≤ n`, `R14`):** -/
theorem fib_lucas_clamped_pocket_bounds {n : ℕ} (hn4 : 4 ≤ n) :
    FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec n <
      FlickerWaveform.Evolution.LucasLimiters.lucasExec (n - 1) ∧
    FlickerWaveform.Evolution.LucasLimiters.lucasExec (n - 1) <
      FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec (n + 1) ∧
    FlickerWaveform.Evolution.FibonacciGearTransitions.fibExec (n + 1) <
      FlickerWaveform.Evolution.LucasLimiters.lucasExec n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn4
  have hsub : 4 + k - 1 = (k + 2) + 1 := Nat.sub_eq_of_eq_add (by ring)
  have hn_eq : 4 + k = (k + 3) + 1 := by ring
  have hn1_eq : 4 + k + 1 = (k + 3) + 2 := by ring
  have hL_prev : lucasExec (4 + k - 1) = fibExec (k + 2) + fibExec (4 + k) := by
    rw [hsub, lucasExec_eq_fib_add (k + 2), show k + 2 + 2 = 4 + k by ring]
  have hL_curr : lucasExec (4 + k) = fibExec (k + 3) + fibExec (4 + k + 1) := by
    rw [hn_eq, lucasExec_eq_fib_add (k + 3), ← hn_eq, show (k + 3) + 2 = 4 + k + 1 by ring]
  have hF_next : fibExec (4 + k + 1) = fibExec (k + 3) + fibExec (4 + k) := by
    rw [hn1_eq, show fibExec ((k + 3) + 2) = fibExec (k + 3) + fibExec ((k + 3) + 1) from rfl, ← hn_eq]
  have hF_k3 : fibExec (k + 3) = fibExec (k + 1) + fibExec (k + 2) := by
    rw [show k + 3 = (k + 1) + 2 by ring]; rfl
  have hp1 : 1 ≤ fibExec (k + 1) := fibExec_pos_of_pos (by linarith)
  have hp2 : 1 ≤ fibExec (k + 2) := fibExec_pos_of_pos (by linarith)
  have hp3 : 1 ≤ fibExec (k + 3) := fibExec_pos_of_pos (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
