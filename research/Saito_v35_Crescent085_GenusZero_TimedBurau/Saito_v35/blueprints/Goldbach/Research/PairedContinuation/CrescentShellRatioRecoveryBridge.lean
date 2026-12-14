module

public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentShellRatioRecoveryBridge
@[expose] public section

theorem shell_ratio_cross_bracket (N d c : ℚ) (hd : 0 < d) (hdN : d ≤ N)
    (hlo : N ^ 2 < d * c) (hhi : d * c ≤ N ^ 2 + 2 * N) :
    d ^ 2 * c ≤ (N ^ 2 + 2 * N) * d ∧
      (N ^ 2 + 2 * N) * d < (d + 1) ^ 2 * c := by
  have hN : 0 ≤ N := le_trans hd.le hdN
  have hcmp : (N + 1) * d ≤ N * (d + 1) := by nlinarith
  have ha : 0 ≤ (N + 1) * d := by positivity
  have hb : 0 ≤ N * (d + 1) := by positivity
  have hsq : ((N + 1) * d) ^ 2 ≤ (N * (d + 1)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcmp) (add_nonneg ha hb)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hhi hd.le]
  · apply (mul_lt_mul_right hd).mp
    calc
      (N ^ 2 + 2 * N) * d * d ≤ ((N + 1) * d) ^ 2 := by
        nlinarith [sq_nonneg d]
      _ ≤ (N * (d + 1)) ^ 2 := hsq
      _ = N ^ 2 * (d + 1) ^ 2 := by ring
      _ < (d * c) * (d + 1) ^ 2 := mul_lt_mul_of_pos_right hlo (by positivity)
      _ = ((d + 1) ^ 2 * c) * d := by ring

-- Exact mathematical identity: natural cross bracket, no rational carrier.
theorem shell_ratio_cross_bracket_nat (N d c : ℕ) (hd : 0 < d) (hdN : d ≤ N)
    (hlo : N ^ 2 < d * c) (hhi : d * c ≤ N ^ 2 + 2 * N) :
    d ^ 2 * c ≤ (N ^ 2 + 2 * N) * d ∧
      (N ^ 2 + 2 * N) * d < (d + 1) ^ 2 * c := by
  have hcmp : (N + 1) * d ≤ N * (d + 1) := by nlinarith
  have hsq : ((N + 1) * d) ^ 2 ≤ (N * (d + 1)) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hcmp hcmp
  constructor
  · nlinarith [Nat.mul_le_mul_right d hhi]
  · apply (mul_lt_mul_right hd).mp
    calc
      (N ^ 2 + 2 * N) * d * d ≤ ((N + 1) * d) ^ 2 := by nlinarith
      _ ≤ (N * (d + 1)) ^ 2 := hsq
      _ = N ^ 2 * (d + 1) ^ 2 := by ring
      _ < (d * c) * (d + 1) ^ 2 := mul_lt_mul_of_pos_right hlo (by positivity)
      _ = ((d + 1) ^ 2 * c) * d := by ring

theorem adjacent_band_positive_balance_nat (d e : ℕ) :
    (d + 1) ^ 2 * ((d + e) ^ 2 + 1) =
      d ^ 2 * ((d + e) ^ 2 + 2 * (d + e)) +
      2 * (d + e) * d * e + (d + e) ^ 2 + (d + 1) ^ 2 := by ring

-- Direct #171 invariant transport; no replacement prime generator.
theorem generated_bank_state_weld (n : ℕ) :
    ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion.StageInvariant n
      (ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion.generatedStage n) :=
  ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion.generatedStage_invariant n

theorem adjacent_band_gap_identity (N d : ℚ) :
    (d + 1) ^ 2 * (N ^ 2 + 1) - d ^ 2 * (N ^ 2 + 2 * N) =
      2 * N * d * (N - d) + N ^ 2 + (d + 1) ^ 2 := by ring

theorem bilateral_reflection_numerator (E x : ℤ) : E - 2 * (E - x) = -(E - 2 * x) := by ring

theorem bilateral_step_numerator (E x a : ℤ) :
    E + 2 - 2 * (x + a) = E - 2 * x + 2 - 2 * a := by ring

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentShellRatioRecoveryBridge
