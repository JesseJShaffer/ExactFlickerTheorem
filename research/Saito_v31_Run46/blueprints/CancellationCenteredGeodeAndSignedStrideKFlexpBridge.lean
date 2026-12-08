module

public import Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace ExactFlickerTheorem.Run46.CancellationCenteredGeode
open scoped BigOperators
@[expose] public section

/-- The positive geometric difference factor. -/
theorem geometric_face_factor (S : ℚ) (k : ℕ) :
    (S - 1) * (∑ j ∈ Finset.range k, S ^ j) = S ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Algebraic receiver after the geometric difference factor is collected.
The generating-series producer and its branch witness are separate. -/
theorem geode_division_receiver (G H : ℚ) (h : (1 - H) * G = 1) :
    G = 1 + G * H := by linarith

theorem hidden_geode_at_cancellation (G M : ℚ) (hd : 1 - M ≠ 0)
    (h : (1 - M) * G = 1) : G = 1 / (1 - M) := by
  apply (eq_div_iff hd).2
  calc G * (1 - M) = (1 - M) * G := mul_comm _ _
    _ = 1 := h

/-- Cleared cubic chart; remains meaningful at zero residual. -/
theorem centered_cubic_cleared (t₂ t₃ w : ℚ) :
    let T := t₂ + t₃
    let d := 1 - 2 * t₂ - 3 * t₃
    T * w * d ^ 2 - t₂ * (d + T * w) ^ 2 * d - t₃ * (d + T * w) ^ 3 =
      T * ((w - 1) * d ^ 3 - (t₂ + 3 * t₃) * T * w ^ 2 * d - t₃ * T ^ 2 * w ^ 3) := by
  dsimp; ring

/-- Cleared signed stride product includes the factor b. -/
def signedStrideKFlexp (H b D : ℤ) (F : ℕ) : ℤ :=
  b * ∏ j ∈ Finset.range (F - 1), (H + b - ((j : ℤ) + 1) * D)

theorem signedStrideKFlexp_one (H b D : ℤ) : signedStrideKFlexp H b D 1 = b := by
  simp [signedStrideKFlexp]

theorem signedStrideKFlexp_step (H b D : ℤ) (F : ℕ) :
    signedStrideKFlexp H b D (F + 2) =
      signedStrideKFlexp H b D (F + 1) * (H + b - ((F : ℤ) + 1) * D) := by
  simp only [signedStrideKFlexp, Nat.add_sub_cancel, show F + 2 - 1 = F + 1 by
    rw [show F + 2 = (F + 1) + 1 by ring, Nat.add_sub_cancel], Finset.prod_range_succ]
  ring

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
  (risingProd factorial_mul_risingProd)

/-- Cleared Tutrank multiplier, with a=M+r-1. -/
theorem tutrank_unary_factor (a u : ℕ) :
    a.factorial * risingProd a u = (a + u).factorial :=
  factorial_mul_risingProd a u

end ExactFlickerTheorem.Run46.CancellationCenteredGeode
