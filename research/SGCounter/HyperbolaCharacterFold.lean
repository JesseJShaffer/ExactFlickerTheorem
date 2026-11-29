module

public import RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.ExactFlickerEpsteinSiegelPositivityBridge

@[expose] public section

/-- Each side of the ordered divisor hyperbola reads the entire Epstein coefficient.
The diagonal, when present, contributes twice its character value to this sum. -/
theorem epsteinDivisorSum_doubled_fold (χ : ℤ → ℤ) (n : ℕ) :
    ∑ a ∈ n.divisorsAntidiagonal, (χ (a.1 : ℤ) + χ (a.2 : ℤ)) =
      2 * epsteinDivisorSum χ n := by
  rw [Finset.sum_add_distrib, two_mul, epsteinDivisorSum]
  exact congrArg₂ (· + ·)
    (Nat.sum_divisorsAntidiagonal (fun d _ => χ (d : ℤ)))
    (Nat.sum_divisorsAntidiagonal' (fun _ u => χ (u : ℤ)))

/-- When the target has character value −1, every physical divisor and its
complement carry opposite unit signs. This also excludes every diagonal row. -/
theorem hyperbola_pair_of_character_neg_one {χ : ℤ → ℤ} (hχ : QuadMultCharZ χ)
    {d u n : ℕ} (hdu : d * u = n) (hn : χ (n : ℤ) = -1) :
    χ (d : ℤ) + χ (u : ℤ) = 0 ∧ d ≠ u := by
  have hsign : χ (d : ℤ) * χ (u : ℤ) = -1 := by
    rw [← hχ.map_mul, hdu, hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hsign with ⟨hd, hu⟩ | ⟨hd, hu⟩ <;>
    exact ⟨by omega, fun h => by subst u; omega⟩

/-- Pointwise cancellation over the full divisor hyperbola forces exact Epstein extinction. -/
theorem epsteinDivisorSum_zero_of_character_neg_one {χ : ℤ → ℤ} (hχ : QuadMultCharZ χ)
    {n : ℕ} (hn : χ (n : ℤ) = -1) : epsteinDivisorSum χ n = 0 := by
  have hzero : ∑ a ∈ n.divisorsAntidiagonal, (χ (a.1 : ℤ) + χ (a.2 : ℤ)) = 0 :=
    Finset.sum_eq_zero fun a ha =>
      (hyperbola_pair_of_character_neg_one hχ (Nat.mem_divisorsAntidiagonal.mp ha).1 hn).1
  rw [epsteinDivisorSum_doubled_fold] at hzero
  omega

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SGCounter
