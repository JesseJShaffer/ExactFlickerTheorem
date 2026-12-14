module

public import RiemannHypothesis.Research.ColtonClosure.ColtonFinitePrefix
public import RiemannHypothesis.Research.ColtonClosure.ColtonIntervalCover

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- The analytic part keeps every single-square terminal in reserve. -/
theorem colton_large_tail (n : ℕ) (h : 1053070 ≤ n) :
    n.primeCounting ≤ 2 * countRefactorableNat n :=
  (Nat.le_add_right _ (2 * (∑ d ∈ cores3.keys,
    ((n/d).sqrt.primesLE \ (gpfOf d).primesLE).card))).trans
      (colton_tail_with_square_saving n h)

/-- The integer certificate and the logarithmic cover meet at a closed endpoint. -/
theorem colton_unconditional_tail_from_one_million :
    ∀ n : ℕ, 1000000 ≤ n → Nat.primeCounting n ≤ 2 * countRefactorableNat n := by
  intro n _
  exact (le_total n 1053070).elim (colton_prefix_1053070 n) (colton_large_tail n)

end
end
end ExactFlickerTheorem.Research.PegBoard
