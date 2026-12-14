module

public import Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Run46.ManeGraded
open scoped BigOperators
@[expose] public section

/-- Grade aggregation in an arbitrary finite index type with computable equality.
Retain the original marks in the source carrier until the readout is specified. -/
theorem grade_readout {ι κ : Type} [DecidableEq κ] (I : Finset ι) (H : Finset κ)
    (grade : ι → κ) (w : ι → ℚ) (f : κ → ℚ)
    (cover : ∀ i ∈ I, grade i ∈ H) :
    (∑ i ∈ I, w i * f (grade i)) =
      ∑ h ∈ H, (∑ i ∈ I, if grade i = h then w i else 0) * f h := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  -- Work pointwise by extracting the uniquely marked summand.
  rw [Finset.sum_eq_single (grade i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn; exact (hn (cover i hi)).elim

/-- Face, edge, and vertex grades before projection. -/
theorem euler_grades (F M : ℤ) : (2 + M - F) - (1 + M) + F = 1 := by ring

/-- Residual estimate from a certified Lipschitz producer. -/
theorem contraction_residual (x s fx ρ : ℚ) (hρ : ρ < 1)
    (hlip : |fx - s| ≤ ρ * |x - s|) :
    |x - s| ≤ |x - fx| / (1 - ρ) := by
  have ht : |x - s| ≤ |x - fx| + |fx - s| := abs_sub_le _ _ _
  apply (le_div_iff₀ (sub_pos.mpr hρ)).2
  linarith

/-- Perturbation estimate once both guarded branches and the coefficient debit
have been supplied by their respective producers. -/
theorem contraction_perturbation (x y z ρ B : ℚ) (hρ : ρ < 1)
    (h1 : |x - z| ≤ B) (h2 : |z - y| ≤ ρ * |x - y|) :
    |x - y| ≤ B / (1 - ρ) := by
  have ht : |x - y| ≤ |x - z| + |z - y| := abs_sub_le _ _ _
  apply (le_div_iff₀ (sub_pos.mpr hρ)).2
  linarith

/-- The positive fifth-root branch is represented by x/2, not an unmarked root. -/
theorem reciprocal_quintic_chart (x : ℚ) (hx : x ^ 5 + x = 32) :
    (x / 2) ^ 5 = 1 - (x / 2) / 16 := by
  linarith only [hx, show (x / 2) ^ 5 = x ^ 5 / 32 by ring]

end ExactFlickerTheorem.Run46.ManeGraded
