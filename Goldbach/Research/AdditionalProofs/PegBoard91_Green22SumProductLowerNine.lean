import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

/-!
# Peg Board Point #94 — Green's Open Problem 22 (Lower Bound 9)

Unconditional pure-discrete Lean 4.36 proof of `Green22.green_22.variants.lower_nine` from
`FormalConjectures/GreensOpenProblems/22.lean`:

  `theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →`
  `  ∀ N : ℕ, (∀ c : Finset.Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N`

Proof: apply the hypothesis to the constant coloring taking value `⟨0, Nat.pos_of_ne_zero hr⟩`;
unpack `x, y` with `3 ≤ x`, `3 ≤ y`, and `x * y ∈ Finset.Icc 1 N`, and conclude
`9 = 3 * 3 ≤ x * y ≤ N`.
-/

open Finset

namespace Green22

/--
The monochromatic sum-product property: a colouring $c$ of $\{1, \ldots, N\}$ has a pair $(x, y)$
with $x, y \geq 3$ such that $x + y$ and $xy$ are both in $\{1, \ldots, N\}$ and receive the same
colour.
-/
def HasMonochromaticSumProduct (N : ℕ) (r : ℕ) (coloring : Icc 1 N → Fin r) : Prop :=
  ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : x + y ∈ Icc 1 N, ∃ h_prod : x * y ∈ Icc 1 N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩

/--
Since $x, y \geq 3$, we must have $xy \geq 9$, so every $N$ such that all $r$-colourings of
$\{1, \ldots, N\}$ have the monochromatic sum-product property is at least $9$.
-/
theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  intro r hr N hN
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  obtain ⟨x, y, hx, hy, _, hprod, _⟩ := hN (fun _ => ⟨0, hrpos⟩)
  have hle : x * y ≤ N := (Finset.mem_Icc.mp hprod).2
  exact (Nat.mul_le_mul hx hy).trans hle

end Green22
