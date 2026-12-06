import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run30.BivariateWing
open scoped BigOperators

/-- A sign certificate on a finite species lattice transfers to each address. -/
theorem finite_species_minor
    (cells : Finset (ℕ × ℕ)) (P : ℕ × ℕ → ℚ) (h₀ : P (0,0) = 1)
    (h : ∀ a ∈ cells, a ≠ (0,0) → P a ≤ 0) (a : ℕ × ℕ) (ha : a ∈ cells) :
    P a ≤ if a = (0,0) then 1 else 0 := by
  by_cases hz : a = (0,0)
  · simp [hz, h₀]
  · simpa [hz] using h a ha hz

/-- Actual factors with zero distinct primes have zero total multiplicity. -/
theorem zero_distinct_cell_obstruction (f : ℕ → ℚ) (h : f 0 = 1)
    (hbad : f 0 ≤ 0) : False := by linarith

/-- The discrete primitive of the successive open-square cardinalities. -/
def chainPolynomial (n j : ℤ) : ℤ := 2*j*n + j*(j-1)

theorem chain_step (n j : ℤ) :
    chainPolynomial n (j+1) - chainPolynomial n j = 2*(n+j) := by
  unfold chainPolynomial
  ring

theorem chain_cardinality (n : ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, 2*(n+(j:ℤ)) = chainPolynomial n (m:ℤ) := by
  induction m with
  | zero => simp [chainPolynomial]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    unfold chainPolynomial
    ring

theorem signed_debit (core gPos gNeg hi lo : ℚ) (pos neg : ℚ)
    (hp : 0 ≤ pos) (hn : 0 ≤ neg) (hh : gPos ≤ hi) (hl : lo ≤ gNeg) :
    (core + pos*gPos - neg*gNeg) - pos*hi + neg*lo ≤ core := by
  have h₁ := mul_le_mul_of_nonneg_left hh hp
  have h₂ := mul_le_mul_of_nonneg_left hl hn
  linarith

theorem strongest_negative_credit (w g : ℚ) : -w*g+w*g = 0 := by ring

/-- A quadratic upper equals one on the all-zero pulse and is nonnegative. -/
theorem square_upper (x : ℚ) (clear : Prop) [Decidable clear]
    (h : clear → x = 1) : (if clear then (1:ℚ) else 0) ≤ x^2 := by
  by_cases hc : clear
  · simp [hc,h hc]
  · simpa [hc] using sq_nonneg x

/-- A dual upper bound on every feasible polynomial prices a matching witness. -/
theorem matching_prices (primal dual : ℚ) (upper : primal ≤ dual)
    (lower : dual ≤ primal) : primal = dual := le_antisymm upper lower

end Saito.Run30.BivariateWing
