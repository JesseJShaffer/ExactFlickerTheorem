import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Order
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Saito.Run30.SupportedBand

/-- Summing the actual weighted budgets makes a transfer within one band irrelevant. -/
theorem band_budget {ι : Type*} (bands : Finset ι) (cost capacity : ι → ℚ)
    (C : ℚ) (h : ∀ j ∈ bands, cost j ≤ C * capacity j) :
    (∑ j ∈ bands, cost j) ≤ C * ∑ j ∈ bands, capacity j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem positive_target {ι : Type*} (bands : Finset ι) (cost cap : ι → ℚ)
    (C B R P ell : ℚ) (h : ∀ j ∈ bands, cost j ≤ C * cap j)
    (hs : 0 ≤ R) (hp : 0 ≤ P) (balance : P*ell+(∑ j ∈ bands, cost j)=B+R)
    (gap : C*(∑ j ∈ bands, cap j)<B) : 0 < P := by
  by_contra a
  have hz : P = 0 := le_antisymm (le_of_not_gt a) hp
  rw [hz, zero_mul, zero_add] at balance
  linarith [band_budget bands cost cap C h]

/-- The head radical is a divisor of its generating positive integer. -/
theorem radical_bound (r m U : ℕ) (hr : r ∣ m) (hm : 0 < m) (hu : m ≤ U) :
    r ≤ U := (Nat.le_of_dvd hm hr).trans hu

/-- A finite prime-power row has the same total before and after per-address
    contributions are gathered into their prime-power columns. -/
theorem prime_power_sum {ι κ : Type*} (s : Finset ι) (powers : Finset κ)
    (charge : ι → κ → ℚ) :
    (∑ i ∈ s, ∑ e ∈ powers, charge i e) = ∑ e ∈ powers, ∑ i ∈ s, charge i e :=
  Finset.sum_comm

end Saito.Run30.SupportedBand
