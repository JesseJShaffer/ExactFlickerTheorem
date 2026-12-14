import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace Saito.Run29.Hybrid

/-- Common positive denominators can be cleared in directed endpoint certificates. -/
theorem mixed_price_bound {ι : Type*} (s : Finset ι) (x cap r slack : ι → ℤ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, x i ≤ cap i)
    (hr : ∀ i ∈ s, r i ≤ slack i) (hs : ∀ i ∈ s, 0 ≤ slack i) :
    (∑ i ∈ s, x i*r i) ≤ ∑ i ∈ s, cap i*slack i := by
  apply Finset.sum_le_sum
  intro i hi
  exact (mul_le_mul_of_nonneg_left (hr i hi) (hx i hi)).trans
    (mul_le_mul_of_nonneg_right (hc i hi) (hs i hi))

/-- The moment equations price occupied smooth atoms at a nonnegative total.
    The remaining budget must then fit the target and capped mixed charge. -/
theorem target_positive {ι : Type*} (s : Finset ι) (x cap r slack : ι → ℤ)
    (b priced smooth target targetPrice : ℤ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, x i ≤ cap i)
    (hr : ∀ i ∈ s, r i ≤ slack i) (hs : ∀ i ∈ s, 0 ≤ slack i)
    (balance : b = priced - smooth + target*targetPrice + ∑ i ∈ s, x i*r i)
    (hsm : 0 ≤ smooth) (hp : 0 ≤ target)
    (cost : priced + (∑ i ∈ s, cap i*slack i) < b) : 0 < target := by
  by_contra bad
  have hz : target = 0 := le_antisymm (le_of_not_gt bad) hp
  rw [hz, zero_mul, add_zero] at balance
  linarith [mixed_price_bound s x cap r slack hx hc hr hs]

end Saito.Run29.Hybrid
