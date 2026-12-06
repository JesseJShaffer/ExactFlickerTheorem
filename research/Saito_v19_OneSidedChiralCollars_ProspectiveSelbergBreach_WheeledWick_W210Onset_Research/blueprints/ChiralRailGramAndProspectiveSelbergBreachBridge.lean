import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Order
import Mathlib.Tactic.Linarith

namespace Saito.Run36.ChiralSelberg

theorem chiral_rail_gram_decomposition_upper_valid {ι : Type*}
    (R : Finset ι) (G C : ι → ℚ) (h : ∀ i ∈ R, G i ≤ C i) :
    ∑ i ∈ R, G i ≤ ∑ i ∈ R, C i := Finset.sum_le_sum h

theorem prospective_chiral_breach_forces_positive_prime_mass {P G S B C : ℚ}
    (hb : C < B) (hB : B ≤ P+G+S) (hs : S ≤ 0) (hg : G ≤ C) : 0 < P := by
  linarith

theorem two_by_two_ablation_monotone_tightening {α : Type*}
    (old new : Set α) (cost : α → ℚ) {x y : α}
    (h : new ⊆ old) (hy : y ∈ new) (ho : ∀ t ∈ old, cost x ≤ cost t) :
    cost x ≤ cost y := ho y (h hy)

theorem strict_raw_horizon_guard_monotonicity {d M Q : ℕ}
    (hm : 1 ≤ M) (h : d*M ≤ Q) : d ≤ Q :=
  le_trans (by simpa using Nat.mul_le_mul_left d hm) h

end Saito.Run36.ChiralSelberg
