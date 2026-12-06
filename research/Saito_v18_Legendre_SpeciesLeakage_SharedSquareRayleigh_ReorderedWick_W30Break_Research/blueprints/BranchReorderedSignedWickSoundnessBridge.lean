import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

namespace Saito.Run35.BranchReorderedSignedWickSoundnessBridge

theorem reordered_signed_branch_indicator_le (I : Finset ℕ) (σ : ℕ ≃ ℕ)
    (branch upper : ℕ → ℚ) (parent whole rough : ℚ)
    (hp : parent ≤ whole) (hb : ∀ i ∈ I, branch (σ i) ≤ upper (σ i))
    (partition : whole = rough + ∑ i ∈ I, branch (σ i)) :
    parent - (∑ i ∈ I, upper (σ i)) ≤ rough := by
  have h := Finset.sum_le_sum hb
  linarith

theorem wheeled_coprime_rail_preserves_lower_bound (S : Finset ℕ)
    (lower rough weight : ℕ → ℚ) (hw : ∀ m ∈ S, 0 ≤ weight m)
    (h : ∀ m ∈ S, lower m ≤ rough m) :
    (∑ m ∈ S, weight m*lower m) ≤ ∑ m ∈ S, weight m*rough m :=
  Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h m hm) (hw m hm)

theorem cube_threshold_excludes_omega_ge_three {u z p q r : ℕ}
    (hu : u < z^3) (hp : z ≤ p) (hq : z ≤ q) (hr : z ≤ r) :
    u < p*q*r := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr
  exact lt_of_lt_of_le hu (by simpa only [pow_succ, pow_zero, one_mul] using h)

theorem species_aware_richert_chen_prime_floor {L P T cap : ℚ}
    (hL : L ≤ P+T) (hT : T ≤ cap) : L-cap ≤ P := by linarith

end Saito.Run35.BranchReorderedSignedWickSoundnessBridge
