import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Saito.Run31.SpeciesDual

theorem weighted_cap {ι : Type*} (s : Finset ι) (g h w : ι → ℚ) (C : ℚ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hb : ∀ j ∈ s, g j ≤ C * h j) :
    (∑ j ∈ s, w j * g j) ≤ C * ∑ j ∈ s, w j * h j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc w j * g j ≤ w j * (C * h j) := mul_le_mul_of_nonneg_left (hb j hj) (hw j hj)
       _ = C * (w j * h j) := by ring

theorem two_cap_lower {ι : Type*} (p s : Finset ι) (g h w : ι → ℚ)
    (y cp co : ℚ) (hp : ∀ j ∈ p, 0 ≤ w j) (hs : ∀ j ∈ s, 0 ≤ w j)
    (bp : ∀ j ∈ p, g j ≤ cp * h j) (bs : ∀ j ∈ s, g j ≤ co * h j)
    (hy : y ≤ (∑ j ∈ p, w j * g j) + ∑ j ∈ s, w j * g j)
    (pos : 0 < ∑ j ∈ p, w j * h j) :
    (y - co * (∑ j ∈ s, w j * h j)) / (∑ j ∈ p, w j * h j) ≤ cp := by
  apply (div_le_iff₀ pos).mpr
  linarith [weighted_cap p g h w cp hp bp, weighted_cap s g h w co hs bs]

/-- Shift both exponent bounds up one to cover also zero prime addresses. -/
theorem ceiling_scaled {L T : ℚ} (P : ℕ) (hL : 1 < L) (hT : 1 ≤ T) (hTL : T < L) :
    L ^ P < L ^ (P+1) / T ∧ L ^ (P+1) / T ≤ L ^ (P+1) := by
  have pos : 0 < T := by linarith
  have posL : 0 < L := by linarith
  have pp : 0 < L ^ P := pow_pos posL _
  constructor
  · apply (lt_div_iff₀ pos).mpr
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left hTL pp
  · apply (div_le_iff₀ pos).mpr
    exact le_mul_of_one_le_right (le_of_lt (pow_pos posL _)) hT

theorem square_shell_ceiling (N P : ℕ) (T : ℚ) (hN : 2 ≤ N)
    (hT : 1 ≤ T) (hTL : T < (N : ℚ)^2) :
    ((N : ℚ)^2)^P < ((N : ℚ)^2)^(P+1)/T ∧
      ((N : ℚ)^2)^(P+1)/T ≤ ((N : ℚ)^2)^(P+1) := by
  have hn : (2 : ℚ) ≤ N := by exact_mod_cast hN
  apply ceiling_scaled P _ hT hTL
  nlinarith

end Saito.Run31.SpeciesDual
