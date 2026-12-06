import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Saito.Run29.ConservedTail

def bankEnd (n w : ℕ) : ℕ := (n*n+2*n)/((w+1)*(w+1))

theorem dyadic_bank_exact : bankEnd 20000000 65536 = 93129 := by
  norm_num [bankEnd]

theorem dyadic_bank_below (b : ℕ) (hb : b ≤ bankEnd 20000000 65536) :
    b < 307*307 := by
  rw [dyadic_bank_exact] at hb
  exact lt_of_le_of_lt hb (by norm_num)

theorem dyadic_population_scale : 65536^3 < (20000000:ℕ)^2 := by
  norm_num

/-- Each priced incidence has a unique physical multiplier. -/
def headScore {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) : ℤ :=
  ∑ x ∈ s, if j x ≤ W then price x else 0

def tailScore {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) : ℤ :=
  ∑ x ∈ s, if W < j x then price x else 0

theorem head_add_tail {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ) (W : ℕ) :
    headScore s j price W + tailScore s j price W = ∑ x ∈ s, price x := by
  unfold headScore tailScore
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : j x ≤ W
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem unchanged_total {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℤ)
    (v w : ℕ) :
    headScore s j price v + tailScore s j price v =
    headScore s j price w + tailScore s j price w := by
  rw [head_add_tail, head_add_tail]

/-- The three ejected raw incidence predicates distinguish the old multiplier
    cap, the old prime-owner cap and the intersection. -/
theorem raw_cut_disjunction (q j W : ℕ) (h : ¬(W < j ∧ W < q)) :
    (j ≤ W ∧ W < q) ∨ (W < j ∧ q ≤ W) ∨ (j ≤ W ∧ q ≤ W) := by
  by_cases hj : W < j
  · exact Or.inr (Or.inl ⟨hj, Nat.le_of_not_gt (fun hq => h ⟨hj,hq⟩)⟩)
  · by_cases hq : W < q
    · exact Or.inl ⟨Nat.le_of_not_gt hj,hq⟩
    · exact Or.inr (Or.inr ⟨Nat.le_of_not_gt hj,Nat.le_of_not_gt hq⟩)

end Saito.Run29.ConservedTail
