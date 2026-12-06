import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Saito.TwinPolignac.Gilbreath

abbrev Row := ℕ → ℤ
def nextRow (r : Row) (j : ℕ) : ℤ := |r (j+1) - r j|
def iterDiff : ℕ → Row → Row
  | 0, r => r
  | k+1, r => iterDiff k (nextRow r)

theorem zero_two_step_preserves_barrier (r : Row) {L : ℕ} (hL : 1 ≤ L)
    (h : r 0 = 1) (ht : ∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) :
    nextRow r 0 = 1 ∧ ∀ j, 1 ≤ j → j < L → nextRow r j = 0 ∨ nextRow r j = 2 := by
  constructor
  · rcases ht 1 le_rfl hL with a | a <;> norm_num [nextRow,h,a]
  · intro j hj hjL
    rcases ht j hj hjL.le with a | a <;>
      rcases ht (j+1) (by linarith) hjL with b | b <;> norm_num [nextRow,a,b]

theorem zero_two_barrier_induction (k : ℕ) :
    ∀ (r : Row) (L : ℕ), k ≤ L → r 0 = 1 →
    (∀ j, 1 ≤ j → j ≤ L → r j = 0 ∨ r j = 2) → iterDiff k r 0 = 1 := by
  induction k with
  | zero => intro r L hk h _; exact h
  | succ k ih =>
    intro r L hk h ht
    cases L with
    | zero => exact False.elim ((not_lt_of_ge hk) (Nat.zero_lt_succ k))
    | succ l =>
      have step := zero_two_step_preserves_barrier r (L := l+1) (by linarith) h ht
      exact ih _ l (Nat.le_of_succ_le_succ hk) step.1
        (fun j hj hl => step.2 j hj (Nat.lt_succ_of_le hl))

theorem causal_lightcone_invariance (k : ℕ) :
    ∀ r s : Row, (∀ j ≤ k, r j = s j) → iterDiff k r 0 = iterDiff k s 0 := by
  induction k with
  | zero => intro r s h; exact h 0 le_rfl
  | succ k ih =>
    intro r s h
    change iterDiff k (nextRow r) 0 = iterDiff k (nextRow s) 0
    apply ih
    intro j hj
    simp only [nextRow,h j (Nat.le_succ_of_le hj),h (j+1) (Nat.succ_le_succ hj)]

theorem even_tail_preserves_parity (r : Row) (h : ∃ a : ℤ, r 0 = 2*a+1)
    (ht : ∀ j, 1 ≤ j → ∃ b : ℤ, r j = 2*b) :
    (∃ a : ℤ, nextRow r 0 = 2*a+1) ∧
    (∀ j, 1 ≤ j → ∃ b : ℤ, nextRow r j = 2*b) := by
  obtain ⟨a,ha⟩ := h
  constructor
  · obtain ⟨b,hb⟩ := ht 1 le_rfl
    change ∃ t : ℤ, |r 1 - r 0| = 2*t+1
    by_cases hs : 0 ≤ r 1-r 0
    · refine ⟨b-a-1,?_⟩
      rw [abs_of_nonneg hs,hb,ha] <;> ring
    · refine ⟨a-b,?_⟩
      rw [abs_of_neg (lt_of_not_ge hs),hb,ha] <;> ring
  · intro j hj
    obtain ⟨a,ha⟩ := ht j hj
    obtain ⟨b,hb⟩ := ht (j+1) (by linarith)
    change ∃ t : ℤ, |r (j+1) - r j| = 2*t
    by_cases hs : 0 ≤ r (j+1)-r j
    · refine ⟨b-a,?_⟩
      rw [abs_of_nonneg hs,hb,ha] <;> ring
    · refine ⟨a-b,?_⟩
      rw [abs_of_neg (lt_of_not_ge hs),hb,ha] <;> ring

end Saito.TwinPolignac.Gilbreath
