import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Saito.Run33.Selberg

def amplitude (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) : ℚ :=
  ∑ r ∈ s, if r ∣ m then w r else 0

def mass (b : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) : ℚ :=
  if m.Coprime b then amplitude s w m ^ 2 else 0

theorem square_weight_nonneg (b : ℕ) (s : Finset ℕ) (w : ℕ → ℚ) (m : ℕ) :
    0 ≤ mass b s w m := by
  unfold mass
  split
  · exact sq_nonneg _
  · exact le_rfl

theorem prime_weight_one (b z p : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hp : p.Prime) (hz : z < p) (hr : p.Coprime b)
    (hb : ∀ j ∈ s, j ≤ z) (h1 : 1 ∈ s) (hw : w 1 = 1) :
    mass b s w p = 1 := by
  have h : amplitude s w p = 1 := by
    unfold amplitude
    rw [Finset.sum_eq_single 1]
    · simp [hw]
    · intro j hj hne
      have hnp : ¬ j ∣ p := fun hd =>
        ((Nat.dvd_prime hp).mp hd).elim hne
          (fun e => (Nat.ne_of_lt (lt_of_le_of_lt (hb j hj) hz)) e)
      simp [hnp]
    · intro h
      exact (h h1).elim
  simp [mass, hr, h]

theorem coprime_cancel (r d q : ℕ) (hr : r.Coprime q) :
    r ∣ d*q ↔ r ∣ d := by
  constructor
  · intro hdq
    obtain ⟨i, j, hi, hj, h⟩ := Nat.dvd_mul.mp hdq
    have hji : j ∣ r := by
      rw [← h]
      exact ⟨i, Nat.mul_comm i j⟩
    have hdiv : j ∣ 1 := by
      have he : Nat.gcd r q = 1 := hr
      rw [← he]
      exact Nat.dvd_gcd hji hj
    have hjo : j = 1 := Nat.dvd_one.mp hdiv
    simpa [← h, hjo] using hi
  · intro hd
    exact dvd_trans hd (show d ∣ d*q from ⟨q, rfl⟩)

theorem mixed_weight (b d q : ℕ) (s : Finset ℕ) (w : ℕ → ℚ)
    (hq : q.Coprime b) (hr : ∀ j ∈ s, j.Coprime q) :
    mass b s w (d*q) = mass b s w d := by
  have ha : amplitude s w (d*q) = amplitude s w d := by
    unfold amplitude
    apply Finset.sum_congr rfl
    intro j hj
    rw [coprime_cancel j d q (hr j hj)]
  simp [mass, Nat.coprime_mul_iff_left, hq, ha]

theorem conservative_debit (budget charge upper : ℚ) (h : charge ≤ upper) :
    budget - upper ≤ budget - charge :=
  sub_le_sub_left h budget

end Saito.Run33.Selberg
