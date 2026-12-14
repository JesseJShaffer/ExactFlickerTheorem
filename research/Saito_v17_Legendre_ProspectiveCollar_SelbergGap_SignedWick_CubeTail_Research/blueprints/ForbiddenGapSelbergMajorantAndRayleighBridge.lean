import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Saito.Run34.SelbergGap

theorem head_part_forbidden_gap {m h q N : ℕ} (hm : m = h*q)
    (lo : N^2 < m) (hi : m ≤ N^2+2*N) (hq : q = 1 ∨ N+1 ≤ q) :
    (q = 1 ∧ N^2 < h) ∨ (N+1 ≤ q ∧ h ≤ N) := by
  rcases hq with rfl | hq
  · exact Or.inl ⟨rfl, by simpa [hm] using lo⟩
  · refine Or.inr ⟨hq, ?_⟩
    by_contra! H
    have u := Nat.mul_le_mul (Nat.succ_le_of_lt H) hq
    nlinarith

theorem majorant_upper_valid {α ι : Type*} (S : Finset α) (I : Finset ι)
    (v : α → ℚ) (a : α → ι → ℚ) (y b : ι → ℚ)
    (hv : ∀ m ∈ S, v m ≤ ∑ i ∈ I, y i * a m i)
    (hb : ∀ i ∈ I, b i = ∑ m ∈ S, a m i) :
    ∑ m ∈ S, v m ≤ ∑ i ∈ I, y i * b i := by
  calc
    _ ≤ ∑ m ∈ S, ∑ i ∈ I, y i * a m i := Finset.sum_le_sum hv
    _ = ∑ i ∈ I, ∑ m ∈ S, y i * a m i := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi => by rw [hb i hi, Finset.mul_sum]

theorem rayleigh_positive_implies_prime_mass {T G B R C : ℚ}
    (he : T+G=B+R) (hr : 0 ≤ R) (hg : G ≤ C) (hc : C < B) : 0 < T := by
  linarith

end Saito.Run34.SelbergGap
