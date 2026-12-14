import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Saito.Run34.Collar

theorem smooth_gt_square_not_prime {s N p : ℕ} (hs : N^2 < s)
    (hp : p ≤ N) : s ≠ p := by
  intro h
  cases N <;> subst s <;> simp_all <;> nlinarith

theorem smooth_gt_square_not_semiprime {s N p q : ℕ} (hs : N^2 < s)
    (hp : p ≤ N) (hq : q ≤ N) : s ≠ p*q := by
  have h := Nat.mul_le_mul hp hq
  nlinarith

theorem shell_subset_symmetric_collar {s n c : ℚ} (hn : 0 < n)
    (hc : c < 1) (hw : 2*n ≤ (1-c)*n^2)
    (hl : n^2 < s) (hu : s ≤ n^2+2*n) :
    c*n^2 < s ∧ s ≤ (2-c)*n^2 := by
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hc) (sq_pos_of_pos hn)]
  · nlinarith

theorem collar_dual_forces_positive_target {ι : Type*} (I : Finset ι)
    (mass charge cost : ι → ℚ) (gap target : ℚ)
    (hm : ∀ i ∈ I, 0 ≤ mass i) (hd : ∀ i ∈ I, charge i ≤ cost i)
    (hb : gap ≤ ∑ i ∈ I, mass i * charge i)
    (ht : ∑ i ∈ I, mass i * cost i ≤ target) (hg : 0 < gap) :
    gap ≤ target ∧ 0 < target := by
  have h := hb.trans ((Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hd i hi) (hm i hi)).trans ht)
  exact ⟨h, hg.trans_le h⟩

end Saito.Run34.Collar
