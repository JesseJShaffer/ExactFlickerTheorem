import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run35.SharedSquareHyperbolaCouplingAndMinimaxBridge

theorem shared_square_dual_upper_sound (I J : Finset ℕ)
    (x cost price resource : ℕ → ℚ) (a : ℕ → ℕ → ℚ)
    (hx : ∀ j ∈ J, 0 ≤ x j) (hy : ∀ i ∈ I, 0 ≤ price i)
    (hc : ∀ j ∈ J, cost j ≤ ∑ i ∈ I, price i * a i j)
    (hr : ∀ i ∈ I, (∑ j ∈ J, a i j * x j) ≤ resource i) :
    (∑ j ∈ J, cost j*x j) ≤ ∑ i ∈ I, price i*resource i := by
  calc
    _ ≤ ∑ j ∈ J, (∑ i ∈ I, price i*a i j)*x j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hc j hj) (hx j hj)
    _ = ∑ i ∈ I, ∑ j ∈ J, price i*(a i j*x j) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = ∑ i ∈ I, price i*(∑ j ∈ J, a i j*x j) := by simp_rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hr i hi) (hy i hi)

theorem adaptive_gram_cut_nonnegative_valid (I : Finset ℕ) (v : ℕ → ℚ)
    (spent cap : ℚ) (h : cap-spent=∑ i ∈ I, (v i)^2) : spent ≤ cap := by
  have hv : 0 ≤ ∑ i ∈ I, (v i)^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  linarith

theorem minimax_ratio_exceeds_one_forces_prime_mass {P G B S lo hi : ℚ}
    (he : B=P+G+S) (hs : S ≤ 0) (hg : G ≤ hi) (hb : lo ≤ B)
    (gap : hi < lo) : 0 < P := by linarith

theorem uniform_minorant_avoids_parallelogram_defect (a b c x y u v : ℚ) :
    let Q := fun (i j : ℚ) => a*i^2+2*b*i*j+c*j^2
    Q (x+u) (y+v) + Q (x-u) (y-v) = 2*Q x y+2*Q u v := by
  dsimp
  ring

end Saito.Run35.SharedSquareHyperbolaCouplingAndMinimaxBridge
