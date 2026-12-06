import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run34.Hyperbolic

theorem secant (A B S H : ℚ) (ha : 0 < A) (hb : 0 < B) :
    0 < A*B/(A^2*B^2+S^2*H^2) :=
  div_pos (mul_pos ha hb) (add_pos_of_pos_of_nonneg
    (mul_pos (pow_pos ha 2) (pow_pos hb 2)) (mul_nonneg (sq_nonneg S) (sq_nonneg H)))

theorem usinh_sector (A B S H q : ℚ) (h : |q| ≤ 1) (he : S*H=q*(A*B)) :
    0 ≤ A^2*B^2-S^2*H^2 := by
  have hq := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (show 0 ≤ 1+q by linarith [(abs_le.mp h).1])
  have hprod : 0 ≤ (1-q^2)*(A*B)^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  calc
    0 ≤ (1-q^2)*(A*B)^2 := hprod
    _ = (A*B)^2-(q*(A*B))^2 := by ring
    _ = A^2*B^2-S^2*H^2 := by rw [← he]; ring

theorem cone_add (u v a b : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*u+b*v :=
  add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)

theorem split_budget (b s : ℚ) (hs : 0 ≤ s) : b-2*s ≤ b-s := by linarith

theorem model_margin (w b s : ℚ) (hs : 0 ≤ s) : w-(b-s) ≤ w-(b-2*s) := by linarith

end Saito.Run34.Hyperbolic
