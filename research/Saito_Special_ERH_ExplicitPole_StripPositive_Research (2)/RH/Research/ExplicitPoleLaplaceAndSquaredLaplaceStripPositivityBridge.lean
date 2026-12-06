import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Saito.Run32.Strip

theorem x_sq_bound (x : ℚ) (hx : |x| ≤ 1/2) : x^2 ≤ 1/4 := by
  have h1 : 0 ≤ (1:ℚ)/2 + x := by linarith [(abs_le.mp hx).1]
  nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hx).2) h1]

theorem laplace_numerator (a x t : ℚ) (ha : 1/2 < a)
    (hx : |x| ≤ 1/2) : 0 < a^2 - x^2 + t^2 := by
  have h : 0 < (a-1/2)*(a+1/2) := mul_pos (by linarith) (by linarith)
  nlinarith [x_sq_bound x hx, sq_nonneg t]

theorem squared_gap (a x t : ℚ) (ha : 1/2 < a^2)
    (hx : |x| ≤ 1/2) : 0 < a^2-x^2+t^2-2*|x|*|t| := by
  have hx2 : |x|^2 = x^2 := sq_abs x
  have ht2 : |t|^2 = t^2 := sq_abs t
  nlinarith [x_sq_bound x hx, sq_nonneg (|t|-|x|)]

theorem squared_numerator (a x t : ℚ) (ha : 1/2 < a^2)
    (hx : |x| ≤ 1/2) :
    0 < (a^2-x^2+t^2)^2 - (2*|x|*|t|)^2 := by
  have h := squared_gap a x t ha hx
  have v : 0 ≤ 2*|x|*|t| := mul_nonneg
    (mul_nonneg (by norm_num) (abs_nonneg x)) (abs_nonneg t)
  have p : 0 < (a^2-x^2+t^2-2*|x|*|t|)*(a^2-x^2+t^2+2*|x|*|t|) :=
    mul_pos h (by linarith)
  nlinarith

theorem positive_cone {ι : Type*} (s : Finset ι) (w h : ι → ℚ)
    (j : ι) (hj : j ∈ s) (hjpos : 0 < w j * h j)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i ∈ s, 0 ≤ h i) :
    0 < ∑ i ∈ s, w i * h i := by
  exact lt_of_lt_of_le hjpos
    (Finset.single_le_sum (fun i hi => mul_nonneg (hw i hi) (hh i hi)) hj)

theorem hybrid_criterion (a u v r : ℚ) (ha : 0 < a)
    (den : 0 < u^2+v^2) :
    (0 ≤ a*u/(u^2+v^2) + r*2*a^3*(u^2-v^2)/(u^2+v^2)^2) ↔
      0 ≤ u*(u^2+v^2) + 2*a^2*r*(u^2-v^2) := by
  have h : a*u/(u^2+v^2) + r*2*a^3*(u^2-v^2)/(u^2+v^2)^2 =
      a*(u*(u^2+v^2) + 2*a^2*r*(u^2-v^2))/(u^2+v^2)^2 := by
    field_simp [ne_of_gt den]
    <;> ring
  rw [h, le_div_iff₀ (pow_pos den 2)]
  simpa using (mul_nonneg_iff_of_pos_left ha :
    0 ≤ a*(u*(u^2+v^2) + 2*a^2*r*(u^2-v^2)) ↔ _)

theorem boundary_cubic (a u c lam : ℚ) :
    u*(u^2+u-c) + 2*a^2*lam*(u^2-u+c) =
    u^3 + (1+2*a^2*lam)*u^2 - (c+2*a^2*lam)*u + 2*a^2*lam*c := by
  ring

end Saito.Run32.Strip
