import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Saito.Run32.Prefix

theorem finite_exclusion {ι : Type*} (others : Finset ι) (w : ι → ℚ)
    (target prefix tail arch : ℚ)
    (rest : ∀ j ∈ others, 0 ≤ w j) (ht : 0 ≤ tail)
    (budget : target + (∑ j ∈ others, w j) + prefix + tail = arch)
    (gap : arch - prefix < target) : False := by
  have h := Finset.sum_nonneg rest
  linarith

theorem orbit_exclusion (k : ℕ) (p rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : k*p + rest + prefix + tail = arch)
    (gap : arch-prefix < k*p) : False := by
  linarith

theorem open_real_pair (p rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : 2*p + rest + prefix + tail = arch)
    (gap : arch-prefix < 2*p) : False :=
  orbit_exclusion 2 p rest prefix tail arch hr ht budget gap

theorem central_single (p rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : p + rest + prefix + tail = arch)
    (gap : arch-prefix < p) : False := by
  linarith

theorem off_line_quadruple (p rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : 4*p + rest + prefix + tail = arch)
    (gap : arch-prefix < 4*p) : False :=
  orbit_exclusion 4 p rest prefix tail arch hr ht budget gap

theorem critical_line_pair (p rest prefix tail arch : ℚ)
    (hr : 0 ≤ rest) (ht : 0 ≤ tail)
    (budget : 2*p + rest + prefix + tail = arch)
    (gap : arch-prefix < 2*p) : False :=
  open_real_pair p rest prefix tail arch hr ht budget gap

theorem central_squared_single (a : ℚ) (h : 0 < a) :
    2*a^3/(a^2)^2 = 2/a := by
  field_simp [ne_of_gt h]
  <;> ring

theorem limiting_squared_pair (a : ℚ) (h : 0 < a) :
    2*(2*a^3/(a^2)^2) = 4/a := by
  rw [central_squared_single a h]
  ring

end Saito.Run32.Prefix
