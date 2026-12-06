import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run30.ConductorWeil

/-- SOURCE_BLUEPRINT. Prices are common-scale rational quadratic evaluations. -/
theorem metric_mismatch (z c : ℚ) (h : z < c) : z+c < 2*c := by linarith

theorem fails_shared_upper (z c price : ℚ) (h : z+c < price) :
    2*((z+c)/2)-price < 0 := by linarith

theorem intrinsic_channel_sum (wz wc dz dc g : ℚ) (lz : g*dz ≤ wz)
    (lc : g*dc ≤ wc) (uz : g*dz ≤ 2*dz-wz) (uc : g*dc ≤ 2*dc-wc) :
    g*(dz+dc) ≤ wz+wc ∧ g*(dz+dc) ≤ 2*(dz+dc)-(wz+wc) := by
  rw [mul_add]
  constructor <;> linarith

/-- Restriction to the first summand bounds any shared lower margin. -/
theorem restrict_first {V U : Type*} (wz dz : V → ℚ) (wc dc : U → ℚ)
    (zero : U) (hz : wc zero = 0) (hd : dc zero = 0) (g : ℚ)
    (h : ∀ v u, g*(dz v+dc u) ≤ wz v+wc u) (v : V) : g*dz v ≤ wz v := by
  simpa [hz, hd] using h v zero

theorem schur_split (a b c x y : ℚ) (ha : a ≠ 0) :
    a*x^2+2*b*x*y+c*y^2 = a*(x+b/a*y)^2+(c-b^2/a)*y^2 := by
  field_simp [ha]
  <;> ring

theorem residual_positive (w p metric g : ℚ) (hd : 0 < metric) (hg : 0 < g)
    (h : g*metric ≤ w-p) : p < w := by
  have hpos := mul_pos hg hd
  linarith

/-- A strictly positive remainder permits a positive residual contribution. -/
theorem pair_compatible (w p : ℚ) (h : p < w) :
    ∃ rem : ℚ, 0 < rem ∧ w = p+rem := by
  exact ⟨w-p, sub_pos.mpr h, by ring⟩

theorem negative_residual_obstructs (w p rem : ℚ) (hn : w < p) (hr : 0 ≤ rem) :
    w ≠ p+rem := by
  intro h
  linarith

end Saito.Run30.ConductorWeil
