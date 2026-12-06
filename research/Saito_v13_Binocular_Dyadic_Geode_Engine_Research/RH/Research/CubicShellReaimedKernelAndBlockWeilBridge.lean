import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saito.Run29.CubicShell

/-- Completing the square in a real symmetric block after the first pivot.
    The scalar pivot lemma is applied repeatedly by rational elimination. -/
theorem schur_identity (a b c x y : ℚ) (h : a ≠ 0) :
    a*x^2+2*b*x*y+c*y^2 =
      a*(x+b/a*y)^2 + (c-b^2/a)*y^2 := by
  field_simp
  <;> ring

theorem positive_pivot (a b c : ℚ) (ha : 0 < a) (hs : 0 < c - b^2/a)
    (x y : ℚ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < a*x^2+2*b*x*y+c*y^2 := by
  rw [schur_identity a b c x y (ne_of_gt ha)]
  by_cases hy : y=0
  · have hx : x ≠ 0 := h.resolve_right (fun hn => hn hy)
    rw [hy]
    simpa using (mul_pos ha (sq_pos_of_ne_zero hx))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (le_of_lt ha) (sq_nonneg _)) (mul_pos hs (sq_pos_of_ne_zero hy))

theorem character_deck_identity (z l x y : ℚ) :
    (z+l)*(x^2+y^2)+2*(z-l)*x*y=z*(x+y)^2+l*(x-y)^2 := by ring

/-- A bound over both independently variable characters restricts to the common
    tested shape, by plugging in that same shape in both argument slots. -/
theorem restrict_common {V : Type*} (W G : V → V → ℚ) (a : ℚ)
    (h : ∀ x y, a*G x y ≤ W x y) (v : V) :
    a*G v v ≤ W v v := h v v

theorem centered_support (r : ℚ) :
    ((90:ℚ)-14-4)*r=72*r ∧ ((90:ℚ)+14+4)*r=108*r := by
  constructor <;> ring

end Saito.Run29.CubicShell
