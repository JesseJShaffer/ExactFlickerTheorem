import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Run42.Reflection

/-- Pairwise change of basis, with the center left as an independent coordinate. -/
theorem reflection_pair_inverse (a b c : ℚ) :
    ((a+b)+(a-b))/2 = a ∧ ((a+b)-(a-b))/2 = b ∧ c = c := by
  refine ⟨?_, ?_, rfl⟩ <;> ring

/-- Cross-parity pairing cancels under reflected matrix entries. -/
theorem sector_cross_zero (a b c d : ℚ) (h1 : a=d) (h2 : b=c) :
    a-b+c-d = 0 := by rw [h1,h2]; ring

/-- The odd-dimensional central coordinate belongs to the plus sector. -/
theorem center_cross_minus_zero (l r : ℚ) (h : l=r) : l-r=0 := by rw [h]; ring

/-- Two-dimensional congruence block with exact coordinate normalization. -/
theorem pair_energy (a b x y : ℚ) :
    a*x*x+2*b*x*y+a*y*y = ((a+b)*(x+y)^2+(a-b)*(x-y)^2)/2 := by ring

/-- A cubic character takes the value one on cubes in its invertible residue support.
    The zero character outside that support must remain a separate branch. -/
theorem cubic_character_fold {K : Type} [CommRing K] (a b c bc conjb : K)
    (hb : b*b=conjb) (hc : c*c*c=bc) :
    a*b*b*c*c*c = a*conjb*bc := by
  calc
    a*b*b*c*c*c = a*(b*b)*(c*c*c) := by ring
    _ = _ := by rw [hb,hc]

theorem cubic_character_unit (a b c : ℤ) (hc : c*c*c=1) :
    a*b*b*c*c*c=a*b*b := by calc
      a*b*b*c*c*c = a*b*b*(c*c*c) := by ring
      _ = _ := by rw [hc,mul_one]

/-- Missing central coordinate can conceal an indefinite direction. -/
theorem odd_center_negative_control :
    (5 : ℤ)*1*1 + 5*(-2)*(-2)+5*1*1 + 2*4*1*(-2)+2*4*(-2)*1 = -2 := by norm_num

end ExactFlickerTheorem.Research.Run42.Reflection
