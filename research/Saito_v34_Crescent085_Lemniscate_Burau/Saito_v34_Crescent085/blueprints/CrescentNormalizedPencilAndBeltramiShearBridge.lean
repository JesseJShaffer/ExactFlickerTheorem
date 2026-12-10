module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CrescentNormalizedPencilAndBeltramiShearBridge
@[expose] public section

def denomQ (s t : ℚ) : ℚ := s ^ 2 + t ^ 2

def uReQ (s t : ℚ) : ℚ := 1 - s / denomQ s t

def uImQ (s t : ℚ) : ℚ := t / denomQ s t

def circleDefectQ (s t r : ℚ) : ℚ :=
  (uReQ s t - (1 - r)) ^ 2 + uImQ s t ^ 2 - r ^ 2

theorem pencil_normalized_cross (s t r : ℚ) (hn : denomQ s t ≠ 0) :
    circleDefectQ s t r * denomQ s t = 1 - 2 * r * s := by
  unfold circleDefectQ uReQ uImQ
  field_simp [hn]
  unfold denomQ
  ring

theorem pencil_two_radius_recovery (D₁ D₂ r₁ r₂ R s : ℚ)
    (h₁ : D₁ = (1 - 2 * r₁ * s) * R)
    (h₂ : D₂ = (1 - 2 * r₂ * s) * R) :
    r₂ * D₁ - r₁ * D₂ = (r₂ - r₁) * R := by
  rw [h₁, h₂]
  ring

theorem beltrami_shear_det (h t : ℚ) (hh : h ≠ 0) :
    (1 / h) * (h + 4 * t ^ 2 / h) - (-2 * t / h) ^ 2 = 1 := by
  field_simp [hh]
  ring

theorem beltrami_shear_quad (h t x y : ℚ) (hh : h ≠ 0) :
    (1 / h) * x ^ 2 + 2 * (-2 * t / h) * x * y +
      (h + 4 * t ^ 2 / h) * y ^ 2 = (x - 2 * t * y) ^ 2 / h + h * y ^ 2 := by
  field_simp [hh]
  ring

theorem folded_absorber_real_nonnegative_iff (h t : ℚ) :
    (h * t = 0 ∧ 0 ≤ 4 * t ^ 2 - h ^ 2) ↔ h = 0 := by
  constructor
  · rintro ⟨hm, hn⟩
    rcases mul_eq_zero.mp hm with he | he
    · exact he
    · rw [he] at hn
      nlinarith [sq_nonneg h]
  · intro he
    rw [he]
    constructor
    · ring
    · nlinarith [sq_nonneg t]

end
end ExactFlickerTheorem.Research.CrescentNormalizedPencilAndBeltramiShearBridge
