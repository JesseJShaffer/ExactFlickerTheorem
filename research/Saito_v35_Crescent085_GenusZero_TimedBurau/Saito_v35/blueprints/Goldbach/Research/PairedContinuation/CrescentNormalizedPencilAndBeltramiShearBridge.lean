module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentNormalizedPencilAndBeltramiShearBridge
@[expose] public section

def denomQ (σ t : ℚ) : ℚ := σ ^ 2 + t ^ 2

def uReQ (σ t : ℚ) : ℚ := 1 - σ / denomQ σ t

def uImQ (σ t : ℚ) : ℚ := t / denomQ σ t

def circleDefectQ (σ t r : ℚ) : ℚ :=
  (uReQ σ t - (1 - r)) ^ 2 + uImQ σ t ^ 2 - r ^ 2

theorem pencil_normalized_cross (σ t r : ℚ) (hn : denomQ σ t ≠ 0) :
    circleDefectQ σ t r * denomQ σ t = 1 - 2 * r * σ := by
  unfold circleDefectQ uReQ uImQ
  field_simp [hn]
  unfold denomQ
  ring

def outerDefectQ (σ t : ℚ) : ℚ := -circleDefectQ σ t 1

def innerDefectQ (σ t : ℚ) : ℚ := circleDefectQ σ t (1 / 2)

theorem signed_defect_cross (σ t : ℚ) (hn : denomQ σ t ≠ 0) :
    outerDefectQ σ t * denomQ σ t = 2 * σ - 1 ∧
    innerDefectQ σ t * denomQ σ t = 1 - σ := by
  constructor
  · unfold outerDefectQ
    have h := pencil_normalized_cross σ t 1 hn
    nlinarith
  · unfold innerDefectQ
    have h := pencil_normalized_cross σ t (1 / 2) hn
    nlinarith

theorem signed_defect_common_scale (σ t : ℚ) (hn : denomQ σ t ≠ 0) :
    (outerDefectQ σ t + 2 * innerDefectQ σ t) * denomQ σ t = 1 := by
  have h := signed_defect_cross σ t hn
  nlinarith [h.1, h.2]

theorem pencil_two_radius_recovery (D₁ D₂ r₁ r₂ R σ : ℚ)
    (h₁ : D₁ = (1 - 2 * r₁ * σ) * R)
    (h₂ : D₂ = (1 - 2 * r₂ * σ) * R) :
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
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentNormalizedPencilAndBeltramiShearBridge
