module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate

@[expose] public section

open scoped BigOperators

abbrev Frame (n : ℕ) := Fin n → Fin n → ℚ

def quadForm {n : ℕ} (A : Frame n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * A i j * x j

theorem quadForm_add {n : ℕ} (D R : Frame n) (x : Fin n → ℚ) :
    quadForm (D + R) x = quadForm D x + quadForm R x := by
  simp only [quadForm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem rayleigh_coercivity {n : ℕ} (D R : Frame n) (x : Fin n → ℚ) (ρ : ℚ)
    (_hρ : 0 ≤ ρ) (_strict : ρ < 1)
    (price : |quadForm R x| ≤ ρ * quadForm D x) :
    (1 - ρ) * quadForm D x ≤ quadForm (D + R) x := by
  rw [quadForm_add, sub_mul, one_mul, sub_eq_add_neg]
  exact add_le_add_left ((neg_le_neg price).trans (neg_abs_le _)) _

def blockQuad {B n : ℕ} (A : Frame n) (x : Fin B → Fin n → ℚ) : ℚ :=
  ∑ b, quadForm A (x b)

theorem block_price {B n : ℕ} (D R : Frame n) (ρ : ℚ)
    (price : ∀ y, |quadForm R y| ≤ ρ * quadForm D y)
    (x : Fin B → Fin n → ℚ) : |blockQuad R x| ≤ ρ * blockQuad D x := by
  unfold blockQuad
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => price (x b))

private theorem one_block {B n : ℕ} (b₀ : Fin B) (A : Frame n) (x : Fin n → ℚ) :
    blockQuad A (fun b => if b = b₀ then x else 0) = quadForm A x := by
  have term (b : Fin B) :
      quadForm A (if b = b₀ then x else 0) = if b = b₀ then quadForm A x else 0 := by
    by_cases h : b = b₀
    · simp [h]
    · simp [h, quadForm]
  unfold blockQuad
  simp_rw [term]
  simp

theorem lcmAnchor_block_invariance {B n : ℕ} (hB : 0 < B) (D R : Frame n) (ρ : ℚ) :
    (∀ x : Fin B → Fin n → ℚ, |blockQuad R x| ≤ ρ * blockQuad D x) ↔
    (∀ y, |quadForm R y| ≤ ρ * quadForm D y) := by
  constructor
  · intro h y
    let b₀ : Fin B := ⟨0, hB⟩
    simpa only [one_block] using h (fun b => if b = b₀ then y else 0)
  · exact block_price D R ρ

def scaled {n : ℕ} (c : ℚ) (A : Frame n) : Frame n := fun i j => c * A i j

theorem quadForm_scaled {n : ℕ} (c : ℚ) (A : Frame n) (x : Fin n → ℚ) :
    quadForm (scaled c A) x = c * quadForm A x := by
  simp only [quadForm, scaled, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem cone_mix_price {n : ℕ} (D₁ D₂ R₁ R₂ : Frame n) (x : Fin n → ℚ)
    (ρ a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |quadForm R₁ x| ≤ ρ * quadForm D₁ x)
    (h₂ : |quadForm R₂ x| ≤ ρ * quadForm D₂ x) :
    |quadForm (scaled a R₁ + scaled b R₂) x| ≤
      ρ * quadForm (scaled a D₁ + scaled b D₂) x := by
  simp only [quadForm_add, quadForm_scaled, mul_add]
  calc
    |a * quadForm R₁ x + b * quadForm R₂ x| ≤
        |a * quadForm R₁ x| + |b * quadForm R₂ x| := abs_add_le _ _
    _ = a * |quadForm R₁ x| + b * |quadForm R₂ x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (ρ * quadForm D₁ x) + b * (ρ * quadForm D₂ x) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = ρ * (a * quadForm D₁ x) + ρ * (b * quadForm D₂ x) := by ac_rfl

end

end ExactFlickerTheorem.RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate
