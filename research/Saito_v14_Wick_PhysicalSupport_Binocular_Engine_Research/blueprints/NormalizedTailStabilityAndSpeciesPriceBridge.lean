/- Evidence class: SOURCE_BLUEPRINT. Run 30 promotion source. -/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Order
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace Saito.Run30.NormalizedTail

def head {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (w : ℕ) : ℚ :=
  ∑ x ∈ s, if j x ≤ w then price x else 0

def tail {ι : Type*} (s : Finset ι) (j : ι → ℕ) (price : ι → ℚ) (w : ℕ) : ℚ :=
  ∑ x ∈ s, if w < j x then price x else 0

theorem conservation {ι : Type*} (s : Finset ι) (j : ι → ℕ)
    (price : ι → ℚ) (w : ℕ) :
    head s j price w + tail s j price w = ∑ x ∈ s, price x := by
  unfold head tail
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : j x ≤ w
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_ge h]

theorem species_price {ι κ : Type*} (s : Finset ι) (j : ι → ℕ)
    (species : ι → κ) (coefficient : κ → ℚ) (w v : ℕ) :
    head s j (coefficient ∘ species) w + tail s j (coefficient ∘ species) w =
    head s j (coefficient ∘ species) v + tail s j (coefficient ∘ species) v := by
  rw [conservation,conservation]

def relative (target base : ℚ) := (target-base)/base

theorem full_from_relative (target base : ℚ) (h : base≠0) :
    base*(1+relative target base)=target := by
  unfold relative
  field_simp [h]
  <;> ring

theorem relative_band (target base radius : ℚ) (hb : 0<base) :
    (-radius≤relative target base ∧ relative target base≤radius) ↔
      (base-radius*base≤target ∧ target≤base+radius*base) := by
  unfold relative
  rw [le_div_iff₀ hb,div_le_iff₀ hb]
  constructor
  · rintro ⟨hl,hu⟩
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    constructor <;> linarith

theorem relative_split (baseline h₁ t₁ h₀ t₀ : ℚ) (hb : baseline=h₀+t₀) :
    relative (h₁+t₁) baseline = ((h₁-h₀)+(t₁-t₀))/baseline := by
  unfold relative
  congr 1
  rw [hb]
  ring

end Saito.Run30.NormalizedTail
