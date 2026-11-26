module

public import Topologies.Domains.RealNumbers
public import Topologies.Domains.SignedIntegerDomains
public import Topologies.ModularTopologies
public import Mathlib.Basic.Complex.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Topologies.ComplexExtensionTopology

@[expose] public section

open Topologies.Domains.SignedIntegerDomains

noncomputable def complexGridEmbed (t_wave r_slot : ℕ) : ℂ :=
  (t_wave : ℂ) + Complex.I * (r_slot : ℂ)

theorem complexGridEmbed_re_im (t_wave r_slot : ℕ) :
    (complexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
    (complexGridEmbed t_wave r_slot).im = (r_slot : ℝ) := by
  unfold complexGridEmbed
  simp

theorem complexGridEmbed_injective : Function.Injective2 complexGridEmbed := by
  intro t₁ t₂ r₁ r₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [(complexGridEmbed_re_im t₁ r₁).1, (complexGridEmbed_re_im t₂ r₂).1] at hre
  rw [(complexGridEmbed_re_im t₁ r₁).2, (complexGridEmbed_re_im t₂ r₂).2] at him
  exact ⟨Nat.cast_injective hre, Nat.cast_injective him⟩

-- ============================================================================
-- 4-QUADRANT SIGNED GRID EMBEDDING & CANONICAL `GaussInt →+* ℂ` HOMOMORPHISM
-- ============================================================================

/-- 4-quadrant signed grid embedding `(t_wave, r_slot) ∈ ℤ × ℤ ↦ t_wave + i * r_slot ∈ ℂ`. -/
noncomputable def signedComplexGridEmbed (t_wave r_slot : ℤ) : ℂ :=
  (t_wave : ℂ) + Complex.I * (r_slot : ℂ)

theorem signedComplexGridEmbed_coe_nat (t r : ℕ) :
    signedComplexGridEmbed (t : ℤ) (r : ℤ) = complexGridEmbed t r := by
  unfold signedComplexGridEmbed complexGridEmbed
  simp

theorem signedComplexGridEmbed_re_im (t_wave r_slot : ℤ) :
    (signedComplexGridEmbed t_wave r_slot).re = (t_wave : ℝ) ∧
    (signedComplexGridEmbed t_wave r_slot).im = (r_slot : ℝ) := by
  unfold signedComplexGridEmbed
  simp

theorem signedComplexGridEmbed_injective : Function.Injective2 signedComplexGridEmbed := by
  intro t₁ t₂ r₁ r₂ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [(signedComplexGridEmbed_re_im t₁ r₁).1, (signedComplexGridEmbed_re_im t₂ r₂).1] at hre
  rw [(signedComplexGridEmbed_re_im t₁ r₁).2, (signedComplexGridEmbed_re_im t₂ r₂).2] at him
  exact ⟨Int.cast_injective hre, Int.cast_injective him⟩

/-- Canonical injective ring homomorphism `ι : GaussInt (ℤ[i]) →+* ℂ` transporting discrete
    Burau 4-cycles, signed clocks, and negative-square absorbers cleanly into `ℂ`. -/
noncomputable def gaussIntToComplex : GaussInt →+* ℂ where
  toFun z := (z.re : ℂ) + Complex.I * (z.im : ℂ)
  map_one' := by simp
  map_mul' a b := by
    simp only [gauss_mul_re, gauss_mul_im, Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc ((a.re : ℂ) * (b.re : ℂ) - (a.im : ℂ) * (b.im : ℂ)) +
            Complex.I * ((a.re : ℂ) * (b.im : ℂ) + (a.im : ℂ) * (b.re : ℂ))
        = (a.re : ℂ) * (b.re : ℂ) + (Complex.I * Complex.I) * ((a.im : ℂ) * (b.im : ℂ)) +
            Complex.I * ((a.re : ℂ) * (b.im : ℂ) + (a.im : ℂ) * (b.re : ℂ)) := by rw [hI2]; ring
      _ = ((a.re : ℂ) + Complex.I * (a.im : ℂ)) * ((b.re : ℂ) + Complex.I * (b.im : ℂ)) := by ring
  map_zero' := by simp
  map_add' a b := by
    simp only [gauss_add_re, gauss_add_im, Int.cast_add]
    ring

theorem gaussIntToComplex_injective : Function.Injective gaussIntToComplex := by
  intro a b h
  have h1 : signedComplexGridEmbed a.re a.im = signedComplexGridEmbed b.re b.im := h
  obtain ⟨hre, him⟩ := signedComplexGridEmbed_injective h1
  ext <;> assumption

theorem gaussIntToComplex_conj (z : GaussInt) :
    gaussIntToComplex (gaussConj z) = starRingEnd ℂ (gaussIntToComplex z) := by
  change ((z.re : ℂ) + Complex.I * ((-z.im : ℤ) : ℂ)) =
    starRingEnd ℂ ((z.re : ℂ) + Complex.I * (z.im : ℂ))
  simp [Complex.conj_I]

end

#print axioms signedComplexGridEmbed_coe_nat
#print axioms signedComplexGridEmbed_injective
#print axioms gaussIntToComplex_injective
#print axioms gaussIntToComplex_conj

end ExactFlickerTheorem.Topologies.ComplexExtensionTopology
