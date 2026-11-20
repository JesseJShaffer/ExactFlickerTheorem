module

public import Goldbach.SemiprimeWitnessLock
public import Operations.ReciprocityRules.ReciprocityRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.SecantParabola

@[expose] public section

def secantProduct (M r : ℕ) : ℕ := (M - r) * (M + r)

theorem secantProduct_strict_antitone_in_radius {M r₁ r₂ : ℕ}
    (hr₂ : r₂ ≤ M) (hlt : r₁ < r₂) :
    secantProduct M r₂ < secantProduct M r₁ := by
  unfold secantProduct
  have hsub1 : M - r₁ + r₁ = M := Nat.sub_add_cancel (by linarith)
  have hsub2 : M - r₂ + r₂ = M := Nat.sub_add_cancel hr₂
  have hsq : r₁ * r₁ < r₂ * r₂ := by
    have hle : (r₁ + 1) * (r₁ + 1) ≤ r₂ * r₂ :=
      Nat.mul_le_mul (Nat.succ_le_of_lt hlt) (Nat.succ_le_of_lt hlt)
    nlinarith
  nlinarith

theorem secantProduct_injective_on_radii {M r₁ r₂ : ℕ}
    (h₁ : r₁ ≤ M) (h₂ : r₂ ≤ M) (h_eq : secantProduct M r₁ = secantProduct M r₂) :
    r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact absurd h_eq (ne_of_gt (secantProduct_strict_antitone_in_radius h₂ hlt))
  · rfl
  · exact absurd h_eq (ne_of_lt (secantProduct_strict_antitone_in_radius h₁ hgt))

end
end ExactFlickerTheorem.Goldbach.SecantParabola
