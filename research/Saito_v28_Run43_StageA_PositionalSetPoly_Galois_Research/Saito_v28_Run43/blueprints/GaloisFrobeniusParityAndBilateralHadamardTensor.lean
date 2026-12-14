module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import FlickerWaveform.ExactSpeciesBridge
public import FlickerWaveform.ExactFlicker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Run43.FAPABilateral
@[expose] public section

open FlickerWaveform.ExactSpeciesBridge
abbrev Species := ExactSpecies.ExactSpecies_canonicalDefinitions.ExactSpecies14
open ExactSpecies.ExactSpecies_canonicalDefinitions (exactSpeciesOf)

/-- The characteristic cubic of three integer coordinates is split; its discriminant is a square. -/
theorem split_cubic_discriminant (a b c : ℤ) :
    let s1 := a+b+c
    let s2 := a*b+a*c+b*c
    let s3 := a*b*c
    s1^2*s2^2-4*s2^3-4*s1^3*s3-27*s3^2+18*s1*s2*s3 =
      ((a-b)*(a-c)*(b-c))^2 := by
  dsimp
  ring

/-- Orientation must be retained when composing norm faces. -/
theorem oriented_norm_product (a b c d : ℤ) :
    (a*c-3*b*d)^2+3*(a*d+b*c)^2 = (a^2+3*b^2)*(c^2+3*d^2) := by ring

theorem inverse_oriented_norm_product (a b c d : ℤ) :
    (a*c+3*b*d)^2+3*(b*c-a*d)^2 = (a^2+3*b^2)*(c^2+3*d^2) := by ring

/-- Nonprincipal cubic norm faces can compose into a principal norm face. -/
theorem cubic_inverse_class_control :
    (73 : ℤ) = 5^2+3*4^2 ∧ (97 : ℤ) = 7^2+3*4^2 ∧
    (73 : ℤ)*97 = (-13)^2+27*16^2 := by norm_num

/-- Native mirrored tensor is exactly the intersection of two radius masks. -/
theorem tensor_hadamard_card (M : ℕ) (D : Finset ℕ) (spL spU : Species) :
    mirroredSpeciesPairTensor M D spL spU =
      (((D.filter fun d => exactSpeciesOf (M-d) = spL) ∩
        (D.filter fun d => exactSpeciesOf (M+d) = spU))).card := by
  unfold mirroredSpeciesPairTensor
  congr 1
  ext d
  simp [and_assoc, and_left_comm, and_comm]

/-- Preserve the same lower address as the upper arm advances by two. -/
theorem physical_mirror_step (M d : ℕ) (hd : d ≤ M) :
    M+1-(d+1) = M-d ∧ (M+1)+(d+1) = (M+d)+2 := by
  constructor
  · exact Nat.add_sub_add_right M d 1
  · ring

end
end ExactFlickerTheorem.Run43.FAPABilateral
