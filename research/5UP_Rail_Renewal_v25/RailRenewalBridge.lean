import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

open scoped BigOperators

/-- Signed quotient coordinates avoid underflow before the physical clip is applied. -/
theorem rail_quotient_reflection (Q i j e ra rb c : ℤ)
    (hc : ra + rb = e + 12 * c)
    (h : 12 * i + ra + (12 * j + rb) = 12 * Q + e) :
    j = Q - i - c := by
  linarith

/-- Fixed-clip lane step. This is an arithmetic identity, not a survival axiom. -/
theorem rail_signed_step (J : Finset ℤ) (Q c d : ℤ) (F U : ℤ → ℤ) :
    (∑ i ∈ J, F i * U (Q + d - i - c)) -
      (∑ i ∈ J, F i * U (Q - i - c)) =
    (∑ i ∈ J, F i * (U (Q + d - i - c) - U (Q - i - c))) := by
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The strict physical extremis clip grows under a smaller renewal width
    or a larger factorial carrier. Target and legal lower-half guard are fixed. -/
theorem extremis_child_clip_mono (E W W' D D' a : ℕ)
    (hW : W ≤ W') (hD : D' ≤ D)
    (ha : D ≤ a ∧ a + D < W ∧ 3 ≤ a ∧ a ≤ E / 2) :
    D' ≤ a ∧ a + D' < W' ∧ 3 ≤ a ∧ a ≤ E / 2 := by
  exact ⟨hD.trans ha.1, lt_of_lt_of_le
    (lt_of_le_of_lt (Nat.add_le_add_left hD a) ha.2.1) hW,
    ha.2.2.1, ha.2.2.2⟩

#print axioms rail_quotient_reflection
#print axioms rail_signed_step
#print axioms extremis_child_clip_mono

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
