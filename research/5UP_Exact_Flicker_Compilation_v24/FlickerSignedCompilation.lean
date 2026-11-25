import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

open scoped BigOperators

/-- Signed operational compilation. The two arm functions are kept at their
    native ratchet coordinates. No positivity premise is introduced. -/
theorem ratchet_signed_four_term (J : Finset ℕ) (s : ℕ)
    (BF DF BR DR : ℕ → ℤ) :
    (∑ j ∈ J, (BF (s + j) - DF (s + j)) * (BR j - DR j)) =
      (∑ j ∈ J, BF (s + j) * BR j) -
      (∑ j ∈ J, DF (s + j) * BR j) -
      (∑ j ∈ J, BF (s + j) * DR j) +
      (∑ j ∈ J, DF (s + j) * DR j) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Lift the existing coordinate replay to an arbitrary physical sample.
    This applies to depth pulses, exact RSC, pseudo RSC, and PA projections. -/
theorem ratchet_sample_replay {α β : Type} (F : ℕ → α) (R : ℕ → β)
    (H k s j : ℕ) :
    (F (ratchetForwardLower s (k+j)), R (ratchetPinnedUpper (H+2*k) (k+j))) =
    (F (ratchetForwardLower (s+k) j), R (ratchetPinnedUpper H j)) := by
  have h : ratchetForwardLower s (k+j) = ratchetForwardLower (s+k) j := by
    simp [ratchetForwardLower, Nat.add_assoc]
  rw [h, ratchet_reset_replay_identity]

/-- Pointwise conservation of signed defects on disjoint donor clips. -/
theorem ratchet_sum_union_of_disjoint (J K : Finset ℕ) (h : Disjoint J K)
    (s : ℕ) (F R : ℕ → ℤ) :
    (∑ j ∈ J ∪ K, F (s+j) * R j) =
      (∑ j ∈ J, F (s+j) * R j) + (∑ j ∈ K, F (s+j) * R j) := by
  exact Finset.sum_union h

#print axioms ratchet_signed_four_term
#print axioms ratchet_sample_replay
#print axioms ratchet_sum_union_of_disjoint

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
