module

public import PhaseFourSharedCofactorAndSignedGram

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The concrete finite feature Gram is positive semidefinite on every
rational coefficient vector. -/
theorem finite_gram_matrix_psd {α β : Type*}
    (A : Finset α) (B : Finset β) (F : β → α → ℚ)
    (w : β → ℚ) :
    0 ≤ ∑ j ∈ B, ∑ k ∈ B,
      w j * finiteGramEntry A F j k * w k := by
  have heq : (∑ j ∈ B, ∑ k ∈ B,
      w j * finiteGramEntry A F j k * w k) =
      ∑ i ∈ A, (∑ j ∈ B, w j * F j i)^2 := by
    calc
      _ = ∑ j ∈ B, ∑ k ∈ B, ∑ i ∈ A,
          w j * F j i * w k * F k i := by
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro k hk
        simp only [finiteGramEntry, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ j ∈ B, ∑ i ∈ A, ∑ k ∈ B,
          w j * F j i * w k * F k i := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_comm
      _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ B,
          w j * F j i * w k * F k i := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
  rw [heq]
  exact finite_gram_feature_energy_nonneg A B F w

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
