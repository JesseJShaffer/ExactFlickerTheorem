module

public import TangentMask

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



open Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
open Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge

theorem tangent_label_size (D : ℕ) : (tangentLabels D).card ≤ D^2 := by
  rw [tangentLabels,Finset.card_product,sq]
  exact Nat.mul_le_mul (collar_mask_size D) (collar_mask_size D)

theorem tangent_label_span {D : ℕ} {z : Finset ℕ × Finset ℕ} (h : z ∈ tangentLabels D) :
    0<tangentFactor z ∧ tangentFactor z ≤ D^2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  constructor
  · exact Finset.prod_pos fun p hp =>
      ((Finset.mem_union.mp hp).elim (collar_mask_labels ha p) (collar_mask_labels hb p)).pos
  have hi : 0 < ∏ p∈z.1 ∩ z.2,p := Finset.prod_pos fun p hp =>
    (collar_mask_labels ha p (Finset.mem_inter.mp hp).1).pos
  refine (Nat.le_mul_of_pos_right (tangentFactor z) hi).trans ?_
  rw [tangentFactor,Finset.prod_union_inter,sq]
  exact Nat.mul_le_mul (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem tangent_diag (j : ℕ) :
    1+(j:ℚ)/2 ≤ selbergG (squarefreeSubsets (2^j)) :=
  (collar_harmonic_octaves j).trans (selberg_G_ge_harmonic_D _)

theorem tangent_label_amp {j : ℕ} {z : Finset ℕ × Finset ℕ}
    (h : z ∈ tangentLabels (2^j)) :
    |tangentWeight (2^j) z| ≤ (((2:ℕ)^j:ℕ):ℚ)^2 := by
  have hp : 0<selbergG (squarefreeSubsets (2^j)) :=
    lt_of_lt_of_le (by positivity) (tangent_diag j)
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  rw [tangentWeight,abs_mul,sq]
  exact mul_le_mul (collar_mask_amplitude ha hp) (collar_mask_amplitude hb hp)
    (abs_nonneg _) (Nat.cast_nonneg _)

theorem tangent_label_mean {D : ℕ} (hd : 1≤D) :
    (∑ z∈tangentLabels D,tangentWeight D z/tangentFactor z) =
    1 / selbergG (squarefreeSubsets D) := by
  rw [← (collar_mask_normalized D hd).2,tangentLabels,Finset.sum_product]
  simp only [selbergQuadForm,tangentFactor,tangentWeight,Nat.cast_prod]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
