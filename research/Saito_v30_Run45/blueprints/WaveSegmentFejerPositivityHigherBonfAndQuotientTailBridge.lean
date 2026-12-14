module

public import RiemannHypothesis.Research.OneSidedFejerWeilAndQuotientFirstPrimeEXBridge
public import Goldbach.Research.PairedContinuation.NonnegativeSplitBonferroniAndPriority7ObstructionBridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Run45.WaveSegmentFejerPositivityHigherBonfAndQuotientTailBridge
open scoped BigOperators
open Goldbach.Research.PairedContinuation.NonnegativeSplitBonferroniAndPriority7ObstructionBridge
@[expose] public section

def gb4Scaled (r : ℕ) : ℤ :=
    24 - 24 * (r : ℤ) + 12 * (r : ℤ) * ((r : ℤ) - 1) -
    4 * (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) +
    (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * ((r : ℤ) - 3)

theorem gb4Scaled_factored (r : ℕ) : gb4Scaled r =
    (((r : ℤ) - 1) * ((r : ℤ) - 2)) * (((r : ℤ) - 3) * ((r : ℤ) - 4)) := by
  unfold gb4Scaled; ring

theorem gb4Scaled_nonneg (r : ℕ) : 0 ≤ gb4Scaled r := by
  cases r with
  | zero => norm_num [gb4Scaled]
  | succ r =>
    cases r with
    | zero => norm_num [gb4Scaled]
    | succ r =>
      have h1 := gb2Scaled_nonneg (r + 2)
      have h2 := gb2Scaled_nonneg r
      rw [gb2Scaled_eq_factored] at h1 h2
      rw [gb4Scaled_factored]
      simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_succ] at h1 ⊢
      have heq : (((r : ℤ) + 1 + 1 - 1) * ((r : ℤ) + 1 + 1 - 2)) =
          ((r : ℤ) + 2 - 1) * ((r : ℤ) + 2 - 2) := by ring
      have h3 : 0 ≤ ((r : ℤ) + 1 + 1 - 3) * ((r : ℤ) + 1 + 1 - 4) := by
        have heq2 : ((r : ℤ) + 1 + 1 - 3) * ((r : ℤ) + 1 + 1 - 4) =
            ((r : ℤ) - 1) * ((r : ℤ) - 2) := by ring
        rw [heq2]; exact h2
      rw [heq]; exact mul_nonneg h1 h3

theorem gb4_bilateral_nonneg (a b : ℕ) : 0 ≤ gb4Scaled a * gb4Scaled b :=
  mul_nonneg (gb4Scaled_nonneg a) (gb4Scaled_nonneg b)

/-- Algebraic sliding-window identity. The overlap input is a *geometric count*,
not a positivity assumption. For actual integer intervals it is n minus the
absolute displacement, clipped at zero. The indexing lemma is separate. -/
theorem window_incidence_double_sum {ι κ : Type} (I : Finset ι) (J : Finset κ)
    (K : ι → ι → ℚ) (e : κ → ι → ℚ) (w : ι → ι → ℚ)
    (hc : ∀ i ∈ I, ∀ j ∈ I, (∑ s ∈ J, (e s i * e s j)) = w i j) :
    (∑ i ∈ I, ∑ j ∈ I, (K i j * w i j)) =
      ∑ s ∈ J, ∑ i ∈ I, ∑ j ∈ I, (K i j * (e s i * e s j)) := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ s ∈ J, (K i j * (e s i * e s j)) := by
      apply Finset.sum_congr rfl; intro i hi
      apply Finset.sum_congr rfl; intro j hj
      rw [← hc i hi j hj, Finset.mul_sum]
    _ = ∑ i ∈ I, ∑ s ∈ J, ∑ j ∈ I, (K i j * (e s i * e s j)) := by
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- Conditional lower-bound transfer in the additive window representation.
The two displayed equalities are the physical pair/diagonal count identities. -/
theorem window_energy_lower {κ : Type} (J : Finset κ) (Q N : κ → ℚ)
    (n δ target norm : ℚ) (hn : 0 < n)
    (hQ : ∑ s ∈ J, Q s = n * target) (hN : ∑ s ∈ J, N s = n * norm)
    (hlocal : ∀ s ∈ J, δ * N s ≤ Q s) : δ * norm ≤ target := by
  have hsum := Finset.sum_le_sum hlocal
  rw [← Finset.mul_sum, hN, hQ] at hsum
  apply (mul_le_mul_left hn).mp
  calc n * (δ * norm) = δ * (n * norm) := by ring
    _ ≤ n * target := hsum

/-- Exact promoted residual identity with all containment conditions explicit. -/
theorem conditional_residual_card {α : Type} [DecidableEq α]
    (S B O : Finset α) (hO : O ⊆ S) :
    (S \ B).card - (O \ B).card = (S \ (B ∪ O)).card := by
  have hsub : O \ B ⊆ S \ B := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hO (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

end
end ExactFlickerTheorem.Research.Run45.WaveSegmentFejerPositivityHigherBonfAndQuotientTailBridge
