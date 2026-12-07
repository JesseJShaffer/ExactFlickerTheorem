import Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
import Mathlib.Tactic.NormNum

namespace Saito.Run37.ChiralCatalanW1

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan
open scoped BigOperators

theorem chiral_lane_square_immunity_and_odd_partition
    (S : Finset ℕ) (f : ℕ → ℚ) (ho : ∀ n ∈ S, n % 2 = 1) :
    (∀ t : ℕ, t^2 % 4 ≠ 3) ∧
    chiralCatSum 1 S f + chiralCatSum 3 S f = ∑ n ∈ S, f n / (n : ℚ)^2 := by
  have src := chiralSplit_pven_catalan_shellMeter_squareImmunity_and_dualTelescope
  exact ⟨src.2.1, (src.1 S f ho).1⟩

private def independentSquare (j shared : ℕ) := j - shared

theorem carbonized_shared_source_species_separation
    (U : ℕ) (bank : Finset ℕ)
    (h : bank = (Finset.Icc 2 (Nat.sqrt U)).filter Nat.Prime) :
    (∀ p : ℕ, p ∈ bank ↔ 2 ≤ p ∧ p ≤ Nat.sqrt U ∧ p.Prime) ∧
    (1215 : ℕ) = 3^5 * 5 ∧ independentSquare 1 1 = 0 ∧
    (4725 : ℕ) = 3^3 * 5^2 * 7 ∧ independentSquare 1 0 = 1 := by
  refine ⟨?_, ?_⟩
  · intro p
    simp only [h, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  · norm_num [independentSquare]

theorem smooth_flicker_set_equality_weight_preservation
    {A B : Finset ℕ} (h : A = B) (w : ℕ → ℚ) :
    ∑ n ∈ A, w n = ∑ n ∈ B, w n := by
  rw [h]

theorem one_sided_collar_fiveup_species_exclusions
    {N s : ℕ} (hs : N^2 < s) :
    (∀ a b : ℕ, a ≤ N → b ≤ N → s ≠ a*b) ∧
    (∀ a b c d : ℕ, a*b ≤ N → c*d ≤ N → s ≠ (a*b)*(c*d)) := by
  have hpair : ∀ a b : ℕ, a ≤ N → b ≤ N → s ≠ a*b := by
    intro a b ha hb he
    have hle := Nat.mul_le_mul ha hb
    rw [← he, ← pow_two] at hle
    exact (not_lt_of_ge hle) hs
  exact ⟨hpair, fun a b c d => hpair (a*b) (c*d)⟩

end Saito.Run37.ChiralCatalanW1
