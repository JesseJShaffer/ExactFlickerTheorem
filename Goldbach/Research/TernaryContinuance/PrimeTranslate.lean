import Goldbach.TernaryCrossover
import Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand
import Mathlib.Tactic.NormNum.Prime

/-! The third prime can move. Each odd prime translates the proved finite
binary prefix to an interval of certified odd targets. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.TernaryContinuance

open Goldbach.TernaryCrossover (IsThreeUnifiedPrimeSum)
open Goldbach.Research.ProofPathChecks.GreatestFactorTransferBand (goldbach_below_13273260)

/-- This uses the existing binary prefix on the remainder at this target. -/
theorem ternary_on_prime_translate {N p : ℕ} (hp : p.Prime) (hpo : p % 2 = 1)
    (hN : N % 2 = 1) (hlo : p + 4 ≤ N) (hhi : N ≤ p + 13273258) :
    IsThreeUnifiedPrimeSum N := by
  have hsub : N - p + p = N := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_right p 4) hlo)
  have h4 : 4 ≤ N - p := by linarith only [hlo, hsub]
  have hlt : N - p < 13273260 := by linarith only [hhi, hsub]
  have hEven : (N - p) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (N - p) with h0 | h1
    · exact h0
    · exfalso
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, h1, hpo, hN] at hm
      norm_num at hm
  obtain ⟨G⟩ := goldbach_below_13273260 (E := N - p) h4 hlt hEven
  exact ⟨p, G.p₁, G.p₂, hp, G.hp₁, G.hp₂, by linarith only [hsub, G.h_sum]⟩

private def anchors : Finset ℕ :=
  {3, 12000017, 24000001, 36000007, 48000013, 60000011, 72000007, 84000013, 96000011}

private theorem anchors_prime {p : ℕ} (hp : p ∈ anchors) : p.Prime ∧ p % 2 = 1 := by
  simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, rfl⟩

/-- The nine certified third-prime intervals overlap. Every odd target
from 7 through the last interval endpoint has a native three-prime witness. -/
theorem ternary_through_109273269 {N : ℕ} (hlo : 7 ≤ N) (hhi : N ≤ 109273269)
    (hodd : N % 2 = 1) : IsThreeUnifiedPrimeSum N := by
  have cover : ∃ p ∈ anchors, p + 4 ≤ N ∧ N ≤ p + 13273258 := by
    simp only [anchors, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
    rcases le_or_gt N 13273261 with h1 | h1
    · left; exact ⟨by linarith only [hlo], by linarith only [h1]⟩
    right; rcases le_or_gt N 25273275 with h2 | h2
    · left; exact ⟨by linarith only [h1], by linarith only [h2]⟩
    right; rcases le_or_gt N 37273259 with h3 | h3
    · left; exact ⟨by linarith only [h2], by linarith only [h3]⟩
    right; rcases le_or_gt N 49273265 with h4 | h4
    · left; exact ⟨by linarith only [h3], by linarith only [h4]⟩
    right; rcases le_or_gt N 61273271 with h5 | h5
    · left; exact ⟨by linarith only [h4], by linarith only [h5]⟩
    right; rcases le_or_gt N 73273269 with h6 | h6
    · left; exact ⟨by linarith only [h5], by linarith only [h6]⟩
    right; rcases le_or_gt N 85273265 with h7 | h7
    · left; exact ⟨by linarith only [h6], by linarith only [h7]⟩
    right; rcases le_or_gt N 97273271 with h8 | h8
    · left; exact ⟨by linarith only [h7], by linarith only [h8]⟩
    right; exact ⟨by linarith only [h8], by linarith only [hhi]⟩
  obtain ⟨p, hp, hl, hu⟩ := cover
  obtain ⟨hprime, hpo⟩ := anchors_prime hp
  exact ternary_on_prime_translate hprime hpo hodd hl hu

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
