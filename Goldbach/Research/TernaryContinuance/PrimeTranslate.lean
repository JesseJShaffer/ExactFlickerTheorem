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
  obtain ⟨G⟩ := goldbach_below_13273260 (E := N - p) (by lia) (by lia) (by lia)
  exact ⟨p, G.p₁, G.p₂, hp, G.hp₁, G.hp₂, by lia [G.h_sum]⟩

private def anchors : Finset ℕ :=
  {3, 12000017, 24000001, 36000007, 48000013, 60000011, 72000007, 84000013, 96000011}

set_option maxRecDepth 65536 in
private theorem anchors_prime {p : ℕ} (hp : p ∈ anchors) : p.Prime ∧ p % 2 = 1 := by
  simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with h | h | h | h | h | h | h | h | h <;> subst p <;> norm_num

/-- The nine certified third-prime intervals overlap. Every odd target
from 7 through the last interval endpoint has a native three-prime witness. -/
theorem ternary_through_109273269 {N : ℕ} (hlo : 7 ≤ N) (hhi : N ≤ 109273269)
    (hodd : N % 2 = 1) : IsThreeUnifiedPrimeSum N := by
  have cover : ∃ p ∈ anchors, p + 4 ≤ N ∧ N ≤ p + 13273258 := by
    simp only [anchors, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
    lia
  obtain ⟨p, hp, hl, hu⟩ := cover
  obtain ⟨hprime, hpo⟩ := anchors_prime hp
  exact ternary_on_prime_translate hprime hpo hodd hl hu

end ExactFlickerTheorem.Goldbach.Research.TernaryContinuance
