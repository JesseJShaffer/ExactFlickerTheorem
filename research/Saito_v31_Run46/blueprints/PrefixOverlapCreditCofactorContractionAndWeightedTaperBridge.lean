module

public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Goldbach.Research.PairedContinuation.NonnegativeSplitBonferroniAndPriority7ObstructionBridge
public import RiemannHypothesis.Research.OneSidedFejerWeilAndQuotientFirstPrimeEXBridge
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Run46.PrefixOverlap
open scoped BigOperators
@[expose] public section

/-- Interval credit from signed prefix conservation. -/
theorem prefix_interval_credit (C D Sc Sd dlo shi slo : ℤ)
    (hC : C = D - Sc + Sd) (hn : 0 ≤ C) (hd : dlo ≤ D)
    (hs : Sc ≤ shi) (ht : slo ≤ Sd) : max 0 (dlo - shi + slo) ≤ C := by
  apply max_le hn
  linarith

/-- The block-additive credit is conservative; the omitted cross-block
intersections carry nonnegative credit. -/
theorem prefix_credit_two_step (C₁ C₂ cross : ℤ) (h : 0 ≤ cross) :
    C₁ + C₂ ≤ C₁ + C₂ + cross := by linarith

/-- Finite telescope of nonnegative cross-block credits. -/
theorem prefix_credit_telescope (n : ℕ) (C X : ℕ → ℤ)
    (h : ∀ i ∈ Finset.range n, 0 ≤ X i) :
    (∑ i ∈ Finset.range n, C i) ≤ ∑ i ∈ Finset.range n, (C i + X i) := by
  apply Finset.sum_le_sum
  intro i hi
  have hn := h i hi
  linarith

/-- Source-product exclusion, with the physical cofactor witness retained. -/
theorem cofactor_product_filter (p q u U : ℕ) (hu : q * u ≤ U)
    (hp : p ∣ u) (hpos : 0 < u) : p * q ≤ U := by
  have hp' : p ≤ u := Nat.le_of_dvd hpos hp
  calc p * q = q * p := Nat.mul_comm _ _
    _ ≤ q * u := Nat.mul_le_mul_left q hp'
    _ ≤ U := hu

/-- Stronger square-horizon filter for the first composite cofactor source.
The minFac square-onset producer supplies hp in the physical application. -/
theorem cofactor_square_filter (p q u U : ℕ) (hu : q * u ≤ U)
    (hp : p * p ≤ u) : q * (p * p) ≤ U :=
  (Nat.mul_le_mul_left q hp).trans hu

/-- With the interval and sixth-derivative envelope fixed, halving the panel
spacing contracts the composite Boole remainder by the exact factor 64. -/
theorem boole_half_spacing (L h M : ℚ) :
    64 * (2 * L * (h / 2) ^ 6 * M / 945) = 2 * L * h ^ 6 * M / 945 := by ring

/-- Weighted-window energy receiver. The actual incidence and norm identities
are the explicit obligations supplied by the Pillar 34 interface. -/
theorem weighted_energy_receiver (δ norm energy winNorm winEnergy : ℚ)
    (hn : 0 < norm) (hnorm : winNorm = norm) (he : winEnergy = norm * energy)
    (hl : δ * winNorm ≤ winEnergy) : δ ≤ energy := by
  rw [hnorm, he] at hl
  exact le_of_mul_le_mul_right (by linarith : δ * norm ≤ energy * norm) hn

end ExactFlickerTheorem.Run46.PrefixOverlap
