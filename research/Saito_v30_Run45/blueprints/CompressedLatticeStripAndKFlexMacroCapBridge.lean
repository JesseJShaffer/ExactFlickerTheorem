module

public import Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Run45.CompressedLatticeStripAndKFlexMacroCapBridge
open scoped BigOperators
open LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge
@[expose] public section

/-- The receiver consumes a cover and per-block bounds, not a hidden prime floor. -/
theorem macro_block_prime_floor {a U q0 cutoff : ℕ} (hcut : cutoff ≤ q0)
    {ι : Type} (I : Finset ι) (B : ι → Finset (ℕ × ℕ)) (cap : ι → ℕ)
    (R : Finset ℕ)
    (hR : ∀ x ∈ R, 2 ≤ x ∧ a ≤ x ∧ x ≤ U ∧ HeadRough q0 x)
    (hcov : ∀ q u : ℕ, a ≤ q * u → q * u ≤ U → q0 ≤ q → q ≤ u →
      HeadRough cutoff q → HeadRough cutoff u → (q, u) ∈ I.biUnion B)
    (hcap : ∀ i ∈ I, (B i).card ≤ cap i) :
    R.card - (∑ i ∈ I, cap i) ≤ (R.filter Nat.Prime).card := by
  have hsum : (I.biUnion B).card ≤ ∑ i ∈ I, cap i :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum hcap)
  exact le_trans (Nat.sub_le_sub_left hsum R.card)
    (headOnly_prime_floor_of_relaxed_pairs hcut R (I.biUnion B) hR hcov)

/-- A rational tangent to the lower reciprocal boundary is conservative. -/
theorem tangent_lower (a q m : ℚ) (ha : 0 ≤ a) (hq : 0 < q) (hm : 0 < m) :
    a * (2 * m - q) / (m * m) ≤ a / q := by
  apply (div_le_div_iff₀ (mul_pos hm hm) hq).2
  nlinarith [mul_nonneg ha (sq_nonneg (q - m))]

/-- The secant of the upper reciprocal boundary covers the whole block. -/
theorem secant_upper (U l q h : ℚ) (hU : 0 ≤ U) (hl : 0 < l)
    (hlq : l ≤ q) (hqh : q ≤ h) :
    U / q ≤ U * (l + h - q) / (l * h) := by
  have hq : 0 < q := lt_of_lt_of_le hl hlq
  have hh : 0 < h := lt_of_lt_of_le hq hqh
  apply (div_le_div_iff₀ hq (mul_pos hl hh)).2
  nlinarith [mul_nonneg hU (mul_nonneg (sub_nonneg.mpr hlq) (sub_nonneg.mpr hqh))]

/-- Existing physical slope identity, retained at the macro receiver. -/
theorem slope_square (b c q u t : ℤ) (ht : t = c * q + b * u) :
    4 * b * c * (q * u) = t ^ 2 - (t - 2 * c * q) ^ 2 :=
  rational_slope_strip_four_bc_sq_diff b c q u t ht

end
end ExactFlickerTheorem.Research.Run45.CompressedLatticeStripAndKFlexMacroCapBridge
