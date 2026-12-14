module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge
public import RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge
public import RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge
public import RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.FoldedCrescentBernsteinAndPhaseCovariantTailBridge
@[expose] public section

-- Quarantined source welds. These aliases deliberately retain the native hypotheses.
abbrev native_pencil :=
  @ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules.mobiusUnitInversion_kRoot_normSq_sub
abbrev native_flicker_projection :=
  @ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge.complexPulseGridFlicker_eq_complexQuotientZoneFlicker
abbrev native_full_burau :=
  @ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge.waveShearCharCarrier_eval_eq_cardinal
abbrev native_gauss_timing :=
  @ExactFlickerTheorem.RiemannHypothesis.Research.ComplexExactFlickerDeRehydratorAndTimingOffsetsBridge.gaussPowClock_timing_offset
abbrev native_gauss_conjugation_tie :=
  @ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge.gauss_conjugation_support_and_owner_flip_iff

-- Exact mathematical identity: reciprocal reflection descends through the fold.
noncomputable def foldedW (s : ℂ) : ℂ := 4 * s * (1 - s)

theorem foldedW_reflect (s : ℂ) : foldedW (1 - s) = foldedW s := by
  unfold foldedW
  ring

-- Conditional receiver. The analytic coefficient-product producer remains separate.
open scoped BigOperators

theorem folded_product_moment_recurrence (a M : ℕ → ℚ) (n : ℕ)
    (ha : a 0 = 1)
    (h : (↑(n + 1) : ℚ) * a (n + 1) +
      (∑ j ∈ Finset.range (n + 1), a j * M (n + 1 - j)) = 0) :
    M (n + 1) = -(↑(n + 1) : ℚ) * a (n + 1) -
      (∑ j ∈ Finset.range n, a (j + 1) * M (n + 1 - (j + 1))) := by
  rw [Finset.sum_range_succ'] at h
  simp only [ha, Nat.sub_zero, one_mul] at h
  linarith

theorem folded_reciprocal_identity (u : ℚ) (hu : u ≠ 0) :
    - (1 - u) ^ 2 / (4 * u) = (2 - u - 1 / u) / 4 := by
  field_simp [hu]
  ring

theorem bernstein_atom_nonnegative (n k : ℕ) (v : ℚ) (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    0 ≤ (Nat.choose n k : ℚ) * v ^ (k + 1) * (1 - v) ^ (n - k) := by
  have h : 0 ≤ 1 - v := sub_nonneg.mpr hv₁
  positivity

theorem nonreal_pair_quadratic_witness (c d : ℚ) (h : c ≠ 0 ∨ d ≠ 0) :
    ∃ a b : ℚ, c * (a ^ 2 - b ^ 2) - 2 * d * a * b < 0 := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · refine ⟨1, 0, ?_⟩
    nlinarith
  · have hd : d ≠ 0 := h.resolve_left (fun hn => hn hc)
    refine ⟨1, d, ?_⟩
    rw [hc]
    nlinarith [sq_pos_of_ne_zero hd]
  · refine ⟨0, 1, ?_⟩
    nlinarith

theorem complex_mul_norm_sq (a b c d : ℚ) :
    (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 =
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring

theorem phase_covariant_squared_margin (r v e : ℚ) (h : r ^ 2 < v) (he : 0 < e) :
    0 < e * v - e * r ^ 2 := by
  exact sub_pos.mpr (mul_lt_mul_of_pos_left h he)

end
end ExactFlickerTheorem.RiemannHypothesis.Research.FoldedCrescentBernsteinAndPhaseCovariantTailBridge
