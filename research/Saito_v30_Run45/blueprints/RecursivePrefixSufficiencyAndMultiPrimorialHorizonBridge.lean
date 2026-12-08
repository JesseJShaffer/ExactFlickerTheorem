module

public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Goldbach.Research.PairedContinuation.HeadOnlyRationalSlopeLatticeAndGridNewtonBridge
public import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Run45.RecursivePrefixSufficiencyAndMultiPrimorialHorizonBridge
open scoped BigOperators
open LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge (vpNat)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (depthPulse)
@[expose] public section

/-- The same original source prefix suffices for every composite in the promoted frame. -/
theorem promoted_frame_source {A P x : ℕ} (hP : P ≤ A) (hx : x < A * P)
    (hx2 : 2 ≤ x) (hn : ¬ x.Prime) : x.minFac < A :=
  recursive_prefix_minFac_lt hx2 (lt_of_lt_of_le hx (multi_primorial_self_contained_horizon hP)) hn

/-- The residual after removal of all original prefix sources has at most one prime factor. -/
theorem promoted_frame_residual {A P x m : ℕ} (hP : P ≤ A) (hx : x < A * P)
    (hm : 1 ≤ m) (hmx : m ≤ x)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → A ≤ p) : m = 1 ∨ m.Prime :=
  strip_below_anchor_leaves_one_or_prime hm hmx
    (lt_of_lt_of_le hx (multi_primorial_self_contained_horizon hP)) hrough

/-- No re-evaluation of incorporated depths under a minimal-lock translation. -/
theorem inherited_depth {H B p r t : ℕ} (hp : p.Prime) (hpH : p ≤ H)
    (hr1 : 1 ≤ r) (hrB : r ≤ B) :
    vpNat p (t * minimalLockAnchor H B + r) = vpNat p r ∧
    (r < t * minimalLockAnchor H B → vpNat p (t * minimalLockAnchor H B - r) = vpNat p r) :=
  minimalLockAnchor_valuation_lock hp hpH hr1 hrB

/-- A single conditional receiver for all three mirrored branches of #167. -/
theorem joint_pulse_three_branches (S : Finset ℤ) (E : ℤ) (p i j : ℕ) :
    mirroredJointPulse S E p i j =
      if (p : ℤ) ^ min i j ∣ E then
        if j ≤ i then maskedDepthCount S p i else ∑ x ∈ S, depthPulse p j (E - x)
      else 0 := by
  by_cases h : (p : ℤ) ^ min i j ∣ E
  · rw [if_pos h]
    rcases le_or_gt j i with hji | hij
    · rw [if_pos hji]; rw [min_eq_right hji] at h
      exact mirroredJointPulse_eq_left_of_le S E p i j hji h
    · rw [if_neg (not_le.mpr hij)]; rw [min_eq_left (le_of_lt hij)] at h
      exact mirroredJointPulse_eq_right_of_lt S E p i j hij h
  · rw [if_neg h]; exact mirroredJointPulse_eq_zero_of_not_dvd S E p i j h

end
end ExactFlickerTheorem.Research.Run45.RecursivePrefixSufficiencyAndMultiPrimorialHorizonBridge
