module

public import Mathlib
public import LPFSlidingTailBound

@[expose] public section

open scoped BigOperators
open Classical
open UnitProgression

namespace FiveUP

/-!
# CRT Prefix Bounding for the Sliding Certificate

This module formalizes the Chinese Remainder Theorem (CRT) continuous mass
and its relationship to the exact discrete prefix survivors.

By separating the ideal fractional expectation (Continuous Mass) from the
discrete interval clipping (Boundary Error), we construct the final
algebraic bridge:
  Continuous Mass - Boundary Error > Tail Capacity ⟹ Goldbach Pair Exists.
-/

/-- The fractional survival rate for stage p in the sliding window. -/
noncomputable def slidingStageFraction (M p : ℕ) : ℝ :=
  1 - (localRayCount M p : ℝ) / (p : ℝ)

/--
The Continuous Mass: The ideal fractional expectation of survivors
in a window of length L after sieving all primes ≤ z.
-/
noncomputable def slidingContinuousMass (M L z : ℕ) : ℝ :=
  (L : ℝ) * ∏ p ∈ (primeGenerators M).filter (fun p => p ≤ z), slidingStageFraction M p

/--
The Boundary Error: The exact difference between the continuous mass expectation
and the actual discrete integer survivors in the physical prefix.
A positive error means the discrete Sieve removed more than the fraction predicted.
-/
noncomputable def slidingBoundaryError (M L z : ℕ) : ℝ :=
  slidingContinuousMass M L z - ((prefixSurvivors M L z).card : ℝ)

/--
Exact Algebraic Reconstitution:
The physical integer survivor count is mathematically equal to the
continuous mass minus the boundary error.
-/
theorem prefix_survivors_eq_mass_sub_error (M L z : ℕ) :
    ((prefixSurvivors M L z).card : ℝ) = slidingContinuousMass M L z - slidingBoundaryError M L z := by
  unfold slidingBoundaryError
  ring

/--
The Ultimate CRT Sliding Certificate:
If the Continuous Mass, after suffering the physical Boundary Error,
still strictly exceeds the topological Z-ray Tail Capacity,
then a Goldbach pair is unconditionally guaranteed to exist within the window.
-/
theorem goldbach_verified_of_crt_sliding_certificate (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
    (h_cert : (slidingTailCapacity M L z : ℝ) < slidingContinuousMass M L z - slidingBoundaryError M L z) :
    0 < (goldbachSet M).card := by
  -- Substitute the algebraic reconstitution
  have h_sub : (slidingTailCapacity M L z : ℝ) < ((prefixSurvivors M L z).card : ℝ) := by
    calc
      (slidingTailCapacity M L z : ℝ) < slidingContinuousMass M L z - slidingBoundaryError M L z := h_cert
      _ = ((prefixSurvivors M L z).card : ℝ) := (prefix_survivors_eq_mass_sub_error M L z).symm

  -- Cast the strict inequality down to the natural numbers
  have h_nat_cert : slidingTailCapacity M L z < (prefixSurvivors M L z).card := by
    exact_mod_cast h_sub

  -- Feed it directly into the topological Tail Bound extraction theorem
  exact goldbach_verified_of_sliding_direct_certificate M L z hM hL h_nat_cert

end FiveUP
