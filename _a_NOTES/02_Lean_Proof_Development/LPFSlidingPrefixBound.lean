module

public import Mathlib
public import LPFSlidingTailBound

@[expose] public section

open scoped BigOperators
open Classical
open UnitProgression

namespace FiveUP

/-!
# The Sliding Prefix Boundary Bound

This module formalizes the Chinese Remainder Theorem (CRT) continuous mass
approximation for the sliding prefix survivor reserve.

Following the exact boundary-defect architecture:
* C_z : Continuous CRT expected mass
* B_z : Signed prefix boundary defect (C_z - S_z)
* T_z : Geometric remaining tail capacity
* H_z : Allowable defect threshold (C_z - T_z)

We prove that if the physical boundary defect B_z is strictly less than
the allowable defect threshold H_z, the direct integer certificate is
satisfied, and a Goldbach pair unconditionally exists.
-/

/-- The fractional survival rate for a single prime: 1 - (ν_p / p) -/
noncomputable def primeSurvivalFraction (M p : ℕ) : ℝ :=
  1 - (localRayCount M p : ℝ) / (p : ℝ)

/--
C_z: The continuous CRT expected mass for a window of length L.
It assumes perfectly independent fractional survival across all primes ≤ z.
-/
noncomputable def continuousWindowMass (M L z : ℕ) : ℝ :=
  (L : ℝ) * ∏ p ∈ (primeGenerators M).filter (fun p => p ≤ z), primeSurvivalFraction M p

/--
B_z: The structural boundary defect for the sliding window prefix.
This measures exactly how much the discrete physical integer Sieve
diverges from the continuous fractional expectation.
-/
noncomputable def prefixBoundaryDefect (M L z : ℕ) : ℝ :=
  continuousWindowMass M L z - ((prefixSurvivors M L z).card : ℝ)

/--
H_z: The Allowable Defect Threshold.
Because S_final ≥ S_z - T_z, and S_z = C_z - B_z, we require B_z < C_z - T_z.
-/
noncomputable def allowablePrefixDefect (M L z : ℕ) : ℝ :=
  continuousWindowMass M L z - (slidingTailCapacity M L z : ℝ)

/--
The Ultimate Sliding Prefix Certificate:
If the exact boundary defect is strictly less than the allowable defect threshold,
the direct integer certificate is satisfied, and a Goldbach pair exists in W.
-/
theorem goldbach_verified_of_prefix_defect_bound (M L z : ℕ) (hM : 3 ≤ M) (hL : L ≤ M)
    (h_bound : prefixBoundaryDefect M L z < allowablePrefixDefect M L z) :
    0 < (goldbachSet M).card := by
  -- 1. Expand definitions
  unfold prefixBoundaryDefect allowablePrefixDefect at h_bound

  -- 2. Algebraic rearrangement: C_z - S_z < C_z - T_z  ==>  T_z < S_z
  have h_rearrange : (slidingTailCapacity M L z : ℝ) < ((prefixSurvivors M L z).card : ℝ) := by
    linarith

  -- 3. Cast the real-valued inequality back into the exact natural numbers
  have h_nat_lt : slidingTailCapacity M L z < (prefixSurvivors M L z).card := by
    exact_mod_cast h_rearrange

  -- 4. Invoke the Direct Sliding Certificate from LPFSlidingTailBound
  exact goldbach_verified_of_sliding_direct_certificate M L z hM hL h_nat_lt

end FiveUP
