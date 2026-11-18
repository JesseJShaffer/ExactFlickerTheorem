import Mathlib

/-!
R014 staged *uncompiled* definitions-only adapter.
This file does not introduce axioms, sorry, or claims of Lean acceptance.
Use with the pinned FiberSpace Mathlib before importing into the native H3-H6 modules.
Mathematical proofs and precise native membership maps are in the handoff.
-/

namespace FiveUP.R014

/-- Map an odd-half-frame index to its physical lower endpoint. -/
def oddX (n : ℕ) : ℕ := 3 + 2 * n

/-- Geometrical number of admissible sliding window starts covering x,
when 3 ≤ x ≤ M and 1 ≤ L ≤ M-1. Off-domain values are not used in the
mathematical R014 certificate; Lean must preserve the carrier guards. -/
def clippedWeight (M L n : ℕ) : ℕ :=
  min (min L (M - L))
    (min (oddX n - 1) (M - oddX n + 1))

/-- Physical index carrier. -/
def physicalOddIndices (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun n => oddX n ≤ M)

/-- Guarded raw two-sided CRT divisibility, including proper-composite
square thresholds. Each p,q must be certified odd primes in the consumer. -/
def rawOwnerPair (E p q : ℕ) : Finset ℕ :=
  (physicalOddIndices (E / 2)).filter (fun n =>
    p * p ≤ oddX n ∧ q * q ≤ E - oddX n ∧
      p ∣ oddX n ∧ q ∣ E - oddX n)

/-- p is the first proper prime divisor of the lower endpoint. -/
def lowerFirstOwner (p x : ℕ) : Prop :=
  Nat.Prime p ∧ p * p ≤ x ∧ p ∣ x ∧
    ∀ r, Nat.Prime r → r < p → ¬ r ∣ x

/-- q is the first proper prime divisor of the upper endpoint. -/
def upperFirstOwner (q y : ℕ) : Prop :=
  Nat.Prime q ∧ q * q ≤ y ∧ q ∣ y ∧
    ∀ r, Nat.Prime r → r < q → ¬ r ∣ y

/-- Genuine ordered first-owner cell, a subset of the raw CRT cell. -/
def firstOwnerPair (E p q : ℕ) : Finset ℕ :=
  (rawOwnerPair E p q).filter (fun n =>
    lowerFirstOwner p (oddX n) ∧
      upperFirstOwner q (E - oddX n))

/-- A bounded exact wheel screen against explicitly selected earlier primes.
The host bridge will link the wheel set to H3 complete-period classes. -/
def wheelScreen (E p q : ℕ) (small : Finset ℕ) : Finset ℕ :=
  (rawOwnerPair E p q).filter (fun n =>
    ∀ r ∈ small,
      (r < p → ¬ r ∣ oddX n) ∧
      (r < q → ¬ r ∣ E - oddX n))

/-- Semantic unscreened earlier-prime violation set. -/
def tailEarlierViolation (E p q : ℕ) (small : Finset ℕ) (r : ℕ) : Finset ℕ :=
  (wheelScreen E p q small).filter (fun n =>
    Nat.Prime r ∧ r ∉ small ∧
      ((r < p ∧ r ∣ oddX n) ∨
       (r < q ∧ r ∣ E - oddX n)))

/-- Weight on an arbitrary bounded set of physical odd indices. -/
def weightOf (M L : ℕ) (s : Finset ℕ) : ℕ :=
  ∑ n ∈ s, clippedWeight M L n

/-- Strictly finite, deliberately coarse union loss; in the arithmetic
oracle individual lower- and upper-side conditions are charged separately.
This definition charges their union once per prime, so it is still a sound
upper charge but not byte-identical to the primary Python tail-charge number. -/
def earlierTailCharge (E L p q : ℕ) (small : Finset ℕ) : ℕ :=
  ∑ r ∈ (Finset.range (max p q)).filter (fun r => Nat.Prime r ∧ r ∉ small),
    weightOf (E / 2) L (tailEarlierViolation E p q small r)

/-- Nonnegative wheel-and-tail first-owner credit floor. -/
def pairCreditFloor (E L p q : ℕ) (small : Finset ℕ) : ℕ :=
  weightOf (E / 2) L (wheelScreen E p q small) -
    earlierTailCharge E L p q small

/-!
Proof tasks for the developer (no assertions silently assumed):
1. Prove clippedWeight = native H5 slidingStartCoverageMultiplicity
   on oddX n ∈ [3,M], 1≤L≤M−1.
2. Prove firstOwnerPair ⊆ rawOwnerPair, uniqueness and the p=q|E guard.
3. Prove pairCreditFloor ≤ weightOf firstOwnerPair by finite-set union
   upper bound and Nat truncated subtraction.
4. Prove source-level weighted CRT closed-form arithmetic using int quotient
   floors and first moments; show the Python arithmetic matches this Finset.
5. Form pairwise-disjoint cross and Prefix-exit owner pair catalogues,
   inject into R013 C_K and F_K, and transport to H3/H4/H5/H6.
6. Add the strict-certificate consumer and #print axioms in isolated staging.
No theorem of all-even positive margin is supplied by these definitions.
-/

end FiveUP.R014
