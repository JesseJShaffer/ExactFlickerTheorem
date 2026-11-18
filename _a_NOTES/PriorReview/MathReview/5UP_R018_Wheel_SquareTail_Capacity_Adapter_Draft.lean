import Mathlib

/-!
R018 isolated research draft. No modifications to the installed FiveUP kernel.
This file uses only Mathlib definitions so that the new physical objects can
be compiled separately on the authorized host before native transport.
It is not asserted compiled in the generation environment.

Target E=2*M >= 6; x is the smaller odd endpoint 3<=x<=M and y=2*M-x.
The pairedWheel deliberately excludes prime endpoint self-exceptions; it is a
SUBSET of the actual base survivor set when the same prime cutoff is used.
The squareTailRay tests a necessary condition for actual prime first-owner
obstruction; it is not asserted to equal the native antiShield first-owner slice.
-/

namespace FiveUP.R018Draft

open Finset
open scoped BigOperators

/-- The smaller odd endpoint with no *raw* small-prime divisor on either side. -/
noncomputable def pairedWheel (M z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter fun x =>
    x % 2 = 1 ∧
      ∀ p : ℕ, Nat.Prime p → p ≤ z → ¬ p ∣ x ∧ ¬ p ∣ (2 * M - x)

/-- Raw q divisibility, charged on the wheel without proper-factor clipping. -/
noncomputable def rawTailRay (M z q : ℕ) : Finset ℕ :=
  (pairedWheel M z).filter fun x => q ∣ x ∨ q ∣ (2 * M - x)

/-- First-owner-necessary square clipping on BOTH endpoints. -/
noncomputable def squareTailRay (M z q : ℕ) : Finset ℕ :=
  (pairedWheel M z).filter fun x =>
    (q ∣ x ∧ q*q ≤ x) ∨ (q ∣ (2*M-x) ∧ q*q ≤ 2*M-x)

/-- All odd prime tail labels capable of being a least factor of a composite
endpoint x or 2*M-x on the physical carrier. -/
noncomputable def tailPrimes (M z : ℕ) : Finset ℕ :=
  (Finset.Icc (z+1) (Nat.sqrt (2*M-3))).filter Nat.Prime

/-- Signed integer lower-bound expression for a proposed disjoint owner-label
matching. The matching-disjointness predicate and cardinal theorem are
specifications for the host Lean build, not assumed here. -/
noncomputable def wheelSquareCertificate
    (M z : ℕ) (edges : Finset (ℕ × ℕ)) : ℤ :=
  ((pairedWheel M z).card : ℤ) -
  ((∑ q ∈ tailPrimes M z, (squareTailRay M z q).card : ℕ) : ℤ) +
  ((∑ e ∈ edges,
       ((squareTailRay M z e.1) ∩ (squareTailRay M z e.2)).card : ℕ) : ℤ)

/-- Elementary square-guard implication, not a first-owner equivalence. -/
theorem lower_square_necessary_implies_raw
    (q x : ℕ) (h : q ∣ x ∧ q*q ≤ x) : q ∣ x := h.1

/-- If x<=y, an equal-prime resonant lower square guard is automatically
bounded by the upper endpoint. -/
theorem lower_square_le_upper
    (q x y : ℕ) (hxy : x ≤ y) (hqx : q*q ≤ x) : q*q ≤ y := by
  omega

/-!
HOST PROOF OBLIGATIONS (not axioms, not admitted theorems):
1. Show (squareTailRay M z q) ⊆ (rawTailRay M z q).
2. For any composite endpoint in pairedWheel M z, its Nat.minFac q is >z,
   q<=sqrt(2*M-3), and the corresponding squareTailRay hits x.
3. For edge labels all distinct and drawn from tailPrimes, establish
   wheelSquareCertificate <= card of Goldbach lower-prime witnesses.
4. Show exact floor-count of permitted residues modulo W_z; branch CRT counts
   are clipped separately on x>=q*q and x<=2*M-q*q.
5. Carry x ↦ M-x and all parity/endpoint guards into native
   antiShieldBaseOffsets / antiShieldTailBlockedOffsets (09B/09C); do not
   identify this deliberately narrow pairedWheel with the native base.
6. Prove the quantitative fixed-z upper envelope with H_z(sqrt M) and use
   the divergence of reciprocal primes to show eventual NEGATIVITY of this
   particular wheel+matching certificate for each fixed z.
7. The required growing-cutoff/all-even strict margin remains OPEN.
-/

end FiveUP.R018Draft
