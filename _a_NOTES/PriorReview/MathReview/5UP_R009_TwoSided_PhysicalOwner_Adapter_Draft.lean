/-!
5UP R009: staged Mathlib-first two-sided physical owner interface.
No new axiom/sorry. NOT COMPILED. No V71 imports in this standalone file.
Native V71 Raw/Q*/K/J must be mapped through an explicit host-checked
parity/clip/period/cubic/TailClear hypothesis; this is NOT a native equality.

Research-grade arithmetic claim:
Take a self-prime-corrected lower Prefix, remove already processed *proper*
prime-divisor strikes from BOTH endpoints, and charge all later divisors only
on the remaining carrier. Exact processed lower/upper intersection is a
composite/composite credit, not a Goldbach witness and not equal to native J.
-/
import Mathlib

namespace FiveUP.R009Draft

noncomputable def oddCarrier (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter Odd

noncomputable def oddPrimePrefix (b : ℕ) : Finset ℕ :=
  (Finset.Icc 3 b).filter Nat.Prime

/-- A small prime is a proper obstruction only when it is smaller than x. -/
def properPrimeObstructs (p x : ℕ) : Prop :=
  Nat.Prime p ∧ p < x ∧ p ∣ x

noncomputable def prefixSafe (M b : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x =>
    ∀ p ∈ oddPrimePrefix b, ¬ properPrimeObstructs p x)

noncomputable def lowerOwnerPrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt M)).filter Nat.Prime

noncomputable def upperOwnerPrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (2 * M - 3))).filter Nat.Prime

noncomputable def lowerHit (M b p : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter (fun x => properPrimeObstructs p x)

noncomputable def upperHit (M b q : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter (fun x => properPrimeObstructs q (2 * M - x))

noncomputable def lowerProcessed (M b cutoff : ℕ) : Finset ℕ :=
  (lowerOwnerPrimes M).biUnion (fun p =>
    if p ≤ cutoff then lowerHit M b p else ∅)

noncomputable def upperProcessed (M b cutoff : ℕ) : Finset ℕ :=
  (upperOwnerPrimes M).biUnion (fun q =>
    if q ≤ cutoff then upperHit M b q else ∅)

noncomputable def residualCarrier (M b lowerCut upperCut : ℕ) : Finset ℕ :=
  prefixSafe M b \ (lowerProcessed M b lowerCut ∪ upperProcessed M b upperCut)

noncomputable def processedOverlap (M b lowerCut upperCut : ℕ) : Finset ℕ :=
  lowerProcessed M b lowerCut ∩ upperProcessed M b upperCut

noncomputable def lowerTailWeight (M b lowerCut upperCut : ℕ) : ℕ :=
  ∑ p ∈ lowerOwnerPrimes M,
    if lowerCut < p then
      ((residualCarrier M b lowerCut upperCut) ∩ lowerHit M b p).card
    else 0

noncomputable def upperTailWeight (M b lowerCut upperCut : ℕ) : ℕ :=
  ∑ q ∈ upperOwnerPrimes M,
    if upperCut < q then
      ((residualCarrier M b lowerCut upperCut) ∩ upperHit M b q).card
    else 0

/-- Signed bound: integer subtraction must not be Nat truncated subtraction. -/
noncomputable def twoSidedLowerCertificate
    (M b lowerCut upperCut : ℕ) : ℤ :=
  ((residualCarrier M b lowerCut upperCut).card : ℤ)
    - (lowerTailWeight M b lowerCut upperCut : ℤ)
    - (upperTailWeight M b lowerCut upperCut : ℤ)

noncomputable def physicalPrimeWitnesses (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => Nat.Prime x ∧ Nat.Prime (2 * M - x))

/-- Checked purely algebraic bridge once cardinal and incidence bounds exist. -/
theorem signed_capacity_from_residual_cover
    (survivors residual tailBad tailLower tailUpper : ℤ)
    (h_exact : survivors = residual - tailBad)
    (h_tail : tailBad ≤ tailLower + tailUpper) :
    residual - tailLower - tailUpper ≤ survivors := by
  omega

/-- Intersecting certified lower and upper processed hits is a valid
    double-composite population provided the hit predicates are proper. -/
theorem processed_overlap_has_both
    (M b cl cu x : ℕ)
    (hx : x ∈ processedOverlap M b cl cu) :
    x ∈ lowerProcessed M b cl ∧ x ∈ upperProcessed M b cu := by
  exact Finset.mem_inter.mp hx

/-- Correct ordering of two-sided stage removal on a common Finset carrier. -/
theorem residual_subset_prefix (M b cl cu : ℕ) :
    residualCarrier M b cl cu ⊆ prefixSafe M b := by
  intro x hx
  exact (Finset.mem_sdiff.mp hx).1

/-!
Host Lean obligations, intentionally NOT postulated as axioms:
  1. prime witness set = residual not struck by any remaining proper owner;
  2. two-sided residual bad-set card ≤ lowerTailWeight + upperTailWeight;
  3. hence twoSidedLowerCertificate ≤ card physicalPrimeWitnesses;
  4. stage and rescued-Prefix monotonicity;
  5. native C12/C13 guarded common-coordinate maps, not raw equalities;
  6. independent all-even lowerCertificate >= 1 (NOT established here).
The first generic signed lemma above is NOT a substitute for the set-cover proof.
-/
end FiveUP.R009Draft
