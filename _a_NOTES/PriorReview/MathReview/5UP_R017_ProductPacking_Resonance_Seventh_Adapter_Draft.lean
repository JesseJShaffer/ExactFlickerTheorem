import Mathlib
import LPFSlidingCoverageWeights
import LPFWindowMultiplicityBridge

/-!
# R017: prime-product packing and resonance-compressed seventh-order CRT tails

Staged only; not host compiled in this environment.
No proof holes or new axioms. Generic order consequences are the only proved lemmas below.
The arithmetic binomial, prime-product and native first-owner bridge are explicitly
recorded as proof obligations, not asserted as proved Lean theorems.
-/

open Classical
open scoped BigOperators

namespace FiveUP.R017

/-- Preserve the exact H5 native weight, not a flat L at boundary offsets. -/
noncomputable def nativeLowerWeight (M L x : ℕ) : ℕ :=
  slidingStartCoverageMultiplicity M L (M - x)

/-- The R017 raw ordered (p,q) candidate needs all of these physical guards. -/
def rawOwnerPair (E x p q : ℕ) : Prop :=
  6 ≤ E ∧ E % 2 = 0 ∧ 3 ≤ x ∧ Odd x ∧ x ≤ E / 2 ∧
  Nat.Prime p ∧ Nat.Prime q ∧
  p * p ≤ x ∧ q * q ≤ E - x ∧ p ∣ x ∧ q ∣ E - x

/-- Lower and upper previous-owner exclusion events, not yet quotiented by resonance. -/
def lowerEarlierEvent (x r : ℕ) : Prop := r ∣ x

def upperEarlierEvent (E x r : ℕ) : Prop := r ∣ E - x

/-- Seventh-order union upper expression in *signed* arithmetic. -/
def oddUpper7 (s1 s2 s3 s4 s5 s6 s7 : ℕ) : ℤ :=
  (s1 : ℤ) - (s2 : ℤ) + (s3 : ℤ) - (s4 : ℤ) +
    (s5 : ℤ) - (s6 : ℤ) + (s7 : ℤ)

/-- The upper bounds are separately justified by sitewise Bonferroni theorems. -/
theorem min_of_certified_uppers
    {unionMass oldUpper compressedUpper : ℤ}
    (hold : unionMass ≤ oldUpper)
    (hnew : unionMass ≤ compressedUpper) :
    unionMass ≤ min oldUpper compressedUpper := by
  exact le_min hold hnew

/-- A strictly better upper cannot weaken the signed reserve certificate. -/
theorem signed_floor_mono
    {reserve oldUpper newUpper : ℤ}
    (h : newUpper ≤ oldUpper) :
    reserve - oldUpper ≤ reserve - newUpper := by
  omega

/-- The newly defined weight is a direct alias of the original H5 weight. -/
theorem nativeLowerWeight_def (M L x : ℕ) :
    nativeLowerWeight M L x = slidingStartCoverageMultiplicity M L (M - x) := by
  rfl

/-!
Required isolated host proof tasks:

(1) `same_prime_two_endpoint_resonance`:
    x≤E, r∣E => (r∣x ↔ r∣(E-x)); and both divisibilities imply r∣E.
    For r<p and r<q, these events may therefore be merged ONLY if r∣E.

(2) `distinct_prime_product_divides_cofactor`:
    With rawOwnerPair and k distinct earlier primes r_i<p dividing x,
    p*Πr_i ≤ x ≤ E/2. Likewise for upper q and s_j<q.
    Use actual first-owner, parity and square guards; do not infer from
    mere divisibility that p is the least proper prime factor.

(3) `productSupportCap_eventMultiplicity_le`:
    Enumerate the split k_low+k_upper via minimal prime products and
    the endpoint inequalities. Preserve an explicit invalid/empty raw-cell case.

(4) `odd_seventh_sitewise_identity`:
    For m>0, sum_{j=1}^7 (-1)^(j+1)*Nat.choose m j
    = 1+Nat.choose (m-1) 7. Zero when m=0.
    Therefore seventh-order intersection sum upper-bounds actual union.

(5) `resonantCompressedUnion_eq_originalUnion`:
    Map duplicate lower and upper r-event labels to one label when r|E;
    show *union* equality and nonincreasing event multiplicity.

(6) `R017_credit_floor_le_actual_first_owner`:
    Transport CRT phase first moments and odd-grid to native H5 weight,
    then restrict to H8 least-owner/TrackB conditional first-tail-owner
    semantics through an explicit membership injection, not just imports.

(7) `B16_le_B17_le_weightedGoldbachSuccess`:
    Use only disjoint genuine first-owner cells and independently valid
    union upper bounds. Global strict B17>0 for every even E remains OPEN.

NO new theorem asserts 4-7 above until the host proves them. The R017
arithmetic checks do not constitute kernel acceptance, and the native
TrackB anti-shield base/tail owner carrier is not silently identified with
raw two-sided CRT candidate cells.
-/

end FiveUP.R017
