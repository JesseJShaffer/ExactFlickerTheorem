import Mathlib
import LPFSlidingCoverageWeights
import LPFWindowMultiplicityBridge

/-!
R016: fifth-order CRT tail corrections and exact native clipped carrier weight.
Staged isolated host module: NOT compiled in this environment. No proof placeholders or new assumptions.
Existing H5 and H8 identifiers are reused, not replaced by generic proxies.
The substantive finite-event sitewise and CRT membership theorems below are
recorded as proof obligations and intentionally NOT asserted as Lean theorems.
-/

open scoped BigOperators
open Classical

namespace FiveUP.R016

/-- The actual native H5 clipped-offset coverage weight on a lower endpoint.
    Caller must establish 2 ≤ x ≤ M before using physical semantics. -/
noncomputable def nativeLowerClippedWeight (M L x : ℕ) : ℕ :=
  slidingStartCoverageMultiplicity M L (M - x)

/-- A native carrier use site that preserves all geometry and obstruction
    coordinates without changing the original definitions. -/
noncomputable def nativeWindowCarrierMass (M a L : ℕ) : ℕ :=
  (slidingWindowCandidateSet M a L).card

/-- A genuine native successful window: never substituted for a CRT credit. -/
noncomputable def nativeWindowSuccessMass (M a L : ℕ) : ℕ :=
  (slidingGoldbachWindow M a L).card

/-- Explicit signed odd-order event union envelopes. Arguments are genuine
    labeled-intersection moments, not products of inferred densities. -/
def unionUpper3 (s1 s2 s3 : ℕ) : ℤ :=
  (s1 : ℤ) - (s2 : ℤ) + (s3 : ℤ)

def unionUpper5 (s1 s2 s3 s4 s5 : ℕ) : ℤ :=
  (s1 : ℤ) - (s2 : ℤ) + (s3 : ℤ) - (s4 : ℤ) + (s5 : ℤ)

/-- Four-disjoint-event-label collision credit, to be established by a
    sitewise proof that disjoint four-label groups consume different labels. -/
def unionUpper3AfterFourCredit (s1 s2 s3 fourCredit : ℕ) : ℤ :=
  unionUpper3 s1 s2 s3 - (fourCredit : ℤ)

/-- The intersection of independently certified union upper bounds remains
    an upper bound; no positivity or prime distribution is inferred here. -/
theorem min_of_three_certified_upper_bounds
    {unionMass u15 u5 u4 : ℤ}
    (h15 : unionMass ≤ u15)
    (h5 : unionMass ≤ u5)
    (h4 : unionMass ≤ u4) :
    unionMass ≤ min u15 (min u5 u4) := by
  exact le_min h15 (le_min h5 h4)

/-- Taking an improved upper bound cannot decrease the integer survivor
    lower estimate. This is pure order arithmetic, not Goldbach closure. -/
theorem better_upper_improves_signed_floor
    {mass oldUpper newUpper : ℤ}
    (h : newUpper ≤ oldUpper) :
    mass - oldUpper ≤ mass - newUpper := by
  omega

/-- A symbolic statement preserving the native full-window target and exact
    two prime-factor endpoint positions. Requires a proved sitewise bridge. -/
def rawOwnerCellEligible (E x p q : ℕ) : Prop :=
  6 ≤ E ∧ E % 2 = 0 ∧
  3 ≤ x ∧ x ≤ E / 2 ∧ Odd x ∧
  Nat.Prime p ∧ Nat.Prime q ∧
  p * p ≤ x ∧ q * q ≤ E - x ∧
  p ∣ x ∧ q ∣ E - x

/-!
Mandatory host proof tasks (NO placeholder axioms or sorry):
  1. R016.odd_order_5_upper_sitewise:
       unionWeight ≤ S1−S2+S3−S4+S5 for nonnegative site weights.
       Identity for m>0: sum_{j=1}^{5}(-1)^{j+1} choose(m,j)
       = 1 + choose(m−1,5).
  2. R016.third_upper_exact_excess:
       U3−actual_union = Σ_{sites with m>0} weight*choose(m−1,3).
  3. R016.four_label_matching_excess_credit:
       sum disjoint-fourfold intersections ≤ exact U3 overcharge.
  4. R016.phasewise_credit_le_actual_owner_pair:
       after preserving square guards and earlier-prime event membership.
  5. R016.B15_le_B16_le_Goldbach:
       typed native carrier and H8 multiplicity coordinates required.
  6. R016.primorial_progression_unbounded_third_error:
       explicit raw 19/23 owner family below; keep as separate theorem.

IMPORTANT: `nativeLowerClippedWeight` uses H5's exact offsets. The
native H8 ownership (`lpfSlice`) and obstruction multiplicity bridge are
not automatically identified with raw R016 CRT cells. No native map is
claimed proven by merely importing these modules.
-/

end FiveUP.R016
