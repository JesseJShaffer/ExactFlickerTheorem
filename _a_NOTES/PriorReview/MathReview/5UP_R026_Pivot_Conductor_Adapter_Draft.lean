import Mathlib

/-!
R026: pivot-paired squarefree Möbius conductor boundary.
STAGED/UNCOMPILED. No new axioms and no proof holes.
The native R025/R020C physical source/cofactor transport and a proof that
actual squarefree divisors pair under a toggled pivot are separate host tasks.
-/

open Classical
open scoped BigOperators

namespace FiveUP.R026

/-- A finite active-prime radical; r is an independently established prime
    divisor of its physical source or upper-cofactor complement. -/
def activeRadical (activeHits : Finset ℕ) : ℕ := ∏ r ∈ activeHits, r

/-- The only uncancelled tail terms after pivot pairing are in D/r < e ≤ D.
    Using `r * e > D` avoids rational coercions. -/
def pivotBand (D r : ℕ) (otherDivisors : Finset ℕ) : Finset ℕ :=
  otherDivisors.filter (fun e => e ≤ D ∧ D < r * e)

/-- Counts of the two signs of the Möbius values on this boundary band. -/
def negativeHighSourceCharge (D r : ℕ) (otherDivisors : Finset ℕ)
    (mu : ℕ → ℤ) : ℕ :=
  ((pivotBand D r otherDivisors).filter (fun e => mu e = 1)).card

def positiveHighCofactorCharge (D r : ℕ) (otherDivisors : Finset ℕ)
    (mu : ℕ → ℤ) : ℕ :=
  ((pivotBand D r otherDivisors).filter (fun e => mu e = -1)).card

/-- The positive and negative boundary signed contributions on one physical site. -/
def signedPivotTail (positive negative : ℕ) : ℤ :=
  (positive : ℤ) - (negative : ℤ)

/-- The exact boundary signed value dominates its negative count. -/
theorem sourceTail_ge_negativeCharge (positive negative : ℕ) :
    - (negative : ℤ) ≤ signedPivotTail positive negative := by
  unfold signedPivotTail
  omega

/-- The exact boundary signed value is at most its positive count. -/
theorem cofactorTail_le_positiveCharge (positive negative : ℕ) :
    signedPivotTail positive negative ≤ (positive : ℤ) := by
  unfold signedPivotTail
  omega

/-- Using a smaller certified tail charge only increases the signed lower bound. -/
theorem bound_improved_by_pivot
    (V selfSource selfCapacity : ℤ) {newCharge oldCharge : ℕ}
    (h : newCharge ≤ oldCharge) :
    V - (oldCharge : ℤ) + selfSource - selfCapacity ≤
    V - (newCharge : ℤ) + selfSource - selfCapacity := by
  omega

/-- A finite maximum of two individually certified lower bounds is valid. -/
theorem max_two_lower_certificates
    {a b exact : ℤ} (ha : a ≤ exact) (hb : b ≤ exact) :
    max a b ≤ exact := max_le ha hb

/-!
Pinned host proof queue:
1. For physical source a or upper rough semiprime b, type the active prime
   radical g of n=E-a or E-b. All primes must be distinct odd r≤z with r∤E.
2. If pivot r|g, prove Finset divisor pairing d=e or d=r*e and
   μ(r*e)=-μ(e), using `Coprime r e`; no implicit exponent multiplicity.
3. Prove exact upper tail identity:
      Σ_{d|g, D<d} μ(d)
        = - Σ_{e|g/r, e≤D, D<r*e} μ(e).
4. Split source boundary into μ(e)=+1 harmful and μ(e)=-1 favorable
   terms; reverse the harmful sign selection for cofactor populations.
5. Prove finite charges H26≤H25 with a typed injection into R025 bad
   conductor events. Carry correct prime-self corrections s and u unchanged.
6. Prove L25≤L26≤R020C signed source-capacity margin≤Goldbach count.
7. Preserve counterexample E=128: L26(D=4)=3 and L26(D=5)=1;
   never reuse R025's D-monotonicity for L26. A finite max envelope is valid.
8. Connect R025/R020C carrier and source-time stage into native BC15/BC16
   only after proving exact physical guard/membership equivalence.
9. Run pinned `lake env lean`, inspect import graph and `#print axioms`.
10. The all-even statement L26(E,z²)>0 beyond explicit E0 is an independent
    analytic obligation with finite base validation, status OPEN.
-/

end FiveUP.R026
