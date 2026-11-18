import Mathlib

/-!
R021: Staged mathlib-first arithmetic interfaces for coupled prime/rough-semiprime
screening. Host compilation has not been performed in this environment.
This module introduces no custom axioms and no proof holes. Conditional order
facts are distinguished from the pending general binomial/cardinality proofs.
-/

open Classical
open scoped BigOperators

namespace FiveUP.R021

/-- The actual R020C common phase screen (coprimality is required on the
complement to the candidate source/cofactor number). -/
def activeEarlierPrime (E z r : ℕ) : Prop :=
  Nat.Prime r ∧ 3 ≤ r ∧ r ≤ z ∧ ¬r ∣ E

def earlierHit (E n r : ℕ) : Prop :=
  r ∣ E - n

/-- A finite screened event multiplicity, using the exact common list. -/
noncomputable def hitMultiplicity (E n : ℕ) (R : Finset ℕ) : ℕ :=
  (R.filter (fun r => earlierHit E n r)).card

/-- Source and upper rough-semiprime carriers are distinct Finsets: their
actual native construction and transport to BC15/BC16 need proofs. -/
noncomputable def primePool (E z : ℕ) : Finset ℕ :=
  (Finset.Icc (z+1) (E / 2)).filter Nat.Prime

/-- Formal truncated inclusion–exclusion evaluated at a site of
m simultaneous violating earlier-prime event labels. -/
noncomputable def truncatedScreen (m k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j * (Nat.choose m j : ℤ)

/-- Exact lower/upper source capacity conditional argument in ℤ. -/
theorem coupled_margin_le_of_two_one_sided
    {sourceLower sourceReal cofactorReal cofactorUpper : ℤ}
    (hSource : sourceLower ≤ sourceReal)
    (hCofactor : cofactorReal ≤ cofactorUpper) :
    sourceLower - cofactorUpper ≤ sourceReal - cofactorReal := by
  omega

/-- Any strict certified signed source–capacity margin gives a positive
signed physical margin if the appropriate native comparison is proved. -/
theorem strict_source_capacity_of_floor
    {floor source cofactor : ℤ}
    (h : floor ≤ source - cofactor) (hpos : 0 < floor) :
    0 < source - cofactor := by
  omega

/-- A conductor projection that only uses exact rational finite densities;
Dirichlet-character identities must be imported through a typed bridge. -/
def coupledLowPhase (alphaHigh : ℚ) (sourceLow cofactorLow : ℤ)
    (alphaLow : ℚ) (totalSource totalCofactor : ℤ) : ℚ :=
  alphaHigh * ((sourceLow - cofactorLow : ℤ) -
    alphaLow * (totalSource - totalCofactor : ℤ))

/-!
Separate host proof obligations, not silently declared as theorems:
1. sitewise `truncatedScreen m (2*h+1) ≤ if m=0 then 1 else 0`,
   `if m=0 then 1 else 0 ≤ truncatedScreen m (2*h)`;
   exact binomial error `choose (m-1) (2*h+1)` / `choose (m-1) (2*h)`.
2. Proper source/rough-semiprime finite event families and the four species
   partition on the physical odd midpoint carrier, with prime-self edges.
3. Unique factor ordered upper semiprime enumeration, source/core and cofactor/core
   and CRT progression moment equality.
4. Multiplicity cap from the product of distinct active primes dividing E-n;
   exactness if source cap ≤2h+1 and cofactor cap ≤2h.
5. Weighted character projection and `W>E` full-orthogonality energy identity.
6. Native V72 BC15/BC16 physical carrier transport and independent strict
   all-even C_2 margin. The last analytic premise remains OPEN.

No imported or compiled native BC15/BC16 theorem is asserted here.
-/

end FiveUP.R021
