import Mathlib

/-!
R015: earlier-prime tail event cancellation and guarded CRT owner credit.

Staged standalone development draft. NOT HOST COMPILED.
Only simple operations are defined here; substantial theorems are recorded below
as obligations for the Lean developer. No `axiom` or `sorry` is introduced.
Do not import into an installed native kernel until compilation and #print axioms.
-/

open scoped BigOperators
open Classical

namespace FiveUP.R015

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- A finite obstruction-event family restricted to a finite physical carrier. -/
def eventCarrier (carrier : Finset α) (A : ι → Finset α) (i : ι) : Finset α :=
  carrier ∩ A i

/-- One-event sum (the R014 union-bound term). -/
def singles (carrier : Finset α) (events : Finset ι) (A : ι → Finset α) : ℕ :=
  ∑ i ∈ events, (eventCarrier carrier A i).card

/-- Labeled pair collision sum: unordered pairs of distinct event labels. -/
def pairIntersections (carrier : Finset α) (events : Finset ι)
    (A : ι → Finset α) : ℕ :=
  ∑ ij ∈ events.offDiag, (carrier ∩ A ij.1 ∩ A ij.2).card

/-- Labeled matching: sets of unordered edges will be implemented through
    `Finset (Sym2 ι)` after the native event-label carrier is fixed. -/
def upperAfterCredit (single intersectionCredit : ℕ) : ℤ :=
  (single : ℤ) - intersectionCredit

/-- The R014 global owner-cell lower floor. -/
def oldOwnerFloor (wheelMass chargedSingles : ℕ) : ℕ :=
  wheelMass - chargedSingles

/-- R015 phasewise floor using any proven tail union upper (not an estimate
    selected from observed Goldbach witnesses). -/
def phaseFloor (wheelMass validTailUpper : ℕ) : ℕ :=
  wheelMass - validTailUpper

/-- Independent valid union upper estimates can be minimized safely. -/
theorem min_two_upper {u v unionMass : ℕ}
    (hu : unionMass ≤ u) (hv : unionMass ≤ v) :
    unionMass ≤ min u v :=
  le_min hu hv

/-- Reusing a single confirmed carrier bound after adding a credit. -/
theorem credit_mono {oldFloor newFloor : ℕ}
    (h : oldFloor ≤ newFloor) : oldFloor ≤ newFloor := h

/-!
Main theorems to be proved in a new isolated module (not declarations here):

1. `R015.sitewise_odd_bonferroni`
   For nonnegative weights, unionWeight <= S1 - S2 + S3 in ℤ.
   Exact sitewise identity m - choose(m,2) + choose(m,3)
        = if m=0 then 0 else 1 + choose(m-1,3).

2. `R015.disjoint_label_matching_upper`
   Given a graph matching whose event indices occur in at most one edge,
   unionWeight + sumMatchedIntersections <= S1.

3. `R015.crt_tail_intersection_weighted_card`
   For x=3+2*n, typed owner pair, and earlier-prime event subsets,
   exact CRT compatibility -> one progression with physical clipping and H5
   moment weights; same-prime opposite-side clauses require prime | E.

4. `R015.bonferroni_owner_pair_floor_le_true_firstowner`
   All square guards, source parity, earlier-prime orders and distinct
   first-owner uniqueness premises must be preserved.

5. `R015.old_floor_le_new_floor`
   Sum of phasewise nonnegative positive-parts dominates old global floor.

6. `R015.credit_catalogue_le_cross_and_exit`
   Disjoint first-owner pair classes, including native self-prime exceptions.

7. `R015.b15_le_weightedGoldbachSuccess`
   Typed bridge from R014/R013 source-prime/Prefix carrier to native H5/H8
   sliding windows; no automatic identification with V71 C13 J credits.

8. `R015.positive_B15_implies_goldbach`
   Requires the strict independent positivity premise. No such universal
   theorem is proved in this batch.

The earlier `pairIntersections` is an ORDERED pair sum and is intentionally
not the unproved unordered S2; do not use it in Bonferroni without halving or
establishing a canonical unordered-pair equivalence first.
-/

end FiveUP.R015
