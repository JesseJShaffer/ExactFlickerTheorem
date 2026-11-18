/-- R004 mathematical Set/Finset interface. Staged, NOT host compiled.
    Definitions in FiveUP.R004Draft deliberately do not overwrite the accepted
    V71 C9 names. Replay and prove explicit maps in FiberSpaceCombined. -/
import Mathlib

namespace FiveUP.R004Draft

/-- Arithmetic prime-pair predicate, order-independent. -/
def pair (E p q : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime q ∧ p + q = E

/-- The odd lower-source carrier: valid only as complete for E=2M≥6. -/
def oddSource (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun a => Odd a)

/-- Witnesses with the smaller, odd prime endpoint a. -/
def oddWitnessFinset (M : ℕ) : Finset ℕ :=
  (oddSource M).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * M - a))

/-- Logical membership of the same concrete odd source carrier. -/
def oddWitnessSet (M : ℕ) : Set ℕ :=
  {a | 3 ≤ a ∧ a ≤ M ∧ Odd a ∧ Nat.Prime a ∧ Nat.Prime (2*M-a)}

/-- Midpoint-set countercase, restricted to M≥3. -/
def midpointCountercase : Set ℕ :=
  {M | 3 ≤ M ∧ ¬ ∃ p q : ℕ, pair (2*M) p q}

/-- Even-target countercase above 4; 4=2+2 is a special prime pair. -/
def evenCountercase : Set ℕ :=
  {E | 6 ≤ E ∧ Even E ∧ ¬ ∃ p q : ℕ, pair E p q}

/-- Full all-even countercase Set for strong Goldbach. -/
def fullEvenCountercase : Set ℕ :=
  {E | 4 ≤ E ∧ Even E ∧ ¬ ∃ p q : ℕ, pair E p q}

/-- The actual theorem target. Definition only, NOT a proof of its truth. -/
def globalGoldbachClaim : Prop := fullEvenCountercase = ∅

/-- Finite proof tests should use this filter, not claim a global proof. -/
noncomputable def boundedCountercase (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 N).filter (fun E => Even E ∧ ¬ ∃ p q : ℕ, pair E p q)

-- IMPORTANT FORMAL PROOF OBLIGATIONS (no axioms or sorry inserted):
-- (A) 3≤M -> a∈oddWitnessFinset M ↔ a∈oddWitnessSet M.
-- (B) 3≤M -> a↦M-a gives bijection onto the native MUR witness rows.
-- (C) 3≤M -> M∈midpointCountercase ↔ oddWitnessFinset M = ∅.
-- (D) evenCountercase = (fun M => 2*M) '' midpointCountercase.
-- (E) 4∉fullEvenCountercase and fullEvenCountercase=evenCountercase.
-- (F) fullEvenCountercase=∅ ↔ ∀ E≥4, Even E → ∃p q, pair E p q.
-- (G) Map to accepted C9 midpoint/even Set, actual native goldbachSet,
--     and C10 upper-cap API WITHOUT replacing existing namespaces.
-- (H) All-target strict-margin proof remains OPEN, not asserted here.
end FiveUP.R004Draft
