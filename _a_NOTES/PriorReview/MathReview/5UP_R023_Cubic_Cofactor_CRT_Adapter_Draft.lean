import Mathlib

/-!
# R023 — Cubic Rough Cofactor and Deduplicated Fivefold CRT

STAGED, NOT COMPILED. Generic finite definitions are isolated from the native
BC15/BC16 carrier; no source edits or host kernel acceptance are asserted.
Mathematical lemma statements and derivations belong in the R023 handoff.
-/

open Classical
open scoped BigOperators
namespace FiveUP.R023

/-- Cubic cutoff with E≥6 in the actual mathematical carrier. -/
def cubicCutoff (E : ℕ) : ℕ :=
  (Finset.range (E + 1)).sup (fun z => if z ^ 3 ≤ E then z else 0)

/-- Integer cubic cutoff can also be supplied as a parameter with exact bounds:
  z³ ≤ E < (z+1)³. This avoids any floating-point dependence in the proof. -/
def CubicGuard (E z : ℕ) : Prop :=
  6 ≤ E ∧ z ^ 3 ≤ E ∧ E < (z + 1) ^ 3

/-- Raw cofactor carrier before imposing the complete small-prime sieve. -/
def PhysicalCofactor (E z p q : ℕ) : Prop :=
  CubicGuard E z ∧ E % 2 = 0 ∧ Nat.Prime p ∧
  z < p ∧ p ≤ q ∧ Odd q ∧ E / 2 ≤ p * q ∧ p * q ≤ E - 3

/-- The complete cubic small-prime wheel on a cofactor q. -/
def NoSmallPrimeDivisor (z q : ℕ) : Prop :=
  ∀ r, Nat.Prime r → r ≤ z → ¬ r ∣ q

/-- Active nonresonant odd prime r; the exact R021 violation label. -/
def ActivePrime (E z r : ℕ) : Prop :=
  Nat.Prime r ∧ r ≠ 2 ∧ r ≤ z ∧ ¬ r ∣ E

/-- Each fivefold upper-complement CRT hit is a predicate on the raw pair. -/
def FiveHit (E z p q : ℕ) (D : Finset ℕ) : Prop :=
  PhysicalCofactor E z p q ∧ D.card = 5 ∧
  (∀ r ∈ D, ActivePrime E z r ∧ r ∣ E - p * q)

/-- Signed fifth-order collision loss weight, after collapsing fivefold
  intersections into a single physical (p,q) cofactor slot. -/
def coalescedWeight (m : ℕ) : ℕ :=
  if 5 ≤ m then Nat.choose (m - 1) 4 else 0

/-- The previous R022 labeled fivefold moment weight on the same slot. -/
def labeledFivefoldWeight (m : ℕ) : ℕ :=
  Nat.choose m 5

/-- A strong physical singleton-modulus condition, independent of AP primes. -/
def SingletonGuard (z d : ℕ) : Prop :=
  (z + 1) ^ 2 ≤ 2 * d

/-- Exact q interval constraints for raw upper semiprimes. -/
def CofactorInterval (E p q : ℕ) : Prop :=
  p ≤ q ∧ E / 2 ≤ p * q ∧ p * q ≤ E - 3

/-!
Required isolated HOST proofs (none are smuggled in as axioms):
1. `cubic_cofactor_bound`: PhysicalCofactor E z p q → q < (z+1)^2.
2. `cubic_rough_iff_prime`: PhysicalCofactor E z p q →
     (NoSmallPrimeDivisor z q ↔ Nat.Prime q).
3. `fivefold_slot_membership_iff`: exact odd CRT residue modulo 2∏D
     and all physical midpoint/square/prime-self guards.
4. `labeled_fivefold_minus_loss`: for m≥5,
     choose m 5 − choose (m−1) 4 = choose (m−1) 5.
5. `coalesced_smallwheel_capacity_upper` and full wheel equality
     with the genuine upper-semiprime cofactor loss LB.
6. `sparse_singleton`: under SingletonGuard z d, the physical
     odd q interval contains ≤1 cofactor in each CRT residue class.
7. `source_sixfold_zero`: if the six smallest active prime product
     exceeds E−z−1 then LA=0; uniform E≤255255 special case.
8. `typed_native_BC15_BC16`: only after proving equality of native
     base-survivor/first-tail-owner cells and R023's owner predicates;
     preserving endpoints, signed side and q self-prime exceptions.
9. `C23_le_weightedGoldbachSuccess` with original R021 source carrier,
     before any all-E strict-positive claim.

Runtime has no pinned `lake`/`lean`, so the definitions are development
material and NOT an accepted proof of the listed obligations.
-/
end FiveUP.R023
