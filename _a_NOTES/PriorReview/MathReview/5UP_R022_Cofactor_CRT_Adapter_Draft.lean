import Mathlib

/-!
R022, source/cofactor p*q CRT inversion and fifth-collision capacity.
STAGED Mathlib-only source, uncompiled on this runtime.
No new axioms or proof holes introduced.

Native BC15/BC16 first-tail-owner sets may require distinct membership
hypotheses; no automatic carrier equality is asserted here.
-/

namespace FiveUP.R022

/-- Exact physical upper ordered semiprime pair predicate. -/
def eligibleUpperPair (E z p q : ℕ) : Prop :=
  Even E ∧ 6 ≤ E ∧ Nat.Prime p ∧ Nat.Prime q ∧
    z < p ∧ p ≤ q ∧ E / 2 ≤ p * q ∧ p * q ≤ E - 3

/-- The active small-prime set for even E and cubic cutoff z. -/
def activePrime (E z r : ℕ) : Prop :=
  Nat.Prime r ∧ Odd r ∧ r ≤ z ∧ ¬ r ∣ E

/-- Unsigned fifth-order hit count on the complementary lower endpoint. -/
def fifthHit (E b : ℕ) (active : Finset ℕ) : Prop :=
  5 ≤ (active.filter (fun r => r ∣ E - b)).card

/-- Arithmetic upper capacity: an odd q candidate on the physical interval
without assuming that q is prime. The modular inverse / CRT optimizer may
replace this scan only after proving equivalence. -/
noncomputable def oddQSlots (E p d : ℕ) : Finset ℕ :=
  (Finset.Icc (max p ((E / 2 + p - 1) / p)) ((E - 3) / p)).filter
    (fun q => Odd q ∧ d ∣ E - p * q)

/-- Stronger upper: restrict all raw q slots to those coprime to the selected
small wheel. This keeps all prime q > z once every wheel prime r ≤ z. -/
noncomputable def wheelQSlots (E p d : ℕ) (wheel : Finset ℕ) : Finset ℕ :=
  (oddQSlots E p d).filter (fun q => ∀ r ∈ wheel, ¬ r ∣ q)

theorem wheel_slots_subset_raw (E p d : ℕ) (wheel : Finset ℕ) :
    wheelQSlots E p d wheel ⊆ oddQSlots E p d := by
  intro q hq
  exact Finset.mem_filter.mp hq |>.1

theorem wheel_slots_card_le_raw (E p d : ℕ) (wheel : Finset ℕ) :
    (wheelQSlots E p d wheel).card ≤ (oddQSlots E p d).card := by
  exact Finset.card_le_card (wheel_slots_subset_raw E p d wheel)

/-- Signed arithmetic avoids natural subtraction truncation in the exact
source/cofactor exchange. -/
def partialLower (base selectedCredit : ℤ) : ℤ :=
  base + selectedCredit

theorem partial_lower_le_exact
    {base selectedCredit exactCredit : ℤ}
    (h : selectedCredit ≤ exactCredit) :
    partialLower base selectedCredit ≤ partialLower base exactCredit := by
  dsimp [partialLower]
  omega

/-!
Host proof obligations (not asserted as theorems here):

1. For prime p>z and squarefree active d, gcd(p,d)=1 and
   d∣(E−p*q) ↔ q≡E*inverse(p,d) (mod d); include odd CRT lift mod 2*d.
2. `eligibleUpperPair` ↔ R021 ordered rough-semiprime B carrier.
3. For every genuine q>z prime, its odd progression slot survives a
   small-prime wheel with wheel primes r≤z.
4. Sum of genuine fivefold semiprime CRT moment ≤ sum of raw / wheel
   slots (each semiprime p*q counted once at p≤q).
5. `LB≤B5≤H5wheel` and source sixfold `LA≤H6raw`.
6. Restrict to p≤K, prove selected collision credit ≤ full LB and
   monotonicity with K; transport R021 signed C2 and self-prime edges.
7. Prove native `C22≤S−U≤goldbachSet.card` using actual BC15/BC16
   source and tail carriers, with complete midpoint/parity guards.
8. Separately establish a uniform POSITIVE C22 margin; this is OPEN.

Do not install this uncompiled adapter in a validated FiberSpace kernel.
-/

end FiveUP.R022
