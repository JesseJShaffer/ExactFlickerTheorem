import Mathlib

/-!
# R013 — cross-side first-owner / Prefix-exit carriers (STAGED, UNCOMPILED)

These definitions isolate the generic finite-set portion of R013. They are NOT
assertions that the native H2-H6 or V71 C12/C13 Finsets already coincide with
these sets. This source is a handoff draft, not a compiled Lean proof.

The independent analytic strict-margin estimate remains open.
-/

open scoped BigOperators
open Classical

namespace FiveUP.R013

noncomputable def oddPhysical (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => x % 2 = 1)

-- Proper-prime-divisor test: excludes the self-prime equality q = n.
def properPrimeFactor (q n : ℕ) : Prop :=
  Nat.Prime q ∧ q < n ∧ q ∣ n

noncomputable def oddPrimePrefix (M z : ℕ) : Finset ℕ :=
  (oddPhysical M).filter (fun x =>
    (∀ q, q ≤ z → ¬ properPrimeFactor q x) ∧
    (∀ q, q ≤ z → ¬ properPrimeFactor q (2 * M - x)))

noncomputable def firstOwnerLower (M z : ℕ) : Finset ℕ :=
  (oddPhysical M).filter (fun x =>
    ∃ p, z < p ∧ properPrimeFactor p x ∧
      (∀ q, Nat.Prime q → q < p → ¬ q ∣ x))

noncomputable def firstOwnerUpper (M z : ℕ) : Finset ℕ :=
  (oddPhysical M).filter (fun x =>
    ∃ p, z < p ∧ properPrimeFactor p (2 * M - x) ∧
      (∀ q, Nat.Prime q → q < p → ¬ q ∣ (2 * M - x)))

noncomputable def crossCredit (M z : ℕ) : Finset ℕ :=
  firstOwnerLower M z ∩ firstOwnerUpper M z

noncomputable def prefixExitCredit (M z : ℕ) : Finset ℕ :=
  (firstOwnerLower M z ∪ firstOwnerUpper M z) \ oddPrimePrefix M z

noncomputable def crossCatalog (M z K : ℕ) : Finset ℕ :=
  (crossCredit M z).filter (fun x =>
    (∃ p, z < p ∧ p ≤ K ∧ properPrimeFactor p x ∧
      ∀ q, Nat.Prime q → q < p → ¬ q ∣ x) ∧
    (∃ p, z < p ∧ p ≤ K ∧ properPrimeFactor p (2 * M - x) ∧
      ∀ q, Nat.Prime q → q < p → ¬ q ∣ (2 * M - x)))

noncomputable def exitCatalog (M z K : ℕ) : Finset ℕ :=
  (prefixExitCredit M z).filter (fun x =>
    (∃ p, z < p ∧ p ≤ K ∧ properPrimeFactor p x ∧
      ∀ q, Nat.Prime q → q < p → ¬ q ∣ x) ∨
    (∃ p, z < p ∧ p ≤ K ∧ properPrimeFactor p (2 * M - x) ∧
      ∀ q, Nat.Prime q → q < p → ¬ q ∣ (2 * M - x)))

-- Weighted physical window starts on the *lower-endpoint* coordinate x.
noncomputable def weight (M L x : ℕ) : ℕ :=
  ((Finset.Icc 2 (M + 1 - L)).filter (fun a => a ≤ x ∧ x < a + L)).card

noncomputable def mass (M L : ℕ) (s : Finset ℕ) : ℤ :=
  ∑ x ∈ s, (weight M L x : ℤ)

-- Signed arithmetic deliberately uses ℤ to avoid truncated subtraction.
noncomputable def cofactorCharge (M L z : ℕ) : ℤ :=
  mass M L (firstOwnerLower M z) + mass M L (firstOwnerUpper M z)

noncomputable def partialCertificate (M L z K : ℕ) : ℤ :=
  mass M L (oddPrimePrefix M z) - cofactorCharge M L z +
    mass M L (crossCatalog M z K) + mass M L (exitCatalog M z K)

-- NATIVE/FORMAL PROOF OBLIGATIONS (not disguised as axioms):
-- (1) crossCredit ⊆ oddPrimePrefix; disjoint crossCredit prefixExitCredit.
-- (2) Unique first-owner fibers biject to R012 filtered p*t cofactor runs.
-- (3) Prime-safe prefix / actual H4 native reserve equivalence.
-- (4) Physical weight ↔ H3/H5 slidingStartCoverageMultiplicity under
--     2≤M, 1≤L≤M−1 and lower x∈[3,M], offset R=M−x.
-- (5) partialCertificate ≤ native weighted successful-window coverage.
-- (6) Piecewise clipped CRT phase counts for p=q|E and p≠q.
-- (7) Any C13 subset injection requires its actual cubic/TailClear guards.
-- (8) A uniform STRICT POSITIVE estimate remains an independent goal.

end FiveUP.R013
