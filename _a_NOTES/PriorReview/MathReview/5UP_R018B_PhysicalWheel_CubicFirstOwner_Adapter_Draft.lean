import Mathlib

/-!
R018 — Physical paired-small-prime wheel, self-prime rescue, proper prime
owner stages, and exact cubic tail-depth-two carrier. STAGED DRAFT.

This module owns definitions only. The theorem statements in the accompanying
handoff are proof targets for the authorized FiberSpace host. No `sorry`,
`axiom`, or fake theorem-completion placeholders are introduced.

Physical carrier: E=2*M, odd x in [3,M], upper y=E-x.
A proper owner strike p|n requires p*p <= n, never the prime self-point n=p.
The source-review status and fresh Lean compile status are independent.
-/

open Classical

namespace FiveUP.R018Draft

noncomputable def oddPhysicalLower (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => Odd x)

noncomputable def oddSmallPrimes (z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 z).filter Nat.Prime

noncomputable def wheelPeriod (z : ℕ) : ℕ :=
  ∏ p ∈ oddSmallPrimes z, p

noncomputable def pairedCoprimeWheel (M z : ℕ) : Finset ℕ :=
  (oddPhysicalLower M).filter fun x =>
    ∀ p ∈ oddSmallPrimes z, ¬ p ∣ x ∧ ¬ p ∣ (2 * M - x)

noncomputable def properBaseSafe (M z : ℕ) : Finset ℕ :=
  (oddPhysicalLower M).filter fun x =>
    ∀ p ∈ oddSmallPrimes z,
      (¬ p ∣ x ∨ x = p) ∧ (¬ p ∣ (2 * M - x) ∨ 2 * M - x = p)

noncomputable def primeSelfEdges (M z : ℕ) : Finset ℕ :=
  properBaseSafe M z \ pairedCoprimeWheel M z

def properPrimeStrike (n p : ℕ) : Prop :=
  Nat.Prime p ∧ p * p ≤ n ∧ p ∣ n

def hitsEitherEndpoint (M p x : ℕ) : Prop :=
  properPrimeStrike x p ∨ properPrimeStrike (2 * M - x) p

noncomputable def stagePrimeOwners (M z K : ℕ) : Finset ℕ :=
  (Finset.Icc (z + 1) K).filter Nat.Prime

noncomputable def stageRay (M z p : ℕ) : Finset ℕ :=
  (properBaseSafe M z).filter (hitsEitherEndpoint M p)

noncomputable def residualAfterOwners (M z K : ℕ) : Finset ℕ :=
  (properBaseSafe M z).filter fun x =>
    ∀ p ∈ stagePrimeOwners M z K, ¬ hitsEitherEndpoint M p x

noncomputable def tailPrimeOwners (M K : ℕ) : Finset ℕ :=
  (Finset.Icc (K + 1) (Nat.sqrt (2 * M - 3))).filter Nat.Prime

noncomputable def lowerTailHit (M K x : ℕ) : Prop :=
  ∃ p ∈ tailPrimeOwners M K, properPrimeStrike x p

noncomputable def upperTailHit (M K x : ℕ) : Prop :=
  ∃ p ∈ tailPrimeOwners M K, properPrimeStrike (2 * M - x) p

noncomputable def tailCrossCredit (M z K : ℕ) : Finset ℕ :=
  (residualAfterOwners M z K).filter fun x =>
    lowerTailHit M K x ∧ upperTailHit M K x

noncomputable def restrictedCrossCredit (M z K Q : ℕ) : Finset ℕ :=
  (tailCrossCredit M z K).filter fun x =>
    (∃ p ∈ tailPrimeOwners M K, p ≤ Q ∧ properPrimeStrike x p) ∧
    (∃ q ∈ tailPrimeOwners M K, q ≤ Q ∧
      properPrimeStrike (2 * M - x) q)

/-!
Ordered native host proof tasks:
1. Prove odd-index affine bijection for oddPhysicalLower, with natural sub guards.
2. Local two forbidden residues, resonance branch, and P_z product CRT count.
3. Prime-self edge partition and native properPrimeStrike/base-safe membership.
4. Exact H5 clipped weighting and CRT ray reflection to TrackBC source mask.
5. Under 2*M-3 < (K+1)^3 and K>=z prove one lower and one upper
   unprocessed proper-prime owner at most; use TrackB cubic first-owner lemmas.
6. Weighted first moment minus tail plus tailCrossCredit equals Goldbach
   witness coverage, after correct lower prime-source and endpoint guards.
7. `restrictedCrossCredit ⊆ tailCrossCredit` and positive certificate consumer.
8. Independently supply a universal strict arithmetic capacity lower margin.
-/
end FiveUP.R018Draft
