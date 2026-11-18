import Mathlib

/-!
# R018A — Strict two-sided base and first-owner cofactor CRT adapter

Staged *definitions and contracts*, not a compiled Lean theorem release.

The strict base is a proper subset of the rescued R017 Prefix and is not
silently identified with TrackB antiShieldBaseOffsets or V72 primeCandidates.
Physical lower endpoints x satisfy 3 ≤ x ≤ M, x odd, and E=2*M.

Arithmetic proof targets (not claimed proved by this file):
1. Full clipped strict-base CRT period count and odd-lattice first moment.
2. For p>z, exact lower and upper proper least-owner iff p*t with t≥p,
   all earlier primes r<p excluding t, and two-sided small-prime conditions.
3. Proper divisor / prime-self / resonance and midpoint reflection adapters.
4. Signed weighted conservation on one typed strict physical carrier.
5. R017 D17 first-owner pair floor injection and disjoint pair catalogue.
6. B18 ≤ weighted strict-base Goldbach witnesses; B18>0 → Goldbach.
7. Separate native V72 BC10 comparison transport: arithmeticPrefixMass + 1 ≤
   primeCandidates.card + remainingGuard on the same M, frame and cutoff.

No `sorry`, `axiom`, `native_decide` or new unverified global positivity claim.
-/

namespace FiveUP.R018ADraft

open scoped BigOperators
open Classical

noncomputable def physicalOddLower (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => x % 2 = 1)

noncomputable def strictBase (M z : ℕ) : Finset ℕ :=
  (physicalOddLower M).filter (fun x =>
    ∀ r : ℕ, Nat.Prime r → r ≤ z →
      ¬ (r ∣ x) ∧ ¬ (r ∣ (2 * M - x)))

noncomputable def lowerProperOwner (M z p : ℕ) : Finset ℕ :=
  (strictBase M z).filter (fun x =>
    Nat.Prime p ∧ z < p ∧ p ∣ x ∧ p ≤ x / p ∧
      ∀ r : ℕ, Nat.Prime r → r < p → ¬ (r ∣ x / p))

noncomputable def upperProperOwner (M z q : ℕ) : Finset ℕ :=
  (strictBase M z).filter (fun x =>
    Nat.Prime q ∧ z < q ∧ q ∣ (2 * M - x) ∧
      q ≤ (2 * M - x) / q ∧
      ∀ r : ℕ, Nat.Prime r → r < q →
        ¬ (r ∣ (2 * M - x) / q))

noncomputable def crossProperOwner (M z p q : ℕ) : Finset ℕ :=
  lowerProperOwner M z p ∩ upperProperOwner M z q

noncomputable def weightedMass (w : ℕ → ℕ) (s : Finset ℕ) : ℕ :=
  ∑ x ∈ s, w x

noncomputable def strictlyPrimePairCarrier (M z : ℕ) : Finset ℕ :=
  (strictBase M z).filter (fun x => Nat.Prime x ∧ Nat.Prime (2 * M - x))

-- These are definitional interfaces; no host compilation is represented.
example (M z p q : ℕ) :
    crossProperOwner M z p q =
      lowerProperOwner M z p ∩ upperProperOwner M z q := rfl

/-!
`strictBase` deliberately excludes prime-self x≤z; a completed native bridge
must either prove the inclusion and state the loss or use the native rescued
carrier.  `BC10.full_original_family` retains its *explicit* calculation
argument.  Exact Species inputs will be added from the Director's documents,
not guessed or assumed here.
-/

end FiveUP.R018ADraft
