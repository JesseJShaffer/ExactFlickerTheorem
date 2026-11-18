import Mathlib

/-!
R019 source STAGING ONLY. Not compiled in this runtime.
No new axioms/sorry. Defines two-sided proper-base-safe coordinates, square-guarded
lower and upper first-owner cells, and native-clipped weighted populations.

For E=2M≥6, N=floor cube root(E−3), and (N+1)^3>E−3,
the mathematical proof obligations in R019_Lean_Handoff are:
  (1) prime-self correct base-safe membership on both endpoints;
  (2) if n is composite and base-safe and n<(N+1)^3, n=p*q with
      distinct or equal primes N<p≤q;
  (3) p>N, p|n, p²≤n iff p is its unique first owner;
  (4) each endpoint owner family is pairwise disjoint;
  (5) owner pair (p,q) is a clipped CRT cell, including p=q|E;
  (6) the signed finite-set inequality B18≤native weighted success.
Do not replace two-sided odd-carrier sets by TrackC prime-source sets.
-/

open scoped BigOperators
open Classical

namespace FiveUP.R019Draft

noncomputable def oddLower (E : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (E / 2)).filter Odd

def properSmallPrime (N n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ p ≤ N ∧ p < n ∧ p ∣ n

noncomputable def baseSafe (E N : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x =>
    ¬ properSmallPrime N x ∧ ¬ properSmallPrime N (E - x))

def cubicEndpointGuard (E N : ℕ) : Prop :=
  E - 3 < (N + 1) ^ 3

def squareGuardOwner (N n p : ℕ) : Prop :=
  Nat.Prime p ∧ N < p ∧ p * p ≤ n ∧ p ∣ n

noncomputable def lowerOwnerCell (E N p : ℕ) : Finset ℕ :=
  (baseSafe E N).filter (fun x => squareGuardOwner N x p)

noncomputable def upperOwnerCell (E N p : ℕ) : Finset ℕ :=
  (baseSafe E N).filter (fun x => squareGuardOwner N (E - x) p)

noncomputable def jointOwnerCell (E N p q : ℕ) : Finset ℕ :=
  lowerOwnerCell E N p ∩ upperOwnerCell E N q

/-- Exact number of admissible starts covering lower coordinate x,
for 1≤L≤M−1 and 3≤x≤M. -/
def clippedWeight (M L x : ℕ) : ℕ :=
  (min x (M + 1 - L) + 1) - max 2 (x + 1 - L)

noncomputable def weightedCard (M L : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, clippedWeight M L x

noncomputable def lowerComposite (E N : ℕ) : Finset ℕ :=
  (baseSafe E N).filter (fun x => ¬ Nat.Prime x)

noncomputable def upperComposite (E N : ℕ) : Finset ℕ :=
  (baseSafe E N).filter (fun x => ¬ Nat.Prime (E - x))

/-- A finite restricted CRT-credit catalogue (without computing a witness). -/
noncomputable def restrictedJointOwner (E N K : ℕ) : Finset ℕ :=
  (baseSafe E N).filter (fun x =>
    ∃ p q : ℕ,
      p ≤ K ∧ q ≤ K ∧
      squareGuardOwner N x p ∧ squareGuardOwner N (E - x) q)

/-- A certificate value in ℤ, so negative bounds remain visible. -/
noncomputable def cubeMargin (E N K L : ℕ) : ℤ :=
  (weightedCard (E / 2) L (baseSafe E N) : ℤ) -
  (weightedCard (E / 2) L (lowerComposite E N) : ℤ) -
  (weightedCard (E / 2) L (upperComposite E N) : ℤ) +
  (weightedCard (E / 2) L (restrictedJointOwner E N K) : ℤ)

-- Suggested host theorem interfaces (not asserted here):
-- theorem cube_owner_unique ... : ∃! p, squareGuardOwner N n p
-- theorem owner_cells_disjoint ... : Disjoint (lowerOwnerCell E N p) ...
-- theorem cube_margin_le_weighted_success ... : cubeMargin E N K L ≤ ...
-- theorem cube_margin_positive_implies_goldbach ... : ...

end FiveUP.R019Draft
