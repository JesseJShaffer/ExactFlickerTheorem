/-!
R012 research staging draft. Mathlib-only definitions; NO proof of Goldbach is claimed.
Do not install into the main Lean chain. Compile in isolated host staging first.
Native FiveUP H3/H4 equality lemmas remain explicit obligations in the handoff.
-/
import Mathlib

namespace FiveUP.R012

/-- Odd lower endpoints in the physical Goldbach half-carrier. -/
def physicalOddSources (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => Odd x)

/-- A proper prime factor is a prime strictly smaller than its endpoint. -/
def properPrimeFactor (q n : ℕ) : Prop :=
  Nat.Prime q ∧ q ∣ n ∧ q < n

/-- Physical Prefix with self-prime exception on *both* mirrored endpoints. -/
def prefixSafe (M z : ℕ) : Finset ℕ :=
  (physicalOddSources M).filter (fun x =>
    ∀ q ∈ Finset.Icc 3 z,
      Nat.Prime q →
        ¬ properPrimeFactor q x ∧
        ¬ properPrimeFactor q (2 * M - x))

/-- All valid native sliding window starts for 1 ≤ L ≤ M−1. -/
def admissibleStarts (M L : ℕ) : Finset ℕ :=
  if 1 ≤ L ∧ L ≤ M - 1 then Finset.Icc 2 (M + 1 - L) else ∅

/-- Exact number of physical starts covering lower source x. -/
def clippedWeight (M L x : ℕ) : ℕ :=
  ((admissibleStarts M L).filter (fun a => a ≤ x ∧ x < a + L)).card

/-- Weighted Prefix reserve; the native H4 carrier equality needs proof. -/
def weightedPrefixReserve (M L z : ℕ) : ℕ :=
  ∑ x ∈ prefixSafe M z, clippedWeight M L x

/-- Multipliers free of odd primes strictly earlier than p. -/
def earlierOddPrimeFree (p t : ℕ) : Prop :=
  ∀ q : ℕ, Nat.Prime q → Odd q → q < p → ¬ (q ∣ t)

/-- Composite lower endpoint x = p*t, inside the physical half-carrier. -/
def lowerMultipliers (M p : ℕ) : Finset ℕ :=
  (Finset.Icc p (M / p)).filter (fun t => Odd t ∧ earlierOddPrimeFree p t)

/-- Composite upper endpoint 2*M-x = p*t, clipped to 3 ≤ x ≤ M. -/
def upperMultipliers (M p : ℕ) : Finset ℕ :=
  (Finset.Icc (max p ((M + p - 1) / p)) ((2 * M - 3) / p)).filter
    (fun t => Odd t ∧ earlierOddPrimeFree p t)

/-- One-sided filters are a safe (possibly double-counted) owner-loss cap. -/
def cofactorCapAt (M L p : ℕ) : ℕ :=
  (∑ t ∈ lowerMultipliers M p, clippedWeight M L (p * t)) +
  (∑ t ∈ upperMultipliers M p, clippedWeight M L (2 * M - p * t))

/-- Candidate first-owner labels are odd primes above z with p²≤2M−3. -/
def tailOwners (M z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (2 * M - 3))).filter
    (fun p => Nat.Prime p ∧ Odd p ∧ z < p)

def cofactorTailUpper (M L z : ℕ) : ℕ :=
  ∑ p ∈ tailOwners M z, cofactorCapAt M L p

/-- Exact finite witness coverage for independent audit, never a cap input. -/
def actualWitnessCoverage (M L : ℕ) : ℕ :=
  ∑ x ∈ (physicalOddSources M).filter
    (fun x => Nat.Prime x ∧ Nat.Prime (2 * M - x)),
      clippedWeight M L x

/-- Strictly positive independent cap, as a proposed Goldbach certificate. -/
def strictCofactorCertificate (M L z : ℕ) : Prop :=
  cofactorTailUpper M L z < weightedPrefixReserve M L z

/-- Earlier odd-prime period, for a canonical arithmetic progression of odd t. -/
def earlierOddPeriod (p : ℕ) : ℕ :=
  ∏ q ∈ (Finset.Icc 3 (p - 1)).filter (fun q => Nat.Prime q ∧ Odd q), q

def coprimePhaseBit (t₀ P i : ℕ) : ℕ :=
  if Nat.Coprime (t₀ + 2 * i) P then 1 else 0

def phaseCount (t₀ P n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, coprimePhaseBit t₀ P i

def phaseFirstMoment (t₀ P n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, i * coprimePhaseBit t₀ P i

/- Pending, not asserted as existing Lean theorems:
  (1) earlierOddPeriod p > 0, period invariance of coprimePhaseBit;
  (2) exact moment under n=Q*P+R, plus clipped remainder;
  (3) H3 clippedWeight equality under x = M-R_offset;
  (4) cofactor first-owner cap relative to native H4 stageFirstLoss;
  (5) strictCofactorCertificate implies native Goldbach cardinality > 0.
All must be discharged by Lean proofs with permitted foundations and no sorry/axiom.
-/
end FiveUP.R012
