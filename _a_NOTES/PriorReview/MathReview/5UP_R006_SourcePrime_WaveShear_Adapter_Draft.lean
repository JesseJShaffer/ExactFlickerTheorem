/-!
R006: Standalone Mathlib definitions for source-prime-conditioned physical
upper-owner Wave–Shear capacity. Source-prepared ONLY, not kernel compiled.
This additive namespace must not replace existing FiveUP/UnitProgression/V71 declarations.

All sets are on the same even target E=2*M and physical lower source [3,M].

Required separate proofs for host developer:
  (A) M>=3 => each composite upper endpoint 2*M-p has a proper odd
      factor q in upperOwnerPrimes M; proof uses q^2 <= upper <= 2*M-3.
  (B) M>=3 and q in upperOwnerPrimes M and q | 2*M =>
      upperSourceHit M q = {q}.
  (C) exact stage first-owner partition, disjointness, positive certificate.
  (D) nat/Int signed phase floor and quotient+boundary-bit equivalence;
      do not use Nat division for negative numerators in floor expressions.
  (E) map sourcePrime to native goldbachSet, R005 odd MUR carrier,
      C12 native Raw/Qstar/K/J only through typed proved injections.
  (F) ∀M existence of strictly positive hybrid is OPEN.
-/
import Mathlib

namespace FiveUP.RegistryR006

/-- Prime lower endpoints in the physical odd Goldbach half-window. -/
def sourcePrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter Nat.Prime

/-- Odd possible proper prime divisors of any composite upper endpoint. -/
def upperOwnerPrimes (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (2*M - 3))).filter Nat.Prime

/-- A physical upper-composite strike at the chosen prime lower source. -/
def upperSourceHit (M q : ℕ) : Finset ℕ :=
  (sourcePrimes M).filter (fun p => (2*M-p) % q = 0)

/-- A strike at any selected upper owner prime, with source-primality kept. -/
def upperSourceHitUnion (M : ℕ) (J : Finset ℕ) : Finset ℕ := by
  classical
  exact (sourcePrimes M).filter (fun p => ∃ q ∈ J, (2*M-p) % q = 0)

/-- Lower prime sources surviving selected upper owner stages. -/
def sourceStage (M : ℕ) (J : Finset ℕ) : Finset ℕ :=
  sourcePrimes M \ upperSourceHitUnion M J

/-- Exact owner-zero source witness set. Not a fresh Goldbach definition. -/
def sourcePairWitnesses (M : ℕ) : Finset ℕ := by
  classical
  exact (sourcePrimes M).filter (fun p => Nat.Prime (2*M-p))

/-- Full physical odd candidate positions at one upper prime q. -/
def rawOddUpperSlots (M q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 3 M).filter
    (fun p => Odd p ∧ (2*M-p) % q = 0)

/-- Resonance improves the raw odd-position cap to exactly one source hit. -/
def sourceUpperCap (M q : ℕ) : ℕ :=
  if (2*M) % q = 0 then 1 else (rawOddUpperSlots M q).card

/-- Integer-valued certified lower bound on actual prime-pair cardinality.
The upper-cap sum is an entirely physical odd-position count, with resonance
reduced to a one-source singleton. Note the deliberate cast to Int. -/
def hybridReserve (M : ℕ) (J : Finset ℕ) : ℤ :=
  ((sourceStage M J).card : ℤ) -
    ((∑ q ∈ upperOwnerPrimes M \ J, sourceUpperCap M q : ℕ) : ℤ)

/-- The mathematical strict-positivity certificate; NOT its universal proof. -/
def HasPositiveHybridCertificate (M : ℕ) : Prop :=
  ∃ J : Finset ℕ,
    J ⊆ upperOwnerPrimes M ∧ 0 < hybridReserve M J

/-- First proper upper divisor owner, expressed as a physical Finset cell. -/
def upperFirstOwner (M q : ℕ) : Finset ℕ := by
  classical
  exact (upperSourceHit M q).filter
    (fun p => ∀ r ∈ upperOwnerPrimes M, r < q → (2*M-p) % r ≠ 0)

-- This is a declarations-only staged adapter. It intentionally adds no
-- unproved 'axiom', 'sorry' or assumption disguised as a theorem.
end FiveUP.RegistryR006
