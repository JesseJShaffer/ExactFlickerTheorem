/-!
R007 additive, UNCOMPILED source-first finite-set definitions.
Standalone Mathlib-first scaffold; host developer should adapt the definitions by
proving mappings to the actual V71 C9/C12 native declarations and owners.
NO theorem below claims the global strict Goldbach margin.
-/
import Mathlib

namespace FiveUP.R007Draft

open Finset

noncomputable def oddSource (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => x % 2 = 1)

noncomputable def primeSource (M : ℕ) : Finset ℕ :=
  (oddSource M).filter Nat.Prime

noncomputable def smallOddPrimes (b : ℕ) : Finset ℕ :=
  (Finset.Icc 3 b).filter Nat.Prime

noncomputable def prefixWheel (b : ℕ) : ℕ :=
  ∏ p ∈ smallOddPrimes b, p

noncomputable def prefixSafe (M b : ℕ) : Finset ℕ :=
  (oddSource M).filter (fun x =>
    (x ≤ b ∧ Nat.Prime x) ∨ Nat.Coprime x (prefixWheel b))

noncomputable def upperOwnerHorizon (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (Nat.sqrt (2 * M - 3))).filter Nat.Prime

noncomputable def rawUpperHit (M q : ℕ) : Finset ℕ :=
  (oddSource M).filter (fun x => q ∣ 2 * M - x)

noncomputable def processedRaw (M : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (oddSource M).filter (fun x => ∃ q ∈ J, q ∣ 2 * M - x)

noncomputable def primeSourceAfter (M : ℕ) (J : Finset ℕ) : Finset ℕ :=
  primeSource M \ processedRaw M J

-- For q ∈ ownerHorizon M \ J and M≥3 the q | 2M case is a
-- genuine unique prime lower source q. Do not apply this outside these guards.
noncomputable def upperCap (M b : ℕ) (J : Finset ℕ) (q : ℕ) : ℕ :=
  if q ∣ 2 * M then
    if q ∈ primeSourceAfter M J then 1 else 0
  else
    ((rawUpperHit M q).filter (fun x =>
      x ∈ prefixSafe M b ∧ x ∉ processedRaw M J)).card

noncomputable def sourcePrimeCertificate (M b : ℕ) (J : Finset ℕ) : ℤ :=
  ((primeSourceAfter M J).card : ℤ) -
    ((∑ q ∈ (upperOwnerHorizon M \ J), upperCap M b J q : ℕ) : ℤ)

/- Proposed theorem contracts, NOT proved by this draft:
  1. primeSource M ⊆ prefixSafe M b
  2. b≤c => prefixSafe M c ⊆ prefixSafe M b
  3. b≥Nat.sqrt M => prefixSafe M b = primeSource M
  4. 3≤M, q∈upperOwnerHorizon M, q|2*M =>
         {x∈primeSource M | q|(2*M-x)} = {q}
  5. 3≤M, J⊆upperOwnerHorizon M =>
       sourcePrimeCertificate M b J ≤ (UnitProgression.goldbachSet M).card
  6. b≤c => sourcePrimeCertificate M b J ≤ sourcePrimeCertificate M c J
  7. J⊆K => sourcePrimeCertificate M b J ≤ sourcePrimeCertificate M b K
  8. positive sourcePrimeCertificate => native V71 evenCountercase exclusion
  9. C13 native credit lower endpoints are composite => source-prime disjoint,
       AFTER an explicit same-M same-z physical coordinate embedding.
  10. R008 must prove full-odd signed carrier bridge before adding J credit.
The actual V71 namespaces/import names and proof bodies must be checked
against the source-routed target kernel on the authorized host.
-/

end FiveUP.R007Draft
