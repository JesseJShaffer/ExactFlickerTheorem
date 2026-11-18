import Mathlib

/-!
# R020C isolated coupled source/cofactor strict-margin adapter
Canonical predecessor: R019C, 575 records, SHA256
bc7ce5a32692cf4f69a3d91249f78d63daa789aae440279615640598eb472cda

The elementary algebra below has complete Lean proof terms in this draft.
Actual source/capacity cardinal, CRT, character and prime-number-theorem
statements are documented as explicit HOST integration contracts in the
R020C handoff. No Lean build/axiom receipt was produced in this environment.
-/

namespace FiveUP.R020C

open Classical
open scoped BigOperators

/-- Odd half-frame 3 ≤ x ≤ E/2. -/
def oddLower (E : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (E / 2)).filter Odd

/-- All small odd primes in the physical modular wheel. -/
def oddPrimesLe (z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 z).filter Nat.Prime

/-- Full odd-prime wheel (prime 2 handled by the odd physical frame). -/
def wheel (z : ℕ) : ℕ :=
  ∏ p ∈ oddPrimesLe z, p

/-- Resonant primes ℓ∣E are removed from the effective phase conductor. -/
def activePrimes (E z : ℕ) : Finset ℕ :=
  (oddPrimesLe z).filter (fun p => ¬ p ∣ E)

def activeWheel (E z : ℕ) : ℕ :=
  ∏ p ∈ activePrimes E z, p

/-- Proper divisor screen including exact prime-self exceptions. -/
def properClear (z n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ z → (p ∣ n → n = p)

/-- Physical unprocessed proper-base predicate. -/
def properBaseRow (E z x : ℕ) : Prop :=
  x ∈ oddLower E ∧ properClear z x ∧ properClear z (E - x)

/-- Two prime factors above the cutoff; equality p=q includes squares. -/
def roughSemiprime (z n : ℕ) : Prop :=
  ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ z < p ∧ p ≤ q ∧ n = p*q

/-- Prime-lower source core, strictly after small prime-self coordinates. -/
noncomputable def sourceCore (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x => z < x ∧ Nat.Prime x ∧ Nat.Coprime (E-x) (wheel z))

/-- Upper semiprime cofactor core. Lower primality is not requested. -/
noncomputable def upperCore (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x => roughSemiprime z (E-x) ∧ Nat.Coprime x (wheel z))

/-- Lower small-prime self coordinates with an upper coprime screen. -/
noncomputable def sourceSelf (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x => x ≤ z ∧ Nat.Prime x ∧ Nat.Coprime (E-x) (wheel z))

/-- Upper rough semiprimes rescued by a small lower prime-self coordinate. -/
noncomputable def upperSelf (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x => x ≤ z ∧ Nat.Prime x ∧ roughSemiprime z (E-x))

/-- The exact signed cancellation in the four species PP/PS/SP/SS. -/
theorem four_species_signed_exchange (PP PS SS : ℕ) :
    (PP : ℤ) + PS - ((PS : ℤ) + SS) = (PP : ℤ) - SS := by
  omega

/-- The universal rational algebra behind the R020 main + coupled error. -/
theorem coupled_phase_identity
    (S0 U0 P T smallSource smallUpper : ℕ) (alpha : ℚ) :
    ((S0 : ℚ) + smallSource) - ((U0 : ℚ) + smallUpper) =
      alpha * ((P : ℚ) - T) +
      (((S0 : ℚ) - alpha * P) - ((U0 : ℚ) - alpha * T)) +
      ((smallSource : ℚ) - smallUpper) := by
  ring

/-- Independent bounds on the negative coupled error and prime-self edge
    give a strict witness-capacity surplus when the main dominates both. -/
theorem strict_from_coupled_error
    (main coupledError selfCorrection errorCap edgeCap : ℚ)
    (hError : -errorCap ≤ coupledError)
    (hEdge : -edgeCap ≤ selfCorrection)
    (hMain : errorCap + edgeCap < main) :
    0 < main + coupledError + selfCorrection := by
  linarith

/-!
Host proof obligations:
* native R019C ProperBase ↔ these odd Lower and upper screens;
* prime/semiprime four-species disjointness under the cube guard;
* sourceRows = sourceCore ∪ sourceSelf;
* upperCofactorRows = upperCore ∪ upperSelf;
* wheel-to-activeWheel on x>z prime and z-rough semiprime coordinates;
* CRT local density alpha(E,z) and Dirichlet-character tensor coefficients;
* exact spectral ledger epsilon = Σ_nonprincipal fhat(chi)(Achi-Bchi);
* analytic PNT/Mertens main lower and independent ONE-SIDED spectral error;
* native BC15/BC16 same-row transport plus finite base.
-/

end FiveUP.R020C
