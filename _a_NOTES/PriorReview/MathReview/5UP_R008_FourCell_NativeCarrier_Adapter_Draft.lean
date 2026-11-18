/-!
5UP R008 — physical four-cell and native carrier crosswalk, definitions-only draft.
Standalone Mathlib-first source, NOT host-compiled or installed.
Preserves existing V71 namespace and source declarations untouched.

Mathematical targets for next host proof:
1. oddCarrier = disjoint union pp,pc,cp,cc.
2. Goldbach cardinality = |pp| = |prefix|-|prefixLowerComposite|
     -|prefixUpperComposite|+|prefixDoubleComposite| (signed over Int).
3. For native J counted with the actual cubic/owner/period/TailClear guards,
   prove its common-coordinate image is subset of prefixDoubleComposite
   when b<=z and owners>z. This is not an unguarded equality.
4. Do not use prime-source resonant singleton on the full Prefix carrier.
5. Do not identify Raw=prefixSafe or J=doubleSemiprime without native maps.
-/
import Mathlib

namespace FiveUP.R008Draft

noncomputable def oddCarrier (M : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun x => Odd x)

noncomputable def sourcePrime (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter Nat.Prime

noncomputable def sourceComposite (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => ¬ Nat.Prime x)

noncomputable def upperPrime (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => Nat.Prime (2 * M - x))

noncomputable def upperComposite (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => ¬ Nat.Prime (2 * M - x))

noncomputable def primePrime (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => Nat.Prime x ∧ Nat.Prime (2 * M - x))

noncomputable def primeComposite (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => Nat.Prime x ∧ ¬ Nat.Prime (2 * M - x))

noncomputable def compositePrime (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => ¬ Nat.Prime x ∧ Nat.Prime (2 * M - x))

noncomputable def compositeComposite (M : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x => ¬ Nat.Prime x ∧ ¬ Nat.Prime (2 * M - x))

noncomputable def smallOddPrimes (b : ℕ) : Finset ℕ :=
  (Finset.Icc 3 b).filter Nat.Prime

/-- Physical proper-divisor Prefix mask: retains p itself at its own source slot. -/
noncomputable def prefixSafe (M b : ℕ) : Finset ℕ :=
  (oddCarrier M).filter (fun x =>
    ∀ p ∈ smallOddPrimes b, ¬ p ∣ x ∨ x = p)

noncomputable def prefixLowerComposite (M b : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter (fun x => ¬ Nat.Prime x)

noncomputable def prefixUpperComposite (M b : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter (fun x => ¬ Nat.Prime (2 * M - x))

noncomputable def prefixDoubleComposite (M b : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter
    (fun x => ¬ Nat.Prime x ∧ ¬ Nat.Prime (2 * M - x))

/-- Bounded ordered double-semiprime *arithmetic candidate*, not native C13 J.
    C13 additionally requires cubic, native credit, phase and TailClear guards. -/
noncomputable def doubleSemiprimeCandidate (M z : ℕ) : Finset ℕ :=
  (compositeComposite M).filter (fun x =>
    ∃ p ell q k : ℕ,
      Nat.Prime p ∧ Nat.Prime ell ∧ Nat.Prime q ∧ Nat.Prime k ∧
      z < p ∧ p ≤ ell ∧ z < q ∧ q ≤ k ∧
      x = p * ell ∧ 2 * M - x = q * k)

noncomputable def properUpperOwner (M b q : ℕ) : Finset ℕ :=
  (prefixSafe M b).filter (fun x =>
    Nat.Prime q ∧ 3 ≤ q ∧ q * q ≤ 2 * M - 3 ∧
    q ∣ 2 * M - x ∧ q < 2 * M - x)

/-!
The formal theorem signatures and proof order are written in
5UP_Goldbach_Registry_R008_Lean_Handoff.md. Keep them as host proof goals;
there are no sorry placeholders and no custom axioms in this draft.
-/
end FiveUP.R008Draft
