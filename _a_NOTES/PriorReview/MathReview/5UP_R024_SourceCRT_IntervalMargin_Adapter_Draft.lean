import Mathlib

/-!
# R024: source sixfold CRT and bounded source interval (STAGED/UNCOMPILED).
All main prime-divisibility and native carrier-map proofs remain explicit host tasks.
Only arithmetic definitions and tautological order consequences are supplied.
No sorry, new axiom or external kernel modifications.
-/

open Classical
open scoped BigOperators

namespace FiveUP.R024

/-- The source pool, evaluated solely from primality of its lower candidate. -/
def lowerSourcePrime (M a : ℕ) : Prop :=
  Nat.Prime a ∧ 3 ≤ a ∧ a ≤ M ∧ Odd a

/-- Only a proper divisor counts as an earlier-prime strike. -/
def properStrike (r n : ℕ) : Prop := Nat.Prime r ∧ r < n ∧ r ∣ n

/-- R020C active r depend on the target's arithmetic phase. -/
def activePrime (E z r : ℕ) : Prop :=
  Nat.Prime r ∧ Odd r ∧ r ≤ z ∧ ¬ r ∣ E

/-- The exact physical positive odd-index source sixfold class.
    A six-prime finite set and pairwise distinctness are consumer premises. -/
def sourceSixfoldRaw (E z a d : ℕ) : Prop :=
  6 ≤ E ∧ E % 2 = 0 ∧
  z < a ∧ a ≤ E / 2 ∧ Odd a ∧
  0 < d ∧ Odd d ∧ d ∣ E - a

/-- Restricted prime-only source credit carrier for one D modulus. -/
noncomputable def sourceSixfoldSet (E z d : ℕ) : Finset ℕ :=
  (Finset.Icc (z + 1) (E / 2)).filter (fun a =>
    lowerSourcePrime (E / 2) a ∧ sourceSixfoldRaw E z a d)

/-- A lower-prime source row may be tested for the complementary *proper*
    prefix without testing the complement for full primality. -/
def sourceScreened (E M z a : ℕ) : Prop :=
  lowerSourcePrime M a ∧
  ∀ r, Nat.Prime r → r ≤ z → ¬ properStrike r (E - a)

/-- The partial-interval source carrier, with cutoff a >= ceil(tau M).
    tau numerator/denominator are supplied as natural parameters. -/
noncomputable def intervalSource (E M z num den : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (fun a =>
    0 < den ∧ den * a ≥ num * M ∧ sourceScreened E M z a)

/-- Upper physical capacity is separate: source-screen on x does not test
    primality of the complementary E-x. -/
def upperRoughSemiprime (E M z x : ℕ) : Prop :=
  3 ≤ x ∧ x ≤ M ∧ Odd x ∧
  (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ z < p ∧ p ≤ q ∧
    E - x = p*q) ∧
  ∀ r, Nat.Prime r → r ≤ z → ¬ properStrike r x

noncomputable def upperCapacity (E M z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 M).filter (upperRoughSemiprime E M z)

/-- Signed arithmetic prevents truncation of a negative intermediate margin. -/
def intervalMargin (S U : ℕ) : ℤ := (S : ℤ) - (U : ℤ)

theorem signed_margin_mono {sourceSubset sourceTotal capacity : ℕ}
    (h : sourceSubset ≤ sourceTotal) :
    intervalMargin sourceSubset capacity ≤ intervalMargin sourceTotal capacity := by
  unfold intervalMargin
  exact sub_le_sub_right (Int.ofNat_le.mpr h) _

/-- This isolated source-only inequality is the form consumed by the native
    R019C source/capacity Goldbach implication after a typed carrier bridge. -/
theorem strict_partial_implies_strict_full
    {partial total capacity : ℕ} (h : partial ≤ total)
    (hp : intervalMargin partial capacity > 0) :
    intervalMargin total capacity > 0 := by
  have hmono := signed_margin_mono (capacity := capacity) h
  exact lt_of_lt_of_le hp hmono

/-!
Next host proof obligations (no theorem name below is claimed compiled):
1. sourceSixfoldRaw odd k equivalence and exact clipped k bounds with
   k_min=ceil(M/d), k_max=floor((E-z-1)/d).
2. Unique source coordinate a after deduplicating 6-element active subsets D,
   and source-only prime certificate; C(m-1,5) incidence correction.
3. LA_K ≤ LA; C23+LA_K ≤ S-U from R021/R023 signed ledger.
4. Source interval subset of full physical R019C sources, retaining
   prime-self and upper semiprime proper-base screens.
5. PNT interval theorem and R020C T~log2*M/log(E) for fixed 0<tau<1;
   threshold tau*=1-log2. Provide native analytic theorem interfaces rather
   than introducing these as axioms.
6. H5/BC15/BC16 true source masks and first-tail-owner carriers require
   precise carrier membership transport; do not identify raw owner rays with
   actual first-owner losses.
7. Actual host lake compile, #print axioms and source-hash audit; no new
   Lean-host receipt exists in this R024 creation runtime.
-/

end FiveUP.R024
