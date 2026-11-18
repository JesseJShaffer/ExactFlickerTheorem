# 5UP Lean Fork Recommendations — Phase-Credit Branch
**Date:** 2026-09-15  
**Status:** Research branch specification only — do **not** modify the current verified Lean tree yet.

## 1. Why fork here

The current exact ledger already gives

\[
\operatorname{goldbachBoundaryDefect}(M)
=
\operatorname{RawRoundingDefect}(M)
-
\operatorname{EndpointEqualityCorrection}(M)
-
\operatorname{PriorOverlapSignedDefect}(M).
\]

The new finite audit through every midpoint \(131\le M\le5{,}000{,}000\) found:

- retention failures: **0**;
- phase-credit positive targets: **0**;
- simple phase-upper positive targets: **0**;
- phase-corrected overlap failures: **0**;
- exact Fraction validation failures: **0**;
- local phase-identity failures: **0**.

The worst phase-corrected overlap/allowance ratio was

\[
0.942969210371\ldots
\]

at \(M=166\).

The maximum observed total phase credit was already negative:

\[
\Phi(132)=-3.058175158175\ldots
\]

and the simple deductive phase upper bound was also negative:

\[
U_\Phi(132)=-2.075757575758\ldots
\]

The large structural checks at \(M=10^8,10^{10},10^{12},10^{14}\), including high-coalescence and deliberately split small-prime phases, also kept both the exact phase credit and the simple upper bound negative.

These numerical results are **discovery/falsification evidence only**.  The fork should formalize only identities that have direct proofs, then isolate any remaining inequality as an explicit theorem obligation.

---

## 2. Central coordinate change

Define, for an active prime generator \(p\),

```lean
noncomputable def localPhaseCredit (M p : ℕ) : ℝ :=
  rawPairedDivisibilityDefect M p -
    ((endpointEqualityCorrectionOffsets M p).card : ℝ)
```

and

```lean
noncomputable def totalPhaseCredit (M : ℕ) : ℝ :=
  ∑ p ∈ primeGenerators M, localPhaseCredit M p
```

Retain the existing definition

```text
totalPriorOverlapDeficit M := - totalPriorOverlapSignedDefect M
```

and prove the exact coordinate change

```lean
theorem goldbachBoundaryDefect_eq_phase_add_overlapDeficit
    (M : ℕ) (hM : 2 ≤ M) :
    goldbachBoundaryDefect M =
      totalPhaseCredit M + totalPriorOverlapDeficit M := by
  ...
```

This should be proved only by rewriting the already-established component ledger.  
It is an **identity**, not a new bound.

---

## 3. Exact local closed form

For an odd active prime \(p\), prove two cases.

### Coalesced phase

If \(p\mid M\),

\[
\phi_p(M)=\frac1p.
\]

Suggested theorem:

```lean
theorem localPhaseCredit_of_odd_prime_dvd
    (M p : ℕ)
    (hpGen : p ∈ primeGenerators M)
    (hpOdd : Odd p)
    (hdiv : p ∣ M) :
    localPhaseCredit M p = (1 : ℝ) / p := by
  ...
```

### Split phase

If \(p\nmid M\),

\[
\phi_p(M)
=
-1-\frac{(2M-2)\bmod p}{p}.
\]

Suggested theorem:

```lean
theorem localPhaseCredit_of_odd_prime_not_dvd
    (M p : ℕ)
    (hpGen : p ∈ primeGenerators M)
    (hpOdd : Odd p)
    (hndiv : ¬ p ∣ M) :
    localPhaseCredit M p =
      -1 -
        (((2 * M - 2) % p : ℕ) : ℝ) / (p : ℝ) := by
  ...
```

The term

```text
(2*M - 2) % p
```

is the Full Modular Signature residual of \(E-2\) with \(E=2M\).  Preserve this form in the API instead of simplifying it away.

### Prime 2

Prove separately:

```lean
theorem localPhaseCredit_two (M : ℕ) (hM : 2 ≤ M) :
    localPhaseCredit M 2 =
      if Even M then (1 : ℝ) / 2 else 0 := by
  ...
```

Do not mix the parity case into the odd-prime theorem.

---

## 4. Immediate deductive envelope

For a split odd active prime,

\[
\phi_p(M)\le -1
\]

because a natural-number remainder is nonnegative.

```lean
theorem localPhaseCredit_le_neg_one_of_not_dvd
    ...
    (hndiv : ¬ p ∣ M) :
    localPhaseCredit M p ≤ -1 := by
  ...
```

For a coalesced odd prime,

\[
\phi_p(M)=1/p.
\]

Therefore define

```lean
noncomputable def simplePhaseUpper (M : ℕ) : ℝ :=
  phaseTwoContribution M +
    (∑ p ∈ primeGenerators M.filter
      (fun p => Odd p ∧ p ∣ M), (1 : ℝ) / p) -
    ((primeGenerators M).filter
      (fun p => Odd p ∧ ¬ p ∣ M)).card
```

and prove

```lean
theorem totalPhaseCredit_le_simplePhaseUpper
    (M : ℕ) (hM : 2 ≤ M) :
    totalPhaseCredit M ≤ simplePhaseUpper M := by
  ...
```

This is the first phase theorem that should be available to later modules.

---

## 5. Do **not** yet assert the empirical negativity theorem

The data found

```text
totalPhaseCredit M < 0
simplePhaseUpper M < 0
```

for every tested \(131\le M\le5,000,000\), and the large structural sanity targets remained strongly negative.

Do **not** add either statement to Lean until a symbolic proof is supplied.

A useful later theorem target is:

```lean
theorem simplePhaseUpper_nonpos_ge_threshold
    (M : ℕ) (hM : PHASE_THRESHOLD ≤ M) :
    simplePhaseUpper M ≤ 0 := by
  ...
```

The threshold should be chosen from the proof, not fitted to the data.

A finite certified interval below that threshold is acceptable as a separate base certificate.

---

## 6. Replacement retention interface

The current coarse route asks for a bound on

```text
lpfDefectBudget
```

after favorable phase information has been discarded.

The phase fork should expose the exact equivalent target

\[
\operatorname{PriorOverlapDeficit}(M)
\le
\frac3{13}\operatorname{correlatedGoldbachMain}(M)
-\operatorname{totalPhaseCredit}(M).
\]

Define

```lean
noncomputable def phaseCorrectedOverlapAllowance (M : ℕ) : ℝ :=
  (3 : ℝ) / 13 * correlatedGoldbachMain M -
    totalPhaseCredit M
```

and prove the purely algebraic bridge:

```lean
theorem correlated_retention_of_phase_corrected_overlap
    (M : ℕ) (hM : 2 ≤ M)
    (hOverlap :
      totalPriorOverlapDeficit M ≤
        phaseCorrectedOverlapAllowance M) :
    10 * correlatedGoldbachMain M ≤
      13 * ((goldbachSet M).card : ℝ) := by
  ...
```

This theorem should use the exact phase/overlap identity and the already-proved correlated-retention bridge.

---

## 7. The real unresolved theorem after the fork

After the coordinate change, the hard theorem is no longer hidden inside a coarse error budget:

```lean
theorem priorOverlapDeficit_le_phaseCorrectedAllowance
    (M : ℕ) (hM : LARGE_THRESHOLD ≤ M) :
    totalPriorOverlapDeficit M ≤
      phaseCorrectedOverlapAllowance M := by
  ...
```

This is the genuine proof bottleneck.

The finite audit shows this inequality through \(M=5,000,000\), with worst observed ratio

\[
\frac{\operatorname{PriorOverlapDeficit}}
     {\operatorname{phaseCorrectedOverlapAllowance}}
=
0.942969210371\ldots
\]

at \(M=166\), but finite evidence must not be used as the theorem.

The shell maxima decline substantially at larger tested scales, but that trend is discovery evidence only.

---

## 8. Recommended module order

Create a new branch/fork and add modules in this order:

1. **`LPFPhaseCredit.lean`**  
   Definitions only: `localPhaseCredit`, `totalPhaseCredit`.

2. **`LPFPhaseCreditClosedForm.lean`**  
   Coalesced formula, split residual formula, prime-2 formula.

3. **`LPFPhaseCreditGlobal.lean`**  
   Exact identity  
   `goldbachBoundaryDefect = totalPhaseCredit + totalPriorOverlapDeficit`.

4. **`LPFPhaseCreditEnvelope.lean`**  
   Split-prime `≤ -1`, coalesced `=1/p`, and `totalPhaseCredit_le_simplePhaseUpper`.

5. **`LPFPhaseCorrectedRetention.lean`**  
   `phaseCorrectedOverlapAllowance` and the algebraic retention bridge.

6. **`LPFPhaseNegativity.lean`** — only after a proof strategy is agreed.  
   No empirical negativity theorem.

7. **`LPFPhaseOverlapCoupling.lean`** — main research target.  
   Prove the prior-overlap deficit fits inside the phase-corrected allowance.

Keep the old `LPFDefectBudget` route intact in the original tree for comparison and regression.

---

## 9. Suggested build/audit gates for every fork step

After each new module:

```bash
lake build <ModuleName>
lake build
rg -n '^\s*axiom\b|(:=|exact)\s+sorry\b|\bsorryAx\b|\badmit\b' --glob '*.lean' .
```

Then inspect the critical theorem:

```lean
#print axioms FiveUP.<theorem_name>
```

Requirements:

- no project `axiom`;
- no `sorry` / `admit`;
- no conjectural analytic estimate;
- no empirical CSV result promoted to a theorem;
- no `native_decide`;
- no unbounded theorem closed by `decide`;
- finite base certificates kept clearly separate from the unbounded argument.

---

## 10. Research recommendation before forking

Before starting module 7, study the **stagewise survivor recurrence** rather than returning to positive pair/triple envelopes.

For the \(j\)-th generator \(p\), let

```text
S_before  = current surviving offsets
H_p       = survivors removed by p
nu_p      = 1 or 2
f_p       = (p - nu_p)/p
```

Then the exact stage defect recurrence is

\[
D_{\text{after}}
=
f_p D_{\text{before}}
+
\left(
H_p-\frac{\nu_p}{p}S_{\text{before}}
\right).
\]

The parenthesized quantity is the **survivor-conditioned stage discrepancy**.

This recurrence retains all previous overlap cancellation automatically and avoids re-expanding the obstruction union into large positive inclusion-exclusion layers.

The next empirical research should log this stage discrepancy on:
- the worst phase-corrected targets;
- one worst target from each dyadic shell;
- selected large structural phases.

The aim is to discover a proof-friendly signed recurrence, not another fitted global constant.

---

## 11. Branch policy

The present Lean implementation remains the reference branch.

The future phase-credit fork should be treated as an experimental proof branch until:

1. modules 1–5 compile sorry-free;
2. `#print axioms` is clean;
3. the exact global identity agrees with the existing ledger;
4. no theorem depends on finite survey data;
5. a defensible route for module 7 exists.

Only then should we consider merging the phase-credit architecture back into the main proof tree.
