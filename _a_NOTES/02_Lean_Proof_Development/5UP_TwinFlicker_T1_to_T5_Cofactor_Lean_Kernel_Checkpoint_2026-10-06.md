# 5UP / MUR / FiberSpace — Twin-Flicker T1→T5 Cofactor-Space & Lean Kernel Checkpoint

**Date:** 2026-10-06  
**Project:** 5UP / MUR / FiberSpace  
**Primary targets:** Twin-prime +2 channel structure, exact cofactor-space accounting, formal Lean 4 validation  
**Kernel:** `FiberSpace-Oct6_Combined` / local organized copy `~/Fork/FiberSpaceCombined`  
**Status:** Empirical T1–T5 program completed through randomized 10B stress; T5 inverse-phase layer exhaustively cross-checked through Lean API; direct Lean audit module compiled successfully.

---

## 1. Executive summary

The Twin-Flicker research program progressed from an empirical weighted +2-channel study into a much narrower exact cofactor-space problem.

The main progression was:

1. **T1 — weighted +2 recurrence at factorial anchors.**
   - Reproduced the original Flicker semantics exactly.
   - Verified direct prime generation through 5,000,000.
   - Cross-audited the local 5UP precomputed generation frontier with **4,999,999 rows and 0 mismatches**.

2. **T2 — exact two-phase external-prime geometry.**
   - For each external prime `q > N`, the lower/upper endpoints forbid exactly two multiplier phases.
   - Complete local phase capacity is exactly `q-2`.
   - Direct phase classification, direct divisibility, square-root completion, T1 per-channel counts, and saved modular blocks all agreed exactly.

3. **T3 — support/depth separation.**
   - Replaced factorial-only anchors by `B = Γ P#`.
   - Separated changes in prime support `P#` from Lighthouse depth `Γ`.
   - Introduced local gain `G_q = 2S - qR` and diagnostic `Z_q = G_q / sqrt(qS)`.
   - Showed very strong fixed-support trajectory coherence and identified repeated finite-window excursions.

4. **T4 — canonical rough-pair / semiprime-rail reduction.**
   - For `q^3 > X`, every proper stage-`q` owner endpoint has exact form `q*p` with prime `p >= q`.
   - Modulo 3 leaves a unique admissible +2 rail orientation.
   - Stage removals become a one-dimensional prime-cofactor rail count.
   - T4 matched every corresponding T3 stage exactly.

5. **T4R — randomized high-range stress.**
   - Extended from the 5M prefix to random windows through **1B** and **10B**.
   - Structural semiprime-rail gates passed throughout.
   - Demonstrated that a universal fixed `|Z|` constant is not the correct invariant; the large `Z` excursions occur in sparse late-stage populations.

6. **T5 — exact prime-cofactor mask space.**
   - Parameterized each rail by its prime cofactor `p`.
   - For each earlier prime `ℓ`, the cofactor is already nonzero mod `ℓ`; exactly one additional nonzero residue is forbidden.
   - Complete-period local cofactor capacity is therefore exactly `(ℓ-2)/(ℓ-1)`.
   - Introduced an exact integral discrepancy recurrence with no probability assumptions.
   - Randomized 1B/10B T5 event audits passed all exact gates.
   - The complete T5 inverse-phase ledger was then exhaustively checked through the Lean API: **5,528/5,528 rows, 0 mismatches**.

The present theorem-facing bottleneck is now sharply isolated:

> **Bound the finite one-residue cofactor occupancy terms `M_ℓ` over the relevant prime-cofactor windows.**

This is much narrower than the original pair-space Flicker problem.

---

## 2. T1 — weighted Twin-Flicker baseline

### 2.1 Paired channel

For factorial anchor

\[
A=N!,
\]

the +2 pair channel is

\[
(L_j(r),U_j(r))=(jA+r,\;jA+r+2).
\]

A structural channel offset `r` is retained when neither endpoint is divisible by any support prime `p ≤ N`.

For each wave:

- `PP`: both endpoints prime,
- `PC`: lower prime only,
- `CP`: upper prime only,
- `CC`: neither prime.

### 2.2 Exact 5M sweep

Direct Eratosthenes sieve through 5,000,000:

- primes: **348,513**
- global odd +2 starts: **2,499,998**
- global PP: **32,463**

Representative anchor counts:

| N | A=N! | structural channels | seeded channels | waves | PP |
|---:|---:|---:|---:|---:|---:|
| 5 | 120 | 12 | 8 | 41,666 | 32,453 |
| 6 | 720 | 72 | 28 | 6,944 | 32,433 |
| 7 | 5,040 | 360 | 126 | 992 | 32,335 |
| 8 | 40,320 | 2,880 | 592 | 124 | 31,869 |
| 9 | 362,880 | 25,920 | 3,523 | 13 | 28,938 |

### 2.3 Independent precomputed validation

The local `5UP_Precomputed_Space/generation` cross-audit checked:

- rows: **4,999,999**
- mismatches: **0**

This tied the direct T1 prime bitmap to the local 5UP generation frontier independently.

---

## 3. T2 — exact external-prime phase capacity

For external prime `q > N`:

\[
j_L\equiv-rA^{-1}\pmod q,
\]

\[
j_U\equiv-(r+2)A^{-1}\pmod q.
\]

Since `q > 2`, the two forbidden phases are distinct. Therefore:

\[
\boxed{\text{local allowed multiplier classes}=q-2.}
\]

### 3.1 Two survivor tracks

T2 distinguished:

- **RAW_MODULAR** — literal zero-modulo strike,
- **PROPER_PRIME** — rescues the endpoint equality case `x=q`, since `q | q` but `q` is prime.

At 5M, the endpoint-equality rescue disappeared entirely from `N ≥ 7` because the factorial anchor was already beyond the active square-root horizon.

### 3.2 Exact T2 gates

The local run passed:

- structural formula counts,
- distinct forbidden phases,
- phase classifier = direct divisibility,
- exact signed CRT recurrence,
- proper square-root completion = direct PP primality,
- T1 per-channel agreement,
- saved modular-block coordinate agreement.

Saved modular audit:

- selected prime-modulus blocks: **16**
- saved coordinates checked: **256**
- missing rows: **0**
- mismatches: **0**

### 3.3 Exact discrepancy recurrence

With

\[
Q=\prod q,\qquad A_q=\prod(q-2),
\]

and physical survivor count `S` from initial population `L`,

\[
\Delta=QS-LA_q.
\]

The stage update was verified exactly as

\[
\boxed{
\Delta_{\rm new}
=
(q-2)\Delta_{\rm old}
+
Q_{\rm old}(2S_{\rm before}-qR_q).
}
\]

This identified the local injection

\[
G_q=2S_{\rm before}-qR_q.
\]

---

## 4. T3 — support ladder and Lighthouse depth

T3 separated the two quantities previously coupled by factorial anchors:

\[
W=P\#,
\qquad
B=\Gamma W.
\]

The support ladder was:

\[
30\to210\to2310\to30030\to510510
\]

corresponding to

\[
P=5,7,11,13,17.
\]

Multiple `Γ` values were tested at each support.

### 4.1 Local gain normalization

T3 introduced

\[
Z_q=
\frac{2S-qR_q}{\sqrt{qS}}.
\]

The initial 5M sweep showed:

- exact recurrence passed everywhere,
- direct phase/divisibility checks passed,
- proper completion equaled direct PP,
- exploratory `|Z| ≤ 12` stress threshold passed at 5M.

Largest 5M observed:

\[
|Z|_{\max}\approx9.835699.
\]

### 4.2 Fixed-support coherence

For well-populated supports, changing `Γ` at fixed `P#` left the `Z_q` trajectory nearly unchanged.

Approximate minimum within-support correlations:

- `P=5`: > 0.9998
- `P=7`: > 0.9993
- `P=11`: > 0.9994
- `P=13`: ~ 0.979
- `P=17`: lower because deep `Γ` values truncate most of the 5M physical window

This strongly suggested that later-stage state is mostly determined by the accumulated prime support and physical window, not by the historical choice of earlier factorial packaging.

---

## 5. T4 — canonical rough-pair state and semiprime rails

Define the canonical rough-pair state:

\[
S_q(B,X)
=
\{x:
B\le x,\ x+2\le X,\ 
\ell\nmid x(x+2)
\text{ for every prime }\ell<q\}.
\]

The proper stage removal set is

\[
R_q(B,X)
=
\{x\in S_q(B,X):q\mid x(x+2)\},
\]

with endpoint-equality prime rescue.

### 5.1 Cube-root transition

For `X=5,000,000`:

\[
173^3=5,177,717>5,000,000.
\]

Thus for every stage `q ≥ 173`, a newly struck endpoint `y` cannot contain three prime factors all at least `q`. The proper first-owner endpoint therefore has exact form

\[
\boxed{y=q p}
\]

with `p` prime and

\[
p\ge q.
\]

### 5.2 Unique mod-3 orientation

For `q,p>3`:

\[
qp\not\equiv0\pmod3.
\]

Exactly one of

\[
qp-2,\qquad qp+2
\]

is divisible by 3.

Therefore each prime-cofactor semiprime rail has one unique mod-3-admissible +2 orientation:

\[
qp\equiv1\pmod3
\Rightarrow x=qp-2,
\]

\[
qp\equiv2\pmod3
\Rightarrow x=qp.
\]

### 5.3 T4 exact validation

At 5M:

- canonical seed cells: **77,667**
- T3 canonical rows checked: **7,592**
- T3 mismatches: **0**

Every structural T4 gate passed:

- stage owner reconstructs as `q*p` with prime `p ≥ q`,
- unique mod-3 direction,
- rail count reconstructs actual removals,
- rough opposite endpoint is prime or rough semiprime,
- event block gains recompose exactly,
- at most one stage hit per physical q-block.

### 5.4 q=509 example

At `B=5,040`, `q=509`:

\[
S=50,738,
\]

\[
R=285,
\]

\[
G=2S-509R=-43,589.
\]

Candidate prime-cofactor rails:

\[
C=1,115.
\]

The 285 surviving rails split into:

- 217 with prime opposite endpoint,
- 68 with rough-semiprime opposite endpoint.

The ordinary interval-boundary contribution was only `+2`; the full-block contribution was `-43,591`.

Therefore the large q=509 excursion is predominantly a **bulk phase-occupancy effect**, not an ordinary left/right truncation artifact.

---

## 6. T4R — randomized high-range stress through 10B

The 5M prefix was intentionally supplemented by random high-range windows.

Randomness was recorded and reproducible, with uniform, log-uniform, and upper-tail strata.

### 6.1 1B randomized run

Configuration:

- physical range: `5,000,001 .. 1,000,000,000`
- window width: **500,000**
- random windows: **48**
- four fresh seeds
- all semiprime-regime prime stages tested inside each selected window

Seeds:

- `5102288233739832957`
- `8521195272187012920`
- `7469649429558807477`
- `8064997701122109924`

Reported prime stages: **103,176**

All exact structural gates passed.

Observed:

\[
|Z|_{\max}=12.612021.
\]

### 6.2 10B randomized run

Configuration:

- physical range: `100,000,000 .. 10,000,000,000`
- window width: **1,000,000**
- random windows: **32**
- four independent fresh seeds

Seeds:

- `928389911830347479`
- `7415780384290164079`
- `4469406525731653260`
- `6127754369306231993`

Reported prime stages: **212,535**

All exact structural gates passed.

Observed:

\[
|Z|_{\max}=17.869711.
\]

### 6.3 Interpretation of the larger Z values

The larger high-range `Z` events occurred in very sparse late-stage rail populations.

This showed that a single universal constant such as

\[
|Z|\le12
\]

is not the correct invariant.

The correct analysis should be **population-aware**.

Across both randomized sweeps:

- total random windows: **80**
- total odd +2 starts: approximately **27,999,920**
- total prime-stage tests: **315,711**
- exact structural failures: **0**

---

## 7. T5 — exact cofactor-space mask

T5 moves entirely into prime-cofactor space.

For stage prime `q`, each candidate rail is parameterized by prime cofactor

\[
p\ge q
\]

with struck endpoint

\[
y=qp.
\]

Modulo 3 determines the unique +2 orientation.

### 7.1 One forbidden nonzero residue

For every earlier prime

\[
5\le\ell<q,
\]

the prime cofactor `p` is automatically nonzero modulo `ℓ`.

The opposite-endpoint condition excludes exactly one additional nonzero residue.

The forbidden residue is:

\[
\boxed{
p\equiv 2q^{-1}\pmod\ell
}
\]

for the `qp-2` orientation, and

\[
\boxed{
p\equiv -2q^{-1}\pmod\ell
}
\]

for the `qp+2` orientation.

Therefore among the `ℓ-1` nonzero cofactor residues, exactly `ℓ-2` remain:

\[
\boxed{
\text{local cofactor capacity}=
\frac{\ell-2}{\ell-1}.
}
\]

### 7.2 Exact local occupancy identity

Let:

- `C_-` = cofactor population before the `ℓ` mask,
- `M_ℓ` = number occupying the unique forbidden residue,
- `C_+ = C_- - M_ℓ`.

Define

\[
J_\ell
=
(\ell-1)C_+
-
(\ell-2)C_-.
\]

Then exactly

\[
\boxed{
J_\ell
=
C_--(\ell-1)M_\ell.
}
\]

This is the exact one-residue finite-window discrepancy.

### 7.3 Exact cumulative discrepancy

Define

\[
A_k=\prod_{\ell\le k}(\ell-2),
\]

\[
B_k=\prod_{\ell\le k}(\ell-1),
\]

and initial cofactor population `C_0`.

Then

\[
\boxed{
\mathcal E_k
=
B_kC_k-A_kC_0.
}
\]

The exact recurrence is

\[
\boxed{
\mathcal E_{\rm new}
=
(\ell-2)\mathcal E_{\rm old}
+
B_{\rm old}J_\ell.
}
\]

This is entirely integral and does not require probabilistic independence, floating-point density, or asymptotics.

### 7.4 Relationship back to Flicker

Let

\[
D(q)
=
\prod_{5\le\ell<q}
\frac{\ell-2}{\ell-1}.
\]

The empirical rail-count error is

\[
E_q^{\rm float}=R_q-C_qD(q).
\]

Then exactly at the algebraic level:

\[
G_q
=
(2S_q-qC_qD(q))
-
q(R_q-C_qD(q)).
\]

Thus a substantial part of the observed pair-space Flicker is the cofactor-space rail discrepancy transported back by factor `q`.

### 7.5 Population-aware H diagnostic

T5 used

\[
H_q=
\frac{R_q-C_qD(q)}
{\sqrt{C_qD(q)(1-D(q))}}
\]

as a descriptive scaling diagnostic only.

The theorem-facing object remains the integral `\mathcal E`.

In the well-populated `C ≥ 50` regime, the 1B and 10B ledgers remained centered close to the complete-period rail product, and the scale of `H` was substantially more stable than the earlier `Z` diagnostic.

---

## 8. T5 randomized exact-event validation

A fresh T5 run used:

**selection seed**

`8308598048494833638`

Selected exact cofactor events:

**35**

Prime table required only through:

**1,167,712**

The run combined:

- deterministic maximum-|H|,
- maximum-|Z|,
- minimum/maximum ratio-to-`D`,
- maximum candidate population,
- highest populated `q`,
- q-stratified random selections.

Every exact T5 gate passed:

- candidate counts match,
- mask survivor counts match stage removals,
- local forbidden residues are nonzero,
- orientation-specific residue classifiers match direct divisibility,
- local `J` single-residue identity holds,
- exact integer recurrence holds,
- direct exact discrepancy agrees,
- final exact comparisons agree,
- exact discrepancy signs agree with floating diagnostic.

---

## 9. FiberSpace-Oct6_Combined kernel validation

### 9.1 Organized kernel

Current local organized kernel:

`~/Fork/FiberSpaceCombined`

The accepted combined migration reports:

- built sources: **390**
- combined axiom reports: **1,335**
- API axiom reports: **431**
- live protocol checks: **319**
- source hashes preserved: **true**
- default targets passed: **true**

The current Lean service identifies itself as:

- backend: `lean`
- kernel checkpoint: `v8_CP2a_Fix1`
- scope: `paired_factor_arithmetic`
- ownership checked: `false`
- service version: `0.1.0`

### 9.2 Existing TrackC theorem infrastructure

The direct T5 audit confirmed that the kernel already contains important formal pieces.

#### Prime cofactor nonzero in ZMod

`FiveUP.UnitModular.TrackC.prime_cofactor_cast_ne_zero`

For primes `s < r`:

\[
(r:ZMod\,s)\ne0.
\]

#### Inverse phase characterization

`source_zero_iff_cofactor_phase_of_inverse`

and

`source_dvd_iff_cofactor_inverse_phase`

formally connect divisibility of the source endpoint to an inverse-defined cofactor phase.

#### Small-prime clearance vs cofactor phases

`source_clear_iff_unshielded_cofactor_phases`

bridges source-side clearance to cofactor phase clearance.

#### Ordered prime-cofactor ownership

`mem_gpf_fiber_iff_ordered_prime_cofactor`

under cubic cutoff:

\[
p\in\text{freshTailGPFFiber}
\iff
p\in\text{baseSafeSources}
\land
\exists q,\;
q,r\text{ prime},\;
N<q\le r,\;
2M=p+qr.
\]

#### Exact source-set equality

`gpf_fiber_eq_ordered_prime_cofactor_sources`

identifies the GPF fiber with the ordered prime-cofactor source set.

#### Window coset and physical bounds

`mem_window_coset_iff_prime_cofactor`

and

`window_coset_prime_cofactor_physical_bounds`

provide the windowed physical counterpart and bounds on the product endpoint.

These existing modules strongly overlap the T4/T5 empirical reduction and should be reused rather than duplicated.

---

## 10. Exhaustive Lean API validation of T5 inverse phases

The first Lean API run sampled 512 rows and returned 0 mismatches.

An exhaustive second run requested a sample size larger than the complete T5 mask ledger, so all available rows were checked:

- T5 mask rows checked: **5,528**
- backend: **Lean interpreter**
- kernel checkpoint: **v8_CP2a_Fix1**
- mismatches: **0**
- pass: **true**

This means every T5 forbidden-residue inverse calculation in `cofactor_mask_stages.csv` was independently reconstructed through the accepted Lean Bézout API.

The validation chain is now:

\[
\text{Python exact T5 arithmetic}
\]

\[
\Updownarrow
\]

\[
\text{Lean API Bézout / inverse phase}
\]

\[
\Updownarrow
\]

\[
\text{existing TrackC inverse/cofactor theorems}
\]

\[
\Updownarrow
\]

\[
\text{direct Lean T5 integer identities}.
\]

---

## 11. Direct T5 Lean audit module

`TwinFlickerT5KernelAudit.lean` compiled successfully.

It imported:

- `TrackC_CofactorResidueBridge`
- `TrackC_OrderedPrimeCofactorOwner`
- `TrackC_PrimeCofactorCoset`
- `MURHPCPairedPrefixCount`
- `MURHPCPeriodicMask`
- `MURHPCPrefixMaskIndex`
- `MURHPCExecutionLaws`

It also proved:

### Local integer identity

\[
\boxed{
J_\ell
=
C_{\rm before}-(\ell-1)M_\ell
}
\]

over `ℤ`.

### Cumulative integer recurrence

\[
\boxed{
\mathcal E_{\rm new}
=
(\ell-2)\mathcal E_{\rm old}
+
B_{\rm old}J_\ell
}
\]

over `ℤ`.

### Flicker decomposition

The algebraic pair-space decomposition was also proved over `ℚ`.

### Axiom report

`#print axioms` returned:

- `t5_local_J_identity_int`
  - `[propext, Quot.sound]`
- `t5_cumulative_E_recurrence_int`
  - `[propext, Quot.sound]`
- `t5_flicker_decomposition`
  - `[propext, choice, Quot.sound]`

These are standard Lean/Mathlib foundational dependencies, not new project-specific assumptions.

For the theorem-facing core, the recommended approach is to keep the essential T5 layer over `ℕ`/`ℤ` and avoid depending on the rational diagnostic theorem unless it is actually required.

The build also printed warnings that the local Mathlib and Batteries repositories have local changes. These warnings should be tracked for reproducibility but did not prevent compilation.

---

## 12. Proposed formal module: TwinFlickerCofactorMask.lean

The next formal module should promote the research audit into reusable theorem infrastructure.

### Stage A — rail orientation

Define the two semiprime-rail orientations from

\[
y=qp.
\]

Prove for primes `q,p > 3` that exactly one of the two ±2 orientations survives mod 3.

### Stage B — cofactor invertibility

Reuse:

`TrackC.prime_cofactor_cast_ne_zero`

to prove `p`/`q` invertibility in every earlier `ZMod ℓ`.

### Stage C — unique forbidden residue

Specialize the existing inverse-phase bridge to derive:

\[
p\equiv +2q^{-1}\pmod\ell
\]

or

\[
p\equiv -2q^{-1}\pmod\ell
\]

according to orientation.

Prove uniqueness inside the nonzero cofactor classes.

### Stage D — local capacity

Define the nonzero cofactor residue set mod `ℓ`.

Prove:

- total nonzero classes = `ℓ-1`,
- one forbidden class,
- retained classes = `ℓ-2`.

### Stage E — finite cofactor candidate set

Define the physical prime-cofactor window corresponding to stage `q`.

Connect it to:

- TrackC ordered-prime-cofactor fibers,
- window cosets,
- physical bounds.

### Stage F — occupancy count

Define:

\[
M_\ell
=
\#\{p\in C_- : p \text{ lies in the unique forbidden residue mod }\ell\}.
\]

Prove:

\[
C_+=C_--M_\ell.
\]

### Stage G — exact local discrepancy

Define:

\[
J_\ell
=
(\ell-1)C_+-(\ell-2)C_-.
\]

Prove:

\[
\boxed{
J_\ell=C_--(\ell-1)M_\ell.
}
\]

### Stage H — exact cumulative telescope

Define products

\[
A_k=\prod(\ell-2),
\qquad
B_k=\prod(\ell-1).
\]

Define

\[
\mathcal E_k=B_kC_k-A_kC_0.
\]

Prove:

\[
\boxed{
\mathcal E_{\rm new}
=
(\ell-2)\mathcal E_{\rm old}
+
B_{\rm old}J_\ell.
}
\]

### Stage I — bridge back to stage removals

Prove a bijection between:

- final surviving prime cofactors,
- T4 semiprime rails,
- proper stage-`q` removals `R_q`.

Reuse the existing TrackC ordered-prime-cofactor fiber results wherever possible.

---

## 13. Recommended API extension

The present Python API is intentionally narrow. It currently exposes:

- `health`
- `bezout`
- `affine_bounds`
- `paired_family`
- `family_point`
- `family_page`
- `parameter_at`
- `parameter_index`

Recommended additive read-only T5 operations:

### 13.1 `cofactor_forbidden_residue`

Inputs:

- `q`
- `ell`
- orientation

Returns:

- inverse of `q mod ell`,
- unique forbidden nonzero cofactor residue,
- proof-backed orientation metadata.

### 13.2 `cofactor_local_J`

Inputs:

- `ell`
- `C_before`
- `M`

Returns exact:

\[
J=C_{\rm before}-(\ell-1)M.
\]

### 13.3 `cofactor_E_step`

Inputs:

- `ell`
- previous `A`
- previous `B`
- `C0`
- `C_before`
- `C_after`

Returns:

- updated `A`,
- updated `B`,
- `J`,
- updated exact `E`.

### 13.4 PrefixMask/rank interval operations

Expose the already-existing kernel PrefixMask/index/rank machinery to query the finite cofactor window directly.

The goal is for Python eventually to **orchestrate Lean-produced exact mask arithmetic**, rather than independently calculating the exact result and using Lean only as a cross-check.

---

## 14. Current open mathematical target

After T5 and the kernel cross-validation, the main unsolved research target is no longer the original pair-space occupancy problem.

It is:

\[
\boxed{
\text{control the finite sequence of one-residue prime-cofactor occupancies }M_\ell.
}
\]

Equivalently, control the exact local terms

\[
J_\ell=C_--(\ell-1)M_\ell.
\]

Potential exact approaches already represented in the kernel include:

- PrefixMask/rank interval decomposition,
- periodic mask blocks,
- CRT residue counts,
- physical CRT exact count,
- correction-product prefix/tail structure,
- sliding-prefix bounds,
- finite Bonferroni/intersection counts,
- ordered prime-cofactor owner structure.

A successful deterministic bound on the cumulative weighted `J_ℓ` terms would directly control

\[
\mathcal E_k,
\]

which in turn controls the deviation of actual finite cofactor survival from the exact complete-period product.

This is presently the sharpest bridge from the empirical Twin-Flicker program toward a reusable formal twin-prime obstruction theorem.

---

## 15. Validation matrix

| Layer | Range / population | Validation | Status |
|---|---|---|---|
| T1 direct prime bitmap | 0–5M | Eratosthenes | PASS |
| T1 precomputed cross-audit | 4,999,999 rows | generation frontier | 0 mismatches |
| T2 phase geometry | 5M | every physical cell / external q | PASS |
| T2 saved modular blocks | 16 q-blocks, 256 coordinates | stored quotient/residual | 0 mismatches |
| T3 support ladder | 5M | 26 support/depth configs | PASS |
| T4 canonical rails | 5M | 7,592 T3 rows | 0 mismatches |
| T4R randomized | to 1B | 48 windows / 103,176 stages | PASS |
| T4R randomized | to 10B | 32 windows / 212,535 stages | PASS |
| T5 randomized exact events | 1B + 10B | 35 selected events | PASS |
| T5 exact cofactor masks | selected events | 5,528 ℓ-mask rows | PASS |
| Lean API inverse phase | all T5 mask rows | 5,528/5,528 | 0 mismatches |
| Direct Lean audit | kernel | T5 J/E identities | COMPILED |

---

## 16. Recommended immediate next steps

1. **Promote `TwinFlickerCofactorMask.lean`.**
   - Reuse TrackC theorem infrastructure.
   - Keep the theorem-facing core integral.

2. **Add a T5 API extension.**
   - Expose exact cofactor residue, local `J`, exact `E` step, and PrefixMask rank queries.

3. **Formalize the rail-removal bijection.**
   - Connect T5 cofactor survivors to T4 stage removals through the existing ordered-prime-cofactor fiber.

4. **Attack the one-residue occupancy bound.**
   - Study `M_ℓ` through exact PrefixMask/CRT interval decomposition.
   - Use correction-product and prefix/tail modules already present in the combined kernel.

5. **Maintain randomized high-range regression tests.**
   - Preserve the 1B/10B tests as empirical regression suites.
   - Treat them as validation and counterexample search, not as proof assumptions.

6. **Preserve reproducibility.**
   - Record all PRNG seeds.
   - Record source/kernel hashes.
   - Track local Mathlib/Batteries changes separately from project source changes.

---

## 17. Core identities to carry forward

### Two forbidden pair phases

\[
j_L\equiv-rA^{-1}\pmod q,
\qquad
j_U\equiv-(r+2)A^{-1}\pmod q.
\]

### Pair-space local gain

\[
G_q=2S-qR.
\]

### Semiprime owner in cube-root regime

\[
y=qp,
\qquad
p\text{ prime},
\qquad
p\ge q.
\]

### Unique cofactor forbidden residue

\[
p\equiv\pm2q^{-1}\pmod\ell.
\]

### Local cofactor capacity

\[
\frac{\ell-2}{\ell-1}.
\]

### Local exact occupancy discrepancy

\[
\boxed{
J_\ell=C_--(\ell-1)M_\ell.
}
\]

### Cumulative exact cofactor discrepancy

\[
\boxed{
\mathcal E_k=B_kC_k-A_kC_0.
}
\]

### Exact recurrence

\[
\boxed{
\mathcal E_{\rm new}
=
(\ell-2)\mathcal E_{\rm old}
+
B_{\rm old}J_\ell.
}
\]

---

## 18. Current assessment

The research has moved from an initially statistical-looking Flicker phenomenon to an exact finite combinatorial structure:

> **A late +2 obstruction stage can be represented as a prime-cofactor rail, and every earlier prime removes one explicitly determined nonzero cofactor residue.**

The complete-period expectation is exact and multiplicative. The remaining deviation is entirely encoded by finite-window occupancy of those forbidden residue classes.

That is the most useful current formulation for the next formal proof stage.
