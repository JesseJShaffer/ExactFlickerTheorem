# 5UP / 5iBER / MUR / FiberSpace — Twin Prime Proof Strategy v2
## Path B: Lean 4 Formal Proof Development

**Date:** 2026-10-12  
**Branch:** Twin Prime Proof Strategy v2  
**Document type:** Lean theorem-development roadmap  
**Companion:** `5UP_Twin_Prime_Proof_Strategy_v2_Research_Path_2026-10-12.md`  
**Status:** PLANNED ROADMAP; existing verified foundations are distinguished from OPEN target theorems.

---

## 1. Formal endpoint and proof standard

Target the unconditional statement:

```lean
theorem twin_primes_infinite :
    ∀ H : ℕ, ∃ p : ℕ,
      H < p ∧ Nat.Prime p ∧ Nat.Prime (p + 2)
```

A suitable Mathlib import and namespace may be used; the statement above is a **target signature**, not a declaration already compiled.

Acceptance standard:

- Lean 4 kernel-checks the complete dependency chain.
- No `sorry`, `admit`, proof-closing `decide` or `native_decide`, or newly introduced project axioms.
- Standard Lean/Mathlib logical foundations (for example `propext`, classical choice and quotient soundness when needed) may appear in axiom reports, but must be reported.
- Source hashes, Mathlib/Batteries/toolchain state, module imports, build reports and `#print axioms` results are preserved for the final checkpoint.
- Existence claims must be distinguished from executable decision procedures, finite tables, or bounded brute-force proofs.

This roadmap does **not** claim global closure has already been achieved.

## 2. Current accepted dependency inventory

Available work reported in the October 6/7 checkpoints:

| Layer | Relevant proof capability | Ledger status |
|---|---|---|
| C1/C2a/C2b | Paired physical coordinates; signed affine owner intersection; elementary prime-owner arithmetic | Accepted checkpoints |
| C3a/C3b Fix3 | Periodic masks, PrefixMask indexes, exact finite clipped rank/count queries and owner/query correspondence | Accepted checkpoints |
| C4 Fix2 | Canonical signed quotient/remainder, inverse modular phase, zero fibers, Shear/ray transport and natural-signature bridge | Accepted checkpoint |
| Track C cofactor modules | Inverse phase, ordered prime cofactor and first-owner fiber lemmas | Present in reviewed kernel reports |
| `TwinFlickerT5KernelAudit.lean` | Local `J_ℓ` integer identity, cumulative `E` recurrence, algebraic Flicker decomposition | Standalone Lean audit COMPILED |
| `TwinFlickerCofactorMask.lean` | Intended reusable T5 package and set-level rail bijection | Proposed / OPEN in reviewed evidence |
| Universal finite-window bound | Bounds on cofactor occupancy and residual owner loss | OPEN |
| Global twin infinitude bridge | Positive realized (+2) survivor for arbitrarily large lower endpoints | OPEN |

The established T5 inverse-phase Python↔Lean cross-check was 5,528/5,528 rows; it validates that finite ledger's inverse computations but does not establish the universal theorem.

The accepted C4 checkpoint includes standard dependencies only as reported; any newly created modules must be audited independently.

## 3. Formal mathematical interface to preserve

Fix `P ≥ 3` with prime support `W = P#` and an anchor `B = Γ·W` where `Γ` has no prime factor above `P`. For `q > P` prime, `q ∤ B`.

Define joint endpoints:

\[
L(j,r)=jB+r,\quad U(j,r)=jB+r+2.
\]

Structural channel:

\[
\mathrm{TwinAdmissible}(W,r)
\iff \gcd(r(r+2),W)=1.
\]

Prime realization:

\[
\mathrm{TwinRealized}(j,r)
\iff \operatorname{Prime}(L(j,r))
\land \operatorname{Prime}(U(j,r)).
\]

Potential Lean construction strategies include `Finset.Icc` physical windows, `Finset.filter` for eligible channels and exact `ZMod q` congruence predicates. Preserve distinction between:

1. raw divisibility strikes;
2. proper-composite obstructions (including prime-self-divisibility rescue);
3. unique least-prime / first-owner partitions;
4. actual joint survivors.

Never replace a set identity by an unproved cardinality approximation.

## 4. Ordered Lean roadmap

### L0 — Frozen dependency and theorem-name audit

**Objective:** Audit actual compiled declarations and their signatures in the selected accepted combined kernel.

**Actions planned:** confirm toolchain and source inventory; open C3b/C4 and Track C cofactor imports; verify theorem names used in T5 audit; run build and axiom reports against a clean baseline. Treat any reported local Mathlib/Batteries modifications as reproducibility inputs.

**Acceptance:** an exact import/theorem inventory and a buildable baseline, without rewriting older modules merely to suit this branch.

### L1 — Core twin-channel representation

**Theorem targets:**
- `upper_eq_lower_add_two`;
- structural Prefix-admissibility and periodic translation;
- exact characterization of first/last physical endpoints;
- correspondence between `TwinRealized` and simultaneous primality in the requested interval.

**Acceptance:** definitions are transparent over Nat/Int as appropriate, with explicitly proved conversions; small-index examples are not used in place of general statements.

### L2 — External-prime two-phase congruences

For odd external prime `q`, with `q ∤ B`, prove:

\[
q\mid(jB+r)\iff
j\equiv-rB^{-1}\pmod q,
\]
\[
q\mid(jB+r+2)\iff
j\equiv-(r+2)B^{-1}\pmod q.
\]

Prove forbidden phases distinct and local admitted residues have cardinality `q-2`.

**Acceptance:** no implicit invertibility, primality or `q>2` assumptions; zero-residual equivalences commute with the C4 signed QR interface.

### L3 — Exact finite CRT cardinalities and physical prefix bridge

**Theorem targets:**
- structural twin channel count over `W`:
  \[
  |A_W^{(2)}|=\prod_{3\le p\le P}(p-2);
  \]
- external combined mask over `L_Q=∏q`:
  \[
  |\mathcal C_Q(r)|=\prod_{q\in Q}(q-2);
  \]
- exact shifted-window decomposition into complete periods and C3b prefix remainder/rank counts.

**Acceptance:** exact equality for arbitrary defined physical window origins; proofs do not infer a finite-window positive result from complete-period positivity alone.

### L4 — Proper obstruction and canonical first-owner partition

**Theorem targets:**
- a candidate endpoint is composite iff it admits an appropriate proper prime divisor at or below its square-root frontier;
- correct boundary `n=q` (a prime dividing itself is not a composite obstruction);
- every excluded candidate has a canonical first-owner and side/witness classification;
- disjoint owner-fiber sets partition the finite failure set, including both-side ownership where appropriate.

**Acceptance:** exact set equality and finite cardinality decomposition without overcounting raw incidences. Distinguish composite endpoints from joint `PP/PC/CP/CC` realizations.

### L5 — Cubic cutoff and prime-cofactor rail theorem

Under explicit `q³ > X` and the proper first-owner hypotheses, prove that a struck composite endpoint has **exact** form

\[
y=q\,p,\qquad \operatorname{Prime}(p),\qquad q\le p.
\]

Prove the unique mod-3 admissible orientation of `qp-2` and `qp+2` and a bijection between owner events and the correctly clipped prime-cofactor rail set.

**Acceptance:** a proof of the bijection/inverse maps, not merely matching finite cardinalities; ensure bounds on both `y` and its paired endpoint.

### L6 — T5 one-residue cofactor mask, local J and cumulative E

For each earlier prime `5≤ℓ<q`, prove the orientation-dependent forbidden class:

\[
p\equiv +2q^{-1}\pmod\ell
\quad\text{or}\quad
p\equiv -2q^{-1}\pmod\ell,
\]

with `p ≠ 0 (mod ℓ)` for prime cofactor `p≥q`. Then prove:

\[
C_+=C_--M_\ell,\quad
J_\ell=C_--(\ell-1)M_\ell
=(\ell-1)C_+-(\ell-2)C_-.
\]

Prove the telescoping/cumulative identity:

\[
\mathcal E_k=B_k C_k-A_k C_0,
\quad
\mathcal E_{\rm new}
=(\ell-2)\mathcal E_{\rm old}+B_{\rm old}J_\ell.
\]

**Reuse:** the existing compiled `TwinFlickerT5KernelAudit.lean` identities and accepted Track C cofactor lemmas. `TwinFlickerCofactorMask.lean` is a **proposed** module name until source/compilation is verified.

**Acceptance:** exact Nat/Int set-to-arithmetic transfer and repeatable Lean compilation/axiom audit. Import-safe reusable theorems, not merely a standalone numeric audit.

### L7 — Exact next-prime and multi-prime Shear-return bridge

For `A_N=N!`, `p=P_next(N)` prove:

\[
p\mid(XA_N+u)
\iff X\equiv-uA_N^{-1}\pmod p;
\]
\[
p\mid(XA_N+u)
\iff p\mid((X+p)A_N+u).
\]

Prove the conditions under which a proper `p`-strike is the first-owner event for a Prefix-safe number; extend to simultaneous finite-prime raw return by CRT.

**Acceptance:** explicit higher-owner and moving-square-frontier correction terms in owner-count transfers. A finite observed contraction percentage is not a Lean premise.

### L8 — Finite-window cofactor occupancy bound [PRIMARY OPEN GATE]

**Required theorem:** a quantitative, deterministic bound on the *actual prime-cofactor population* in each forbidden `ℓ` residue class, under the correct physical bounds, side/owner filters and stage indices.

The bound may be formulated through exact C3b prefix ranks, intersections, CRT, C4 Shear normalization and owner/disjointness lemmas, but its statement must be strong enough when inserted into the full stage recurrence.

**Acceptance:** a universal theorem with all free indices quantified. A complete-period product, prime-residue independence assumption, finite-tested maximum or statistical `O(sqrt n)` observation does not satisfy this gate.

**Handoff dependency:** the strongest valid theorem candidate from Research Path A, stages R3–R7.

### L9 — Global positive physical survivor margin [OPEN]

Construct, for **every** bound `H`, a finite physical interval or a finite set of eligible pairs with lower endpoints greater than `H`. Prove an exact decomposition

\[
\mathrm{TwinCount}(I)
=\mathrm{AdmittedCount}(I)
-\mathrm{UniqueFailedCount}(I),
\]

and a strict inequality

\[
\mathrm{UniqueFailedCount}(I)
<
\mathrm{AdmittedCount}(I)
\]

after all relevant proper prime owners through the physical square-root horizon have been considered.

Alternative algebraic formulations using a proven lower bound on cofactor or joint survivors are acceptable if shown equivalent to actual simultaneous primality.

**Acceptance:** strict positivity with growing location, not merely with growing size of a fixed initial interval. Handle square-frontier births, special small endpoints and cofactor/boundary exceptions.

### L10 — Final Twin Prime theorem and closure audit

**Bridge:** extract an element of the positive finite survivor set for each `H`; derive `H<p`, `Nat.Prime p` and `Nat.Prime (p+2)`.

**Final acceptance suite:**
1. `lake build` cleanly succeeds for the selected pinned kernel and new Twin branch;
2. theorem type is the unconditional all-`H` signature in §1;
3. no `sorry`, `admit`, `native_decide`, proof-closing `decide` or project-added axioms;
4. `#print axioms` and imports audited;
5. no hidden bounded-search/finite-experiment premises;
6. source, dependency and reproducibility manifest written, and exact theorem statement preserved.

**Endpoint:** `twin_primes_infinite` accepted by the Lean kernel with the declared proof standard.

## 5. Dependency graph and critical gate

```text
Accepted C1/C2/C3b/C4 + TrackC cofactor theorems
       |
       +--> L1, L2 --> L3 exact CRT / PrefixMask
       |                         |
       +--> L4 first owners --> L5 semiprime rail bijection
                                 |
                              L6 T5 J/E
                                 |
       L7 next-prime return -----+
                                 |
                       L8 UNIFORM COFACTOR
                          OCCUPANCY BOUND
                                 |
                    L9 POSITIVE SURVIVOR MARGIN
                                 |
                     L10 TWIN PRIME INFINITUDE
```

**The known bottleneck is L8 together with its L9 transfer.** All earlier exact modular identities are necessary infrastructure but do not by themselves yield an infinitude theorem.

## 6. Research-to-Lean handoff format

For every proposed theorem from the companion research path, require:

- stable lemma identifier and mathematical statement;
- domain, finite intervals, lower/upper endpoint conventions;
- exact assumptions (prime support, smoothness, cubic cutoff, stage relations, cofactor primality, first-owner state, and complete square-root horizon);
- precise Finset or set definition;
- dependency import list and expected Nat/Int/ZMod type conversions;
- counterexample scan report, including any known failed stronger versions;
- finite audit receipt for debugging only;
- proposed proof decomposition and axiom report.

No numerical script is called as an axiom or proof-producing oracle.

## 7. Planned module decomposition (names provisional, not preexisting files)

The existing October 5 plan proposed the following useful modular split; retain or reconcile names against L0 inventory before introducing any new source:

- `MURHPCTwinFlicker.lean` — channels, joint realization and periodicity.
- `MURHPCTwinFlickerPhase.lean` / `MURHPCTwinLocalCapacity.lean` — exact two phases and local `q-2`.
- `MURHPCTwinCRTCapacity.lean` / `MURHPCTwinPrefixMask.lean` — exact full-period and clipped prefix counts.
- `MURHPCTwinOwner.lean` — proper and first-owner partitions.
- `TwinFlickerCofactorMask.lean` — cofactor rail and T5 `J/E` structures.
- `MURHPCTwinFlickerBridge.lean` — final deterministic survivor inequality.
- Final theorem file: name to be chosen after the accepted kernel interface has been checked.

These are **possible formal divisions**, not evidence that files have been created or theorems proved. No kernel rewrite is authorized by this document.

## 8. Source checkpoints and limitations

- [Twin +2 research plan, 2026-10-05](https://drive.google.com/file/d/1tY66eFw6d3GBE6mb2-i3-ziTeODknm4A/view)
- [Twin T1–T5 cofactor/Lean checkpoint, 2026-10-06](https://drive.google.com/file/d/1OK-4sdVPOQBfNUA9aTguFOUSc3ZCf1ME/view)
- [Accepted C4 Fix2/HPC capacity checkpoint, 2026-10-06](https://drive.google.com/file/d/1AT-lTJ6qQ5kaPwthlmYL_hGbhaLc3giC/view)
- [C4 API signed quotient/residual and Shear reference](https://drive.google.com/file/d/1K16y_p5SUppQSAgMO1nxqg8OdOFFlcUC/view)
- [Next-prime cycle and return, 2026-10-07](https://drive.google.com/file/d/1JtrdNvlW3-qq96z0au57utJpiQBHzDJp/view)

**Formal finish line:** a compilation- and axiom-audited unconditional Twin Prime theorem. If L8 or L9 cannot be closed, the accepted stopping artifact is an exact, isolated **OPEN** statement with proven dependencies, not a mislabeled proof.
