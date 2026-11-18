# 5UP-MUR-Space — Affirmative Mathematical Research Documentation Standard

**Effective for:** ProjectReview sequential mathematical batches, including the Batch 036 continuation and Batches 101–103 onward.  
**Archive policy:** Preserve historical source files; release revisions as new versioned artifacts.  
**Purpose:** Record every established theorem, proof, identity, method, and bounded arithmetic result as an auditable, affirmative statement.

## Required format for each mathematical record

**Finding ID · evidence class · title**

**Statement.** A complete affirmative formula or theorem with explicit quantifiers.  
**Hypotheses/domain.** Integers, primes, modulus, cutoffs, endpoints, and physical-window restrictions.  
**Derivation/proof.** The arithmetic argument, equivalence, counting identity, or independently checked computation.  
**Certainty/horizon.** `UNIVERSAL—TO INFINITY`; `UNIVERSAL CONDITIONAL—TO INFINITY`; `FINITE CERTIFICATE`; `LEAN-CHECKED` (module/build/axioms recorded); or `DEFINED METHOD` (for formalization plans).  
**Method.** E.g. 5UP LPF/GPF coordinate ownership, union-set alignment, MUR mass summing, mirrored windows, primorial/factorial transfer, CRT physical-prefix counting, compensated inclusion–exclusion.  
**Project relation.** Track A/B/C/BC/F/V69, Goldbach surplus, composite anti-shield, OMC, or constructive cutoff selection.  
**Source.** Document/lemma/module name, source-file digest where available, audit row or bounded input when finite.

## Arithmetic evidence taxonomy

| Class | Reporting standard |
|---|---|
| UNIVERSAL—TO INFINITY | The claim is proved for every member of its stated infinite domain. |
| UNIVERSAL CONDITIONAL—TO INFINITY | The implication is proved for every member satisfying all its stated hypotheses. |
| FINITE CERTIFICATE | The calculation is established for the stated finite inputs, ranges, cutoffs, and samples. |
| LEAN-CHECKED | The named theorem's build result, kernel version, and axiom audit are recorded from evidence. |
| DEFINED METHOD / HANDOFF | A precise theorem specification and proof dependency path support future formalization. |
| SOURCE CUSTODY | Original evidence, source lineage, and versioned output are traceable. |

## Separate presentation layers

1. Universal statements and complete arithmetic derivations.
2. Bounded calculations with exact endpoints and independent corroboration.
3. Lean kernel facts with referenced build logs and exact theorem names.
4. Theorem specifications for the next mathematical stage.
5. Batch continuity and project-wide relationships.

## Mathematical certainty by quantification

A universal factorization fact may apply to all integers even when a final conjecture is still the project's research objective. A conditional Goldbach capacity theorem is stated as the full proven implication. A finite positive-margin result is stated with its exact target and cutoff. A proposed adaptive cutoff is recorded as a definite function together with the finite sample on which it was tested. The next theorem target is stated constructively as the inequality to derive.

**Examples of affirmative presentation**

- `For every even E≥6 and 0≤c≤z(E): G(E)=L₂(E)−C_z(E) and G(E)≥L₂(E)−C_c(E).`
- `For every E and c satisfying L₂(E)>U₃(E,c), the Goldbach half-carrier contains a prime pair.`
- `Among the 30 specified Batch 103 targets, the tested logarithmic cutoff satisfies L₂>C_c for all 30.`
- `The next research target is a universal construction of c(E) with L₂(E)>U(E,c(E)) above an explicit threshold.`

## Versioning and integrity

A revision receives a new versioned name and a link to its predecessor. The 50-finding sequence, original identifiers, source checksums, independent audit records, and archival folder remain linked. Source files retain read-only custody. Newly derived files are uploaded as new items to the existing `ProjectReview/InitialTesting_UnorganizedDownloads_Review` batch archive.
