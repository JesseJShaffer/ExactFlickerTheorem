# Anti-Shield independent-bound Lean handoff — v1, 2026-09-23

**Status: proof scripts authored and source-reviewed; NOT compiled here.**
This workspace has no Lean or Lake executable. No claim of a new checked
theorem, current-source green build, or unconditional Goldbach proof is made.
The included launcher compiles against your pinned checkout and returns all
success/failure logs in one gzip archive. Do not merge on source review alone.

## 1. Run this first

Extract the package anywhere. From the extracted package directory:

```bash
sha256sum -c SHA256SUMS.txt
bash run_build.sh '/full/path/to/FiberSpace-Sept23_V3'
```

Supply the path of your existing Lean checkout, not the research-output folder.
The launcher requires the existing `leanprover/lean4:v4.35.0-rc2` environment.
It runs `lake build` for the imported project dependencies; it does not run
`lake update`, change the manifest, install a compiler, or overwrite project
sources. New modules are compiled into an isolated import overlay. Existing
Lake build caches may be updated normally. Every attempt produces a return
`.tar.gz`, even on failure. **Upload that archive.** No numerical sweep is run.

## 2. Modules and exact scope

| Order | File | Implemented statement / limitation |
|---|---|---|
| 1 | `AntiShieldRawBaseEnvelope.lean` | Defines H, D, U from merged raw and strict sets; proves H ⊆ C ⊆ U and H disjoint D. |
| 2 | `AntiShieldTailRawFirstMoment.lean` | Defines B1 independently; proves tail losses ≤ B1, the lower bound G ≥ |H|−B1, and B1 < |H| implies an actual pair. |
| 3 | `AntiShieldCRTResidueCapacity.lean` | Derived-stage coprimality, exact base-wheel and W*p residue floor counts, first-moment arithmetic equality, and a single-cell CRT counting theorem. |
| 4 | `AntiShieldBonferroniTail3.lean` | Third-order upper bound via existing intersection sums; min(first moment, third order) bounds distinct losses. |
| 5 | `AntiShieldPhaseNonSaturation.lean` | Free window placement and local first-moment survival gate; explicit uniform research predicates and conditional large/finite synthesis. **Uniform non-saturation is not proved.** |

The first two files retain the V3 source and append helpers. The three later
files are new. The combined package is uncompiled until the returned build
establishes otherwise.
There are no `sorry`, `admit`, new axiom declarations, `decide`, or `native_decide`
in these source files. This textual inspection is not a kernel audit.

Module 3 uses a finite set of canonical residues modulo W*p. It is an exact
arithmetic reference implementation, not an efficient wheel enumerator for
large W. Equal signed residues are counted once automatically. It includes
the CRT cell primitive for a future sparse enumerator. It does not yet prove
the optimized Cartesian-product reindexing of good W-residues and distinct
tail residues. Module 4 uses exact project intersection-cardinality sums;
the optimized sparse CRT floor evaluator for every double/triple intersection
is likewise a later implementation refinement. These limitations do not
change the stated upper-bound theorem, but they matter for computation.

## 3. Mathematical corrections and invariants

1. The strict physical predicate and raw divisibility remain separate.
   D uses the existing `modularEndpointCorrectionOdd`; prime endpoints and
   the diagonal are not removed merely because their residual is zero.
2. Bonferroni arithmetic is in integers. `S1 - S2 + S3` in natural numbers
   would truncate too early; the nonnegative integer result is converted
   to a natural only after the upper bound is established.
3. A length-L local window is `[a,a+L)` intersected with the existing
   physical domain. The empty window is empty; parity and boundary clipping
   are retained. The strict test compares cardinalities, not raw length L.
4. The all-midpoints theorem in module 5 still takes an explicit uniform
   non-saturation hypothesis and a finite-base hypothesis. It covers M ≥ 3;
   target E=4 remains the separate elementary diagonal case.
5. K_min(E), the minimum witness radius, is distinct from L(p), the
   guaranteed consecutive-target coverage span. The latter is the quantity
   to compare with the next-anchor gap. Local window length does not silently
   replace it. No new fixed numerical horizon or fitted gap law is asserted.

The quoted E=60 example remains a mathematical source example, not a new
kernel-checked example in this package. Avoid claiming a compiled certificate
for it until it is independently formalized or evaluated with a trusted proof.

## 4. Next handoff after compilation

First resolve any compiler diagnostics in this package while keeping the
merged definitions fixed. Review `axioms.log`, theorem types, and source
hashes together; a successful `#print axioms` does not discharge hypotheses.

Then choose an independently specified cutoff/placement rule and prove its
strict budget. The candidate statement is already explicit:

`tailRawArithmeticCapacity M c < rawSafeBaseArithmeticCount M c`

or the corresponding windowed or Bonferroni inequality. The research task
is proving that condition uniformly, not replacing it by a final-survivor
count, an identity, a fitted success rate, or a new assumption hidden in an
apparently unconditional theorem. The first moment may be too coarse at some
cutoffs; the minimum with the third-order bound is provided for that reason.

## 5. Provenance and review limits

- [Independent Anti-Shield derivation, September 23](https://drive.google.com/file/d/1CjL0jAOI1r0MLRinF-PzFvAkZvgz0d4N/view).
- [Merged source snapshot](https://drive.google.com/drive/folders/1sLWONsGnSr3aWjACod_w_3JKtbyYcvQq).
- [Post-merge review and theorem roadmap](https://drive.google.com/file/d/1Kyf6WOsubVCNnaHS0R4IkK8xCqEy_nDC/view).

The derivation and relevant merged source files were read directly. Available
context from “Goldbach Countercase Analysis” and “Strengthen Unit Procession”
was retrieved, and the September 23 Shield and arithmetic-matching
checkpoints were read directly; conversation retrieval
was a summary, not the complete live transcript. The baseline hash manifest
records the actual dependency files read. The launcher records any differences
in your checkout and builds the current files without reverting them.

This handoff continues the current Gate G branch. It preserves the Unit
Procession and existing first-owner constructor; it does not begin a replacement
prime-sieve branch. Prior ledger archival work has a separate checkpoint.

## 6. Alignment with Strengthen Unit Procession

V3 already contains `AntiShieldRawBaseEnvelope` and
`AntiShieldTailRawFirstMoment`. This package preserves every original
declaration and appends helper lemmas; it does not substitute another sieve.
The first-moment namespace fix (`open UnitProgression`) is retained.

The arithmetic joint-owner branch is a separate compatible route. Preserve
the first-owner cofactor condition `z = 1 ∨ p ≤ z`, the four joint cofactor
regimes, and the two-composite exclusion `p² + q² ≤ 2M`. The reviewed
`UnitModularJointOwnerCofactorGap.lean` states these constraints; the new
Anti-Shield modules do not weaken or replace them. No unrestricted equality
between prime-source OMC counts and all physical candidate counts is used.

A Shield at q dividing E excludes q as complement owner for a different
prime source p. It does not exclude all other owners. Factorial placement
and phase transport remain inputs to the uniform strict-budget research,
not assumptions smuggled into the finite counting results.

Reviewed checkpoints:
- [Shield / Anti-Shield](https://drive.google.com/file/d/1bHEQxBtmiTCUlYw44giPbnpqQWnkbdp_/view)
- [Arithmetic matching and joint owners](https://drive.google.com/file/d/1yDHtTdrcq4NbyFZywgNiVbMgLFVxlmgP/view)
