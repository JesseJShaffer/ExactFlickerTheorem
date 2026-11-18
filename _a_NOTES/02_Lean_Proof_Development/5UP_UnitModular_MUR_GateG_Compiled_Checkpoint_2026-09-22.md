# 5UP / MUR / UnitModular — Gate G compiled compatibility checkpoint

**Date:** 2026-09-22 (America/Phoenix)  
**Project:** 5UP-MUR-Space; V4 all-integer first-owner backend; FiberSpace physical MUR  
**Status:** `FORMALIZED_COMPILED` for Gate G, **as reported by the Director's local pinned Lean build**. This document does not represent an independent build by the author.  
**Main source:** returned `UnitModularMURAdapter(1).lean` (library suffix is not part of the Lean module name).  
**Destination:** `Working/5UP-Project-Coordination-Folders/LedgerLog/2026-09-22/`.  
**Preservation:** New checkpoint only; do not replace earlier ledger entries or alter already compiled source files.

## 1. Purpose and origin

The development began with a prime-free **construction** of the existing Unit Procession coordinates from the all-integer modular signature `C(N,d)=(N/d,N%d)`, followed by all-integer first ownership and compatibility with the existing Unit, Inverse and Square Processions. The aim was to avoid assuming a prior prime list **as a constructor input** while preserving the geometric meanings and the existing MUR/Lean proof spine.

Gates A–F established compatible modular selectors, owner stages/layers, finite products, exponent fibers and CRT preflight. Gate G connects that construction to **the actual, parity-reduced physical paired-obstruction universe** of FiberSpace. It is not an OMC-only replacement and does not equate the full physical new-hit count with a source-prime-only histogram.

The long-term PIE motivation is to count the physical obstruction union by **disjoint first hits** while retaining the information about repeated raw incidence and endpoint corrections. First ownership eliminates duplicate counting **of the final union**; it does not make modular overlaps cease to exist or prove a non-saturation inequality.

## 2. Reported kernel verification

Director-provided terminal output:

```text
info: UnitModularMURAdapter.lean:393:0: 'FiveUP.UnitModular.modularTotalRaw_eq_union_add_overlap_and_endpoint' depends on axioms: [propext, choice, Quot.sound]
Build completed successfully (9013 jobs).
```

The listed axioms are Lean's ordinary foundations (`propext`, choice and `Quot.sound`); no new mathematical postulate is disclosed in this final theorem's reported axiom printout. The returned Gate G source contains no `sorry`, `admit`, `native_decide`, or custom `axiom` declaration. The transcript excerpt certifies the named terminal theorem's dependencies, not an individual `#print axioms` result for every other imported theorem. Preserve the complete local build log and toolchain/Mathlib revisions for full reproducibility.

## 3. Existing mathematical objects left unchanged

For even target `E=2M`, offsets `R` belong to the existing `midpointParitySpace M`; paired endpoints are `GoldbachL M R = M-R`, `GoldbachU M R = M+R`. A *proper* stage obstruction tests divisibility and excludes an endpoint equal to the stage prime. The stage-2 parity reduction and the diagonal remain governed by the existing FiberSpace conventions.

The adapter's `modularOddStages M` is defined through `FactorialFirstOwner.derivedOddPrimeGenerators M`, then proved equal to the existing `oddPrimeGenerators M`. The raw zero-residue relation is a different object from `modularProperPaired`; the latter requires `p < endpoint` on an obstructed side. `Nat.Prime` appears in the compatibility proof, not in the new modular obstruction predicate.

This gate preserves the full physical candidate population, including rows with a composite left endpoint; the strict OMC source-prime subset is a separately typed specialization for later work.

## 4. Source-level theorem map (all in `FiveUP.UnitModular`)

| Theorem | Exact role |
|---|---|
| `modularOddStages_eq_existing` | V4-derived odd stages = existing physical odd-stage generators. |
| `modularProperPaired_iff_existing` | At an active stage, modular zero residues + strict endpoint test iff `PairedObstructs`. |
| `modularBeforeOdd_eq_survivorsBeforeOdd` | Earlier-stage avoidance equals the existing before-stage survivor set. |
| `modularStrictHitsOdd_eq_stageStrictHitsOdd` | Proper stage hit sets agree. |
| `modularRawHitsOdd_eq_stageRawHitsOdd` | Raw modular residue-zero hit sets agree for any stage parameter. |
| `modularNewHitsOdd_eq_stageNewHitsOdd` | New hits agree at active stages. |
| `modularPriorHitsOdd_eq_stagePriorHitsOdd` | Previously obstructed stage hits remain explicit and agree. |
| `modularEndpointCorrectionOdd_eq_existing` | Raw-but-not-proper endpoint correction sets agree. |
| `modularRaw_eq_new_add_prior_add_endpoint` | Exact stage-level raw-incidence ledger. |
| `modularNew_card_eq_physicalNewHitsOdd` | New-hit cardinality equals the existing physical count. |
| `modularStageDiscrepancy_eq_existing` | Local signed discrepancy uses the same pre-stage survivors and new-hit counts. |
| `modularPhysicalSignedDiscrepancy_eq_existing` | Full modular physical signed discrepancy equals `physicalSignedDiscrepancy`. |
| `modularPhysical_goldbach_card_eq_ideal_sub_discrepancy` | Existing exact Goldbach-cardinality telescope transported under `3 ≤ M`. |
| `modularPhysical_goldbach_pos_iff` | Existing positivity criterion transported under `3 ≤ M`. |
| `modularNewHitsOdd_pairwiseDisjoint` | No two active stages first-own the same physical offset. |
| `modularOwnedUnionOdd_eq_blocked` | Disjoint first-owner union equals the full proper physical blocked set. |
| `modularBlockedOdd_card_eq_sum_first_hits` | Physical blocked union cardinality is the sum of first-hit cardinalities. |
| `modularBlockedOdd_card_eq_physical_new_hits` | Same union count in pinned physical `physicalNewHitsOdd` terms. |
| `modularTotalRaw_eq_union_add_overlap_and_endpoint` | **Terminal PIE-sensitive MUR ledger**: total raw incidences = blocked union + prior incidences + endpoint corrections. |

## 5. Exact counting and signed-identity results

Write, for active stage `p` and fixed physical midpoint `M`, `Raw_p`, `New_p`, `Prior_p`, and `End_p` for the adapter's finite sets. At the stage level:

\[
|\mathrm{Raw}_p|=|\mathrm{New}_p|+|\mathrm{Prior}_p|+|\mathrm{End}_p|.
\]

With `Blocked` the physical union of proper hits:

\[
\mathrm{Blocked}=\bigsqcup_{p\in\mathrm{Stages}}\mathrm{New}_p,
\qquad |\mathrm{Blocked}|=\sum_p|\mathrm{New}_p|=\sum_p N_p^{\mathrm{phys}}.
\]

Summing raw incidences over the *same* parity-valid physical universe gives:

\[
\boxed{\sum_p|\mathrm{Raw}_p|=|\mathrm{Blocked}|+\sum_p|\mathrm{Prior}_p|+\sum_p|\mathrm{End}_p|.}
\]

This is an exact replacement for a powerset PIE expansion **when the question is cardinality of this union**. It does **not** assert that `Raw_p` are disjoint, nor that the prior-overlap term vanishes, nor that the first-owner count has already been bounded independently of final survivors.

The original signed physical telescope is preserved *without taking absolute values*:

\[
D_{\mathrm{modular}}(M)=D_{\mathrm{physical}}(M),
\qquad |\mathrm{goldbachSet}(M)|=A_{\mathrm{physical}}(M)-D_{\mathrm{modular}}(M)
\quad (M\ge3).
\]

Its criterion `0 < |goldbachSet M| ↔ D_modular(M) < A_physical(M)` is an exact equivalence, **not** a new proof of the strict inequality.

## 6. What remains open, without conflating accounting and an inequality

The mathematical next step is an *independent* usable bound for the genuinely new paired obstruction mass or signed discrepancy that improves on the broad raw-ray ceiling. A candidate route is to use horizontal first ownership together with retained modular phases, vertical exponent fibers, factorial/primorial cells, and the proposed fractal/multiscale descriptions to characterize the prior-overlap contribution. All proposed inequalities must be formulated on one specified legal physical window/cutoff, preserve endpoint corrections and signed cancellation, and avoid feeding in the exact final prime-pair count as a purported independent bound.

An OMC restriction theorem may later specialize this exact physical first-owner object to strict prime-left rows. That restriction is **not the definition of Gate G** and is not implied by simply identifying unrestricted `N_p^phys` with `H_p(E)`.

## 7. Research provenance

- User-provided successful Gate G transcript, September 22, 2026: 9,013-job build and axiom line quoted above.
- User-returned `UnitModularMURAdapter(1).lean`, 393 lines, module `UnitModularMURAdapter` (ignore attachment-index suffix).
- Compiled source prerequisites: prior `FactorialFirstOwner*`, V2 compatibility modules, Gates A–F and G0 CRT preflight, as reported in this conversation.
- Ledger context: `5UP_Research_Checkpoint_2026-09-22_Night_Session.md`; `5UP_5iBER_OMC_Integrated_Next_Research_Plan_2026-09-22.md`; and `5UP_MUR_FiberSpace_19UP_Dependency_and_Research_Map_2026-09-21.md`.
- Recommended durable evidence: full `gateG-build.log`, `lean-toolchain`, `lake-manifest.json`, source hashes, and separate `#print axioms` output for any later promoted theorem.

**Checkpoint decision:** Freeze Gate G as the compiled compatibility layer. Continue studying applications of prime-free first ownership and exact overlap accounting without altering the established physical MUR universe or treating disjoint ownership as a stand-alone Goldbach bound.
