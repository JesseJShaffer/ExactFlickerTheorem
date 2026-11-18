# 5UP / MUR / 5iBER — V4 Detection–Owner Bridge Compiled Checkpoint

**Ledger date:** 2026-09-22 (user-local)
**Status:** User-reported successful local build of `V4DetectionOwnerBridge.lean`; source and build observations recorded, not independently recompiled here.
**Project:** 5UP-MUR-Space / 5UP-Mod-Space
**Related idea:** `5UP_V4_DetectionOwnerBridge_Compiled_Idea_2026-09-22.json`
**Branch:** Prime-free Unit / Inverse / Square procession construction, alongside factorial V4 first ownership.

## 1. Evidence and provenance

The user supplied this command and terminal result from `~/FiberSpace`:

```text
lake build V4DetectionOwnerBridge.lean
...
Build completed successfully (8954 jobs).
```

The provided console excerpt displays compilation progress and the successful conclusion, without a full per-declaration transcript. This is **reported local compilation evidence** for the bridge build, not a claim that the assistant ran Lean locally, proved downstream theorems, or built every project target. Prior user report: corrected `V4ZeroSupport.lean` and `V4FirstOwnerBridge.lean` compiled after removing diagnostic `#eval`, introducing the classical scope/noncomputable owner filter, and fixing conjunction/membership proofs.

**Exact source snapshot used to draft bridge:** `V4DetectionOwnerBridge.lean` from `V4DetectionOwnerBridge_Draft_2026-09-22.zip`. Local build might have used a corrected copy; no revised bridge source or commit hash was supplied with the successful terminal transcript. Archive/file checksums and pinned Mathlib revision are not present in the supplied build excerpt. Preserve this distinction for reproducibility.

## 2. Current typed construction

For `N : ℕ`, the common prime-free detection domain and zero-residual set are

\[
D_N=\{d:2\le d\le\lfloor\sqrt N\rfloor\},\qquad
Z_N=\{d\in D_N:N\bmod d=0\}.
\]

`unitYV4 N` chooses `min' Z_N` when nonempty, with fallback `N`; `squareYV4 N` chooses `max' Z_N` when nonempty, with fallback `1`. The Unit, Inverse, and Square `XYZ` meanings remain unchanged. `firstOwnerAt N d` requires `2 ≤ d`, `d ∣ N`, and no earlier integer in `[2,d)` divides `N`. `firstOwnerLayer B d` is defined on the full potential stage range and is not restricted to the square-root execution prefix. No prime list or `Nat.Prime` is used in these constructors.

## 3. Bridge declarations present in the drafted source

- `mem_detectionZeros_iff_dvd`: a detection zero iff the stage is an integer `2 ≤ d ≤ Nat.sqrt N` and divides `N`.
- `firstOwnerAt_iff_le_detectionZeros`: under `d ≤ Nat.sqrt N`, first ownership iff membership in the zero set and leastness there.
- `firstOwnerAt_mem_detectionZeros` and `first_detection_zero_is_owner`: owner-to-zero and minimum-zero-to-owner directions.
- `unitYV4_eq_of_firstOwner` and `unitYV4_firstOwner_of_nonempty`: identify the constructed Unit `Y` with the first detection owner when support is nonempty.
- `no_detection_owner_of_empty`: empty support excludes any owner inside the square-root prefix.
- `firstOwnerAt_iff_unitYV4`: for `d ≤ Nat.sqrt N`,

\[
\operatorname{firstOwnerAt}(N,d)\iff
\bigl(Z_N\ne\varnothing\ \land\ \operatorname{unitYV4}(N)=d\bigr).
\]

The earlier `V4FirstOwnerBridge.lean` contains unique-owner and owner-layer disjointness results. The prime terminal owner lies outside the square-root detection prefix; the Unit fallback is deliberately handled separately.

## 4. Scope and open proof gates

This build provides the local arithmetic bridge; **it is not yet** the central compatibility theorem `unitYV4 N = Nat.minFac N` for `2 ≤ N`. It also does not prove prime-stage characterization, square-root coverage, high survivors, factorial-to-primorial reconstruction, equivalence with every preexisting FiberSpace definition, MUR overlap reduction, or a Goldbach/Anti-Shield capacity bound.

**Next Lean unit:** `V4UnitMinFacCompatibility.lean` (working name). Prove that empty detection support yields the prime-case fallback for `N ≥ 2`; nonempty detection minimum is the least prime factor; conclude `unitYV4 N = Nat.minFac N`; then establish Unit Z / Inverse coordinate equivalence. Follow with `V4SquareProcessionCompatibility.lean` for the largest divisor `≤ Nat.sqrt N` and the square test. Preserve the existing kernel and add adapter theorems until these compile. Once source and environment are frozen, collect command, pinned Lean/Mathlib revision, `#print axioms` on key theorems, and SHA-256 of compiled source files.

## 5. Third Round coordination boundary

This checkpoint records the V4 prime-free Unit branch specifically. Third Round `FiberSpace`/GateG checkpoint review is a *separate requested follow-up* and must not be represented here as having already changed the mathematical status of this branch. Do not conflate this bridge's successful build with unrelated `GateG` or `V8.x` compilation and proof claims; track each source, target, date, and environment independently.

## Source trail

- User's `lake build V4DetectionOwnerBridge.lean` terminal excerpt, 2026-09-22 local; final line `Build completed successfully (8954 jobs).`
- `V4ZeroSupport(1).lean` and `V4FirstOwnerBridge(1).lean` uploaded in this conversation as the prior locally corrected dependency sources.
- `V4DetectionOwnerBridge.lean` previously delivered in `V4DetectionOwnerBridge_Draft_2026-09-22.zip`.
- `5UP_Factorial_FirstOwner_Step1_V4_2026-09-22.md` and `.json`.
- `5UP_V4_Unit_Procession_PrimeFree_Construction_Proposal_2026-09-22.md` and associated idea JSON, preserved in `LedgerLog/2026-09-22/`.
