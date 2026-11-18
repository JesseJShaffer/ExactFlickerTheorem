# UnitModular Gate G — Physical MUR obstruction adapter

**Authored:** 2026-09-22. **Build status:** source prepared, **NOT COMPILED IN THIS ENVIRONMENT**. Run it in the pinned user's Lean 4.35.0-rc2 / FiberSpace Mathlib project. Do not mark it kernel-certified on the basis of this note. Its predecessor gates A–F/G0 are reported by the user as built.

## Design scope

The adapter is against the actual **physical parity-reduced midpoint universe** (`midpointParitySpace M`) and the actual `PairedObstructs` from the pinned project. It does not replace the physical universe with OMC prime-source rows. For the even target `E=2*M`, rows are `R` with endpoints `M-R`, `M+R` as in the existing MUR sieve. The definition `modularProperPaired` is prime-free and uses exactly the modular quotient/remainder coordinate's zero remainder, plus the strict `p < endpoint` requirement. The stage inventory `modularOddStages M` is derived from V4 integer-first-owner layers/survivors at cutoff `sqrt (2*M)`, with the parity stage 2 removed.

This module establishes, *once compiled*, the following exact compatibility statements:

1. Derived modular stages = existing odd prime stages (same cutoff).
2. At active stages, modular strict paired obstruction = existing `PairedObstructs` (including endpoint-equals-stage exemption).
3. Before-stage survivors, strict hits, new hits, prior hits, raw zero-remainder hits, and endpoint corrections match the existing physical sets.
4. `raw = new + prior + endpoint` stage-by-stage, all in the same physical universe.
5. New-hit cardinality = `physicalNewHitsOdd`, and signed per-stage discrepancy agrees with the physical ledger.
6. `modularPhysicalSignedDiscrepancy = physicalSignedDiscrepancy`; the exact Goldbach-cardinality/telescope equation transports unchanged.
7. First-hit sets are disjoint, their union is the full parity-valid physical obstruction union, and cardinality is the sum of first hits.
8. Globally, `total raw incidence = blocked union cardinality + total prior-hit overlap + total endpoint corrections`. This is the specific PIE-sensitive accounting identity; it does **not** prove that raw overlaps vanish or that a universal strict Goldbach inequality holds.

## Actual pinned source inspected

Google Drive `Third Round/FiberSpace-Sept21_v5/`:

- `PairedObstruction.lean` — `EndpointObstructs p x := Nat.Prime p ∧ p ∣ x ∧ p < x` and `PairedObstructs` on the two endpoints.
- `LPFMidpointParitySpace.lean` — `midpointParitySpace`.
- `LPFOddStageSurvivors.lean` — `stageStrictHitsOdd`, `survivorsBeforeOdd`, `stageNewHitsOdd`, `stagePriorHitsOdd`.
- `LPFOddStageHitIdentity.lean` and `LPFOddStageRawHitLedger.lean` — strict/raw/prior/endpoint accounting and `physicalNewHitsOdd`.
- `LPFPhysicalDiscrepancy.lean` — actual `physicalSignedDiscrepancy`, `physicalIdealMass`, and Goldbach count equation.
- `LPFObstructionMultiplicity.lean` — the pre-existing obstruction-multiplicity lens (not replaced here).

Also imports the user's **built** `UnitModularCRTPreflight.lean`, which imports the factorial first-owner and modular compatibility modules. Existing source files are untouched.

## Install/build locally

Place `UnitModularMURAdapter.lean` beside the previously compiled UnitModular modules in the root of the same pinned FiberSpace Lake project (no `(1)`/`(2)` suffixes). Do **not** copy or overwrite the `.lean.bin` fetch copies; they were read-only source inspection artifacts.

```bash
lake build UnitModularMURAdapter.lean 2>&1 | tee gateG-build.log
```

For a conventional named Lake target, use `lake build UnitModularMURAdapter` if your lakefile registers one. The `.lean`-target command follows your prior successful local builds.

After compilation, collect:

```bash
grep -nE '^[[:space:]]*(sorry|axiom|admit|native_decide)\b' UnitModularMURAdapter.lean || true
lake env lean UnitModularMURAdapter.lean 2>&1 | tee gateG-axioms.log
```

The source ends with four `#print axioms` checks. Capture any warnings/errors, particularly the **first diagnostic**. Source-level inspection cannot replace the user's kernel check.

## Boundary

The new first-owner constructor avoids a prime list in **definitions**. The compatibility proof may use `Nat.Prime` to show equality with the old kernel. Unique first ownership makes the *final union count* disjoint; individual stage raw modular shadows still overlap. Their counts remain in the `prior + endpoint` corrections and in the exact signed discrepancy. Neither the OMC-only spectrum nor a noncircular numerical upper bound is assumed.
