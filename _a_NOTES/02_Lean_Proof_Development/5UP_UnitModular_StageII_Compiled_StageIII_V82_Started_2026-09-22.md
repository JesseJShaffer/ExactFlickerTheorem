# 5UP-MUR-Space — Stage II complete; V8.2 owner-overlap integration started

**Local research date:** 2026-09-22 (America/Phoenix). **Status:** Stage II FORMALIZED_COMPILED per Director's local Lean log; Stage III source prepared, not yet Lean-compiled.

## Stage II build evidence

The isolated `~/FiberSpace_GateG` branch built `UnitModularFiberSpaceIntegration.lean` successfully (9,014 jobs). Local terminal reported standard Lean/Mathlib axioms `[propext, choice, Quot.sound]` for each of:

- `FiveUP.UnitModular.integration_stage_contract`
- `FiveUP.UnitModular.integration_physical_contract`
- `FiveUP.UnitModular.integration_pie_contract`
- `FiveUP.UnitModular.integration_goldbach_pos_iff`

This proves interface compatibility; it does **not** prove a new universal Goldbach inequality.

## Primary kernel / branch decision

The Director identifies `FiberSpace-Sept22_V8_2` as the current primary kernel. Do **not** overwrite its source with the older Gate G fork. V8.2 contains an independently returned Gate G source with SHA-256 `26f8a5026b9fab895eefbcc91a84a63b470cd2eceff56ab964b3da5508180392`, matching the Director's locally returned compiled Gate G file. (The initial generated Gate G package differs in file header/tactic details, so it is **not** the canonical post-build source.)

The V8.2 source listing already includes `LPFPriorHitMinFacSplit.lean`, `LPFCrossEndpointOwnerBridge.lean`, `LPFPairedOwnerExponentFiber.lean`, and `LPFCrossEndpointPriorInjection.lean`; these were read and used for the Stage III adapter design.

## Stage III prepared (pending local Lean build)

**New module:** `UnitModularV82OwnerOverlapBridge.lean`.

1. Define modular same- and cross-endpoint filters on Gate G's `modularPriorHitsOdd`.
2. At an active stage, prove their equality to V8.2's physical classes, disjointness, and union into modular prior hits.
3. Transport same-endpoint earlier first-owner + later divisor facts and cross-endpoint two-owner facts.
4. Refine the local and global ledgers to `raw = new + same + cross + endpoint corrections`, retaining the exact blocked union and signs.
5. Transport existing finite owner/exponent-fiber capacity bounds without claiming that they close the Goldbach inequality.

### Test location and procedure

Test in a *copy of V8.2*. Add only the previously compiled Stage II module (if not present) and the Stage III file. Do not overwrite preexisting first-owner, CRT, FiberSpace, MUR, or Gate G files. Do not run `lake update`.

```bash
set -o pipefail
lake build UnitModularV82OwnerOverlapBridge.lean 2>&1 | tee UnitModularV82OwnerOverlapBridge-build.log
```

If this source fails due to an interface/Lean elaboration mismatch, preserve the full error log and repair **only the new Stage III file**, not previously certified modules. The primary V8.2 merge should wait for a successful isolated build plus full-kernel regression.
