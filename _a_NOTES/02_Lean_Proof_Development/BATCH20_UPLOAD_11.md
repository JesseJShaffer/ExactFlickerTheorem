# T5 direct Lean-kernel validation

`FiberSpace-Oct6_Combined` already contains the cofactor and mask infrastructure
needed by T5.

Relevant existing kernel modules include:

- `TrackC_CofactorResidueBridge.lean`
- `TrackC_OrderedPrimeCofactorOwner.lean`
- `TrackC_PrimeCofactorCoset.lean`
- `TrackC_SourceSievedCofactorCapacity.lean`
- `MURHPCPairedPrefixCount.lean`
- `MURHPCPairedPrefixMask.lean`
- `MURHPCPeriodicMask.lean`
- `MURHPCPrefixMaskIndex.lean`
- `MURHPCExecutionLaws.lean`

The current installed Python API is narrower than the full source kernel. It
exposes Lean-backed Bézout, affine bounds, paired-family enumeration, and
parameter/index queries. `t5_lean_api_crosscheck.py` therefore uses the current
API to cross-check the modular-inverse portion of the T5 forbidden-residue law.

`TwinFlickerT5KernelAudit.lean` directly imports the deeper kernel modules,
checks their theorem signatures, and proves the exact T5 local/cumulative
discrepancy identities.

## 1. Direct Lean compilation

Copy `TwinFlickerT5KernelAudit.lean` into the project root or a source directory
visible to Lake, then run:

```bash
cd /path/to/FiberSpace-Oct6_Combined
lake env lean TwinFlickerT5KernelAudit.lean
```

For an axiom report:

```bash
lake env lean TwinFlickerT5KernelAudit.lean > TwinFlickerT5KernelAudit.log 2>&1
grep -n "depends on axioms" TwinFlickerT5KernelAudit.log
```

## 2. Existing Python API cross-check

From an environment where `murhpc_api` is installed:

```bash
python3 t5_lean_api_crosscheck.py \
  --project /path/to/FiberSpace-Oct6_Combined \
  --mask-stages /path/to/TwinFlicker_T5_Cofactor/cofactor_mask_stages.csv \
  --samples 512 \
  --seed 8308598048494833638 \
  --backend interpreter \
  --output TwinFlicker_T5_LeanAPI_Audit.json
```

If the optional accepted native API executable is present, repeat with:

```bash
--backend native
```

The API client verifies the organized project receipt, source hashes, pinned
toolchain, and dependency revisions before starting Lean.

## Recommended next API extension

Add read-only operations for:

- `cofactor_forbidden_residue(q, ell, orientation)`
- `cofactor_local_J(ell, C_before, M)`
- `cofactor_E_step(ell, A, B, C0, C_before, C_after)`
- PrefixMask/rank interval queries already represented in the kernel.

That would let the Python T5 harness obtain the complete exact cofactor-mask
calculation from Lean, rather than only cross-checking the inverse phase.
