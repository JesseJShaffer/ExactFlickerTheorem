# Signature bridge proof repair v3 — 2026-09-24

## Reviewed evidence

Input: `repair_20260924T110442Z_x6j70xui.tar.gz`.
SHA256: `efd6255bb7548d3f6385bb6dd41dc144499cba3c2957e24192932d9eb4a5932c`.
The v2 repair installed its header change. The returned log records successful
builds of ModularSignatureKernelOperations and ModularSignatureCrossFieldArithmetic_v2.
The only failed target listed is UnitModularPrimeSourcePhysicalBridge, at its
cardinality and diagonal proofs. The post-build theorem audit did not run.

## Two proof changes

1. `unitPrimeSourceOffsets_card`: make the image-function equality explicit
   with `change M - R = M - S at heq`. Together with the existing domain bounds,
   this gives omega the natural subtraction equality needed for injectivity.
2. `unitPrimeSource_diagonal`: supply `M % 2 < 2`, split the equivalence into
   directions, and carry the primality proposition explicitly. The arithmetic
   subgoals then express only that a nonzero remainder modulo 2 equals 1.

Definitions, theorem statements, candidate geometry, owner rules, and the
other seven Batch2 modules are unchanged. This is a proof repair, not a new
uniform Anti-Shield strictness result.

## Run

From any directory:

```bash
python3 /path/to/Signature-Bridge-Fix-v3-2026-09-24/repair_and_build_v3.py /home/js-one/FiberSpace
```

The script checks the pinned Lean v4.35.0-rc2 toolchain and source hash, backs up
this one source file, applies the repair, runs `lake build`, and then audits
85 theorem declarations and their axiom dependencies. Unknown edits to the
target source cause a diagnostic stop before replacement. Already-corrected
source is accepted. It does not edit lakefile.toml, update dependencies, or
clear caches. A return .tar.gz is printed on success or failure; upload it.

## Validation status

The patch and installer were reviewed; Python syntax and archive checksums
were checked locally. Lean is unavailable in the assistant environment.
Compilation and the theorem audit remain pending your local run.
