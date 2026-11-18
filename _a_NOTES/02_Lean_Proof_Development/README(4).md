# Header review and regression syntax repair — v4, 2026-09-24

## Findings from the supplied return

Reviewed `repair_20260924T112445Z_pkicu5o1.tar.gz`, its status, build log,
all eight returned Lean source headers, and source differences from the prior return.

- `UnitModularPrimeSourcePhysicalBridge` built successfully (7.3 seconds).
  This confirms the v3 cardinality and diagonal proof repairs compiled.
- The build then failed in `LedgerBatch2Regression.lean:28:4` on numeral
  projection syntax: `4.factorial` (the line also contains `5.factorial`).
- All eight returned Batch2 sources use ordinary imports without `module`,
  `public import`, or an exposed public section header.
- Seven files are byte-identical to the previous return; the bridge is the
  delivered v3 proof repair. This bundle alone does not establish any additional
  later edits by Antigravity or a subsequent successful build.
- `completed` is false and no final axioms.log is present. The audit is pending.

## Header convention

For current project-owned additions, use ordinary `import` headers and no
leading `module` or blanket `@[expose] public section`. Match the working
kernel rather than switching isolated files to a different module mode.
Do not remove headers from Mathlib or dependency packages.

Lean's module system is an optional visibility mode, not merely decorative
syntax. A file beginning with `module` can import only files also in that
mode. `public import` re-exports imported public information; `public section`
controls declaration visibility; `@[expose]` controls definition-body exposure.
These mechanisms have different purposes. An ordinary file can consume a
module-mode dependency, so globally uniform headers are not required.

A future migration should proceed from dependencies to their importers in
an isolated checkout, choosing public APIs and exposed definitions deliberately,
then building and checking theorem interfaces and dependencies. Blanket search
and replace is not the migration plan.

Reference: https://lean-lang.org/doc/reference/latest/Source-Files-and-Modules/
The supplied v4.35.0-rc2 logs independently demonstrate the earlier incompatible
import error and the subsequent success after ordinary-import normalization.

## This repair

Only `LedgerBatch2Regression.lean` changes. The two factorial expressions
become `Nat.factorial 4` and `Nat.factorial 5`. The intended mathematical
statement and proof are unchanged. The script backs up the original file,
rejects unknown local edits, accepts an already-corrected file, runs `lake build`,
and then runs the existing 85-theorem interface/axiom audit.
It does not modify headers, lakefile.toml, other proofs, caches, or dependencies.

```bash
python3 /path/to/Signature-Regression-Fix-v4-2026-09-24/repair_and_build_v4.py /home/js-one/FiberSpace
```

Upload the printed return .tar.gz on success or failure. If Antigravity has
changed this exact regression file since the supplied return, the installer
will preserve it and stop for comparison instead of replacing those edits.

## Validation

Python syntax, the exact two-expression diff, and packaged checksums were
checked here. Lean compilation and the final audit require your local run.
This repair does not change the outstanding uniform Anti-Shield inequality.
