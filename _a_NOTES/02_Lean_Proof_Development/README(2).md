# Modular signature reference addendum — v1, 2026-09-24

## Status and purpose

The supplied SignatureIntegrationAudit-results(1).txt contains all 85 expected
existing-kernel theorem/axiom reports. No error was found. The union of reported
axioms is propext, Classical.choice, Quot.sound. This closes the selected
signature/Shield-interface audit. It does not audit every kernel declaration,
the new reference addendum, or the separate unfinished Anti-Shield package.

This addendum organizes the uploaded reference material into eight importable
modules. It uses the current audited kernel for encoding, decoding, direct
arithmetic, cross-modulus operations, and residue equality. New reference
names live in FiveUP.UnitModular.Reference. Canonical qr* names remain in
FiveUP.UnitModular. Definitions and proofs in the existing kernel are not
replaced. The assistant performed source review; this addendum still needs
your local compilation.

## Build first

From any directory, run the script by its path:

```bash
python3 /path/to/Modular-Signature-Addendum-v1-2026-09-24/build_addendum.py "$HOME/FiberSpace"
```

It builds the existing cross-modulus dependency, compiles eight addendum modules
in a separate output directory, checks 40 named reference theorems and their
axioms, and prints a .tar.gz return on success or failure. It preserves kernel
source and lakefile.toml. It records differences from the reviewed baseline.
Send the printed archive back. No numerical sweep is involved.

## Placement after successful review

The proposed kernel subfolder is:

`FiberSpace/Addendum/ModularSignature/`

under the project root `/home/js-one/FiberSpace`.

Files: Definitions.lean, Recovery.lean, Arithmetic.lean, Coordinatewise.lean,
ResidualArithmetic.lean, DirectBridge.lean, Examples.lean, Kernel.lean.

An importing file uses:

```lean
import FiberSpace.Addendum.ModularSignature.Kernel
```

For future agents, copy API_GUIDE.md alongside this folder. Keep the source
attachments as historical references outside the active import graph. The
attached older direct/cross-field files should not replace their repaired
kernel versions.

To include the addendum in ordinary Lake builds after installing those source
files, register a library if the existing project configuration does not already
cover the module tree:

```toml
[[lean_lib]]
name = "FiberSpaceSignatureReference"
roots = ["FiberSpace.Addendum.ModularSignature.Kernel"]
```

Then use `lake build FiberSpaceSignatureReference`. Add that library to the
existing defaultTargets list only if you want it included in every default
build. Do not create a second defaultTargets key. The supplied launcher needs
no configuration change. The earlier README's `lake build File.lean` commands
should be replaced by registered library/module targets or explicit Lean
compilation as the launcher does.

## Review of the supplied sources

| Source | Finding / treatment |
|---|---|
| Definitions | Useful representation layer. Original reconstruction proof repeats the Nat.div_add_mod multiplication-order problem. Replaced with aliases and the audited qrDecode_qrEncode proof. |
| Recovery | Useful exact-recovery interface; retained under the reference namespace. |
| Arithmetic | Useful decode/operate/encode specification, including truncated subtraction; retained and bridged to direct operations. |
| Coordinatewise | Useful indexed-family laws; retained. Does not by itself reconstruct missing entries of a finite truncated signature. |
| ResidualArithmetic | Duplicates residual_add_formula, residual_mul_formula, and SameResidual. Isolated reference names and reused the canonical predicate with modulus first. |
| Examples | Retained as named theorems for lookup and axiom audit. |
| Kernel | Reworked as the addendum's single import point. |
| DirectArithmetic_v3(2) | Older proof text restores known multiplication-orientation failures and redundant dsimp. Use the repaired existing kernel file. |
| CrossFieldArithmetic (1) | Duplicates canonical qrCross* declarations. Imports the older direct module without the normalized-coordinate bridge used by its simp proofs. Use the audited _v2 kernel module. |

Moving a .lean file into a folder changes its import path; it does not change
its namespace or prevent declaration collisions. Accordingly both the module
paths and reference namespace are explicit here. Ordinary imports match the
current kernel. No migration of dependency-library headers is proposed.
