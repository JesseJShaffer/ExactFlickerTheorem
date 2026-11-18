# Ledger Lean Batch 2 — v1, 2026-09-24 UTC

Baseline: **FiberSpace-Sept23_V3**. This is an additive source package for local
compilation. It has been mathematically and statically reviewed here; **it has
not been compiled here**. No Lean executable is installed in this runtime.

## 1. What to run

Extract the archive into a fresh directory. From the extracted package:

```bash
sha256sum -c SHA256SUMS.txt
bash run_build.sh "/absolute/path/to/FiberSpace-Sept23_V3"
```

Replace only the project path with your existing checkout containing
`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. You can call the
launcher from any working directory. It resolves its own package path.

The launcher:

1. verifies the delivered files and the pinned Lean version;
2. records differences from the reviewed V3 source hashes;
3. builds the three existing dependency targets in your checkout;
4. compiles the eight package modules into a separate import overlay;
5. checks theorem signatures and prints axiom dependencies for all 86 named
   theorems in these eight modules;
6. writes `status.json`, logs, sources, and checksums to a uniquely named return
   directory and prints the return `.tar.gz` path and SHA256.

**Upload the final return `.tar.gz`, even if compilation fails.** Stop at the
first failure; do not remove hypotheses or suppress a proof error. The launcher
does not copy these source files into your kernel, edit the lakefile, invoke
`lake update`, or overwrite earlier return directories. Lake may update the
ordinary build cache when compiling dependencies.

If baseline differences are reported, they remain in the record. A successful
run then certifies the selected local checkout, not byte identity with the
reviewed Drive snapshot. Toolchain changes stop the build. After this batch
passes, integration into the kernel and its full-project build are separate
steps.

## 2. Package contents and order

| Module | Scope |
|---|---|
| `UnitModularSignatureComplementBridge.lean` | Existing signature constructor; addition/multiplication carries; complement borrow; first proper collision equals existing Unit Y; existence iff composite on the declared domain. |
| `AntiShieldFactorialPhaseTransport.lean` | Signed forward/reverse transport under actual divisibility resets; factorial multiples; retained anchor phase; natural-complement bridge. |
| `UnitModularTargetShield.lean` | Target-divisor hits force self-source equality; two distinct such hits are impossible; small-prime Shield forces a larger first owner; explicit square cutoff forces a prime complement. |
| `UnitModularPrimeSourcePhysicalBridge.lean` | Unit-Z-defined source restriction of the current physical space; image/cardinality bridge; diagonal; proper complement obstruction; exact recovery of physical survivors. |
| `LedgerBatch2Regression.lean` | Eight boundary/carry/borrow/diagonal/endpoint regression theorems. |
| `ModularSignatureDirectArithmetic_v3.lean` | Existing LedgerLog proposal text, included unchanged as a dependency. Not a newly authored module. |
| `ModularSignatureKernelOperations.lean` | Proposal-to-kernel constructor equality, canonical decode injectivity, normalized addition/multiplication equalities, direct-rebase equality, and explicit borrow operation. |
| `ModularSignatureCrossFieldArithmetic_v2.lean` | LedgerLog cross-modulus proposal with its import changed to the completion bridge; the mathematical statements and proofs otherwise retained. |

The first four modules depend only on existing V3 sources and earlier modules
within this package. They do not require the previous untested AntiShield
CRT/Bonferroni package. The arithmetic proposal files are compiled afterward.

## 3. Proof scope

The Shield prime-forcing theorem has explicit small-prime divisibility and
square-cutoff hypotheses. No theorem here asserts that every even target
satisfies them. The research objective remains an independently established
uniform non-saturation or strict-capacity theorem. See `PENDING_WORK_REGISTER.md`.

All four primary modules stay in `FiveUP.UnitModular` and use the existing
`coordinate`, `unitY`, `unitZ`, `IsFirstOwner`, `midpointParitySpace`, and Gate G
obstruction semantics. Prime-source restriction does not replace the full
physical candidate population. The diagonal is retained; the target 4 is
outside the odd-endpoint physical domain and is handled separately.

## 4. What is checked here

Source-level dependency names, arithmetic derivations, package checksums,
Python syntax, shell syntax, and the launcher's diagnostic packaging on an
invalid project path. These checks do **not** establish Lean compilation.
The return bundle from your actual kernel supplies that evidence.

The launcher rejects audited dependencies on `sorryAx`, `Lean.ofReduceBool`,
and `Lean.trustCompiler`. Ordinary Lean/Mathlib foundations such as `propext`,
`Classical.choice`, and `Quot.sound` are not rejected. The printed theorem types
must also be reviewed for their assumptions.

## 5. Review documents

- `PENDING_WORK_REGISTER.md`: current priorities, historical aliases, and remaining workflows.
- `LEDGER_MODULE_CROSS_REFERENCE.md`: all 234 Lean filename references extracted from 236 LedgerLog/2 Markdown documents, compared with the 218 Lean sources listed at V3 root.
- `MODULAR_OPERATIONS_REVIEW.md`: precise arithmetic operations, the new proposal's integration, and limits relevant to the proof path.
- `BASELINE_SOURCE_HASHES.json`: hashes of inspected baseline sources/configuration; not a claim that all 218 sources were independently audited.

