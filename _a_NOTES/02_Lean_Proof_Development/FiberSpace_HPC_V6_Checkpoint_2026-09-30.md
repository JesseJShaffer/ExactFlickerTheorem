# FiberSpace HPC V6 — Lean checkpoint

**Checkpoint prepared:** September 30, 2026 (America/Phoenix)  
**Verified build milestone:** September 29, 2026  
**Kernel location:** `FiberSpace-Setp29_HPC_V6` — exact folder name supplied by the user.  
**Latest verified milestone:** OwnerBuffer Fix1 compiled and audited.

## Evidence and baseline

The user confirms the kernel and previously pending `.lake/build` files are uploaded to the folder above. This quick checkpoint records the verified build evidence; the newly uploaded folder has not yet been independently compared with that build.

- Evidence: `build(9).log`, `summary(9).json`, `axioms(4).log`.
- Build: **completed successfully, 9,051 jobs**; build and audit exit codes both **0**.
- Audit: **37 expected theorem reports**, all present and checked.
- Foundations reported: `propext`, `Classical.choice`, `Quot.sound`; no additional project axiom or admitted-proof dependency in these reports.
- Toolchain: `leanprover/lean4:v4.35.0-rc3`.
- Compiled checkout: `/home/js-one/Fork/FiberSpaceB`.
- Package: `MURHPC_OwnerBuffer_HPC4_Fix1`; its historical HPC4 name remains the build identifier even though the uploaded snapshot is now V6.

## Completed proof chain

| Module milestone | Established role | Expected audit reports passed |
| --- | --- | ---: |
| Enumeration | Finite progression enumeration and row layout | 16 |
| RayBridge Fix1 | Clipped modular rays agree with physical endpoint obstruction | 25 |
| FirstOwnership Fix1 | Least owner, disjoint owner layers and owner partition | 28 |
| OwnerMerge | Minimum-owner merging, stage-order independence and batch composition | 35 |
| OwnerCode + OwnerBuffer Fix1 | Encoded finite buffers refine first ownership | 37 |

These are per-module audit counts, not a count of all kernel theorems.

## What the new checkpoint establishes

Storage code `0` represents no owner; a positive stage stores its own value. Zero-aware minimum updates implement the existing `Option Nat` owner merge. Capacity bounds preserve representability when initial values and stages fit.

For an in-range local cell `j`, global row `lo+j` maps to physical offset `offsetAt t (lo+j)`. Under the stated valid-stage, block-bound and exact-hit-oracle hypotheses, decoding the computed cell yields `firstObstruction` for the supplied stage inventory and obstruction policy.

Blocks agree with the corresponding whole-domain cells. Reordered or repeated stages preserve minimum ownership, and stage batches combine by pointwise owner merge. The current executable reference uses `List Nat`.

## Next work and next checkpoint

1. **Array refinement:** prove initialization, indexed reads/writes and array bounds agree with the compiled list reference; establish machine-word conversion without truncation.
2. **Sparse updates:** prove that visiting only the clipped progression hits produces the same owner cells, including the chosen endpoint exclusions.
3. **Segment assembly:** connect a disjoint covering of row intervals to finalized summaries, including empty and final-short blocks.

**Next larger checkpoint:** a strict segmented owner engine with the concrete array/sparse-update implementation connected to physical first ownership and whole-domain summaries.

Stage batches covering the same rows must merge owner cells before forming histograms. Finalized disjoint row segments may add histogram counts. Incidence depth and exponent information retain separate accumulation contracts.

The compression/CL1 branch can proceed through ordered signed-column reconstruction, serialization roundtrip and decoded-query equivalence. Those storage proofs remain separate from this completed owner-buffer milestone.

## Source fingerprints for the next rebase

| Compiled file | SHA-256 |
| --- | --- |
| `MURHPCOwnerCode.lean` | `a4aab013f09c15a826eec6481a0dce194b6e4c48992863873bcc65a6a6444932` |
| `MURHPCOwnerBuffer.lean` | `d120afeda5e47d3e17ac668b65a47d2c932a1d5cb09c396a06a82545f3b39d48` |
| `MURHPCOwnerBufferAudit.lean` | `87ce9e96596b6cbbc3df3e8ee8cf195b8f34e89d6bae791211cddf7b801de610` |

Before the next module is installed, compare V6 sources, toolchain and dependency revisions with this successful baseline. Preserve the compiled proof contracts and continue the no-`sorry`, no-project-axiom, no-`decide`/`native_decide` proof policy.
