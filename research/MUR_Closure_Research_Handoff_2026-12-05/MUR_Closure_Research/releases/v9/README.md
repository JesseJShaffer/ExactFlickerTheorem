# MUR screened capacity and short windows — V9

This incremental source package extends the verified V6–V8 native continuation. It contains four new Lean modules, exact verification receipts/logs, two small integer diagnostics, and an update explaining the mathematical results and remaining obligations.

**Status:** 68 public theorems and 16 public definitions checked under Lean 4.36.0. Uniform strict cardinal surplus and the historical capstone repair remain open. Read `UPDATE.md` for the detailed result and evidence distinctions.

## Contents

| Path | Purpose |
|---|---|
| `Goldbach/Research/PairedContinuation/PhaseRestrictedFinalCapacity.lean` | Exact final cofactor screen and slack |
| `Goldbach/Research/PairedContinuation/ShortWindowGroupedSurvival.lean` | Partial lower-wheel bounds and native telescope |
| `Goldbach/Research/PairedContinuation/JointScreenedObstruction.lean` | Disjoint excess and exact reciprocal-row budget decrease |
| `Goldbach/Research/PairedContinuation/JointScreenedClosureReceiver.lean` | Conditional prime-pair and native FTDM receiver |
| `Verification/V9Verification.json` | Consolidated source, foundation and replay evidence |
| `Verification/*Verification.json`, `*_compile.log`, `*_axioms.log`, `*_kernel.log` | Per-module and joint-import receipts |
| `Verification/DeltaDiscreteImportClosure.json` | New import edges checked against frozen V8 boundaries |
| `Verification/FrozenEvidence/` | Small predecessor metadata receipts, not predecessor proof sources |
| `Diagnostics/` | Exact finite integer scripts, JSON outputs and run log |
| `UPDATE.md` | Mathematical explanation, corrections and proof obligations |

The proof package contains no native kernel copy, PDF archive, compiler distribution, Mathlib tree or compiled-object cache. Any separately retained object delta is a rebuild aid, not additional proof evidence.

## Toolchain and dependencies

- Lean: **4.36.0**, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib revision used in the existing workspace: `8f0b06a5e55dda386538d4d631fca67d6a523055`.
- Dependencies: the previously verified native kernel and V6, V7 and V8 additions, already built into one compatible object root.
- Native namespace: `ExactFlickerTheorem.Goldbach.Research.PairedContinuation`.

Merge the four source files into the matching paths of the existing project. The replay helper may also compile directly from this extracted package while resolving predecessor objects from the native workspace. It does not download, reconstruct or rebuild predecessors.

## Replaying the additions

From a workspace with the pinned compiler, `leanchecker`, Mathlib and predecessor objects available:

```bash
python /path/to/V9/Verification/replay_v9.py \
  --project-root /path/to/ExactFlickerTheorem \
  --object-root /path/to/unified/prebuilt/objects
```

If `--object-root` is omitted, the helper uses the native project's `.lake/build/lib/lean`. The root must contain the compatible native and V6–V8 modules; a second incomplete top-level `Goldbach` root can shadow required objects. The helper obtains Lake's environment first and then prepends the selected unified root.

For each selected V9 module, the helper checks the packaged source hash and public declaration inventory, compiles with `-DwarningAsError=true`, runs every public foundation query and separately invokes `leanchecker`. It writes new results beneath `Verification/LocalReplay/` without replacing the original verification receipts. `--modules` can restrict a replay to a named addition when its imports are already built.

The helper enforces the exact Lean version and commit. It records the expected Mathlib revision, but does not independently establish the provenance of a user's supplied Mathlib objects. The original package's import receipts document the environment used here.

The local development `verify_v9.py` collector can reuse hash-matching successful module receipts instead of repeating finished builds. `audit_v9_import_delta.py` needs the previous V8 evidence package to regenerate the import-delta receipt. The included frozen metadata explains that chain; no repository-wide or current-Drive re-audit is implied.

## Diagnostics

Run either script with Python and NumPy:

```bash
python Diagnostics/final_capacity_joint_tail_diagnostic.py
python Diagnostics/short_window_partial_wheel.py
```

Both scripts report exact finite counts. They do not create Lean numeral proofs. Original source hashes are recorded where available; the joint diagnostic's external predecessor source checks are optional when the script is used outside its original workspace. The combined diagnostic files are well below 2 MB.

The short-window certificate 132 belongs to the admission at reflected source 31. It must not be added to an endpoint margin whose bank already screens that source. The final-source reduction from one to zero and the finite common-bank margin are recorded separately.

## Limits of the verification claim

All four new proof sources have zero prohibited complete-token and raw-substring matches, including comments; each is below 800 lines and disables implicit variables. Their public foundations are contained in `{propext, Classical.choice, Quot.sound}`. There are no new continuous carriers or imports, and no new external imports beyond the inherited discrete closure.

The user's literal prohibition across all transitive native and toolchain text is **not satisfied** by the inherited tree: previously recorded comment and toolchain occurrences remain. Required foundation-query commands are evidence files, not custom logical declarations. These scoped successes must not be relabeled as full textual compliance, an unconditional Goldbach proof, a full legacy demodulator integration, or a repair of `full_MUR_success`.
