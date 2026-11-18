# Track C V17a checkpoint

## Reported build results

The V17 run `trackc-ordered-owner-v17-20260928T054405Z` returned `ordered_owner_compile_status=1`. Lean failed at line 49 of `TrackC_OrderedPrimeCofactorOwner.lean` while proving

```lean
2 * M = (2 * M - p) + p
```

over natural numbers. The subtraction identity needs `p ≤ 2*M`. The source filter supplies the stronger bound `p ≤ M`, but the first V17 draft had not put it into the tactic context. Its reported `sorryAx` dependencies follow from that failed proof, so V17 should not be marked compiled.

The separately supplied `lake build` completed successfully with 9,494 jobs. The staged Track C module lives in `trackc_runs` and is compiled by its runner, so the full project build does not certify V17. The V17 manifest shows the root `MURZeroFiberBaseSafeCapacity.lean` hash unchanged before and after.

## V17a changes

- The forward implication now derives `p ∈ lowerPrimeCandidates M` from `p ∈ baseSafeSources M N`, then obtains `p ≤ M` from `mem_lowerPrimeCandidates_iff`. This is the same bound used in the compiled V16a cofactor module.
- The runner searches both `trackc_runs` at the project root and `step2_runs/trackc_runs`, and resolves the V16a manifest's V11–V15a absolute paths if the entire runs directory was relocated. Its new run is written alongside the selected V16a directory.
- In the uploaded `FiberSpace-Sept27_TrackC_v4` Drive snapshot, `trackc_runs` is a child of `step2_runs`. The V17 script has no move command; it only makes a directory and copies the staged source to its run directory. The snapshot does not establish when the local move happened.

The relocated-path runner was exercised with a fixture containing V16a and V11–V15a directories in `step2_runs/trackc_runs`, and old root paths in the manifest. It resolved all dependencies and staged the next run beside V16a. That fixture used a fake `lake` invocation and therefore says nothing about Lean compilation. Shell syntax checks passed, and the V17a Lean source contains no `sorry` or `admit`.

## Run

Put the `.lean` and `.sh` files together, then run:

```bash
bash run_trackc_ordered_owner_v17a_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

Inspect the generated `ordered_owner-build.log` and `manifest.txt`. The desired status is `ordered_owner_compile_status=0` and axiom lists without `sorryAx`. The root file should have the same hash before and after.

Once this bridge compiles, the remaining countercase target is an independent, source-aware upper bound on the number of ordered equations `2*M = p + q*r` with both `p` and `q` prime and `q ≤ r` in the physical window. The identity alone is exact accounting and does not establish the strict Goldbach gap.
