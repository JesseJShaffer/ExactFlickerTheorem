# Step 5 rerun: filtered tail intersections

The first Step 5 run (`step5-filtered-intersections-20260926T115721Z`) returned exit status 1. The sole Lean error was an unsolved definitional equality in the last line of `freshTailBlocked_card_eq_filteredTailT1_sub_T2` at source line 303. The two sides use the same intersection sums, with local aliases `s` and `A` on the left and their definitions on the right.

The repaired version adds `rfl` after `norm_num` to close that definitional equality. No mathematical statement, cutoff, or hypothesis changed. This file is **awaiting a local Lean compile**, so the exact theorem remains unverified. The first run printed `sorryAx` for this theorem because it contained an unsolved goal; that result cannot serve as a proof.

## Local check

Place the repaired `.lean` file and `.sh` runner together and run:

```bash
bash run_mur_step5_v2_filtered_intersections_2026-09-26.sh ~/Fork/FiberSpaceA
```

The runner backs up the installed source, installs the repaired module, and records source hash, compiler log, and exit status under `step5_runs/`. Please return `manifest.txt` and `lean-build.log`. A successful run should have `exit_status=0` and list only `[propext, choice, Quot.sound]` for `freshTailBlocked_card_eq_filteredTailT1_sub_T2`.

The theorem, if compiled, identifies the filtered tail union cardinality with the first intersection sum minus the second under `2*M < (N+1)^3`. The subsequent work is to relate the first sum to the existing `freshTailFirstMoment` and then determine a justified capacity estimate; the equality alone does not prove Goldbach.
