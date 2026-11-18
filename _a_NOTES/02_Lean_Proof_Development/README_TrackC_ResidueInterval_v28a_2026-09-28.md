# Track C V28a — repair the progression injectivity proof

Date: 2026-09-28 (America/Phoenix).
Status: repair drafted; local Lean compilation pending.
Prerequisite: the successful V27 finite-wheel stage.

Run with the Lean source beside the runner:

```bash
bash run_trackc_residue_interval_v28a_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

Return `residue_interval-build.log` and `manifest.txt` from the new run directory.
The runner requires eight named reports with standard axioms only.

## What failed and what changed

V28 failed in `residue_prefix_card`, at the injectivity proof for
`fun k => a + k * W`. The arithmetic tactic treated an unreduced function
application as a separate expression. V28a explicitly exposes the equality
and uses addition cancellation:

```lean
change a + k * W = a + k' * W at hEq
have hMul : k * W = k' * W := Nat.add_left_cancel hEq
exact Nat.eq_of_mul_eq_mul_right hW hMul
```

The repair also follows the compiler's warning fixes: `if_pos` becomes
`ite_eq_left`, `if_neg` becomes `ite_eq_right`, and the unused `Nat.mul_mod`
simp argument is removed.

All definitions and theorem statements are unchanged. `V28a_changes.diff`
contains the complete Lean source diff. The downstream `sorryAx` reports
in the failed V28 run must clear before this stage is accepted.

## Verification

- Shell syntax check passed; source filename and eight-report list checked.
- The unchanged arithmetic formula retains V28's completed checks:
  12,393 prefix cases, 294,066 interval cases, and 1,000 large-anchor cases.
  The existing results are included, labeled as checks of the unchanged formula.
- Lean/Lake is unavailable here; your local run is the proof check.
- The runner stages a versioned run and records baseline hashes.

## Roadmap and checkpoint

| Stage | Outcome | Status |
|---|---|---|
| V27 | U_N <= C_D; monotonicity; exactness at D=N | Compiled |
| V28a | Exact single-residue interval count | Repair awaiting build |
| V29 | Sum allowed phases and prime-source exceptions to identify C_D | Next planned module |
| Full checkpoint | Preserve the checked counting chain, kernel, staged modules, manifests, and axiom logs | After V29 compiles |
| Capacity estimate | Establish C_D(M) < A for suitable D(M) <= N(M) | Main unresolved estimate |

The checkpoint target and the route toward U_N < A are unchanged.
