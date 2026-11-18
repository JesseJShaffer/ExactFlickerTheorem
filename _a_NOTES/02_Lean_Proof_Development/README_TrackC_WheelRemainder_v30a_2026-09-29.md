# Track C V30a — exact remainder budget

Date: September 29, 2026 (America/Phoenix).
Baseline: FiberSpace-Sept28_TrackC_v7, including compiled V29a.
Status: **Lean proof bodies supplied; local compilation pending.**

## Run

Extract the package into ScriptSpace with the Lean file and shell runner together:

```bash
bash run_trackc_wheel_remainder_v30a_2026-09-29.sh ~/Fork/FiberSpaceTrackC/
```

Return `wheel_remainder-build.log` and `manifest.txt` from the printed run
directory. Acceptance requires compilation status 0 and eleven expected axiom
reports using only propext, choice, and Quot.sound. The runner follows the V29a
manifest, supports relocated dependencies, requires no rg, and records baseline
hashes. It stages a new module without changing baseline source files.

## V30a repair

The uploaded V30 run failed only at line 53 in
`residue_prefix_quotient_remainder`. The final `nlinarith only` call did not
close the arithmetic contradiction. V30a explicitly expands `(c+1)*W` into
`c*W+W`, then closes the linear arithmetic with `omega`:

```lean
      have hMul := Nat.mul_le_mul_right W hc
      rw [Nat.add_mul, Nat.one_mul] at hMul
      omega
```

All definitions and theorem statements are unchanged. The runner still imports
successful V29a directly and does not depend on failed V30. The previous run's
baseline hashes agree; its source matches the delivered V30 source exactly.
Compilation remains pending; acceptance still requires eleven clean reports.

The numerical diagnostics below are retained from V30 because their formulas
are unchanged. They were not rerun for this proof-only repair. V30a's shell
syntax check passed.

## What the module adds

Fix a positive wheel period W and its finite allowed residue set R contained
in [0,W). Define the remainder count

    B_R(t) = #{a in R : a < t mod W}.

The Lean definition is the equivalent sum of 0/1 indicators. V30 proves the
single-residue quotient/remainder identity and aggregates it to

    prefix_R(t) = floor(t/W) * |R| + B_R(t).

For the half-open interval [lo,hi), the exact count is the natural difference
of these two prefix counts, including reversed and empty intervals. When
lo<=hi, its balanced identity is

    H + floor(lo/W)*|R| + B_R(lo)
      = floor(hi/W)*|R| + B_R(hi).

The lower remainder is an actual subtraction term. Dropping it gives the
explicit candidate envelope

    V = (floor(hi/W)-floor(lo/W))*|R| + B_R(hi)   if lo<hi,
        0                                      otherwise.

V30 proves H<=V. The quotient difference counts the difference between aligned
prefix blocks; it is not necessarily the number of complete periods contained
inside [lo,hi). This distinction matters for intervals crossing a boundary.

For each GPF owner r, use V29a's physical lower endpoint and its high endpoint
plus one, and R=pairedWheelResidues M D r. Keep the existing low-prime source
correction unchanged. Summing gives

    wheelFloorCapacity = wheelRemainderCapacity <= wheelRemainderEnvelope.

The conditional theorem connects a strict envelope estimate to Goldbach using
the existing hypotheses M>=3, D<=N, and 2M<(N+1)^3. It does not prove that strict
estimate. Squares, the midpoint endpoint, and prime-equality exceptions remain
present in the inherited physical domain.

## Concrete diagnostic result: the coarse envelope is too loose

The focused run checks nine existing fixtures with exact integer cube cutoff N
and D=min(N,11). Every exact count agrees with direct physical enumeration and
the earlier V29 fixture. The proposed envelope loses the strict gap in five
of these nine cases:

| M | A | Exact C_D | Coarse envelope | Envelope < A? |
|---:|---:|---:|---:|:---:|
| 3 | 1 | 0 | 0 | yes |
| 14 | 3 | 1 | 2 | yes |
| 49 | 7 | 5 | 6 | yes |
| 2,224 | 81 | 45 | 78 | yes |
| 10,000 | 357 | 232 | 518 | no |
| 10,594 | 272 | 188 | 420 | no |
| 50,000 | 1,308 | 1,045 | 2,583 | no |
| 94,417 | 1,634 | 1,531 | 3,638 | no |
| 100,000 | 2,332 | 2,147 | 5,079 | no |

At M=94,417 the discarded cancellation is 2,107, while the true gap is only
103. At M=100,000 it is 2,932, while the true gap is 185. This rejects this
particular envelope as a uniform closure at this cutoff choice. It does not
refute Goldbach, the exact capacity identity, or every other cutoff choice.

The residual itself does not shrink simply because W is large. V30 states the
exact special case hi<W: both quotient terms vanish and the full count is
B_R(hi)-B_R(lo). An ordinary `decide` example is included for kernel evaluation during the
local build: a nonzero residual count with zero complete-prefix block contribution.

## Validation and limits

- 5,181 finite interval checks cover period 1, residue 0, empty masks, reversed
  bounds, exact boundaries, and nonzero starts. Direct enumeration, V28's floor
  formula and V30's quotient/remainder formula agree.
- All nine physical fixtures agree fiber by fiber; squares and low-source
  exceptions remain in the comparison.
- The focused run completed in about 1.3 seconds here. Its logs, rows and
  manifest are included under validation/focused_run.
- Shell syntax passed and the source contains no sorry or new axiom declaration.
- No Lean/Lake compilation was performed here. Python checks do not certify
  the Lean proof terms. Compilation is the next gate.

Optional reproduction (already performed here):

```bash
python3 check_trackc_wheel_remainder_v30.py --self-test
python3 check_trackc_wheel_remainder_v30.py --max-seconds 120
```

The diagnostic is intentionally limited to the nine fixtures; it is not a
new broad sweep. It writes a unique run directory, logs, configuration hash,
rows and summary. The time limit cannot exceed 570 seconds.

## Roadmap

1. Compile V30 and inspect all eleven axiom reports. This is an incremental
   remainder-accounting checkpoint on top of the accepted V29a milestone.
2. Retain the two-endpoint cancellation in the next estimate. Study the allowed
   residue count on the actual arc determined by lo mod W and interval length,
   jointly with E and owner r; arbitrary-phase upper bounds can lose the gap.
3. Test a specific sharper inequality before writing its Lean proof. A failed
   estimate should be recorded with its explicit counterexample, not hidden
   behind an assumed certificate.
4. The full proof target remains an upper bound for C_D and a lower bound for A
   with a strict gap for suitable cutoffs. No global strict bound was established
   by this diagnostic.

Track C remains isolated. This package imports no HPC v6 debugging modules and
makes no changes to the v7 kernel snapshot.
