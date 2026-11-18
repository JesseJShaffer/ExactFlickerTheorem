# Track C V31 — placed cyclic arcs and the L4 support check

Date: September 29, 2026 (America/Phoenix).
Baseline: FiberSpace-Sept28_TrackC_v7 plus accepted V30a run
`trackc-wheel-remainder-v30a-20260929T100547Z`.
Status: **Proof bodies supplied; local Lean compilation pending.**

## Run

Keep the Lean source and runner in the same directory in ScriptSpace:

```bash
bash run_trackc_cyclic_arc_v31_2026-09-29.sh ~/Fork/FiberSpaceTrackC/
```

Return `cyclic_arc-build.log` and `manifest.txt`. Acceptance requires status 0
and eleven expected axiom reports using only propext, choice and Quot.sound.
The runner imports successful V30a, follows its dependency manifest, records
baseline hashes and supports relocated run directories. No rg is required.

## What the L4 review contributes

The relevant recent L4 - Goldbach Counter passages were retrieved and reviewed.
Their concrete recommendation was to retain

    E = p + q*r, q<=r  =>  q^2<=q*r  =>  p<=E-q^2.

With E=2M and p=M-K this is q^2<=M+K (or K>=q^2-M over integers).
The user-facing inequality does not require primality; it follows from ordered
cofactors. The whole V27 relaxation already has q<=r, because its multiplier
set uses Icc(N+1,r). V29 also keeps its high endpoint at most r. V30a preserves
that exact count. Thus this support constraint has not been lost in the floor
sum or remainder conversion.

V31 makes that fact explicit in `finite_wheel_square_source_support`, including
the K form using natural arithmetic. `finite_wheel_square_support_filter_eq`
states that adding the proposed source-support filter removes no points. It
prevents double-counting an existing restriction as a new capacity saving.
L4's suggestion remains useful for alternative LPF indexing, but it cannot
shrink this existing GPF count merely by being restated.

The retrieved L4 passages also distinguish residue injectivity from prime
survival and note that higher powers of an already-cleared prime add no new
divisibility hits. This package uses the arithmetic support recommendation;
it does not depend on Burau representation claims or claim a fresh audit of
those separate PDF/CSV artifacts.

## The new interval identity

For canonical allowed residues R modulo W>0, put

    L = max(0,hi-lo),  s = lo mod W,  d = L mod W.

Then

    count_R([lo,hi)) = floor(L/W)*|R| + Arc_R(s,d).

Arc_R(s,d) counts the allowed classes encountered in [s,s+d), wrapping across
W if necessary. Because d<W, the arc does not repeat a residue. Its formal
definition uses V30a's exact interval count; no averaging is used.

This quotient is based on interval LENGTH. In contrast, the difference
floor(hi/W)-floor(lo/W) in the earlier aligned-prefix formula may include a
boundary crossing even when no whole period fits in the interval. The V31
identity includes both endpoint cancellations automatically and handles
empty/reversed intervals by L=0.

The new lemmas prove Euclidean shift identities, whole-period translation,
the exact length/arc decomposition, and its specialization to L<W. The owner
sum retains the existing low-prime source correction and yields

    wheelFloorCapacity = wheelCyclicCapacity.

The final Goldbach implication still takes the explicit strict-capacity
estimate as a hypothesis. V31 does not claim to have proved that estimate.

## Focused diagnostic: actual phase versus worst phase

For each owner mask, the diagnostic keeps the actual interval length but
replaces its actual start residue with the worst start among all W phases.
This is a specific upper-bound candidate, not a statement that every
phase-independent method must fail. Its independent per-owner maxima need
not be simultaneously attainable for one target.

| M | A | Exact C_D | Sum using worst arc phases | Removed by L4 filter |
|---:|---:|---:|---:|---:|
| 3 | 1 | 0 | 0 | 0 |
| 14 | 3 | 1 | 2 | 0 |
| 49 | 7 | 5 | 5 | 0 |
| 2,224 | 81 | 45 | 86 | 0 |
| 10,000 | 357 | 232 | 375 | 0 |
| 10,594 | 272 | 188 | 334 | 0 |
| 50,000 | 1,308 | 1,045 | 1,590 | 0 |
| 94,417 | 1,634 | 1,531 | 2,301 | 0 |
| 100,000 | 2,332 | 2,147 | 2,984 | 0 |

Here N is the least integer >=2 with 2M<(N+1)^3 and D=min(N,11).
Every exact count agrees with the prior fixture and direct physical enumeration.
All nine have zero full-length block contribution; their counts are actual
short arcs plus the small-prime correction. That is a finding for these
fixtures, not an asymptotic statement.

At M=94,417, actual capacity is 1,531 while A=1,634. Independent worst phases
raise capacity to 2,301. At M=100,000 they raise 2,147 to 2,984 while A=2,332.
This particular bound loses strictness on six of nine fixtures. It remains an
upper bound; what fails is its ability to close the strict estimate at these
cutoff choices.

## Validation

- 5,181 cyclic interval and translation cases pass: period 1, zero residue,
  empty mask, wrapping, multiple periods, reversed bounds and nonzero starts.
- All nine physical fixtures pass fiber by fiber, including square and
  low-prime cases; zero points are removed by the square-support condition.
- The focused run took about 1.5 seconds here; logs, source hashes, summary,
  per-point data and representative phase-loss witnesses are included.
- Runner shell syntax passed; no proof placeholders or new axioms are declared.
- Lean/Lake is unavailable here. The local compilation and axiom reports are
  the proof gate; Python checks do not validate Lean proof terms.

Optional reproduction (already run):

```bash
python3 check_trackc_cyclic_arc_v31.py --self-test
python3 check_trackc_cyclic_arc_v31.py --max-seconds 120
```

Keep the included V30 support script alongside the V31 checker. The diagnostic
has nine fixed points, writes a unique run directory and caps its requested
runtime at 570 seconds. There is no need for a broad new sweep to test this
particular candidate.

## Next proof obligation

After this compiles, further progress needs an estimate on the SUM of actual
arc occupancies, coupled to E and the actual GPF owner stages, compared with
an independent lower bound on baseSafeSources. Individual worst phases discard
useful placement; the L4 square constraint is already consumed. A new claim
must provide a quantitative saving beyond these identities.

The next research step is to test a coupled phase estimate before adding another
conditional certificate. V31 isolates the exact short-arc target; it does not
turn a reindexing or a failed coarse bound into a proof of universal strictness.
