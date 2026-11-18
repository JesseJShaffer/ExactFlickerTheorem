# Track C V29a — exact wheel aggregation

Date: 2026-09-28, America/Phoenix.
Prerequisite: compiled V28a, whose eight theorem reports passed.
Status: **Lean draft awaiting local compilation.**

## Run

Keep the Lean source and runner in the same directory:

```bash
bash run_trackc_wheel_aggregation_v29a_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

Return `wheel_aggregation-build.log` and `manifest.txt` from the printed run
directory. The runner checks fourteen named theorem reports, allows only
standard axioms, records baseline hashes, and follows the V28a dependency
manifest. It supports stages relocated to `step2_runs/trackc_runs` and does
not require `rg`.

## V29a proof repairs

V29 failed in two proof steps. This revision keeps every definition and
all theorem statements unchanged:

1. `mem_paired_wheel_residues_iff`: transfer each negated equality with
   explicit implications using `Nat.dvd_iff_mod_eq_zero` and `hSource`.
2. `finite_wheel_eq_high_union_low`: split explicitly on whether the source
   exceeds D and reconstruct union membership. The complementary branch
   uses `Nat.le_of_not_gt`.

The runner imports successful V28a directly; it does not import failed V29.
V29's downstream `sorryAx` reports do not constitute successful proofs.
This revision still requires local Lean compilation and all fourteen clean
axiom reports before the checkpoint is accepted.

## The identity being compiled

Write E=2M and W=the product of primes through D. For each existing prime
owner r, define

\[
\ell_r=\max\left(N+1,\left\lfloor\frac{M-1}{r}\right\rfloor+1\right),
\]

\[
h_r=\min\left(r,\left\lfloor\frac{E-2}{r}\right\rfloor,
                  \left\lfloor\frac{E-(D+1)}r\right\rfloor\right).
\]

Numerators use natural subtraction. The endpoint theorem handles truncation
and empty intervals explicitly. For M>=3 and r>0, membership in this
interval is exactly the conjunction

\[
N+1\le q\le r,\quad M\le qr\le E-2,\quad D<E-qr.
\]

Let R(E,D,r) consist of residues 0<=a<W for which every prime s<=D satisfies

\[
a\not\equiv0\pmod s,\qquad ar\not\equiv E\pmod s.
\]

When s divides E and r is invertible modulo s, these two forbidden phases
coincide. The definition tests the actual residues, so coincident strikes
are automatically counted once.

Using V28a's exclusive-prefix count P, the high-source contribution is

\[
H_r=\sum_{a\in R(E,D,r)}
       \bigl(P(h_r+1;W,a)-P(\ell_r;W,a)\bigr).
\]

The low correction is indexed by the finite set of primes p<=D satisfying

\[
p\le M,\quad r\mid E-p,\quad
N+1\le (E-p)/r\le r,
\]

with no prime s<=D dividing (E-p)/r. Let its cardinality be B_r^{low}.
This preserves the prime-source exceptions without scanning the whole
source interval. This symbol is distinct from V25's composite-source
overcount B; the Lean definition is `wheelLowPrimeSources`.

The main identity is

\[
\boxed{C_D=\sum_r\bigl(H_r+B_r^{low}\bigr)
       =\texttt{wheelFloorCapacity}(M,N,D).}
\]

The owner sum uses the existing `freshTailWindowGPFStages`. Squares q=r,
the source endpoint p=M, and small prime sources remain included. Each
residue count uses its actual interval position; there is no replacement
by complete-period density.

The final two theorems connect this expression to the existing chain:

\[
U_N\le\texttt{wheelFloorCapacity},\qquad
\texttt{wheelFloorCapacity}<|A|\Longrightarrow G\ne\varnothing.
\]

The identity requires M>=3. The upper-bound link also requires D<=N, and the
Goldbach implication additionally uses the existing strict cube cutoff
2M<(N+1)^3. The strict inequality remains the independent estimate to prove.

## Included proof steps

- Aggregate an arbitrary finite set of canonical residues using V28a.
- Prove the division endpoints match the high-source physical interval.
- Transfer both divisibility tests to the wheel residue.
- Identify source clearance below D with primality, preserving p=s.
- Split each fiber into disjoint high and low pieces.
- Reindex the low piece by its small prime source, with an injective map.
- Prove the exact fiber and total capacity identities.
- Connect the total to U_N and the conditional Goldbach theorem.

## Validation

The unchanged V29 counting formulas previously passed the targeted Python identity check on 3,028 boundary parameter choices,
covering 23,507 owner fibers. These include D=0, D=1, D larger than E,
empty intervals, N=0 and N=1, and square and endpoint cases. All nine earlier
fixtures also matched both direct enumeration and the new decomposition.

| M | N | D | High floor sum | Low prime correction | C_D |
|---:|---:|---:|---:|---:|---:|
| 14 | 3 | 3 | 0 | 1 | 1 |
| 49 | 4 | 4 | 4 | 1 | 5 |
| 10594 | 27 | 11 | 187 | 1 | 188 |
| 94417 | 57 | 11 | 1531 | 0 | 1531 |
| 100000 | 58 | 11 | 2147 | 0 | 2147 |

At M=14, the correction retains p=3 with q=r=5. A high-mask-only count
would omit it. Full results are in `validation/aggregation_checks.json`.
The fixed check took 1.438 seconds here; it is not a new broad Goldbach sweep.

V29a passed shell syntax validation. The included numerical results and
mock-compiler relocation results are retained from V29, not rerun for this
proof-only repair. Lean/Lake is unavailable here; local compilation remains
the proof validation.

Optional reproduction of the finite identity checks:

```bash
python3 check_trackc_wheel_aggregation_v29.py
```

API references consulted: [Nat.ModEq](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/ModEq.html)
and [natural division](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Div/Basic.html).

## Roadmap and checkpoint

| Stage | Status / next action |
|---|---|
| V27 upper capacity | Compiled |
| V28a single-residue interval count | Compiled |
| V29a combined interval expression | Proof repair; compile and inspect the fourteen reports |
| Full counting checkpoint | Save after V29a compilation and axiom checks pass |
| Uniform strict capacity | Bound the explicit owner sum above and A below with a strict gap for suitable D(M)<=N(M) |

For the checkpoint, preserve the kernel source, `lean-toolchain`, Lake
configuration and dependency manifest, and the complete `trackc_runs` tree
(including any relocated dependencies). Include each stage's Lean source,
compiled object, build log, and manifest. If retaining compiled build folders,
keep them with the same snapshot. A baseline `lake build` is useful, but the
individual staged-module checks are essential because those modules need
not be registered in the baseline Lake targets.

After this checkpoint the definitions, phase transfer, exact interval
counting, and conditional countercase implication will be connected. The
next research step is the strict capacity estimate; further numerical work
should test a specific proposed bound or cutoff rule.
