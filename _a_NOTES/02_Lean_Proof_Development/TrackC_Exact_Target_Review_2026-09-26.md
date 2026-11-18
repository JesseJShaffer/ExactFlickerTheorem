# Track C: exact zero-fiber countercase target

## Source and build state

Authoritative source reviewed: `Third Round/FiberSpace-Sept26_TrackC`, including `MURZeroFiberPhysicalSets.lean`, `MURZeroFiberCountercase.lean`, `MURZeroFiberBaseSafeCapacity.lean`, and `step6_runs/step6-filtered-excess-20260926T121217Z`. The current base-safe module's SHA-256 is `8802f3d648a952198985c1be6114b9b0ea6a817871adc8fe292e2facb0f36c3c`, identical to the Step 6 source used in this review.

The Step 5 V2 identity compiled previously with ordinary Lean dependencies: under `3 ≤ M` and `2*M < (N+1)^3`, the number of distinct base-safe sources struck by tail fibers is `T₁−T₂`. The **current Track C Step 6 result is not successful**: its manifest has `exit_status=1`; the three new Step 6 theorems contain `sorryAx` in that failed run. There are two tactical errors in the singleton-sum proof at lines 334 and 353. The accompanying versioned Track C source repairs those two lines and awaits a local compile.

## Exact notation and target

Let `E=2M`, `M≥3`, and choose a cutoff `N` with `E < (N+1)^3`. The kernel defines the lower prime sources `S={p prime: 2≤p≤M}` and active reflected zero fibers by `p % q = E % q` for prime `q≤sqrt(E)`. Split active q into base `q≤N` and tail `q>N`.

| Symbol | Kernel expression | Meaning |
| --- | --- | --- |
| `A` | `baseSafeSources M N` | Prime sources avoiding all base fibers. |
| `T₁` | `filteredTailT1 M N` | Sum of the cardinalities of tail fibers restricted to `A`. |
| `T₂` | `filteredTailT2 M N` | Sum of pairwise intersections of those restricted fibers. |
| `F` | `freshTailBlocked M N` | Distinct base-safe sources struck by at least one tail fiber. |

The compiled identities give `|A|=|goldbachSet M|+|F|` and, under the cube cutoff, `|F|=T₁−T₂`. Thus the **exact per-midpoint target** is

```text
T₁ < |A| + T₂.
```

A countercase forces the exact saturation equation `T₁=|A|+T₂`. The strict target is equivalent to a Goldbach pair at `2M`; the Track C Lean file explicitly proves this equivalence and the countercase saturation implication. **That reduction is algebraic. It does not establish the strict inequality.** The proposed global research claim is to establish it for each `M≥3` at an independently fixed admissible cutoff, such as the least `N≥2` satisfying `2M < (N+1)^3` used by the finite audit. The cutoff policy needs a Lean definition and existence/minimality lemmas before a global theorem is stated.

## Where a proof must add information

The Lean `CapacityBounds` structure records three independently established estimates `L≤|A|`, `T₁≤U`, and `V≤T₂`, together with `U<L+V`. A compiled constructor for such bounds, uniform in `M` at a fixed cutoff policy, would close the countercase. The primary simpler route is `T₁<|A|` (`V=0`); its finite audit covered `M=3..10000` without a failure, but this is a stronger statement and only empirical there. The exact overlap correction allows `T₁` to exceed `|A|` by less than `T₂`.

The bounds must count **prime sources in the physical half-interval** with their actual residue phases. A frequency over all integers, bounded tail depth, or a selected CRT representative does not supply a source-prime bound. The earlier selected canonical CRT ray can be empty in `[3,M]` even when base-safe sources exist.

## Semiprime stage bookkeeping

For the nth prime `Pₙ`, count the products `Pₙ·pᵢ` with primes `pᵢ<Pₙ` by **largest prime factor** ownership. Each product has least prime factor `pᵢ` and largest prime factor `Pₙ`; multiplication by `Pₙ` is injective, so there are exactly `n−1` such distinct semiprimes. The square `Pₙ²` is a separate diagonal case. This is a precise combinatorial lemma to formalize, and it respects the user's chosen ownership convention.

The count `n−1` is for the unrestricted stage products. When restricting to complements `E-p`, the physical interval, prime source `p`, or active divisors `q≤sqrt(E)`, some products may be absent. In the current zero-fiber kernel the strike index is an **active divisor q**; a semiprime with largest factor `Pₙ` is usually recognized via its least factor `pᵢ`, and `Pₙ` itself need not be active. A bridge lemma must therefore filter the stage products into the actual source/tail fibers before using `n−1` in a capacity estimate.

## Local Lean check

Keep `TrackC_ExactCapacityTarget_2026-09-26.lean` and its runner together:

```bash
bash run_trackc_exact_capacity_2026-09-26.sh ~/Fork/FiberSpaceA
```

The runner backs up `MURZeroFiberBaseSafeCapacity.lean`, checks the versioned Track C source under that module name, writes a manifest and Lean log in `trackc_runs`, and restores the original source even if the check fails. Return the manifest and log. The Track C target and repaired Step 6 proofs are pending this check; no axiom, `sorry`, or `admit` is added in the proposed source.
