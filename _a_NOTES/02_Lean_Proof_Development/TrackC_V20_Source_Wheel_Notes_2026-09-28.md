# Track C v20: source sieve phases

## V19 checkpoint

The user's Lean log reports successful compilation for all four V19 theorems, with only `propext`, `choice`, and `Quot.sound` in their axiom lists. The Python audit completed all 9,998 midpoints from `M=3` through `M=10000`, with 41 sampled owner-containment checks. For that range, `L=5,7,11` gave a strict V19 capacity; `L=3` did not.

The relaxed capacity is **not** uniformly strict at fixed small limits. Targeted evaluations of the same V19 audit function, including its owner-containment check, gave:

| M | cutoff N | base-safe A | U_5 | A-U_5 | A-U_7 | A-U_11 | A-U_13 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 50,000 | 46 | 1,308 | 1,331 | -23 | 200 | 308 | 391 |
| 500,000 | 100 | 8,824 | 11,774 | -2,950 | -985 | -22 | 705 |
| 1,000,000 | 125 | 16,020 | 22,529 | -6,509 | -2,725 | -840 | 548 |

A nonpositive gap means the *relaxed upper bound* fails to establish strict capacity. It is neither a Goldbach counterexample nor a failure of the owner containment theorem. These are isolated evaluations, not a sweep of the intervening range.

## HPC v3 review

- `MURHPCProgressions.lean` defines `firstHit`, `progressionCount`, and `progressionList` for exact physical residue streams. Its `pair_rays_exact` and clipped-progression statements are in `TARGET` comments, not Lean theorems.
- `MURHPCEnumeration.lean` supplies proof bodies for finite progression exactness and count, but its own header says local compilation remains the validation gate. We did not verify a compile log for that recent module.
- `LPFSlidingCoverageEarlierPrimePeriod.lean` states product-period laws for earlier prime masks. Its method transfers directly to the periodic part of the V19 source sieve.
- `LPFSlidingCoverageSquareBound.lean` bounds earlier sliding first-hit losses by a square-threshold multiplier count. Its Goldbach extraction still assumes a strict total capacity comparison. It counts a different population from the V19 ordered prime cofactor ledger.
- `LPFSlidingPlacementAggregate.lean` also extracts Goldbach only under an explicit aggregate CRT budget.

Therefore HPC gives a useful **finite counting interface**, but no theorem found there proves the V19 strict inequality. Importing those modules across branches would add dependencies without closing the inequality. V20 uses the product-period idea in Track C's own namespace.

## V20 target

`TrackC_SourceWheelPeriod_2026-09-28.lean` proves, subject to local compilation, that when `p>L`, the V19 source predicate is exactly the divisibility-free mask for primes through `L`, repeating with period `∏_{s≤L, prime s}s`. It also writes each V19 cofactor fiber as the union of:

1. sources above `L` filtered by that periodic wheel; and
2. sources at or below `L`, where a source equal to a tested prime must be preserved.

This is a structural bridge for a later *local, finite interval count* of the high-source component. Counting complete primorial periods alone will not bound the remainder in an arbitrarily placed physical interval. The remaining strict capacity comparison must be proved separately, with a cutoff `L` that can vary with `M` or a sharper exact owner count.

## Compile

From the directory containing the package:

```bash
bash run_trackc_source_wheel_v20_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner stages the module beside the latest compiled V19 stage found under either `trackc_runs` or `step2_runs/trackc_runs`, records imported paths and hashes, and leaves the root kernel untouched. It writes `source_wheel-build.log` and a manifest in a versioned run directory. This package was syntax checked for the shell script; Lean is unavailable in the assistant workspace, so the Lean module needs the user's local compile result.
