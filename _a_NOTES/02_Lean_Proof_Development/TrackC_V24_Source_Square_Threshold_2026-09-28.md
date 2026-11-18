# Track C V24: source-square threshold

## Verified checkpoint

The uploaded V23a manifest reports `source_sieve_saturation_v23a_compile_status=0`. Its staged source SHA-256 matches the V23a package (`a7e40c6e65be54b486c529056ee7bf2f5d57a70626cf13d40e6f52cbed15be21`), and the kernel baseline SHA-256 is unchanged. All five printed theorem dependencies contain `propext`, `choice`, and `Quot.sound`, with no `sorryAx`. The unused `hM` warning has no proof effect.

## New structural step

Use the cube-window base cutoff `N` as the V19 source-sieve limit `L=N`. If a physical source `p` is composite but survives that sieve, every prime divisor of `p` exceeds `N`, and therefore

`(N+1)^2 ≤ p ≤ M`.

For an ordered complement `q*r=2*M-p`, this forces

`q*r ≤ 2*M-(N+1)^2`.

The V24 Lean module proves these statements. The two-sided physical bounds remain in force, and the repeated-factor cofactor `q=r` is retained. This is a location restriction on V19's false-positive sources, not a universal strict capacity estimate.

Five small spot checks of the existing V19 audit function (with owner containment verification enabled) gave:

| M | N | base-safe A | source-sieved U_N | A-U_N |
|---:|---:|---:|---:|---:|
| 49 | 4 | 7 | 5 | 2 |
| 2,224 | 16 | 81 | 42 | 39 |
| 10,000 | 27 | 357 | 171 | 186 |
| 50,000 | 46 | 1,308 | 666 | 642 |
| 100,000 | 58 | 2,332 | 1,286 | 1,046 |

These are selected points, not a sweep. The next countercase capacity target is the physical inequality `U_N < A` with `2*M < (N+1)^3`, supported by a source-aware bound for the false-positive region and a lower bound on the base-safe population.

## Run

```bash
bash run_trackc_source_square_threshold_v24_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the successful V23a stage, stages this module separately, and records the kernel baseline checksum before and after. Please return the new build log and manifest. The local workspace lacks `lake`, so the new proofs have not been compiled here.
