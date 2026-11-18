# Track C: physical second-strike threshold

The user-submitted v12 manifest reports `overlap_compile_status=0`, the same
SHA-256 for the root baseline before and after, and the expected v11 import.
The build log reports only `[propext, choice, Quot.sound]` for both v12
theorems. The staged source hash matches the source in our v12 package.

The new v13 module works under `M≥3`, `N≥2`, and `2*M<(N+1)^3`.
For a fresh loss `p`, let `q=minFac(2*M-p)` and
`t=freshTailGPFOwner M p`. The earlier compiled work gives prime factors
`N<q≤t` and the physical GPF stage `t`. The first v13 theorem shows

`q ∈ freshTailWindowGPFStages M N ↔ M ≤ q*q`.

The second theorem equates the set of fresh losses hit by two *distinct*
physical coset stages with the set of fresh losses satisfying `q<t` and
`M≤q*q`. In particular `q=t` is a single strike; repeated prime
exponents do not create a second modular residue class.

This is a finite classification theorem, not yet a strict capacity
estimate. Once it compiles, the next exact counting identity is

`Σ_(r in physical window) |gpfCosetSources M N r|
    = |freshTailBlocked M N| + |freshTailLPFSquareOverlap M N|`.

Combined with the existing base-safe partition, the strict summed-capacity
condition becomes a comparison of the overlap count with the Goldbach source
count. Its independent bound remains the mathematical target.

Run the new module with:

```bash
bash run_trackc_second_strike_v13_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the compiled v12 and v11 stages, creates a separate run
folder, and records `second_strike-build.log` and `manifest.txt`. It uses
standard Unix tools and leaves the root module untouched.
