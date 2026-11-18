# Track C v21: exact physical multiplier count

## Checkpoint

The user's V20 log reports `source_wheel_compile_status=0` and axiom lists containing only `propext`, `choice`, and `Quot.sound`. The root `MURZeroFiberBaseSafeCapacity.lean` hash is identical before and after the V20 run.

V19 showed that every fresh tail loss belongs to a source-sieved ordered prime cofactor fiber. V20 separated the low-source equality exceptions from the genuinely periodic source wheel.

## This module

At a fixed prime GPF stage `r`, write `E = 2*M` and `p = E-q*r`. The physical range `2 ≤ p ≤ M` is exactly `M ≤ q*r ≤ E-2`, given `E=p+q*r`. V21 makes the prime multiplier `q` a finite-set coordinate:

```text
N < q ≤ r, q prime, r prime,
M ≤ q*r ≤ 2*M-2,
sourceSmallPrimeClear L (2*M-q*r).
```

The proposed Lean proofs establish:

1. the image of that multiplier set under `q ↦ 2*M-q*r` equals the V19 source-sieved fiber;
2. this map is injective on the physical set, since `r` is prime and positive;
3. fiber and multiplier cardinalities agree exactly; and
4. the existing conditional Goldbach capacity can be stated as a sum of these physical multiplier counts.

No complete-wheel average substitutes for the actual interval. The remaining question is a strict inequality comparing this local count to `baseSafeSources`. Fixed `L=5` already fails at `M=50,000` for the relaxed capacity; a proof needs an adaptive `L` or a sharper count.

## Compile

From the extracted package directory:

```bash
bash run_trackc_physical_multiplier_v21_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner locates the latest successful V20 stage in either `trackc_runs` location, checks the versioned dependencies, stages this module, logs the compile result and hashes, and leaves the root kernel untouched. The shell script was syntax checked here. Lean was unavailable in the assistant workspace, so this module requires a local compile.
