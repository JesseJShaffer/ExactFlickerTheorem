# Track C v22: local multiplier wheel phase

## Compiled checkpoint

The user's v21a manifest reports `physical_multiplier_compile_status=0`. Its source SHA-256 matches the supplied correction. All four printed theorem axiom lists contain only `propext`, `choice`, and `Quot.sound`; the root kernel hash is unchanged.

V21a established the exact per-stage identity between V19 source-sieved cofactor cardinality and the number of physical prime multipliers `q` satisfying `M ≤ q*r ≤ 2*M-2`.

## V22 statements

The proposed module proves that the **small-prime source mask** repeats when `q` advances by `W = sourceWheelPeriod L`, provided the shifted product remains within the physical horizon:

```text
source = 2*M - q*r
shifted source = 2*M - (q+W)*r
source = shifted source + r*W
```

It retains the boundary condition `source > L` for the V19 source predicate, since a source equal to one of the tested primes is a legitimate exception. It also reindexes the high-source V20 set exactly by a filtered subset of the V21a prime multipliers, with equal cardinality.

The `Nat.Prime q` condition is **not periodic** under `q ↦ q+W`. V22 does not replace prime multiplier counts by wheel residue density or a complete-block average. The remaining target is a local bound on prime multipliers in the surviving phases of the actual interval, compared with `baseSafeSources`.

## Compile

From the extracted package directory:

```bash
bash run_trackc_multiplier_wheel_v22_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the latest successful v21a run and its prior staged dependencies, records a new run ID and hashes, and leaves the root kernel untouched. The shell script passed syntax checking. Lean was unavailable in the assistant workspace; this source requires the user's local compilation. A successful log should have `multiplier_wheel_compile_status=0` and no `sorryAx` in the printed axiom lists.
