# Track C V23: source-sieve saturation

## Verified input

The uploaded V22 manifest reports `multiplier_wheel_compile_status=0` and an unchanged baseline checksum. Its four printed declarations have only `propext`, `choice`, and `Quot.sound` in the axiom lists.

## Mathematical checkpoint

For a physical source `2 ≤ p ≤ M`, the V19 predicate `sourceSmallPrimeClear L p` is equivalent to `Nat.Prime p` as soon as `sqrt M ≤ L`. A composite `p` has a least prime factor at most `sqrt p`; a prime source passes because its only prime divisor is itself.

In the cube window `2*M < (N+1)^3`, V17a counts fresh losses exactly by ordered prime cofactors. V23 proves that when `sqrt M ≤ L`, each V19 source fiber equals the V17a owner fiber. The key reverse inclusion checks that a prime source with complement `q*r`, where both factors exceed `N`, cannot be blocked by a base prime `≤ N`.

Therefore, in this saturated range:

`U_L = freshTailBlocked.card`, and `U_L < baseSafeSources.card ↔ goldbachSet.Nonempty`.

This gives a clear constraint on the research target: simply raising the sieve cutoff until the V19 count becomes strict is not an independent proof. The remaining work is an arithmetic placement bound on the **physical** prime cofactor intervals with a restricted `L < sqrt M`, plus a separately justified positive lower bound for base-safe sources. V22's wheel phase alone counts no prime cofactors. No universal strict inequality is asserted in V23.

## Run

From the directory containing the files in this package:

```bash
bash run_trackc_source_sieve_saturation_v23_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner requires the successful V22 stage, resolves the prior stage paths even if `trackc_runs` was moved under `step2_runs`, stages this module without modifying the kernel baseline, and writes a manifest and `source_sieve_saturation-build.log` to the new run directory. Please send the build log and manifest. Local static checks here cannot execute Lean because `lake` is unavailable.
