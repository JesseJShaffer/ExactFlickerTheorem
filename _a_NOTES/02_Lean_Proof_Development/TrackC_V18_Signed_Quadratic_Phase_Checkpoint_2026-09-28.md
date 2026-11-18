# Track C V18: signed quadratic phase bridge

## Compiled starting point

The user-provided V17a manifest (`trackc-ordered-owner-v17a-20260928T065420Z`) reports `ordered_owner_compile_status=0`. The three printed theorem axiom lists contain only `propext`, `choice`, and `Quot.sound`, and the root kernel SHA-256 is unchanged before and after (`8802f3d648a952198985c1be6114b9b0ea6a817871adc8fe292e2facb0f36c3c`).

## Why this phase bridge

For a midpoint `M` and offset `k ≤ M`, set the lower endpoint to `M-k` and the upper endpoint to `M+k`. Their product satisfies

```text
M*M - k*k = (M-k)*(M+k).
```

For a prime `r`, the square-gap divisibility condition is exactly the union of the two signed endpoint strikes:

```text
r ∣ M*M - k*k ↔ r ∣ M-k ∨ r ∣ M+k.
```

The upper branch `r ∣ M+k` corresponds to the Track C complement obstruction. The lower branch `r ∣ M-k` can be present only if `r` equals the prime source `p = M-k`. Thus the quadratic condition must retain its sign; it is not, by itself, an upper-complement strike count.

`TrackC_SignedQuadraticPhase.lean` supplies three theorems:

1. The natural-number square-gap factorization.
2. The exact two-branch prime-divisibility equivalence.
3. For each V17a GPF-owned fresh loss, an offset and ordered prime cofactor with `p+k=M`, `M+k=q*r`, `M*M-k*k=p*(q*r)`, the owner square-gap strike, and the exact lower-branch exception `r ∣ M-k ↔ r=p`.

This is a relational and placement theorem. It introduces no unconditional strict capacity bound. The next countercase goal remains a lower bound for physical prime-source offsets relative to the ordered upper-phase owner count, derived without using the unknown Goldbach count.

## Run and verification

Keep the Lean source and runner in the same directory, then run:

```bash
bash run_trackc_signed_quadratic_v18_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner finds the last successful V17a stage in either `trackc_runs` or `step2_runs/trackc_runs`, resolves the older manifest paths if the runs directory moved, and logs its staged checksum, baseline checksums, status, and printed axiom lists. `bash -n` passed. A lightweight fixture exercised the relocated dependency path selection with a fake `lake`; that test does **not** compile Lean. The Lean source contains no `sorry`, `admit`, or new axiom declarations. V18 awaits the user's local Lean result.
