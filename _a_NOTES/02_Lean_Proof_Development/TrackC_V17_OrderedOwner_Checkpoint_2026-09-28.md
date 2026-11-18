# Track C checkpoint: ordered prime-cofactor owner (V17)

## Confirmed input

The user-reported V16a run `trackc-prime-cofactor-v16a-20260928T052853Z` has `prime_cofactor_compile_status=0`. Its two printed theorem axiom lists contain only `propext`, `choice`, and `Quot.sound`. Its manifest shows the same root kernel SHA-256 before and after: `8802f3d648a952198985c1be6114b9b0ea6a817871adc8fe292e2facb0f36c3c`.

V16a identifies physical coset membership with a base-safe prime source `p` and prime cofactor `q > N` satisfying `2*M = p + r*q`. A source may lie in two cosets if its complement has two distinct prime factors. Counting both cosets therefore carries the V14 overlap correction `H`.

## V17 statement

`TrackC_OrderedPrimeCofactorOwner.lean` characterizes the unique greatest-prime-factor owner fiber by

```text
p ∈ freshTailGPFFiber M N r
  ↔ p ∈ baseSafeSources M N ∧
    ∃ q, Nat.Prime q ∧ Nat.Prime r ∧ N < q ∧
      q ≤ r ∧ 2*M = p + q*r.
```

The theorem assumes `3 ≤ M` and `2*M < (N+1)^3`. The diagonal `q = r` is retained, so a prime square is counted once. Existing semiprime and GPF-fiber theorems then yield the exact disjoint identity

```text
|freshTailBlocked M N|
  = ∑ r ∈ freshTailWindowGPFStages M N,
      |orderedPrimeCofactorSources M N r|.
```

This is an exact reformulation of the actual fresh losses. By itself it supplies no strict capacity estimate and proves no Goldbach instance beyond the existing conditional implications. The next mathematical target is an independent upper bound on the ordered affine prime solutions in the physical window, together with a lower bound on the base-safe sources, strong enough to show a strict gap. Counting actual fresh losses against actual Goldbach solutions would be circular as a proof of the strict gap.

## Local checks and run

The local finite diagnostic checked the ordered factor/GPF-owner correspondence across `M=3..500` (146,847 source-stage checks) with no mismatches. This is a smoke check of the arithmetic statement, not a Lean proof. `bash -n` passes for the V17 runner. Lean is unavailable in this workspace, so V17 remains **uncompiled** until the local run returns a manifest and axiom output.

Place the `.lean` file and `.sh` file in the same directory, then run:

```bash
bash run_trackc_ordered_owner_v17_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner stages the module under `trackc_runs/`, imports the last successful V16a and its dependency chain, records checksums and compiler output, and leaves the root file untouched.
