# Step 6: identify the filtered incidence excess

## Verified input

The local Step 5 V2 run `step5-v2-filtered-intersections-20260926T120457Z` exited with status `0`. Its manifest source SHA-256 `afc085f0d3811542ef9b8dc4c716b16cf8e838aeabd3298e1b385380c96c6555` matches the delivered Lean source. The axiom report for `freshTailBlocked_card_eq_filteredTailT1_sub_T2` is `[propext, choice, Quot.sound]` with no `sorryAx`.

## New Lean targets

Step 6 adds three theorems:

1. `filteredTailT1_eq_freshTailFirstMoment`: count singleton intersections by reversing the order of summation over source points and tail indices.
2. `freshTailIncidenceExcess_eq_filteredTailT2`: with `3 ≤ M` and `2*M < (N+1)^3`, use the Step 5 identity and the first-moment equality to show that the exact overcount equals the pairwise intersection sum.
3. `baseSafe_add_filteredTailT2_eq_goldbach_add_firstMoment`: substitute that explicit overlap into the Step 4 balance.

The proposed Step 6 source is **not yet locally compiled**. These identities account exactly for double counting; they add no lower bound for prime sources and no Goldbach existence claim.

Place the Lean source and runner in the same directory, then run:

```bash
bash run_mur_step6_excess_2026-09-26.sh ~/Fork/FiberSpaceA
```

The runner keeps a copy of the compiled Step 5 source and writes a manifest with source hash and exit status, plus a Lean log, in `step6_runs`. Return the manifest and log for verification. The next research step is a genuinely independent capacity inequality on the base-safe source set and filtered tail fibers.
