# TB-O3 Research Findings and Lean Path

Research snapshot: 2026-10-09 local / 2026-10-10 UTC.

## Accepted theorem interfaces

- TB-O1, `MURZeroFiberOverlapCredit`: under the cube cutoff, `|overlapSources|=filteredTailT2`; `firstMoment=|freshTailBlocked|+|overlapSources|`.
- TB-O2, `TrackF_ES12_OverlapCreditSpeciesBridge`: structural distinct-semiprime credit subset of overlapSources; its card bounds `filteredTailT2` from below; conditional Goldbach certificate.
- The attempted **uniform** arithmetic strict bound is not proved. This script does not promote numerical tests to a Lean theorem.

## Pilot evidence (independent Python exact arithmetic)

For M=3..2000 inclusive (1998 midpoints), all 1998 cube-cutoff checks and structural K=T2 controls passed. The package checked 11,621 `D`-policy cases, of which 10,098 passed the sufficient strict bound, and 1,523 did not. Failure of a conservative capacity certificate is **not** a failure of Goldbach.

- `D=N` passed 1998/1998 finite cases. This is the *source roughness cutoff*, not the older TrackC factor-capped `D`.
- `D=2` passed 475/1998, failed 1523/1998; the first failure was at M=34, and the most negative tested margin at M=1991 was -150.
- Nondegenerate cases `D<floor(sqrt(M))`: passed 7134/8657 (failed 1523), so a weak uniformly fixed D is not automatically sufficient.
- Exact-source controls `D>=floor(sqrt(M))`: passed 2964/2964; this does **not** supply an independent short-window placement theorem.

Stress control used four points M=14895,100000,250000,500000. All four satisfied K=T2 and the cube cutoff. `D=N` passed all four; `D=2` and `D=5` failed all four. `D=11` passed only one of four. The tests give no general strict inequality.

At M=14895, N=30, exact values are:

```
|A| = 981,  |F| = 389,  T1 = 420,  T2 = K = 31,  G = 592.
```

For this point, the `D=N=30` arithmetic bounds certify strict margin `L_D+K_D-U_D=461`; `D=floor(sqrt(M))=122` gives the exact-source control margin 592.

## Research decisions

1. Preserve the accepted TB-O1/TB-O2 Lean modules unmodified; the new code is analysis only.
2. Distinguish fixed D, evolving D=N, and exact-source D=sqrt(M). In particular, never conflate this new **source roughness** D with TrackC's independent GPF multiplier-counting D.
3. Next experiments should search for the smallest arithmetic D policy at large M that maintains positive **certified** margin, with special attention to whether D=N is truly essential or can be reduced to a smaller growth law.
4. For a future Lean TB-O3 module, formalize the **pointwise witness-cover inequalities** first. These are honest finite theorems and need not assert positivity for every M.
5. The uniform strict inequality U_D < K_D+L_D remains the only proof-closing quantitative obligation in this route. The finite pilots do not establish it.

## Proposed Lean placements (not installed)

```
TrackB/Capacity_and_Structure/MURZeroFiberSourceRoughBounds.lean
   import MURZeroFiberOverlapCredit
   -- define R_D, S_D, finite arithmetic witness counts
   -- prove baseSafe lower / firstMoment upper / structural credit lower

TrackF/ExactSpecies/TrackF_ES12_WeightedMomentCapacity.lean
   import MURZeroFiberSourceRoughBounds
   import TrackF_ES12_OverlapCreditSpeciesBridge
   -- connect the policy bounds to the accepted TB-O2 certificate

Verification/TrackB/TrackB_TB03CapacityAudit.lean
   -- signatures + axiom prints + finite non-proof sanity checks
```

Avoid reverse `TrackB -> TrackC` or `TrackB -> TrackF` imports; place cross-branch capacity bridges downstream in TrackF.
