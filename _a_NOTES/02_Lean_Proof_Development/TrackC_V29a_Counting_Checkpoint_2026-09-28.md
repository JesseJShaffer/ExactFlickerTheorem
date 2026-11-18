# Track C — V29a counting checkpoint


Date: September 28, 2026 (America/Phoenix).
Status: **V29a compiled successfully on the user's machine; attached evidence verified.**


## Build evidence


Run: `trackc-wheel-aggregation-v29a-20260929T045503Z`.


- Compile status: 0.
- Axiom check status: 0; fourteen expected theorem reports.
- Only `propext`, `choice`, and `Quot.sound` occur; no `sorryAx`.
- Staged source hash matches the delivered V29a source.
- Baseline source hash is unchanged before and after the run.
- Dependency: successfully compiled V28a, with dependencies recorded in the manifest.


Source SHA256: `1e71d53ccb9277e2d4f5b906bca52684a68f661968ef9e126c5aa1cb1a5b7a86`.


This verifies the submitted staged-module run. It does not certify a new
whole-repository Lake build or archive the user's compiled kernel here.


## What is now connected


Write E=2M, A=baseSafeSources M N, and U_N for the source-sieved cofactor
capacity at cutoff N. V27 introduced the relaxed finite wheel capacity C_D.
V28a supplied exact single-residue interval counts. V29a aggregates these
counts into the exact owner-fiber sum:


    C_D = wheelFloorCapacity M N D
    U_N ≤ C_D                     (M ≥ 3 and D ≤ N)


Each owner fiber is the sum of allowed-residue counts in its physical
multiplier interval and a correction for low prime sources p≤D. The
construction preserves square cofactors q=r, the p=M endpoint, coincident
forbidden phases, empty intervals, and small-prime equality exceptions.


The compiled final theorem is:


```lean
theorem goldbach_of_wheel_floor_capacity
    (M N D : ℕ) (hM : 3 ≤ M) (hDN : D ≤ N)
    (hcut : 2 * M < (N + 1) ^ 3)
    (hStrict : wheelFloorCapacity M N D < (baseSafeSources M N).card) :
    (goldbachSet M).Nonempty
```


The countercase therefore requires |A|≤C_D. A strict upper capacity bound
C_D<|A| contradicts that necessary condition.


## Exact remaining target


For every M≥3, find suitable N,D satisfying D≤N and 2M<(N+1)^3, and prove


    wheelFloorCapacity M N D < (baseSafeSources M N).card.


The small even target E=4 is separate. Choosing N≥2 is consistent with the
existing adaptive cube cutoff. V27 also proves C_N=U_N under N≥2 and the
cube bound; smaller D gives a relaxation. D=11 is an empirical choice in
some fixtures, not a proved universal cutoff.


V29a proves an exact counting identity and a conditional implication. The
strict estimate remains the substantive research obligation.


## Next work and testing decision


1. Work directly from the compiled floor sum: separate complete-period
   contributions from the actual residual interval contribution, keeping
   the low-prime correction explicit.
2. Seek an upper bound for their sum and a lower bound for |A| with a strict
   gap. A large wheel period alone does not bound the residual contribution.
3. Before formalizing a proposed estimate, test that specific bound on
   boundary fixtures and hard anchors. No additional broad ownership sweep
   is required to accept this counting checkpoint.
4. Formalize a surviving estimate as the next capacity module. Its statement
   must display the estimate assumptions; it must not conceal C_D<|A| in a
   certificate field and count that as resolving the bound.


## Preserve the kernel checkpoint


Save the kernel sources, lean-toolchain, Lake configuration and dependency
manifest, plus the complete trackc_runs tree (including relocated stages).
Keep staged Lean sources, compiled objects, build logs and manifests
alongside each other. A baseline lake build is useful, but staged modules
also need their individual compile and axiom records.


The attached run evidence establishes the planned exact-counting milestone.