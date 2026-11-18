# Track C countercase: next Lean milestone

## Decision

Continue Lean against the unchanged `FiberSpace-Sept26_TrackC_v1` kernel. The V2 and V3 owner/exponent audits completed 9,998 midpoints (`M=3..10000`) with zero owner mismatches. More broad testing of those exact identities would repeat established finite checks. Test a new proposed **independent capacity estimate** only when its precise inequality and phase restrictions are stated.

The compiled Track C reduction remains:

```text
E=2M, 3≤M, E<(N+1)^3,
A=baseSafeSources M N,
F=freshTailBlocked M N,
F.card=T₁−T₂,
countercase ⇒ T₁=A.card+T₂.
```

Our next kernel milestone is the **first owner**, not another survivor-count reformulation. The versioned module `TrackC_FreshTailFirstOwner_2026-09-27.lean` proposes three theorems:

1. `p∈F ↔ p∈A ∧ ¬Prime(E−p)`.
2. An active prime `q≤N` cannot divide `E−p` for `p∈A`.
3. For `p∈F`, `N < Nat.minFac(E−p)`.

The third theorem identifies the canonical LPF first obstruction in the tail. It uses neither the cube cutoff nor Goldbach existence. Once it compiles, add the cutoff and prove that `E−p=q*r` has two prime factors counted with multiplicity, ordered `N<q≤r`. The diagonal `q=r` must remain. Then reindex `F.card` by the GPF stage `r`; no `n−1` omission or extra exponent hit is permitted.

## The actual strict target

The existing `TrackC.StrictCapacityAt M N` is `T₁<A.card+T₂`. Its equivalence to a Goldbach pair is already compiled, so the owner classification is a structural bridge and **cannot itself prove** that inequality. The strongest simple candidate `T₁<A.card` held in the uploaded finite run for all `M=3..10000`; the minimum observed gap was 1 and the maximum observed `T₁/A.card` was `0.625` (at `M=163`). A uniform proof would require a phase-sensitive bound on **prime sources** in the physical window. The raw number `n` of semiprimes owned by `P_n` is too large to provide that bound without filters. If the stronger first-moment bound cannot be proved, use the exact `T₂` correction through `TrackC.CapacityBounds`.

The research question to isolate is: **Can the disjoint LPF owner cells of semiprime complements saturate every base-safe prime source in the physical interval?** A proposed answer must supply a uniform arithmetic inequality, not merely an exact owner reindex or a CRT count over a full period.

## Local Lean check

Keep the Lean file and the runner in the same directory. The runner records hashes, Lean output, and exit status under `trackc_runs`; it does not edit the kernel source.

```bash
bash run_trackc_first_owner_2026-09-27.sh ~/Fork/FiberSpace-Sept26_TrackC_v1
```

Use the actual local path to the v1 checkout if it differs. This environment has no `lake` toolchain, so the new theorem proofs are **drafts awaiting your Lean compile result**. Inspect the logged `#print axioms` results after a successful check. The existing versioned exact-target module and its earlier successful `lake lean` run are separate from the unchanged installed v1 source.
