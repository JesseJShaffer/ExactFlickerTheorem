# Step 5: exact filtered tail intersections

Target: compiled Step 4 module inside `FiberSpace-Sept26_V2`.

The source-prime tail family has at most two zero-fiber hits per point
when `2M < (N+1)^3`. Step 5 restricts each fiber to `baseSafeSources M N`
and proves that restriction preserves this depth bound. It defines
the first and second intersection sums of that **filtered** family:

```text
K₁(A) = ∑ first-order filtered intersections
K₂(A) = ∑ pairwise filtered intersections.
```

The main proposed Lean theorem is the exact cardinal identity

```text
|freshTailBlocked M N| = K₁(A) − K₂(A)
```

in integer cardinalities under the cube cutoff. The proof uses the
kernel's generic Bonferroni sandwich, the filtered multiplicity bound,
and vanishing of third and fourth intersections. It creates no new
axioms and does not use a density assumption. **The new file has not
yet been compiled on the local V2 toolchain.**

This theorem is a filtered version of the kernel's existing unfiltered
tail `T1−T2` identity. The filter is essential: a tail hit already
blocked by a base fiber cannot consume fresh capacity.

The next small Lean lemma identifies `K₁(A)` with Step 3's
`freshTailFirstMoment`, which sums the cardinalities of the filtered
individual fibers. It amounts to enumerating the one-element
subsets in the generic first intersection sum. After that,
Step 4's abstract excess `R = firstMoment − freshTailBlocked.card`
equals `K₂(A)` under the cutoff. The audited finite ledger found
this equality at all 9,998 midpoints `M=3..10000`; the Lean
identification remains to be compiled.

## Local check

Place the versioned Lean source and runner together; run them against
the local V2 checkout:

```bash
bash run_mur_step5_filtered_intersections_2026-09-26.sh ~/Fork/FiberSpaceA
```

The runner backs up Step 4, installs Step 5 at the same Lean module
name, and writes a hash, compiler output, and exit status to
`step5_runs`. Review `#print axioms` for the new exact identity.

The remaining research estimate must compare the independent
base-safe source population against the exact filtered tail union.
Counting the full-integer orbit at frequency `1/q` does not by itself
bound hits among prime sources.
