# Track C V26 — cofactor residue bridge

Date: 2026-09-28. Baseline: FiberSpace-Sept28_TrackC_v5 plus compiled V25.

## Confirmed V25 checkpoint

The supplied run `trackc-source-overcount-v25-20260928T124953Z` reports:

- `source_overcount_compile_status=0`
- `source_overcount_axiom_check_status=0`
- Eleven theorem reports, all with `[propext, choice, Quot.sound]`.
- Identical baseline hashes before and after the run.
- Staged source SHA-256 matching the V25 file delivered in this conversation.

This establishes the V25 exact overcount decomposition and two-semiprime
characterization in your local kernel. The package retains copies of the supplied
V25 log and manifest as evidence.

## Run V26

Extract the package with the Lean file and runner together, then run:

```bash
bash run_trackc_cofactor_residue_v26_2026-09-28.sh ~/Fork/FiberSpaceTrackC/
```

The runner stages a new `trackc-cofactor-residue-v26-...` directory alongside
the successful V25 stage. It searches `trackc_runs` and
`step2_runs/trackc_runs`, checks the V25 compile/axiom statuses, and resolves
dependencies from its manifest. No `rg` installation is needed.

Return `cofactor_residue-build.log` and `manifest.txt`. Seven theorem reports
are expected. V26 is a draft awaiting local Lean compilation; Lean/Lake is
unavailable in the assistant environment.

## Mathematical content

For the exact physical equation `E=2*M=p+q*r`, take a base prime `s<=N`.
Since the complement factors are prime with `N<q<=r`, r is invertible modulo s.
The module proves the exact strike relation

```text
s divides p  iff  q = E * r⁻¹ in ZMod s.
```

It then expresses `sourceSmallPrimeClear N p` as follows, over only base primes
that do not divide E:

```text
q != E * r⁻¹ (mod s)  OR  E = s + q*r.
```

The second branch is the essential prime-source exception `p=s`. Base primes
dividing E are already harmless to the source, by V25's shielded-stage lemma.
Composite overcount sources cannot use the exception, so they must avoid the
forbidden residue outright.

The new `sourcePhasePhysicalMultipliers` retains all of these conditions:

- Both q and r prime.
- `N<q<=r`, including q=r.
- `M<=q*r<=2*M-2`.
- The exact phase predicate with the source-prime exception.

The file proves this finite set equals the V21 physical multiplier set at L=N.
Its sum therefore equals `freshTail.card + sourceOvercountCard`, by V25.
There is no averaging over a full primorial period and no assertion that
prime multipliers themselves are periodic.

## Printed checks

1. `prime_cofactor_cast_ne_zero`
2. `source_zero_iff_cofactor_phase_of_inverse`
3. `source_dvd_iff_cofactor_inverse_phase`
4. `source_clear_iff_unshielded_cofactor_phases`
5. `physical_multipliers_eq_phase_physical`
6. `source_overcount_avoids_unshielded_phase`
7. `source_phase_sum_eq_freshTail_add_overcount`

## Validation boundary and next task

Bash syntax and runner fixtures were checked: relocated dependencies, a
simulated compiler failure, a simulated `sorryAx` result, and refusal to use a
V25 stage lacking successful axiom checks. These are runner checks, not Lean
compilation. The proof uses the Mathlib ZMod cast/divisibility interface and
field inversion for prime moduli; local compilation checks compatibility with
your pinned toolchain and Mathlib version.

Once V26 compiles, the remaining task is to bound these prime multipliers in
their actual intervals, retaining the phase and endpoint correction. Full-wheel
cardinality alone does not provide that interval estimate. The strict target
remains `U_N < A`; V25 gives the exact diagnostic identity `U_N+G=A+B`.
