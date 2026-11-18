# Track C V16: prime-cofactor target

## Accepted V15a result

The supplied V15a manifest reports `resonance_compile_status=0`, a
staged source hash matching the delivered V15a source, and identical
root-module hashes before and after the run. All five printed V15a
theorems list only `[propext, choice, Quot.sound]`; the earlier V15
`sorryAx` failure is resolved.

## V16 statement

For `M≥3`, `N≥2`, `2M<(N+1)^3`, and any physical window prime stage
`r`, V16 aims to prove the exact equivalence

`p∈C_r ↔ p∈A ∧ ∃q, Prime(q) ∧ N<q ∧ 2M=p+r*q`,

where `A` is the base-safe prime-source set. It then shows that such a
cofactor satisfies `M≤r*q` and `r*q+2≤2M`. The prime square case
`r=q` is included. This places both primality conditions and the
physical interval in the same affine equation.

This is an exact reparametrization of a stage coset, not an estimate of
the number of affine prime solutions. A source-aware bound on the
nonresonant stage costs is still the mathematical target. For
zero-resonance targets, V15a's stage budget is the same as the exact
V14 coset incidence; no wheel-average argument supplies the needed
strict local inequality.

## Checks and build

The shell runner passes `bash -n`. A bounded direct arithmetic check
over `M=3..500` compared the coset condition and prime-cofactor
condition at 146,847 source-stage instances, with zero mismatches.
This is a finite diagnostic; V16 has not been compiled in Lean here.

Extract the `.lean` and `.sh` beside the other Track C scripts and run:

```bash
bash run_trackc_prime_cofactor_v16_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the successful V15a and earlier compiled modules,
writes `prime_cofactor-build.log` and `manifest.txt` under a new run
directory, and leaves the root module unchanged. Confirm a zero
compile status and the two printed axiom lists before using V16 as a
kernel theorem.
