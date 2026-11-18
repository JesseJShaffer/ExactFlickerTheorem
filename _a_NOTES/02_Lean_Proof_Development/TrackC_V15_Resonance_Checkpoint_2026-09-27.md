# Track C V15: resonant prime-source stage

## Compiled baseline and exact result

The supplied V14 build log reports success with standard Lean axioms only,
and its manifest gives an unchanged root-module hash. V14 proves

`Σ_(r∈S) |C_r| = |F| + |H|` and `|A| = |F| + |G|`,

where `S` is the physical stage window, `C_r` its actual base-safe
prime-source coset, `F` the fresh composite losses, `H` their second
distinct physical strikes, `A` the base-safe sources, and `G` the
Goldbach sources. Thus the proposed strict incidence budget is exactly
`|H| < |G|`. V14 does not prove that strict inequality.

## New arithmetic bound

The V15 module proves, for any `r∈S` with `r∣2M`,

`C_r = A ∩ {r}` and hence `|C_r| ≤ 1`.

Indeed the coset equation gives `p % r = (2M) % r = 0` for a prime
source `p`; since `r>1`, this forces `p=r`. When `r∤2M`, a source in
`C_r` cannot equal `r`.

Consequently, with `B_r = 1` for resonant stages and `B_r = |C_r|`
otherwise, `Σ|C_r| ≤ Σ B_r`. A strict `Σ B_r < |A|` would yield a
Goldbach source through the existing capacity theorem. **V15 does not
assert this strict inequality.** Assigning one to an empty resonant
coset can make this budget larger than the exact incidence sum.

| Even target | Active cutoff `N` | Resonant stages `r∈S, r∣2M` | Their coset sizes |
| ---: | ---: | :--- | :--- |
| 30 | 3 | `{5}` | `{5: 1}` |
| 58 | 3 | none | — |
| 210 | 5 | none | — |
| 512 | 8 | none | — |
| 542 | 8 | none | — |

For `M=3..1000`, an independent finite script checked 352 resonant and
15,417 nonresonant physical stage instances against the stated
identities, with zero mismatches. This checks the arithmetic and does
not replace Lean compilation or a uniform Goldbach proof.

The zero-resonance targets remain decisive: on a power of two the
resonance discount is absent, so the V15 capacity sum equals the V14
coset sum. A future proof must control the actual placement of
base-safe prime sources in nonresonant stages, especially in the
physical interval. Full wheel averages do not imply the needed
short-interval bound.

## Build

Place the `.lean` and `.sh` files beside the earlier Track C scripts,
then run in that directory:

```bash
bash run_trackc_resonance_v15_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the successfully compiled V14 stage and its
dependencies, writes `resonance-build.log` and `manifest.txt` to a new
`trackc_runs/trackc-resonance-v15-*` directory, and leaves the root
module untouched. Its shell syntax has been checked here. No Lean
compiler is present in this workspace, so the V15 theorem proofs await
your local build result. Review the compile status and `#print axioms`
lines before treating this stage as a kernel result.
