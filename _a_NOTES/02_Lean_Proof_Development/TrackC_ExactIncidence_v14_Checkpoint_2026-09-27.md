# Track C: exact physical coset incidence

The submitted v13a manifest reports `second_strike_compile_status=0` and
identical root-module hashes before and after. The v13a log lists only
`[propext, choice, Quot.sound]` for both second-strike theorems.

The next module, `TrackC_ExactPhysicalCosetIncidence_2026-09-27.lean`, is
**awaiting a Lean build**. It records the following finite identities for
`M≥3`, `N≥2`, `2*M<(N+1)^3`. Write `F` for the fresh losses, `A` for the
base-safe sources, `G` for the Goldbach sources, `S` for the physical
window stages, `C_r` for their actual prime-source cosets, and `H` for
`freshTailLPFSquareOverlap M N`.

1. A fresh loss has coset multiplicity
   `1 + (if p∈H then 1 else 0)`. The semiprime square case has one
   distinct factor stage.
2. Summing over the physical stage and the fresh-source coordinates in
   either order gives `Σ_(r∈S)|C_r| = |F| + |H|`.
3. Together with the compiled partition `|A|=|G|+|F|`, the proposed
   strict summed-capacity inequality is equivalent to `|H|<|G|`.

The third point is an exact reduction, not an independent strict bound.
The next mathematical task is a bound on the physical second-strike
population relative to the candidate population that does not use
Goldbach existence as an assumption. If such a bound fails for some
midpoints, this equivalence identifies the failure cleanly rather than
concealing it in a generic capacity certificate.

Extract the v14 `.lean` and `.sh` together into the script directory,
then run:

```bash
bash run_trackc_exact_incidence_v14_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The runner imports the successful v13a, v12, and v11 staged modules;
it records a new `exact_incidence-build.log` and `manifest.txt` without
altering the root module. Its shell workflow was checked locally; no
Lean compiler is installed in this workspace.
