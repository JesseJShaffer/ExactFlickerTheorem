# Track C checkpoint: the September 27 v2 kernel

The uploaded `FiberSpace-Sept27_TrackC_v2` contains the nine staged v11 Lean
sources, their `.olean` files, and a manifest with compile status zero for
every stage. Its `freshTail_eq_window_coset_union` build log lists only
`propext`, `choice`, and `Quot.sound`. The original project root module is
separate from the staged Track C files.

Let `E=2*M`, `N≥2`, `E<(N+1)^3`, `A=baseSafeSources M N`,
`F=freshTailBlocked M N`, and `G=goldbachSet M`. Let `C_r` denote the
base-safe prime sources in the physical window whose residue equals `E % r`.
The compiled v11 theorem gives `F=⋃ C_r` and the base module gives
`|A|=|G|+|F|`. Therefore a strict bound on the *union* is already
equivalent to the desired local Goldbach pair; that bound cannot be supplied
by the identity itself.

## The new overlap object

For a fresh loss `p`, the reflected complement is a canonical semiprime
`E-p=q*t`, where `N<q≤t` are prime. A physical stage `r` hits `p` if and
only if `r=q` or `r=t`. When `q=t`, there is one distinct hit; when `q<t`,
the LPF contributes a second hit precisely if its stage is in the physical
window. In this setup that second-stage condition reduces to `M≤q²`.

Define `H` as the number of fresh losses with `q<t` and `M≤q²`. Then the
exact finite incidence identity to formalize next is

`Σ_(r in physical window) |C_r| = |F| + H`.

Consequently the strict summed-capacity target is `H<|G|`. This is a
*stronger* claim than `G` being nonempty. It still needs an independent
placement or counting argument; the union identity and CRT periodicity
do not prove it.

The companion Lean module `TrackC_PhysicalCosetOverlap_2026-09-27.lean`
states the exact two-factor coset membership theorem and its two-distinct-
stage overlap consequence. It is a **candidate stage awaiting the user's
Lean build**; it is not reported as compiled. The v12 runner imports the
successfully compiled v11 stage into a separate run folder and records the
new build result without modifying the root module.

## Bounded audit

The Python audit computes the exact sets and counts at every midpoint
`3≤M≤10,000`, checking the direct coset union and direct incidence sum
independently at 41 sampled midpoints. The local run completed in 6.65
seconds: 9,998 midpoints, zero discrepancies in the sampled direct checks,
zero nonstrict summed-capacity cases, and minimum strict gap 1. For `M=9`,
`|A|=3`, `|G|=2`, `|F|=1`, `H=1`, and the coset incidence sum is 2. For
`M=10,000`, the respective counts are `357, 231, 126, 20, 146`.

The audit is finite evidence about the proposed inequality, not a proof
for every midpoint. The existing semiprime theorem justifies its factor
classification under the selected cube cutoff; the Lean overlap stage
checks the exact prime-label formulation in the kernel.

## Run the next Lean stage

Put the `.lean` and `.sh` files together, then run:

```bash
bash run_trackc_coset_overlap_v12_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

The printed run folder contains `overlap-build.log` and `manifest.txt`.
If compilation succeeds, the next proof should connect the stage-label
lemma to the exact incidence identity above. The independent mathematical
task after that is an upper bound on `H` relative to the Goldbach source
population that does not assume a Goldbach pair.
