# Track C: exact physical coset audit

## Verified checkpoint

The submitted v10 manifest reports zero compile status for all eight
staged modules and identical baseline SHA-256 before and after. The
horizontal-signature axioms are the ordinary Lean kernel axioms shown
in its build log; `sorryAx` is absent.

## Why the coset cover needs an independent estimate

Let `E=2*M`, `N≥2`, and `E<(N+1)^3`. Write `A` for
`baseSafeSources M N`, `F` for `freshTailBlocked M N`, and `C_r` for
`gpfCosetSources M N r`, indexed by `freshTailWindowGPFStages M N`.
The v11 module states and proves in Lean syntax, pending a local build,

`F = union_{r in window} C_r`.

For the reverse inclusion, a stage `r` satisfies `(N+1)*r≤2*M`.
Since `N≥2`, `r<M`. If a base-safe prime source `p≤M` lies in `C_r`,
then `r` divides its complement `E-p≥M>r`; that complement is composite.
The forward inclusion follows from its canonical GPF owner under the
cube cutoff.

Thus the union is a precise encoding of fresh losses. Merely proving
that the union is smaller than `A` is the same local existence problem
as proving a Goldbach source. The sum of coset cardinalities is a
different, potentially useful sufficient target because it counts
overlaps. With a fresh complement `q*r`, `N<q≤r`, the GPF `r` contributes
one incidence; its LPF `q` contributes a second exactly when `q<r`
and `M≤q²`. A square contributes once. This suggests the next exact
Lean identity:

`sum_{s in window} |C_s| = |F| + |{p in F : q(p)<r(p) and M≤q(p)²}|`.

Using `|A|=|G|+|F|`, the strict summed-capacity condition becomes
`overlap_count < |G|`. This is stronger than Goldbach nonemptiness and
must be supported by an independent placement estimate. We should not
substitute a complete primorial-period density for that physical count.

## Build

```bash
bash run_trackc_coset_exactness_v11_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

Inspect `coset_exactness-build.log` and `manifest.txt` in the printed
run directory. No sliding-branch capacity changes are included.
