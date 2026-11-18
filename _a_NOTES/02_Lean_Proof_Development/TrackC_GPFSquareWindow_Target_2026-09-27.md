# Track C: GPF square window

## Confirmed v7 build

The submitted `trackc-gpf-coset-v7-20260927T102152Z` manifest reports status
zero for the base, first owner, semiprime, canonical owner, GPF fibers, and
coset bridge. The baseline SHA-256 was the same before and after. Both new
logs list only `propext`, `choice`, and `Quot.sound` (some signature theorems
need fewer). This validates those finite Lean statements against the user's
kernel; it does not establish an unconditional Goldbach proof.

## The next physical restriction

Let `E=2*M` and let `p≤M` be a base-safe prime source whose complement
`y=E-p` is a fresh composite loss. Under `E<(N+1)^3`, the existing canonical
semiprime theorem gives `y=q*r` with primes `N<q≤r`. Since `p≤M`, we have
`M≤y≤r²`. The previous cofactor bound gives `(N+1)*r≤E`.

Thus the GPF owner lies in the finite window

`W(M,N) = {prime r>N : M≤r² and (N+1)*r≤2*M}`.

This is a necessary owner range, not a claim that each prime in the range
owns a loss. The GPF fibers remain disjoint, and their exact sum equals the
number of fresh losses. A countercase forces the target-dependent cosets

`C_r = {p∈baseSafeSources(M,N) : p mod r = (2*M) mod r}`

for `r∈W(M,N)` to cover all base-safe sources. An uncovered source gives a
Goldbach pair. A separate sufficient capacity target is

`sum_{r∈W(M,N)} |C_r| < |baseSafeSources(M,N)|`.

The capacity inequality has not been established in general; overlapping
cosets may make this sum much larger than the union. The uncovered-source
form is the more precise local placement goal. Whole-period CRT counts do
not establish placement inside the source interval.

## Build

Unpack the companion bundle into one directory and run:

```bash
bash run_trackc_gpf_window_v8_2026-09-27.sh ~/Fork/FiberSpaceTrackC/
```

Inspect `gpf_window-build.log` and `manifest.txt` in the printed run
directory. The new square-window module is a draft until that build passes.
