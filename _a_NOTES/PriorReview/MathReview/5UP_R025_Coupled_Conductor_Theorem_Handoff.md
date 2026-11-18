# R025 — Signed squarefree-conductor source/cofactor discrepancy

**Date:** October 24, 2026. **Parent:** R024 canonical, SHA-256 `1f0474c08bb21fbf0ffc409a076d24f1431b97f84144436da79fbe04620e2033`. **Status:** derived universal finite arithmetic; direct independent audits; Lean source staged/uncompiled; all-even strict margin remains open.

## 1. Physical populations and normalizations

Set `E=2M≥6`, `z=⌊E^(1/3)⌋`, and `R_E={r odd prime:3≤r≤z,r∤E}` with `W*=ΠR_E`. The unscreened source pool `A` comprises odd primes `z<a≤M`. The unscreened upper rough-semiprime pool `B` comprises the **integers** `b=pq` where prime `z<p≤q`, `M≤pq≤E−3`, counted once with square p=q allowed. Each complementary lower position `x=E−b` lies on the same odd physical grid.

For each squarefree `d|W*`, let `A_d=# {a∈A : d | E−a}`, `B_d=# {b∈B : d | E−b}`. For r|E, both pools consist of units modulo r, hence those r-events never obstruct either endpoint; only `R_E` appears in these conductor populations.

The full R020C prime-self corrections are `s` (small lower prime-source rows) and `u` (small complementary lower prime in an upper rough-semiprime row). Keep these separate from the unscreened core. Prime-pair membership of `(a,E−a)` is never queried by the certificate provider.

## 2. New elementary theorem: signed cutoff and one-sided tail

Möbius inversion over the squarefree active wheel gives

`core = Σ_{d|W*} μ(d)(A_d−B_d)`, `S−U=core+s−u=PP−SS≤G(E)`.

For arbitrary `D≥0` define

`V_D=Σ_{d|W*,d≤D} μ(d)(A_d−B_d)`;

`H_D=Σ_{d>D, μ(d)=−1} A_d + Σ_{d>D,μ(d)=+1} B_d`.

Since every `A_d,B_d≥0`, the uncounted high-conductor signed contribution is at least `−H_D`. Therefore

`L25(E,D)=V_D−H_D+s−u ≤ S−U ≤ G(E)`.

A strictly positive L25 for a **particular target** is a valid arithmetic Goldbach certificate. The inputs are source primes, upper semiprime factors, congruence occupancy, and prime-self positions; the upper endpoint paired with a source is never prime-tested.

**Monotonicity, exact increments:** If a squarefree occupied conductor `d>1` moves from above to below the cutoff, L25 gains `A_d` when μ(d)=+1, and `B_d` when μ(d)=−1; at d=1 it gains `A_1`. Every gain is nonnegative. The complete cutoff `D≥E−z−1` gives exact `L25=S−U`. Define `D_cert(E)` as the least positive cutoff with L25>0 when it exists; this is distinct from K_min (Goldbach witness radius).

## 3. The physical conductor frontier

For every upper rough semiprime, `x=E−b∈[3,M]`; consequently `B_d=0` for `d>M`. For a lower source a, `E−a∈[M,E−z−1]`. If `d>M` and `d | E−a`, the quotient `(E−a)/d` is the sole positive integer below two, namely 1. Hence `a=E−d` and `A_d∈{0,1}`. The entire high `d>M` sector has a source-only, at-most-one-candidate geometry.

These restrictions are universal and preserve the exact odd phase. They can be paired with interval-indexed prime progression bounds without invoking Goldbach primality of a complementary endpoint.

## 4. Exact conductor-centered coupled phase identity

Let `α_D=Σ_{d|W*, d≤D} μ(d)/φ(d)` (with **all** squarefree active products, including unoccupied moduli), `α=Σ_{d|W*}μ(d)/φ(d)`, `P=|A|`, `T=|B|`. Define `ε_D=V_D−α_D(P−T)` and `ε=core−α(P−T)`.

Then exactly

`ε=ε_D+R_D−(α−α_D)(P−T)`, where `R_D=Σ_{d>D}μ(d)(A_d−B_d)≥−H_D`.

Thus the **one-sided discrepancy bound**

`ε≥ε_D−H_D−(α−α_D)(P−T)`

holds for every even E and every D. Adding the main term α(P−T) and self corrections reproduces precisely L25. The derivation uses rational identities; no phase independence or growing-modulus prime equidistribution is assumed.

## 5. Audits and quantitative examples

Primary: 216 targets through E=10,000,002, 1,484 conductor cutoffs, 1,450 positive cutoff certificates. At `D=z²`, 211/216 positive; at `D=max(1,⌊M/16⌋)`, 216/216 positive. Independent direct-SPF scan: 61 even targets through E=6,006,002, 412 matching conductor bounds, with correct self-prime and complete-source capacity populations. Centered identity: 28 exact-rational tests over 14 targets. Discrete first-positive threshold: 216/216 audited.

At E=1,000,000: z=100, S=8824, U=5030, exact S−U=3794. L25(D=10000)=978; L25(D=31250)=2163; `D_cert=5133`. At E=6,006,002, `D_cert=127463` and `L25(D=z²=32761)=−12098`, despite exact S−U=13749; at `D=M/16=187687` the certified bound is +2417. Retain this as a failure case for the universal policy `D=z²`.

## 6. R026 route to an all-even theorem

Prove an explicit conductor cutoff function `D(E)` together with independent lower bounds for `V_D` and upper bounds for `H_D` such that

`V_{D(E)}−H_{D(E)}+s−u > 0`

uniformly for sufficiently large even E. A conductor choice `D=E^θ` below the large-modulus range is attractive for the prime-in-progressions input, but the finite R025 thresholds are not an infinite growth theorem; they vary significantly by E. The high-conductor charge must be controlled from actual physical prime and semiprime progressions without assuming prime-source uniformity in every growing modulus. Preserve the R020C positive main term and one-sided ε budget when choosing a method.

Native Lean integration tasks: exact squarefree Mobius finite sieve, integer sign-tail inequality, monotonic cutoff, physical singleton, prime-self guards, actual BC15/BC16 carrier injection and host axiom audit. `5UP_R025_Squarefree_Conductor_Adapter_Draft.lean` is staged; compile only on the pinned host, with run budget ≤570 seconds and memory <8 GiB. No previous Drive file or source theorem is to be overwritten.
