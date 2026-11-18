# R024 — Sixfold Prime-Source CRT and Coupled Interval Capacity

**Parent**: R023 canonical SHA-256 `972fe324a4d5a4b158a3dfeec84cf977558505deb1d971ebd13088c7e9674962`.

**Evidence classes:** the algebraic finite-set and CRT identities below hold for every admissible even `E`; the finite numerical audits verify selected bounded targets; prime number theorem (PNT) and inherited R020C rough-semiprime asymptotic yield the unfiltered limiting coefficient; the signed coupled phase discrepancy and all-even Goldbach closure remain open; Lean adapter staged/uncompiled.

## 1. Keep the three physical populations distinct

Fix `E=2M≥6`, `z=floor(cuberoot E)`, and the active odd primes `R_E(z)={r≤z:r prime, r ∤ E}`. The R020C *unscreened* prime pool `A` is the lower odd primes `z<a≤M`. The source population `S` counts lower primes whose complementary `E−a` has no proper odd prime divisor `≤z`, retaining the separate small-prime source-self set `s`. The capacity `U` counts upper rough semiprimes `b=pq`, `z<p≤q`, `M≤b≤E−3`, whose complementary lower `x=E−b` passes the proper-base screen, including the lower prime-self correction `u`.

R019C gives `S−U=PP−SS≤PP=G(E)`. The source-sixfold error in R021 is an obstruction correction on **unscreened lower primes A** and should be counted before applying the source screen: a row contributing to it has a small-prime obstruction in its upper endpoint and accordingly is generally absent from S.

## 2. Exact sixfold source CRT progression

Take six distinct `r_i∈R_E(z)` and `d=∏ r_i`. For an unscreened source prime `z<a≤M`, sixfold incidence means `d | (E−a)`. Since E is even and d odd, `a=E−k*d` is odd iff k odd; exact physical inequalities give

`ceil(M/d) ≤ k ≤ floor((E−z−1)/d)`, with k positive odd.

The set of admissible k is one arithmetic progression with step two. The corresponding a values are uniquely physical; deduplicate across six-subsets D, then certify that a is prime by a lower-source-only trial/sieve test. For every such certified a let `m=m_E(a)=#{r∈R_E(z):r|(E−a)}`. It contributes exactly `binom(m−1,5)` to the source sixfold loss `L_A`. Choosing a finite restricted event-prime cutoff K≤z yields a subset of certified a, hence a nonnegative monotone lower credit

`0≤L_A,K(E)≤L_A(E)`, and `K1≤K2 => L_A,K1≤L_A,K2`.

With all active primes selected (`K=z`) the CRT construction covers every m≥6 source and gives **exact** L_A. The source-prime certification is independent of primality of `E−a` and is an arithmetic census, not a distribution theorem for every even target.

The R023 signed exchange formula is `S−U=C23+L_A`. Thus

`C24(E,K):=C23(E)+L_A,K(E)≤S−U≤G(E)`.

Where a parent `C23` is unavailable, a source-loss count alone is **not** a complete certificate. The 113 inherited R021/R023 baselines have `L_A=0`, so their C24 equals C23. The larger six stress targets have positive source credits but the R023 checkpoint does not include a certified C23 for them; they remain source-population/upper-capacity test targets.

## 3. Source sixfold single-slot stopping rule

An odd k progression has spacing 2d. Its admissible a interval `(z,M]` has span `<M−z`; therefore if `2d≥ M−z−1`, the progression has at most one admissible odd source candidate (a conservative sufficient inequality). The least six distinct active odd primes have product at least `3·5·7·11·13·17=255255`. For every even `E≤1021020`, `M≤510510`, `z≥2`, and `M−z−1<510510=2·255255`. Hence any nonempty sixfold source CRT progression has **at most one** physical odd a. This is a universal arithmetic theorem for the stated bounded range, distinct from the older `L_A=0` result through `E≤255255`.

An upper for `L_A` is available from raw source CRT slot counts: `L_A≤Σ_D slots_D` (the sixth binomial moment), or more sharply after deduplicating a and applying the same multiplicity conversion used in R023. Large-modulus cells can be certified by testing a single candidate and its source-prime predicate.

## 4. Partial source lower versus full cofactor capacity

For a fixed `0≤τ<1`, define `S_τ` as the set of valid prime source rows `a≥max(3,ceil(τ M))` with proper small-prime screening on `E−a`. Then `S_τ⊆S` and the **entire** upper-semiprime capacity U is kept unchanged. Consequently

`C24,τ(E):=|S_τ(E)|−|U(E)|≤S(E)−U(E)≤G(E)`.

This is an all-E conditional Goldbach certificate: if C24,τ>0 for a specified target, Goldbach holds there. It never checks whether the paired upper endpoint of a source prime is itself prime. The 14 selected targets from E=10000 through 10000002 are all positive at τ=1/4 and τ=1/3. At τ=2/5, 9/14 are positive, and at τ=1/2, none of the 14 is positive. These are **finite** results.

The independent SPF oracle reconstructs the full PP/PS/SP/SS species populations, verifies 98 cutoff configurations and verifies all 14 exact sixfold source error counts at the same targets. Pair primality is used only in the secondary audit.

## 5. Sharp unfiltered asymptotic cutoff

For every fixed 0<τ<1, z=E^(1/3)+O(1) and M=E/2, PNT gives

`P_τ=#{prime a: max(z,ceil(τM))≤a≤M}=(1−τ+o(1))*M/log(E)`.

The inherited R020C theorem gives for the full unscreened rough-semiprime pool

`T(E,z)=(log(2)+o(1))*M/log(E)`.

Therefore

`P_τ−T=(1−τ−log(2)+o(1))*M/log(E)`.

The threshold is `τ_*=1−log(2)≈0.3068528194400547`. At τ=1/4 the unfiltered coefficient is `3/4−log(2)≈0.05685281944>0`; at τ=1/3 it is `2/3−log(2)≈−0.02648051389<0`. Thus τ=1/3 has an eventually **negative unscreened leading difference** even though the sampled finite screened certificates are positive. This establishes a limitation of that particular main-term strategy, not of Goldbach.

R020C's common CRT residue factor has uniform lower asymptotic `α(E,z)≥(6*C2*exp(−γ)+o(1))/log(E)`. For τ=1/4, the corresponding **positive** uniform lower coefficient of `α(Pτ−T)` is `≈0.1264363886*M/log(E)^2`, versus `≈0.68241756*M/log(E)^2` for the full source. The latter has much more analytic slack. Neither controls the coupled phase discrepancy by itself.

Define the source-interval coupled discrepancy (prime-self boundaries kept separately)

`ε_τ(E)=[S_τ−αP_τ]−[U_0−αT]`.

Then `S_τ−U=α(P_τ−T)+ε_τ−u` once τM>z. The R024 universal strict-margin obligation is a target-uniform lower bound on ε_τ with total negative error smaller than the positive main term; for full-source work, use R020C's larger coefficient and source-self corrections. No such uniform discrepancy estimate was proved in this batch.

## 6. Native Lean and integrity

Stage Mathlib-only definitions and simple source CRT/parity lemmas; use H5 exact physical window and BC15/BC16 source-first-owner carrier only with explicitly proved bridges. The source-sixfold pop lives in the **pre-screened source-prime pool**, not in the screened source S. The distinct cubic cofactor wheel is unchanged. Compile on pinned host and audit `#print axioms`; the current runtime has no Lean/lake compiler. No original kernel/Drive files are modified.

**Next work R025:** quantitatively bound the coupled conductor-dependent ε(E) for full-source α(P−T) with error coefficient strictly below 0.68241756 (plus small self terms), or prove another independent positive all-even signed margin. Prioritize high-modulus and small-conductor decomposition and actual source-prime distribution, not exact cofactor census alone.
