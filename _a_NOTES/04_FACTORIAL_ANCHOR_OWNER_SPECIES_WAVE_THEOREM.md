# CatalanRefocus — Branch 02: anchored sieve ownership × Exact Species × native wave

Date: 2026-10-18. Additive derivation. Primary mechanism: factorial anchoring, prime ownership, finite exact species and quotient-wave/shear. CRT is not used. This is mathematical analysis; no Lean kernel compilation is claimed.

## A. Governing distinction and definitions

Let `m>=2`, `B=m!`, `W=∏_{p≤m, p prime}p`, and `r=next_prime(m)` (the least prime strictly greater than m). Consider the *positive prefix* `I(B,L)={B+s:1≤s≤L}`, `L>=1`. Define the earlier-prime physical strike condition `q|n` AND `n≥q²`. Define the newly activated first-owner r-strike by

```
New_r(B,L) = {n=B+s in I: r|n, n≥r², gcd(s,W)=1}.
```

**Theorem B02.1 — native anchor reduction.** As `W|B`, for each prime `q≤m`, `q|n iff q|s`; hence `gcd(n,W)=gcd(s,W)`. Since r is the *next* prime, there are no intermediate primes. Therefore `New_r` is EXACTLY `{n in I: n composite and LPF(n)=r}`. The threshold `n≥r²` removes the exceptional prime `n=r` and is automatic for any composite with least prime r. If r is not the next prime or the old sieve alphabet is incomplete, this equivalence must NOT be claimed: only first ownership relative to the chosen sieve is valid.

**Theorem B02.2 — exact r-adic offsets.** As `r ∤ B`, there is a unique `s_e∈{1,...,r^e−1}` such that `B+s_e≡0 (mod r^e)`; explicitly `s_e=(-B) mod r^e`. Then

```
{s ∈ [1,L] : r^e | (B+s)} = {s_e + k r^e : k>=0, s_e + k r^e≤L}.
C_e = max(0,1+floor((L-s_e)/r^e))
    = floor((B+L)/r^e)-floor(B/r^e).
```

Moreover `s_(e+1)=s_e+t_e r^e` for `t_e∈{0,...,r−1}`, so `s_e` is nondecreasing. **The first e with s_e>L terminates all larger powers locally.** This may happen earlier than `r^e>B+L` and requires NO globally chosen exponent cutoff. Merely knowing `r^e>L` is not sufficient: there may still be one hit.

**Exact worked example (the local-power issue in miniature).** Set `m=5`, so `B=120`, `W=30`, `r=7`; take `L=250`. For `e=2`, the first `r²=49` offset is `s₂=27` (`B+s₂=147`), which has earlier prime owner 3 and is therefore **not** a new-owner-7 strike. The five `7²`-multiple offsets in the prefix are `27,76,125,174,223`; only `s=223` survives the old-owner filter. This survivor is `B+223=343=7³`, a **cube-correction** species, not an exact-exponent-two square species. Indeed `s₃=(-120) mod 343=223`, even though `7³=343>L=250`. Hence the heuristic `r^e>L ⇒ no interference` is false, while the exact offset law retains the event. This is a concrete, reproducible separation of exponent species, earlier-owner blocking, and the physical prefix.

**Theorem B02.3 — earliest-owner exponent populations.** Let `K_e` count offsets in `New_r` divisible by `r^e`; then `K_(e+1)≤K_e`, and the number of first-owner roots with **exact** exponent `v_r(n)=e` is `K_e−K_(e+1)`. `K_e` can be evaluated from `s_e+k r^e` with the older-owner gcd and square-activation check applied; no factorization of the cofactor is necessary. This partitions the owner-prime exponent as:

```
e = 1            -> singleton r, no owner square blocks, no owner cube correction
e = 2k, k>=1     -> exactly k owner square blocks, no owner cube correction
e = 2k+3, k>=0   -> exactly k owner square blocks, one owner cube correction
```

These are species of **the owner prime r**. The complete Exact Species of n also depend on the cofactor's prime exponents. They are not inferred merely from the r-adic classification.

## B. Exact physical Dirichlet/cofactor identity (no factorization oracle needed)

Every n in `New_r` factors uniquely as `n=r^e a` with e>=1, `gcd(a,r)=1`, `gcd(a,W)=1`; require `r^e a≥r²`. Conversely each such pair in `(B,B+L]` is in `New_r`. Put `z_r=chi4(r)/r²` and let

```
A_e(B,L;r)={a≥1 : gcd(a,rW)=1, B<r^e a≤B+L, r^e a≥r²}.
```

Then the **exact physical first-owner Catalan contribution** is

```
C_new(B,L;r)= Σ_{n∈New_r} chi4(n)/n²
              = Σ_{e≥1} z_r^e Σ_{a∈A_e} chi4(a)/a².
```

The outer sum is finite **by B02.2**. This is not a full finite-alphabet Euler factor and its cofactor sets depend on e. For `r≡3 (mod 4)`, `z_r<0` and adjacent exponent parities flip signs for a fixed cofactor. **Do not cancel geometric series across varying A_e without proving the physical placements match.**

For each e, cofactor a lies in the exact integer interval

```
floor(B/r^e)+1 ≤ a ≤ floor((B+L)/r^e),
```

with the stated roughness and activation conditions. This is the direct bounded-exponent mechanism the original project sought: higher powers leave local interference exactly when their first offset exceeds L. Full Catalan's constant is still defined by an infinite series; the *local physical population* is finite.

**Important prime-creep distinction.** If a new largest prime r is ADDED TO AN ALLOWED SMOOTH ALPHABET P, roots newly admitted are `r^e a` with prime factors of a in old P, so r is GPF. If r is ADDED TO THE SIEVE, new FIRST-owner composites require a to have no prime factor below r, so r is LPF. These are distinct operations and must not be equated. The physical theorem concerns the latter, the Euler `Δ_rΦ=(L_r−1)Φ_P` concerns the former.

## C. Coefficientwise Exact Species and PIE

For each n (when its complete factorization has been verified), write `n=R S² C³` with singleton count `ω(R)`, actual square count `Ω(S)`, cube-correction prime count `ω(C)` and Boolean `C>1`. Define the complete contribution polynomial

```
F_new(u,v,w,t) = Σ_{n∈New_r} chi4(n)/n² *
                   u^ω(R) v^Ω(S) w^ω(C) t^(#positive-even-exponent primes).
```

This is finite and coefficientwise exact. The same finite positions admit signed PIE over the old prime strikes and a disjoint first-owner partition. Filtering by Exact Species commutes with these finite sum identities because each n has one unique prime-exponent map. An OR bitmask alone is insufficient for square counts.

**Not claimed:** the full n-species from owner r exponent alone, or a new identity peculiar to Catalan's constant. The algebra remains valid for any completely multiplicative weight `χ`; the distinctive χ4 information is the sign alternation at primes `r≡3 mod 4` and the comparison of those signed contributions with unsigned strikes under the SAME physical placement constraints.

## D. Exact native quotient-wave and shear transport

For host `N≥1`, define `c_N(n)=floor(N/n)−floor(N/(n+1))`, a nonnegative integer; don't replace it by a 0/1 flag in dense regions. A position `n` is occupied at quotient level n iff `c_N(n)>0`. For fixed `New_r`, define

```
Q_new(N)=(1/N) Σ_(n∈New_r) chi4(n)*(n+1)/n * c_N(n)
        = Σ_(n∈New_r) [chi4(n)/n²] * rho_N(n),
rho_N(n) = n*(n+1)*c_N(n)/N.
```

For an integer shear `δ≥0`, the unnormalized mass `T_N=N Q_new(N)` obeys the **exact crossing-flux law**

```
T_(N+δ) − T_N
 = Σ_(n∈New_r) [chi4(n)*(n+1)/n]
       * ( count{j≥1: N<j*n≤N+δ}
           −count{j≥1: N<j*(n+1)≤N+δ} ).
```

This is obtained directly from native integer quotient waves, not CRT. It localizes *all changes* to the entry and exit ray crossings `jn` and `j(n+1)`; it is not a statistical assertion or a prime gap theorem. For `N=B²`, every `n=B+s>B` lies above the sparse threshold `H_N=max{h:h(h+1)≤N}`, so `c_N(n)∈{0,1}`. This makes `B²` a natural exact square-boundary probe for the factorial prefix, without assuming any special signed cancellation. If `New_r` or I change with N, a separate entry/exit term must be included; the displayed theorem keeps the physical root set fixed.

## E. Discovery discriminators and formalization gates

1. **Local exclusion:** For a specified (m,L), determine e at which `s_e>L` and certify all higher new-prime powers absent. Contrast with the unjustified heuristic `r^e>L`.
2. **Complete species:** Compare owner-exponent-only buckets with verified full `R,S,C` species, and report incomplete cofactor factorization explicitly as unresolved, never prime.
3. **Weighted vs unweighted:** At the SAME positions compare `#New_r`, signed `Σchi4(n)/n²`, unsigned `Σ1/n²`, and wave `Q_new(N)`, not different or event-enriched catalogs.
4. **Character-specific claim:** Find a nontrivial relation that fails or changes under the trivial character; a coefficientwise PIE equality alone is general and is not evidence for Catalan-specific prime behavior.
5. **Lean:** Candidate proof order `factorial_old_prime_iff_offset`, `new_prime_first_owner_iff`, `power_offset_monotone`, `local_power_vanish`, `first_owner_cofactor_bijection`, `wave_crossing_flux`, and only then `species_weighted_PIE`. Check actual v71c declarations before integration. No kernel compilations have occurred for this branch.

No research-scale run was performed when preparing this theorem document. The local code is instrumentation for the director to explore this exact statement; it does not establish a new global prime distribution theorem or Goldbach proof.
