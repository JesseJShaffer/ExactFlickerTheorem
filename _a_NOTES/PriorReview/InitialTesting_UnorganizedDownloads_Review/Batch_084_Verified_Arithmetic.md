# Batch 084 — Verified Arithmetic: Ray Kinematics, Cube-Depth Survivors, MUR Mirror Geometry and Parity Mass

**Archive track:** `ProjectReview/InitialTesting_UnorganizedDownloads_Review`; sources are original, read-only copies.  **Batch sequence:** 084, continuing 076–083.

## Executive findings

- **New exact countercases for a historical universal hypothesis:** `N=50` gives `R_α=5^{-2α}>0`; `N=286` gives `R_α=11^{-2α}>0` for every real `α>0`, under the cube-depth survivor and geometric-owner definitions. This refines the research toward the positive-contamination-subtracted critical gap `D_α`.
- **Exact, universally quantified core:** prime-ray equations, mirror-phase collapse, CRT full-period local counts, cube-depth `Ω≤2` classification, LPF-owned capacity partition, dual-extremal finite-set correspondence, and the MUR incidence–redundancy identity.
- **Independent checks:** 2,540,362 primary + 453,330 secondary = **2,993,692 PASS**. Primary scanned all **2,498** even targets `6≤N≤5,000` and their **1,561,250** physical positions; secondary used an independent trial-division oracle through `N=1000`, exact fractions, and CRT checks.
- **Scope/compilation:** the source documents include theorem statements, conceptual discussions, partial Lean implementations and historical reports; this batch independently verifies mathematical statements and programmatic arithmetic, while the receiving V69 kernel remains subject to its own Lean build/axiom scan.

## 1. The exact physical mathematical objects

For even `N≥6`, let `M=N/2` and `A_N={a odd : 3≤a≤M}`. Its size is `floor((M−1)/2)`. Each `a` pairs with `b=N−a`; it determines one unordered pair, and the midpoint radius is `R=M−a`.

For prime `p`, the **divisibility ray** consists of integer multiples of `p`, with geometric carrier `R_p(t)=(pt,p,t)`, while the **canonical LPF layer** includes composites `n=p t` whose least prime factor is `p`. The latter begins at `p²` and is pairwise disjoint across generators.

For the cube-depth cutoff `z=ceil(N^(1/3))`, define `S_z(N)⊆A_N` by removing every `a` where some odd prime `p≤z` properly divides `a` or `N−a`; self-division by `p` is retained as prime behavior. Every surviving endpoint is prime (`Ω=1`) or semiprime (`Ω=2`).

Let `M11,M12,M21,M22` be geometric weighted masses over PP, PS, SP, SS species, with `owner(prime)=1`, `owner(composite)=lpf(composite)`, and `w=(owner(a)owner(b))^{-α}`, `α>0`. Then
`L_α = M11 − M12 − M21 + M22`, `G=M11`, `R_α=M22−M12−M21`, and `D_α=L_α−M22=G−M12−M21`. The implication `D_α>0 ⇒ G>0` is exact.

## 2. New finite counterexample certificate — N=50

- `N=50`, `z=ceil(cuberoot 50)=4`; only odd generator is `p=3`.
- The physical candidate domain has 12 odd lower endpoints `3,5,...,25`. Prime–prime survivors: `(3,47),(7,43),(13,37),(19,31)`; semiprime–semiprime survivor `(25,25)`; there are zero mixed survivors.
- Since `25=5²`, its weight is `(5·5)^{-α}=5^{-2α}`. Therefore `R_α(50)=5^{-2α}>0` for **every** `α>0`; at `α=1`, the value is the exact rational `1/25`.
- The endpoint `(3,47)` is prime–prime and must survive: the raw congruence `3|3` is a prime self-hit, corrected by strict proper divisibility.

## 3. Second finite counterexample certificate — N=286

- `N=286`, `z=7`; odd generator set `{3,5,7}`. The only SS survivor is `(143,143)` with `143=11·13`. No PS or SP survivors occur.
- With geometric owner 11 on both endpoints, `R_α(286)=11^{-2α}>0` for **every** `α>0`. At `α=1`, the exact rational is `1/121`. Twelve prime–prime pairs also survive.
- These two countercases refine the source-proposed *Geometric Residual Negativity Conjecture*. The retained, arithmetically valid certificate is the critical gap `D_α>0`, or the equivalent independent capacity bound.

## 4. Universal identities and V69 capacity transfer

**Correlated CRT:** for odd prime `p`, let `ν_p(N)=1` if `p|N` and 2 otherwise. Then `#raw_survivor_residues(p)=p−ν_p(N)` and, over a complete odd primorial wheel `W=∏p`, `#raw_survivor_residues(W)=∏_p(p−ν_p(N))`. Distinguish these complete-wheel counts from proper-divisor obstruction counts on the finite candidate interval.

**First-owner/capacity:** every cube-depth survivor has exactly one species in PP/PS/SP/SS. Denoting unweighted survivors by `T`, composites by `C` and Goldbach pairs by `G`, `T=G+C`. The same-carrier strict inequality `C<T` is equivalent to `G>0`. A sharper, *independently established* upper bound `C≤C*<T` suffices.

**Parity gap:** `D_α=G−M12−M21`, and every mixed composite owner exceeds `z`; thus `M12+M21≤z^{-α}C` and `D_α≥T−(1+z^{-α})C`. A proved placement-sensitive lower bound for `T` and upper bound for `C` can turn this into a proof-producing inequality.

**MUR incidence:** define `m(a)` as the number of distinct odd prime generators that properly obstruct at least one endpoint, `I=Σm(a)` and `R=Σ_{m(a)>0}(m(a)−1)`. Then `A+R=G+I` for every finite physical target domain. Map zero-obstruction `a` to `(N−a,a)` to bridge MUR and the dual-extremal formulation.

**Mirror extremal:** the ordered pair gap `N−2a` is strictly decreasing in `a` over `A_N`, so all minimum/maximum extrema of the inhabited Goldbach set exist by finite-set order theory. The diagonal `a=M` has radius 0 when it is admissible.

## 5. Reconciliation with historical source content

**Source statements:** the September 3 `Goldbach_Cube_Depth_Ray_Survival_Research_Summary` distinguishes exact identities, prior empirical runs, the original signed-mass logical issue, the corrected `D_α`, and placement-sensitive analytical goals. The seven `Synergies` revisions supply Python experiments and evolving draft Lean snippets, including a proposed universal `R_α≤0` target. The two exact residual counterexamples above are **new findings of this batch**, derived from those precise definitions.

**MUR revisions:** `Claud-Formulating MUR Postulate-r1` formulates a conditional mirror-closure verification rule with seam hypotheses; `r2` corrects census/window scope and midpoint-band normalization; `r3` identifies dual extremal witnesses as finite-set consequences of an existing Goldbach witness and specifies the exact `a↦(N−a,a)` map.

**Historical Lean status:** the project progress checkpoint includes drafted `sorry`/conditional declarations; this register treats them as dependencies. No receiving-kernel `lake build` was performed in this archive review.

## 6. Numbered mathematical findings (source-linked)

### PR-084-001 — Exact geometric carrier
**Class:** `PROVED`. **Original sources:** `S01,S12`.  For each prime p, R_p(t)=(pt,p,t) has derivative (p,0,1), second derivative zero, and speed sqrt(p²+1) when t is real multiplier-time.

### PR-084-002 — Complementary ray angles
**Class:** `PROVED`. **Original sources:** `S01,S12`.  Angle from X-axis α_p=atan(1/p); from Z-axis θ_p=atan(p); α_p+θ_p=π/2. Projection conventions are distinguished.

### PR-084-003 — Arithmetic wavelength/flux dictionary
**Class:** `PROVED`. **Original sources:** `S01,S12,S14`.  For divisibility hits, wavelength λ_p=p, frequency f_p=1/p, angular frequency ω_p=2π/p; v_x f_p=1 and v_x ω_p=2π.

### PR-084-004 — Carrier versus occupancy
**Class:** `PROVED`. **Original sources:** `S01,S12,S14`.  The entire carrier x=pt includes all real t, integer t selects divisibility points, and LPF-owned composite points require t≥p and all prime factors of t≥p.

### PR-084-005 — Proper endpoint versus raw strike
**Class:** `PROVED`. **Original sources:** `S03,S12,S14`.  If a=p, then p|a is a raw modular hit, while its strict composite-obstruction predicate p|a∧p<a is false; a second endpoint may remain properly obstructed.

### PR-084-006 — Prime-square launch law
**Class:** `PROVED`. **Original sources:** `S01,S12,S14`.  For prime p, the first composite with lpf(n)=p is p². Raw divisor rays can meet composites before p² with another LPF.

### PR-084-007 — Inverse-plane seam
**Class:** `PROVED`. **Original sources:** `S12,S13`.  U(n)=(n,lpf(n),n/lpf(n)) and I(n) swaps the last coordinates. For n≥2 their equality occurs exactly at prime squares.

### PR-084-008 — Normalized factor law
**Class:** `PROVED`. **Original sources:** `S12,S14`.  u(n)=log lpf(n)/log n, v(n)=log(n/lpf(n))/log n gives u+v=1 for n≥2, separating primes, prime squares and other composites.

### PR-084-009 — MUR mirror phase
**Class:** `PROVED`. **Original sources:** `S01,S12,S14`.  For even N and candidate a, N−a≡N−a (mod p) and forbidden residues are 0,N mod p; they coalesce iff p|N.

### PR-084-010 — CRT local count
**Class:** `PROVED`. **Original sources:** `S02,S12,S14`.  For each odd prime p, ν_p(N)=1 when p|N and 2 otherwise; exactly p−ν_p(N) residue classes survive the raw paired divisibility test.

### PR-084-011 — Full-period CRT product
**Class:** `PROVED`. **Original sources:** `S02,S12,S14`.  Across a complete odd-primorial period P(z), raw paired survivors count ∏_{3≤p≤z}(p−ν_p(N)); physical truncated intervals require placement corrections.

### PR-084-012 — Angular exclusive flux
**Class:** `DEFINITION`. **Original sources:** `S03,S12,S14`.  Assign each candidate first to its least striking prime and weight exclusive strikes by atan(1/p), providing an ordered, disjoint diagnostic.

### PR-084-013 — Angular-flux implementation adjustment
**Class:** `CORRECTION`. **Original sources:** `S03,S12,S14`.  The early flux script marks a%p=0 or (N−a)%p=0, including equality a=p. For physical composite coverage use proper strikes and preserve distinct raw data.

### PR-084-014 — Paired carrier size
**Class:** `PROVED`. **Original sources:** `S12,S14,S17`.  For even N≥6, A_N={odd a:3≤a≤N/2}, cardinal floor((N/2−1)/2). Mirror involution determines unordered pairs.

### PR-084-015 — Cube threshold defined exactly
**Class:** `PROVED`. **Original sources:** `S04,S14`.  Choose z=ceil(N^(1/3)) in integer arithmetic, so z³≥N and (z−1)³<N. This handles perfect cubes without floating-point drift.

### PR-084-016 — Cube-depth arithmetic classification
**Class:** `PROVED`. **Original sources:** `S02,S04,S14`.  A component m>1 with m≤N and all proper prime factors >z is prime or semiprime (Ω(m) in {1,2}), because any three prime factors >z give m>z³≥N.

### PR-084-017 — Four-species decomposition
**Class:** `PROVED`. **Original sources:** `S04,S14`.  On the cube-safe physical survivor carrier: T=PP+PS+SP+SS. Only PP counts Goldbach pairs.

### PR-084-018 — Canonical false-owner ledger
**Class:** `PROVED`. **Original sources:** `S02,S04,S14`.  Assign a false pair to the LPF of its left composite endpoint, if present; otherwise to its right composite endpoint. This is a unique proper composite owner.

### PR-084-019 — Capacity bridge
**Class:** `PROVED`. **Original sources:** `S02,S04,S14`.  For the same cube-depth carrier, T(N)=G(N)+C(N); G>0 iff T>C. This is a cardinal identity valid for every even N≥6.

### PR-084-020 — Raw signed parity charges
**Class:** `PROVED`. **Original sources:** `S05,S14`.  χ(m)=(-1)^Ω(m) yields signs PP:+, PS:−, SP:−, SS:+ on the cube-depth partition.

### PR-084-021 — Unit-line owner normalisation
**Class:** `CORRECTION`. **Original sources:** `S05,S08,S14`.  For geometric weights set owner(prime)=1; retain true least prime factors for arithmetic ownership. This repairs the historic weighted-mass implementation mismatch.

### PR-084-022 — Weighted mass partition
**Class:** `PROVED`. **Original sources:** `S05,S06,S07,S08,S14`.  For α>0, L_α=M11−M12−M21+M22; M11 equals the count G of prime-prime witnesses.

### PR-084-023 — Residual mass
**Class:** `PROVED`. **Original sources:** `S07,S08,S14`.  R_α=L_α−G=M22−M12−M21. Its sign is a substantive quantitative condition, separate from the exact identity.

### PR-084-024 — Exact N=50 residual exception
**Class:** `NEW_FINITE_COUNTEREXAMPLE`. **Original sources:** `S08,S14`.  At N=50,z=4 the only composite cube-depth survivor is 25+25 and there are zero mixed survivors; hence R_α(50)=5^(−2α)>0 for every α>0.

### PR-084-025 — Exact N=286 residual exception
**Class:** `NEW_FINITE_COUNTEREXAMPLE`. **Original sources:** `S08,S14`.  At N=286,z=7 the only composite survivor is 143+143, with 143=11·13, and zero mixed survivors; R_α(286)=11^(−2α)>0 for every α>0.

### PR-084-026 — Corrected critical parity gap
**Class:** `PROVED`. **Original sources:** `S07,S08,S14`.  D_α=L_α−M22=M11−M12−M21. D_α>0 implies G≥1 because M12,M21≥0.

### PR-084-027 — Critical gap monotonicity
**Class:** `PROVED`. **Original sources:** `S07,S14`.  For fixed N and β≥α>0, D_β≥D_α because mixed geometric weights are positive and decrease with exponent.

### PR-084-028 — Capacity route into parity gap
**Class:** `PROVED`. **Original sources:** `S07,S14`.  Mixed mass ≤ z^(−α) C and G=T−C, giving D_α≥T−(1+z^(−α))C; an independent lower bound for T and upper bound for C supplies a strict certificate.

### PR-084-029 — Positive signed mass criterion revised
**Class:** `CORRECTION`. **Original sources:** `S05,S06,S14`.  Positive L_α includes PP and SS positive species. The correction isolates SS explicitly in D_α or supplies an independent residual bound.

### PR-084-030 — Historical finite UPRST census
**Class:** `SOURCE_REPORTED_FINITE`. **Original sources:** `S04,S14`.  The September 3 summary reports 4,998 targets through N=10,000 with conserved four-species, LPF ownership, and Goldbach PP identities.

### PR-084-031 — Historical critical-gap survey
**Class:** `SOURCE_REPORTED_FINITE`. **Original sources:** `S07,S14`.  The summary reports α=0.5 positive critical gaps for even N through 100,000 and a progression to 1,000,000 in steps of 100; the review retains the experimental scope.

### PR-084-032 — Monte Carlo large-target checkpoint
**Class:** `SOURCE_REPORTED_EMPIRICAL`. **Original sources:** `S09,S10,S11`.  The historical prose reports a million-sample large-N weighted residual experiment. Statistical receipts and exact integer statements are indexed separately.

### PR-084-033 — Dual-extremal midpoint map
**Class:** `PROVED`. **Original sources:** `S15,S18`.  Every unordered Goldbach pair p≥q≥3 of N corresponds to q∈A_N with p=N−q, and half-gap R=(p−q)/2=N/2−q.

### PR-084-034 — Extremal monotonicity
**Class:** `PROVED`. **Original sources:** `S15,S18`.  The pair gap N−2q is strictly decreasing as the lower prime q increases. Extrema exist constructively whenever the finite Goldbach set is inhabited.

### PR-084-035 — Dual-extremal existence dependency
**Class:** `DEPENDENCY`. **Original sources:** `S15,S18`.  Universal existence of dual extremal witnesses is equivalent to universal Goldbach existence; derivation of extremal structure uses one existing witness.

### PR-084-036 — MUR closure operator
**Class:** `CONDITIONAL_ABSTRACT_THEOREM`. **Original sources:** `S16`.  For involution σ, M(S)=S∪σ(S) is extensive, monotone, idempotent. Verification transfer V(M(S))↔V(S) uses explicit mirror-invariance and seam predicates.

### PR-084-037 — MUR obstruction multiplicity
**Class:** `PROVED`. **Original sources:** `S17,S18`.  Define the distinct set of odd primes properly dividing either paired endpoint; multiplicity zero iff both endpoints prime on A_N.

### PR-084-038 — MUR redundancy census
**Class:** `PROVED`. **Original sources:** `S17,S18`.  Let A be candidates, G zero-multiplicity candidates, I=sum of multiplicities, R=sum(m−1) over obstructed points. Then A+R=G+I.

### PR-084-039 — MUR radial bijection
**Class:** `PROVED`. **Original sources:** `S17,S18`.  The map a↦(N−a,a) identifies MUR zero-obstruction candidate offsets with extremal Goldbach pairs, preserving the gap transform N−2a.

### PR-084-040 — Window and census separation
**Class:** `REVIEW_CORRECTION`. **Original sources:** `S17`.  The C1–C5 full-carrier census and C6–C9 midpoint/window certificate modes use different data and requirements; finite window certificates need explicit interval endpoints.

### PR-084-041 — Historical midpoint-band normalization
**Class:** `SOURCE_REPORTED_DEFECT`. **Original sources:** `S17`.  The r2 review records a factor-of-two inconsistency between the intended δ=c log²(t)/(2𝔖(t)) and a script using c log²(t)/𝔖(t).

### PR-084-042 — Square-root cutoff and physical endpoint
**Class:** `PROVED`. **Original sources:** `S12,S14,S17`.  For any composite endpoint m, lpf(m)²≤m, so generator primes at most floor sqrt(m) suffice to detect every composite endpoint.

### PR-084-043 — CRT full wheel versus physical carrier
**Class:** `REVIEW_CORRECTION`. **Original sources:** `S03,S14,S17`.  Full-period modular survivor densities count congruence classes. The finite odd half-domain uses quotient/remainder placement and prime-equality properness corrections.

### PR-084-044 — Lean source acceptance protocol
**Class:** `DEPENDENCY`. **Original sources:** `S05,S15,S17,S18,S20`.  Explicit source annotations separate exact arithmetic, source-reported Lean builds, conditional statements, axioms, and drafted sorry terms; receiving-kernel validation is a separate audit.

### PR-084-045 — Cross-track V69 closure interface
**Class:** `SYNTHESIS`. **Original sources:** `S14,S17,S18,S19,S20`.  Transfer the physical T=G+C and MUR A+R=G+I identities to the same carrier; construct an independent strict upper bound C*<T, or directly G=A−C*+slack with proved nonnegative slack.

### PR-084-046 — Finite countercase priority
**Class:** `RECOMMENDATION`. **Original sources:** `S08,S14,S18`.  Regress N=50 and N=286 for every future parity-residual candidate; retain the mixed/SS ledgers and the exact proper-strike semantics.

### PR-084-047 — Ray-compression β diagnostic
**Class:** `DEFINITION`. **Original sources:** `S04,S14`.  For a semiprime n=rq with primes r≤q, β=log(r)/log(q)∈(0,1]. Its distribution measures factor shape; a uniform pair-coverage estimate requires additional inequalities.

### PR-084-048 — Root-of-unity projector
**Class:** `PROVED`. **Original sources:** `S01,S12,S14`.  For prime p, 1_{p|n}=(1/p)∑_{j=0}^{p−1} exp(2πijn/p). This encodes exact modular phase without changing the proper-divisor rule.

### PR-084-049 — Primer singular-series enhancement
**Class:** `PROVED`. **Original sources:** `S02,S12,S14`.  For odd p|N, the raw-paired local survival p−1 instead of p−2 yields enhancement (p−1)/(p−2); a full-period quantity is exact for a fixed prime set.

## 7. Independent audit totals

| Audit | Oracle and coverage | Individual checks | Failures |
|---|---|---:|---:|
| Primary | SPF-based exact arithmetic, all even N=6..5000 | 2,540,362 | 0 |
| Secondary | Independent trial-division, all even N=6..1000, rational masses | 453,330 | 0 |
| **Combined** | Distinct source-code algorithms | **2,993,692** | **0** |

Primary checks, by category:
- `cube_cutoff`: 2,498
- `mirror_involution`: 1,561,250
- `no_small_proper_factor`: 232,448
- `cube_omega_bound`: 232,448
- `cube_prime_semiprime`: 232,448
- `unit_prime_iff`: 127,622
- `domain_card`: 2,498
- `survivor_partition`: 2,498
- `owner_capacity`: 2,498
- `goldbach_exact`: 2,498
- `MUR_census`: 2,498
- `forbidden_residues`: 11,444
- `local_CRT`: 11,444
- `local_factor`: 11,444
- `unique_proper_owner`: 104,826

Secondary checks, by category:
- `trial_factor_product`: 322,624
- `midpoint_symmetry`: 62,250
- `rough_omega`: 13,801
- `primary_secondary_agreement`: 2,490
- `goldbach_witness_bijection`: 498
- `residual_mass_identity`: 498
- `raw_vs_proper`: 1,356
- `raw_endpoint_exception`: 1,356
- `obstruction_owner_first`: 48,449
- `CRT_full_period_product`: 4
- `residual_example_recovered`: 4

Selected physical-domain census:

| N | z | Candidate positions | PP | PS | SP | SS | Blocked |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| 50 | 4 | 12 | 4 | 0 | 0 | 1 | 7 |
| 76 | 5 | 18 | 5 | 0 | 0 | 0 | 13 |
| 98 | 5 | 24 | 3 | 0 | 1 | 1 | 19 |
| 210 | 6 | 52 | 19 | 0 | 5 | 3 | 25 |
| 212 | 6 | 52 | 6 | 1 | 3 | 1 | 41 |
| 992 | 10 | 247 | 13 | 7 | 12 | 3 | 212 |
| 5000 | 18 | 1249 | 76 | 22 | 38 | 9 | 1104 |

## 8. Original-source chain of custody

All sources retain their original Google Drive file IDs, lengths, and SHA-256 digests. The 2 DOCX ray-kinematics occurrences are byte-identical, so document content is counted once for deduplicated-source interpretation. Both PDF versions are distinct originals.

| Ref | Original source | Bytes | SHA-256 first 16 | Original Drive link |
|---|---|---:|---|---|
| S01 | `Synergies in 3D Number Line Search.md` | 7,406 | `5a8e4c1760a19429` | [Source](https://drive.google.com/file/d/1huI0KKDwokZ9VEv6zjVaIz2w88EiMse6/view) |
| S02 | `Synergies in 3D Number Line Search (1).md` | 6,786 | `b6afde27f6e9ac84` | [Source](https://drive.google.com/file/d/1vF1ORjUVB5V0dHmH1n9L3p7kmNzzcqFd/view) |
| S03 | `Synergies in 3D Number Line Search (2).md` | 5,988 | `36d9f3d17ae644c0` | [Source](https://drive.google.com/file/d/1WRwldhJ0hOSFNbcY_KWc_39fA928uqJr/view) |
| S04 | `Synergies in 3D Number Line Search (3).md` | 5,944 | `68355888c7a0e5d5` | [Source](https://drive.google.com/file/d/14Ypv0lVATHfTExfzJRzG8U-VJqrfl6Kj/view) |
| S05 | `Synergies in 3D Number Line Search (4).md` | 5,076 | `2fe7c1ff5c461e8d` | [Source](https://drive.google.com/file/d/1AMg37ofczU7s3OgSBkqoe33d4_DLsd6T/view) |
| S06 | `Synergies in 3D Number Line Search (5).md` | 4,735 | `9ee25ebc515aa90d` | [Source](https://drive.google.com/file/d/1UD-rmmpnRM6ZL8noctdgRVVrQrifUffQ/view) |
| S07 | `Synergies in 3D Number Line Search (6).md` | 3,119 | `ce31939b50b84705` | [Source](https://drive.google.com/file/d/10OEGND7L9vBLCyI3Qavibg2iR9hE9x3C/view) |
| S08 | `Synergies in 3D Number Line Search (7).md` | 5,914 | `20fef79bbdcdac63` | [Source](https://drive.google.com/file/d/11tLtAoOrAmsSvqCsIjUmZ0_xCRClBpg6/view) |
| S09 | `Synergies in 3D Number Line Search.txt` | 5,038 | `c4ba6436489c5fbd` | [Source](https://drive.google.com/file/d/1asE3Jz_9k_Meq60MiU8v6aD3O2EFInhM/view) |
| S10 | `Synergies in 3D Number Line Search.pdf` | 35,891 | `789d026901e32446` | [Source](https://drive.google.com/file/d/1Imoes_nIge9MWfKxKM4ROw3e4vP7TkVC/view) |
| S11 | `Synergies in 3D Number Line Search (1).pdf` | 34,699 | `caaa314d3d22a34b` | [Source](https://drive.google.com/file/d/1XPYtQmpUV-B1VQ67Oftl5bsmEtOVhouO/view) |
| S12 | `Unit_Procession_Ray_Kinematics_and_Goldbach_Survival_Conjecture.docx` | 50,101 | `fbc62b0cdb17ddcb` | [Source](https://drive.google.com/file/d/1Qx_jQ0UdCYBPNyCrXkbuo-OKfJA4TG2k/view) |
| S13 | `Unit_Procession_Ray_Kinematics_and_Goldbach_Survival_Conjecture (1).docx` | 50,101 | `fbc62b0cdb17ddcb` | [Source](https://drive.google.com/file/d/1vT3shd9u_li9q9emcoBbD3ZhZsNmYZbq/view) |
| S14 | `Goldbach_Cube_Depth_Ray_Survival_Research_Summary_2026-09-03.docx` | 46,757 | `c2367f30dea48db9` | [Source](https://drive.google.com/file/d/1Y8IWT3VzCLEmbzNrIdqBw0I3tM19Ycqe/view) |
| S15 | `Unified_MidpointResidual_DualExtremal_Postulate.docx` | 41,249 | `cd479a44ab75fbe5` | [Source](https://drive.google.com/file/d/1cUtauS33OwSo1g1Xa4zp4t7UZGWuTtFi/view) |
| S16 | `Claud-Formulating MUR Postulate-r1.txt` | 6,329 | `061a314829e5ba58` | [Source](https://drive.google.com/file/d/1Lo3_opPf2EVGepzRdqC9TOg918ksD5Rr/view) |
| S17 | `Claud-Formulating MUR Postulate-r2.txt` | 14,296 | `64512a5612efc25e` | [Source](https://drive.google.com/file/d/1P_lshvndgpPX226N3OQ3wMSuwa4s1aVK/view) |
| S18 | `Claud-Formulating MUR Postulate-r3.txt` | 8,771 | `e03e61768fa2853e` | [Source](https://drive.google.com/file/d/1KIZ9IeT353LUsmoJ0yO34vbmQltmgmWS/view) |
| S19 | `Project progress check.md` | 6,156 | `3897721030cb2b55` | [Source](https://drive.google.com/file/d/1wTs4tF_-5RA5jV5XidmNy2y-6cOgVhNn/view) |
| S20 | `Project progress check-4.txt.md` | 31,465 | `037dd839c6af536b` | [Source](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view) |

## 9. Recommended Lean import / closure sequence

1. **Definitions:** `RayCarrier`, `ProperPairedObstruction`, `GoldbachOddHalfDomain`, `CubeDepth`, `StrictCubeSurvivors`. Preserve raw-vs-proper semantics as separate functions.
2. **Finite partition:** prove `cube_survivor_species_partition`, `cube_false_owner_disjoint`, `cube_survivors_eq_PP_add_false`, and identify PP with `UnitProgression.goldbachSet` on the same half-domain.
3. **Signed mass:** formalize `weighted_species_identity`, `residual_at_50_pos`, `residual_at_286_pos` (exact rational for α=1), `critical_gap_pos_implies_goldbach`, and `critical_gap_capacity_lower_bound`.
4. **MUR bridge:** prove `m_zero_iff_both_prime`, `mur_obstruction_redundancy_identity`, and the `dual_extremal_finite_bijection`; treat diagonal midpoint explicitly.
5. **Physical closure:** connect V69 Track C/BC/F to the exact physical survivor `T` and a **separately proved** bound `C≤C*<T`; alternatively use a signed discrepancy bound strict relative to the CRT main term. Any intermediate theorem must preserve the exact generator cutoff and target carrier.
6. **Verification discipline:** build in the receiving kernel with source-level `sorry`/`axiom` checks, `#print axioms` on exported theorems, and independent certificate rechecks. Honor ≤8 GiB memory, ≤6 cores, ≤570-second segment workloads.

## 10. Archival status

- Numbered findings: **49**; reviewed source occurrences: **20**; distinct source content SHA-256 values: **19**.
- Proven universal statements are distinguished from historical finite empirical runs, newly checked counterexamples, proposed analytical envelopes, and sourced Lean snippets.
- Original folders and files were accessed read-only. The report and audit ZIP are newly versioned artifacts under the dedicated ProjectReview archive.
