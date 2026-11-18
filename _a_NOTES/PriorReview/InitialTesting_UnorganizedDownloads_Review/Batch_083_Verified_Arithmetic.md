# Batch 083 — Verified Arithmetic: Historic Lean Sieve Formalization, Square-Shell Ownership, and Physical Goldbach Transport

**Archive sequence:** Batch 083, dedicated Initial Testing / Unorganized Downloads review.  **Source occurrences:** 19; **numbered findings:** 49; **independent finite checks:** 3,067,740 (primary 2,960,318; secondary 107,422); **failures:** 0.

## Executive mathematical findings

1. **Universal structural identity:** square shell `[k²,(k+1)²)` has `2k+1` integer cells, and the composite cells partition exactly by their canonical least prime factor. The correct first-owner multiplier range is `ceil(k²/p) ≤ z ≤ floor(((k+1)²−1)/p)` with `minFac(z)≥p`.
2. **Two separate physical carriers recovered:** the early Python iterator used `[k+2, 2k+1]`, which contains exactly `k` integers, while the theorem source uses the square shell, which contains `2k+1` integers. A carrier-consistent density is necessary for quantitative theorem transport.
3. **Exact occupancy counterexamples:** `k=2` has `3/5` composites; `k=50` has `90/101`; `k=100` has `178/201`. The historic proposal `ρ(k)<1/2` for all square shells is replaced by a source-consistent actual count or another independently bounded capacity quantity.
4. **Exact cofactor counterexample:** `10153=11×13×71` occurs in shell `k=100`; LPF owner `11>√100` has composite `z=923`. The correct `z is prime` lemma requires its `z≤k` assumption or a revised regime partition.
5. **Quantitative reconstruction at `k=100`:** exact dense first owners `155`, exact later owners `23`, composite total `178`; the historical raw bilinear ceiling `127` overcounts later-owner composites by `104`. A placement- and cofactor-sensitive envelope is the next constructive object.
6. **Goldbach closure linkage:** physical paired-CRT roots are `±M (mod p)` with one-root resonance when `p|M`. Exact physical placement and proper self-divisor rules supply the appropriate inputs to V69 `qFloor`, `jFloor`, `bCap` and its strict all-target certificate.

## Scope and verification standard

This report preserves original mathematical notation and distinguishes: **UNIVERSAL** algebraic theorems valid for every admissible integer; **FINITE VERIFIED** results checked directly; **SOURCE REPORTED** historical producer and Lean claims; **SOURCE HYPOTHESIS** proposed estimates; and **CONDITIONAL CLOSURE** theorem implications with explicitly stated arithmetic inputs. Historical source material was accessed read-only. The primary audit uses a dedicated SPF array, the secondary uses trial division and a separate residue-count implementation. Its checks are finite statements; the algebraic proofs of universal facts are stated in the records below.

## Primary exact identities and proof sketches

For `k≥2`, `S_k={n∈ℕ:k²≤n<(k+1)²}`. By subtraction `|S_k|=2k+1`. For composite `n=pz` with canonical LPF `p`, `z≥p` and `p²≤n`; since `n<(k+1)²`, `p≤k`. Every composite has exactly one such `p`, so the slices are disjoint and their total is the actual composite count.

For each generator `p`, division by `p` yields the exact multiplier interval `z_min=(k²+p−1)//p` and `z_max=((k+1)²−1)//p`. The canonical owner condition requires `minFac(z)≥p`. This gives a concrete, exact, all-`k` first-owner count. Counting its members with a broad interval-length bound creates a separate numerical envelope to be validated.

For the paired Goldbach carrier at even `E=2M≥6`, use odd `x` with `3≤x≤M`, `y=2M−x`. For odd prime `p`, local obstructing classes in the offset variable are `R≡M` and `R≡−M (mod p)`. There are `p−1` allowed classes if `p|M`, and `p−2` otherwise. CRT gives a product on a *full modulus period*; a clipped physical interval adds translated prefix counts and proper-prime endpoint corrections.

For a finite target-specific candidate set `C` containing the actual prime-pair set `F`, define `D=C\F`. Then `C=D⊔F`, hence `|C|=|D|+|F|` and `|D|<|C|⇒|F|>0`. To apply this to Goldbach, the set `F` must use the correct primality predicate and the bound must hold for every required target.

## Source custody register

| Ref | Original source and revision | Drive link | Drive size (B) | Local review SHA-256 |
|---|---|---|---:|---|
| S01 | FormalizingPrimeSieves.txt | [Original](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view) | 85,651 | `9a4522e2af6ee6e1` |
| S02 | Formalizing prime sieves in LEAN.md | [Original](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view) | 8,435 | `266c706f9cb84b3f` |
| S03 | Formalizing prime sieves in LEAN (1).md | [Original](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view) | 7,621 | `fc95ed2b3bf31175` |
| S04 | Formalizing prime sieves in LEAN (2).md | [Original](https://drive.google.com/file/d/1R9T4N98TUJkm9ESRUSTgLL4E6PkNpo2q/view) | 6,464 | `d47424a1b76d544d` |
| S05 | Formalizing prime sieves in LEAN (3).md | [Original](https://drive.google.com/file/d/1nZ9l3Qe8E_mwiCegDItVK1CxuqyLpvUK/view) | 4,166 | `60b41249f259182e` |
| S06 | Formalizing prime sieves in LEAN (4).md | [Original](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view) | 6,918 | `791adf11952eb3d6` |
| S07 | Formalizing prime sieves in LEAN (5).md | [Original](https://drive.google.com/file/d/1NTkqbL8nAC-mAt3O86O1VnK08ltU9M_S/view) | 6,239 | `6ee9dabb4b462ef5` |
| S08 | Formalizing prime sieves in LEAN (6).md | [Original](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view) | 5,075 | `c1a44f075045c900` |
| S09 | Formalizing prime sieves in LEAN (7).md | [Original](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view) | 5,262 | `a08739e7dac7774d` |
| S10 | Formalizing prime sieves in LEAN (8).md | [Original](https://drive.google.com/file/d/1LUC3feOatd1Dn7uegqUdjjhbJr2l4ysx/view) | 4,784 | `2291b4519e1afc76` |
| S11 | Formalizing prime sieves in LEAN (9).md | [Original](https://drive.google.com/file/d/1xB644qan21wVHoh7sDcgrJLw2zi3uVlM/view) | 6,951 | `dbf68f0ba80edc83` |
| S12 | Formalizing prime sieves in LEAN (10).md | [Original](https://drive.google.com/file/d/1iOvIADy4sscBFhSgZT2xnmp7bl3_ukeh/view) | 6,514 | `e8673c26d0ef4c31` |
| S13 | Formalizing prime sieves in LEAN (11).md | [Original](https://drive.google.com/file/d/1Apaq5KxN-Qlms46ciq5y-3DRsLyuQzrn/view) | 6,983 | `13ad0d9acbf4e60a` |
| S14 | Formalizing prime sieves in LEAN (12).md | [Original](https://drive.google.com/file/d/1GPClYtJnLz_LuATkIwm93dx-RgEqqrHC/view) | 4,963 | `7105a80458513e48` |
| S15 | Formalizing Prime Sieves in Lean.pdf [10-page branch] | [Original](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view) | 206,867 | `8406c41db9b4c41b` |
| S16 | Formalizing Prime Sieves in Lean.pdf [15-page branch] | [Original](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view) | 286,158 | `41d56b1d2be1a508` |
| S17 | Parity, Primes, and Goldbach's Conjecture.pdf | [Original](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view) | 713,221 | `49818dfa4e2f8aa7` |
| S18 | Evaluating Goldbach Conjecture Proof Attempt.pdf | [Original](https://drive.google.com/file/d/1xnaCCGnx3XWP7RgudSI53TuWEyonEeDp/view) | 170,584 | `4443f9f8213760e2` |
| S19 | Project progress check-4.txt.md | [Original](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view) | 31,465 | `037dd839c6af536b` |

**Hash provenance:** hashes identify local review snapshots. The two identically titled historical PDFs are recorded separately by Drive ID, source size and page count (10 pages / 15 pages). The original Google Drive file byte sizes are captured independently of render-normalized review snapshots.

## Numbered findings and transfer decisions

### PR-083-001 — Exact square-shell cardinality
**Classification:** UNIVERSAL. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

For integer k≥1, the geometric shell is [k²,(k+1)²)∩ℕ and its cardinality is (k+1)²−k²=2k+1. This is the appropriate carrier for the source square-shell first-owner experiment. The equality is an algebraic identity for every k.

### PR-083-002 — Prime/square composite decomposition
**Classification:** UNIVERSAL. **Original sources:** [S02](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

For n≥2, n is prime exactly when minFac(n)=n, equivalently n/minFac(n)=1. The square-shell candidate set partitions into primes and composites, hence prime_shell(k)+composite_shell(k)=2k+1. The physical interpretation retains distinct prime and composite species.

### PR-083-003 — Canonical first-owner uniqueness
**Classification:** UNIVERSAL. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

Every composite n has a unique least prime factor p; assigning n to p produces pairwise-disjoint sets. Thus the exact number of composites in a shell equals Σ_{p prime≤k}|{n in shell: minFac(n)=p}|. This is the same first-owner principle used in Tracks C and BC.

### PR-083-004 — Square-root LPF bound
**Classification:** UNIVERSAL. **Original sources:** [S02](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

If n is composite and k²≤n<(k+1)² then minFac(n)²≤n<(k+1)², hence minFac(n)≤k. This is a universal capacity support restriction on generator indices, independently of density estimates.

### PR-083-005 — Exact multiplier endpoints
**Classification:** UNIVERSAL. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

For p≥2, pz lies in [k²,(k+1)²) precisely when ceil(k²/p)≤z≤floor(((k+1)²−1)/p). The integer form is z_low=(k²+p−1)//p and z_high=((k+1)²−1)//p. No real-number rounding convention is required.

### PR-083-006 — Cofactor least-factor criterion
**Classification:** UNIVERSAL. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

For p prime, n=pz has least prime factor p if z≥p and all prime factors of z are ≥p. For z≥2, the condition minFac(z)≥p captures this; the p² first occurrence follows. It converts the ray geometry to exact first-owner counting.

### PR-083-007 — Valid disjoint multiplier count
**Classification:** UNIVERSAL. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

Composite_shell(k)=Σ_{p prime≤k} # {z: z_low(k,p)≤z≤z_high(k,p), z≥p, minFac(z)≥p}. This is an exact enumerative identity for every k≥2. The crucial analytical task is constructing a strict independent upper bound on this exact sum.

### PR-083-008 — Finite shell verifier branch
**Classification:** SOURCE REPORTED FINITE. **Original sources:** [S04](https://drive.google.com/file/d/1R9T4N98TUJkm9ESRUSTgLL4E6PkNpo2q/view); [S05](https://drive.google.com/file/d/1nZ9l3Qe8E_mwiCegDItVK1CxuqyLpvUK/view).

The early Lean discussion distinguishes computational reflection for a bounded k-domain from a symbolic all-k capacity theorem. Its bounded examples are useful regression targets; accepting an all-k statement requires the corresponding general proof body and exact hypotheses.

### PR-083-009 — Historical carrier change in Python
**Classification:** SOURCE CODE OBSERVATION. **Original sources:** [S06](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view); [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view).

The September test script loops n through range(k+2,2*k+2), hence examines exactly k positions [k+2,2k+1]. Its output uses a column named shell_capacity=2k+1. The iterator and the denominator refer to different intervals.

### PR-083-010 — Historical occupancy denominator diagnosis
**Classification:** INDEPENDENT MATHEMATICAL CORRECTION. **Original sources:** [S06](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view); [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view).

For that original Python interval the appropriate occupancy denominator is k, while the true square shell uses [k²,(k+1)²) and denominator 2k+1. A physical-carrier equivalence theorem is required when importing either output into V69 or into the same historical density conjecture.

### PR-083-011 — Square-shell occupancy counterexample k=2
**Classification:** FINITE COUNTEREXAMPLE. **Original sources:** [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

At k=2 the shell [4,9) has three composites {4,6,8} out of five positions. Thus its actual composite-occupancy ratio is 3/5>1/2. This exact counterexample guides replacement of the proposed universal sub-half upper bound.

### PR-083-012 — Square-shell occupancy k=50
**Classification:** INDEPENDENT VERIFIED. **Original sources:** [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

At k=50 the shell [2500,2601) has 90 composites and 11 primes. Actual composite occupancy is 90/101≈0.8911. The historical source separate dense count 77 is correct, and the actual remaining first-owner count is 13.

### PR-083-013 — Square-shell occupancy k=100
**Classification:** INDEPENDENT VERIFIED. **Original sources:** [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

At k=100 the true square shell [10000,10201) has 178 composites and 23 primes. Composite occupancy is 178/201≈0.88557. Its exact dense/bilinear first-owner decomposition is 155+23=178.

### PR-083-014 — Historical k=100 raw bilinear ceiling
**Classification:** SOURCE-TO-AUDIT RECONCILIATION. **Original sources:** [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

The 15-page branch records k=100 with dense count 155, raw bilinear ceiling 127 and sum 282 versus capacity 201. The independently verified actual later-owner composite count is 23. The excess in that raw ceiling is 104 at k=100, while 155+23=178 retains disjoint ownership.

### PR-083-015 — Historical k=100000 bound receipt
**Classification:** SOURCE REPORTED FINITE. **Original sources:** [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

The 15-page research transcript reports at k=100000 dense=180728, bilinear interval ceiling=136547, total=317275, physical capacity=200001. It identifies the overly broad raw multiplier count and motivates a placed/cofactor-sensitive estimate.

### PR-083-016 — Boundary condition on prime cofactor
**Classification:** UNIVERSAL CONDITIONAL. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

A correct sufficient prime-cofactor lemma states: if z>1, z≤k, p²>k, and minFac(z)≥p, then z is prime. Indeed composite z would satisfy minFac(z)²≤z≤k<p²≤minFac(z)². Each hypothesis controls a genuine arithmetic boundary.

### PR-083-017 — Composite cofactor in alleged bilinear range
**Classification:** EXACT COUNTEREXAMPLE. **Original sources:** [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

At k=100, n=10153=11·13·71 lies in [10000,10201), with canonical owner p=11>sqrt(100). Its cofactor z=13·71=923 is composite, minFac(z)=13≥11, and z>k. Therefore the unqualified statement that every cofactor in p>sqrt(k) is prime must retain the additional z≤k condition or a different regime threshold.

### PR-083-018 — Distinguishing real lengths from integer fibers
**Classification:** UNIVERSAL. **Original sources:** [S10](https://drive.google.com/file/d/1LUC3feOatd1Dn7uegqUdjjhbJr2l4ysx/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

The exact multiplier interval is a finite integer fiber. Replacing its cardinality by length/p plus a fractional model creates a signed quotient/remainder term whose sign depends on placement. Track BC uses exact translated-prefix terms rather than an unsigned uniform-density assumption.

### PR-083-019 — All-integer source/capacity conservation
**Classification:** UNIVERSAL. **Original sources:** [S02](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

Any square shell partitions into primes and composites, yielding number_of_units = (2k+1)−composite_shell(k). A strict count of composites below 2k+1 yields a unit by elementary cardinality. The exact identity holds without an analytic model; the strict universal bound is the independent closure target.

### PR-083-020 — Historical sub-half bound status
**Classification:** CORRECTED RESEARCH HYPOTHESIS. **Original sources:** [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view).

The early documents propose ρ(k)<0.5 for all k as an avenue to close square-shell capacity. The exact shell examples at k=2, 50 and 100 locate its failure for the ordinary composite count, guiding research toward a different capacity quantity or correct relative bound.

### PR-083-021 — Finite discrepancy investigation
**Classification:** SOURCE REPORTED METHOD. **Original sources:** [S07](https://drive.google.com/file/d/1NTkqbL8nAC-mAt3O86O1VnK08ltU9M_S/view); [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view).

The early data review recommends streaming CSV analyses of occupancy and density rather than loading large runs into memory. Retain its chunk/row provenance and compare derived summaries with the producer interval definition before using proposed constants.

### PR-083-022 — Historical full-range index correction
**Classification:** SOURCE CODE OBSERVATION. **Original sources:** [S06](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view); [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view).

The test preallocated LPF data through 2*k_max and then addressed 2*k+1 near the final k, producing an off-by-one array fault. Enlarging the array bound repairs memory access for that iterator; the interval/denominator distinction is handled separately.

### PR-083-023 — Segmented LPF implementation
**Classification:** SOURCE REPORTED METHOD. **Original sources:** [S11](https://drive.google.com/file/d/1xB644qan21wVHoh7sDcgrJLw2zi3uVlM/view); [S12](https://drive.google.com/file/d/1iOvIADy4sscBFhSgZT2xnmp7bl3_ukeh/view); [S13](https://drive.google.com/file/d/1Apaq5KxN-Qlms46ciq5y-3DRsLyuQzrn/view); [S14](https://drive.google.com/file/d/1GPClYtJnLz_LuATkIwm93dx-RgEqqrHC/view).

Later versions replace an SPF table of size (k_max+1)² with per-chunk segmented factor tables. This is appropriate for the FX-8350 memory ceiling. The scripts retain streaming CSV writers and self-check requirements as reusable HPC infrastructure.

### PR-083-024 — Independent script-output requirements
**Classification:** RECOMMENDATION. **Original sources:** [S06](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view); [S07](https://drive.google.com/file/d/1NTkqbL8nAC-mAt3O86O1VnK08ltU9M_S/view); [S13](https://drive.google.com/file/d/1Apaq5KxN-Qlms46ciq5y-3DRsLyuQzrn/view); [S14](https://drive.google.com/file/d/1GPClYtJnLz_LuATkIwm93dx-RgEqqrHC/view).

For every future density or capacity row, record the physical interval endpoints, inclusive/exclusive conventions, carrier cardinality, sieve prime horizon, owner definition, source-code SHA, and independent count reconciliation. This is essential before transferring a tested envelope into V69.

### PR-083-025 — Full primorial residue transport
**Classification:** UNIVERSAL. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

For distinct odd prime moduli P, the CRT counts complete periods as the product of local survivors. The p-local paired roots are ±M; when p|2M they coalesce. On a clipped physical interval, count whole periods plus translated prefix fibers.

### PR-083-026 — Local CRT root collision
**Classification:** UNIVERSAL. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

For odd prime p and even target 2M, the paired forbidden residues in the offset variable are ±M mod p. Local survival cardinality is p−1 if p|M and p−2 otherwise. This condition is exact and source-compatible with V69 correlated resonance.

### PR-083-027 — Natural subtraction and ZMod
**Classification:** UNIVERSAL FORMALIZATION. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

For modular quadratic reasoning use ZMod p or integer arithmetic for (M−R)(M+R). The finite source prose contains Nat expressions where underflow can change a congruence predicate outside R≤M; the formal module should preserve the physical range or use signed residue semantics.

### PR-083-028 — Correct per-target phase dependency
**Classification:** UNIVERSAL. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

The local p-root count depends on M modulo p. Consequently an all-target CRT density certificate must include the collision-sensitive factors and the physical placement phase; a raw product with two forbidden residues for every p is the nonresonant branch only.

### PR-083-029 — Historical inverse-procession chain
**Classification:** SOURCE REPORTED. **Original sources:** [S01](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view); [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view).

The 10-page branch narrates InverseProcession, Telescope and finset/list conversion. It includes source-reported successful building of some named modules and exhibits introduced axioms in the later capstone draft. Maintain source-reported build provenance distinctly from the present V69 build.

### PR-083-030 — Sorted-list telescoping proof goal
**Classification:** UNIVERSAL CONDITIONAL. **Original sources:** [S01](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view); [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

For a finite sorted set of primes, the algebraic sieve densities telescope, with a product of local survival factors. Lean can use finite-set induction or ordered-list induction; the proof type should expose the finite index set and exact term weight. An arithmetic product identity is distinct from a physical Goldbach lower bound.

### PR-083-031 — Source axiom dependence found
**Classification:** SOURCE-LEVEL AUDIT. **Original sources:** [S01](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view); [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

The historic inverse-procession text visibly includes axioms such as discrete_surplus_bound and finset_to_list_sum; the revised branch contains explicit sorry placeholders. These sources are development history, and V69 theorem imports should use the independently verified repaired native statements.

### PR-083-032 — Rough and prime endpoint semantics
**Classification:** UNIVERSAL. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view); [S18](https://drive.google.com/file/d/1xnaCCGnx3XWP7RgudSI53TuWEyonEeDp/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

A z-rough endpoint can be prime or composite according to its cofactor and cutoff. To identify actual Goldbach pairs, use primality at both endpoints or a complete proper-prime-divisor horizon. This distinction is essential for translating any approximate survivor lower bound.

### PR-083-033 — Parity of Goldbach coordinates
**Classification:** UNIVERSAL. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view).

For E=2M≥6, the odd-odd physical carrier is x odd, 3≤x≤M, with reflected y=2M−x. Its cardinality is floor((M−1)/2), and it includes the prime diagonal x=M when M is an odd prime. E=4 is handled as 2+2.

### PR-083-034 — Three-prime parity bookkeeping
**Classification:** UNIVERSAL. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view).

A sum of three odd primes is odd, while a sum of two odd primes is even. Every additive Chen/Goldbach bridge must preserve the number of terms, parity, and whether a residual ±2 is introduced. A stated identity in one geometry requires a proof connecting it to the target even pair count.

### PR-083-035 — Prime gap versus symmetric witness radius
**Classification:** UNIVERSAL. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view).

The nearest prime to a midpoint and the nearest reflected pair of primes are distinct optimization problems. A guaranteed prime in each of two nearby windows provides a Goldbach witness only with an exact complementary-sum coupling; an independent window occupancy argument is a different theorem.

### PR-083-036 — Minimal witness radius and parity
**Classification:** UNIVERSAL. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view).

If p≤M and q=2M−p are prime, the witness radius is R=M−p. Odd endpoint parity fixes R mod 2. The minimum such R is K_min when the set is nonempty; its value can be experimentally measured without conflating it with a guaranteed coverage span L(P).

### PR-083-037 — Chen almost-prime sector
**Classification:** SOURCE METHOD. **Original sources:** [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view).

The parity/Chen discussion explores prime-plus-semiprime decompositions. In the modern Track F cube-safe sector census, this corresponds to distinguishing PP from PS/SP/SS rather than identifying rough pairs with PP. The species split is the actionable receiving interface.

### PR-083-038 — Variance and collision-rich residual proposal
**Classification:** SOURCE HYPOTHESIS. **Original sources:** [S18](https://drive.google.com/file/d/1xnaCCGnx3XWP7RgudSI53TuWEyonEeDp/view).

The adversarial PDF evaluates earlier proposed variance/sumset growth claims and the proposed threshold n=731. Its discussion points to proof obligations for uniform error bounds and residue-aligned worst cases. Preserve as proposed research until a symbolic source theorem supplies the exact comparison.

### PR-083-039 — Brun–Titchmarsh alternative
**Classification:** SOURCE REPORTED METHOD. **Original sources:** [S18](https://drive.google.com/file/d/1xnaCCGnx3XWP7RgudSI53TuWEyonEeDp/view).

The later pages explore substituting upper estimates from Brun–Titchmarsh for a heuristic variance bound, and record difficulties with summed upper-error size. This is a candidate bound-development experiment rather than a replacement for exact V69 physical carrier accounting.

### PR-083-040 — Fracture identity in project check
**Classification:** UNIVERSAL CONDITIONAL. **Original sources:** [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

The historic project-progress file separates a rough candidate set C, a true witness set F, and residual obstructed set D. Under the explicit inclusion F⊆C and definition D=C\F, the disjoint identity |C|=|D|+|F| holds for every finite C. It can be restated as a set partition in Lean.

### PR-083-041 — Fracture closure gate
**Classification:** UNIVERSAL CONDITIONAL. **Original sources:** [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

From |C|=|D|+|F|, an independently certified strict bound |D|<|C| forces |F|≥1. This arithmetic capacity pattern aligns with V69D certificate consumers when C,D,F use the same carrier and primality semantics.

### PR-083-042 — Phase transport remains an independent task
**Classification:** RECOMMENDATION. **Original sources:** [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

When a square-shell bound or fixed-period CRT statistic is moved into V69, provide a bridge theorem that maps its counted cells into the odd-odd physical Goldbach carrier and preserves multiplicity, self-divisor corrections and translated prefix placement.

### PR-083-043 — Independent recipient in V69
**Classification:** RECOMMENDATION. **Original sources:** [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

Direct the new exact first-owner interval and correlated phase formulas toward qFloor, jFloor, and bCap of the V69E interface. The objective is qFloor(M,z)+jFloor(M,z) ≥ bCap(M,z)+1 on the genuine physical carrier.

### PR-083-044 — Avoid reimporting shell density constant
**Classification:** RECOMMENDATION. **Original sources:** [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

Retain the exact shell first-owner partition, the finite benchmark rows, and the corrected carrier audit. Choose a new independently proven envelope based on actual owner populations; source-proposed sub-half occupancy and broad raw bilinear ceilings are regression targets.

### PR-083-045 — Source branch provenance
**Classification:** SOURCE INTEGRITY. **Original sources:** [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view).

There are two distinct PDF versions titled Formalizing Prime Sieves in Lean: a ten-page inverse/telescope branch and a fifteen-page follow-on containing raw-bilinear test receipts and transition toward first-owner proof files. The registry maintains distinct Drive IDs and page counts.

### PR-083-046 — AgentAttemptLog serial integrity
**Classification:** SOURCE INTEGRITY. **Original sources:** [S01](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view); [S02](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view); [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S04](https://drive.google.com/file/d/1R9T4N98TUJkm9ESRUSTgLL4E6PkNpo2q/view); [S05](https://drive.google.com/file/d/1nZ9l3Qe8E_mwiCegDItVK1CxuqyLpvUK/view); [S06](https://drive.google.com/file/d/1XY-9gqKWE8S3HDFoR0JIUGh1W0i2jBqb/view); [S07](https://drive.google.com/file/d/1NTkqbL8nAC-mAt3O86O1VnK08ltU9M_S/view); [S08](https://drive.google.com/file/d/1xDeoF4L-VIhBJp3sfvtPsbk2_0Pv7UhU/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S10](https://drive.google.com/file/d/1LUC3feOatd1Dn7uegqUdjjhbJr2l4ysx/view); [S11](https://drive.google.com/file/d/1xB644qan21wVHoh7sDcgrJLw2zi3uVlM/view); [S12](https://drive.google.com/file/d/1iOvIADy4sscBFhSgZT2xnmp7bl3_ukeh/view); [S13](https://drive.google.com/file/d/1Apaq5KxN-Qlms46ciq5y-3DRsLyuQzrn/view); [S14](https://drive.google.com/file/d/1GPClYtJnLz_LuATkIwm93dx-RgEqqrHC/view).

The aggregate text and thirteen sequential Markdown exports are preserved as separate files; their subject sequence moves from symbolic versus finite proof strategy to shell density, streaming, and segmented-memory experiments. The registry retains every source occurrence.

### PR-083-047 — Verification scope and kernel status
**Classification:** AUDIT SCOPE. **Original sources:** [S01](https://drive.google.com/file/d/1wGUYMHBYHHbSLJOhjuG1Cckq-lzChFEl/view); [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

The new primary and secondary audits establish exact finite integer identities and counterexamples in the recorded domains. Historical Lean acceptance statements remain source-reported. A downstream kernel build and axiom report should resolve the receiving theorem status.

### PR-083-048 — Universal theorem transfer index
**Classification:** UNIVERSAL SUMMARY. **Original sources:** [S02](https://drive.google.com/file/d/1ZypZ30NM0o2HfLEbNOtddz6IoNF5c8gj/view); [S03](https://drive.google.com/file/d/1TSKJ8w612b7AoOQ28Z54eJiuHwaTNrxH/view); [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S15](https://drive.google.com/file/d/1Fu6MRT-0DFWboUmRMGLKR4bCUGz_z0Kh/view); [S17](https://drive.google.com/file/d/1X8y3v9SIm_IpBJQwvWnZ5EPwJAvAO4ED/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

Universal reusable proofs are the square-shell size, LPF prime classification, first-owner partition, p² gateway, exact cofactor floor fiber, CRT residue collision, Goldbach carrier reflection, and the finite set fracture identity. Each holds for all integers satisfying its hypotheses.

### PR-083-049 — Proof-dependent strict Goldbach target
**Classification:** CONDITIONAL CLOSURE. **Original sources:** [S09](https://drive.google.com/file/d/1NI5mGvg1apo0UkKIZ9TIWwfFeaEOhzqC/view); [S16](https://drive.google.com/file/d/1jhn7aYC--J1tYZQFbB1dLxbAvcV_RpPJ/view); [S19](https://drive.google.com/file/d/1_BiqhKdcSk5fpjmdSIhDlTobruG8YFXR/view).

Combine actual PP membership with the exact V69 bilateral conservation G+H+B*=|Q*|+J. A fully independent all-target strict placement certificate qFloor+jFloor≥bCap+1 then yields G≥1; this is the explicit downstream theorem dependency supported by the review.

## Quantitative independent tests

Primary audit `primary_audit.json`: **2,960,318 checks, 0 failures**. Tested all square shells `2≤k≤1200` and all their physical integers, the paired CRT product and residue phase for midpoint classes `2≤M≤64`, and the proper-obstruction/primality equivalence on the physical Goldbach carrier through `M=450`.

Secondary audit `secondary_audit.json`: **107,422 checks, 0 failures**. Uses trial-division prime oracle (independent from SPF), direct multiplier-owner counting for `2≤k≤220`, clipped residue counts for `2≤M≤150`, and independent PDF-branch page audit.

| k | Shell | Capacity | Composite cells | Prime cells | Actual composite occupancy |
|---:|---|---:|---:|---:|---:|
| 2 | 4–8 | 5 | 3 | 2 | 60.00000% |
| 7 | 49–63 | 15 | 12 | 3 | 80.00000% |
| 20 | 400–440 | 41 | 34 | 7 | 82.92683% |
| 50 | 2,500–2,600 | 101 | 90 | 11 | 89.10891% |
| 100 | 10,000–10,200 | 201 | 178 | 23 | 88.55721% |
| 500 | 250,000–251,000 | 1,001 | 930 | 71 | 92.90709% |
| 1000 | 1,000,000–1,002,000 | 2,001 | 1,849 | 152 | 92.40380% |
| 1200 | 1,440,000–1,442,400 | 2,401 | 2,235 | 166 | 93.08621% |

**Historical k=100 branch cross-check:** raw dense=155, raw later capacity=127, raw sum=282. Exact first-owner dense=155, later=23, composites=178, primes=23, total carrier=201.

**Independent cofactor regression:** k=100; 11>√100; 10153∈[10000,10201); 10153=11×923; 923=13×71; `minFac(923)=13≥11`; `923>100`. This is an exact integer counterexample to an overgeneralized cofactor-primality assertion.

**Cross-batch reciprocal-envelope regression:** finite source-era claims of the form `Σ_{√k<p≤k} 1/p ≤ 0.7/log(k)` are contradicted at k=100, and the partial sum for p=11,13,17 alone equals `551/2431 ≈ 0.22666` while `0.7/log(100)≈0.15200`. The correct limiting size of the full prime-reciprocal sum is on the order of `log(2)`, rather than `log(2)/log(k)`.

## Recommended implementation path to FiberSpace V69

1. **Keep** `SquareShellLPFExact` with an explicit `S_k` carrier, cardinal `2k+1`, canonical owner `minFac`, and exact integer multiplier interval. Prove the core finite-set identities before introducing real-valued envelopes.
2. **Separate** the two historical domains by naming the shorter `[k+2,2k+1]` experiment distinctly. Bind all density numerators and denominators to the same finite carrier.
3. **Refine** `BilinearCofactorSpecies`: retain the valid prime-forcing result with hypothesis `z≤k`, and classify the `z>k` range by prime/exponent/cofactor species. Route the latter into Track C/F first-owner and cube-safe logic.
4. **Develop** placed exact bounds instead of broad raw-capacity sums. The historical k=100 case illustrates how a broad later-owner bound of 127 can be sharpened to actual 23 once the LPF and cofactor restrictions are enforced.
5. **Transfer** paired CRT quotient/remainder, collision-sensitive roots and proper self-divisor corrections to the V69 bilateral carrier. Prove the cell-to-carrier correspondence first.
6. **Close** the existing V69D certificate consumer via a fully independent all-target inequality `qFloor+jFloor≥bCap+1`, or use its eventual-plus-finite variant with a kernel-certified finite base.

## Next archive scope

Batch 084: remaining `Unorganized Downloads` research threads, including Synergies in 3D Number Line Search revisions, ray kinematics, the complementary shape postulates, and checkpoint source histories. Prioritize new math and deduplicate repeated paper exports against Batches 001–083.

## Reproducibility and integrity

Independent audit scripts (`audit.py`, `secondary.py`), complete audit JSON, the 49-record machine-readable index, and the source registry accompany this report. Test programs used bounded memory and did not run the historical 200,000-shell or full HPC jobs. All source files remain read-only in Drive. Report and audit artifacts are new, versioned outputs.
