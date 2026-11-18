# Batch 088 — Verified Arithmetic and Source Audit
**5UP-MUR-Space | InitialTesting_UnorganizedDownloads_Review | 2026-10-15**

## Executive findings and scope
**17 original Drive source occurrences**, 17 distinct byte hashes; **48 numbered source-linked findings**. **4,887,087 finite arithmetic checks passed, zero failures** across two independently implemented programs. The principal new dataset is a contiguous **303,012-integer** slice, N=182,297–485,308.

**Scope boundary:** these are exact finite results, universal elementary identities, source-reported Lean build outcomes, conditional lemmas, and stated research targets, each differentiated below. There was no new receiving-kernel Lean build and no attempt to turn finite checks into an all-target existence theorem. Drive source bytes were not modified.

## Dataset accounting
| Source classification | Rows | Status |
|---|---:|---|
| Unit (Prime) | 23,881 | source and independent trial division agree |
| Non-Square Rectangle (Semiprime) | 63,836 | source and independent trial division agree |
| Square | 270 | source and independent trial division agree |
| Squarelike Rectangle (Complex) | 215,025 | source and independent trial division agree |
| **TOTAL** | **303,012** | all rows partitioned exactly |

Stage 1: 215,295 rows; Stage 2: 63,836; Prime survivor: 23,881. The export has one leading blank line but otherwise a complete, headerless, seven-column data record per integer. Source field 4 is the largest divisor not exceeding √N; it is not the LPF field.

## Central mathematical bridge to V69
For even E=2M≥6 define the **physical odd half-carrier** A(E)={a odd : 3≤a≤M}. Then T(E)=|A(E)|=⌊(M−1)/2⌋. Let G(E)=#{a∈A(E): a prime and E−a prime}. For any first-owner accounting on this carrier, exact set decomposition gives T(E)=G(E)+C(E), where C(E) counts candidate positions with at least one composite endpoint. All source classifications must be transported to the *pair* carrier before using this equality.

For odd prime p, the exact full-period paired residue factor is **p−1 when p|E, and p−2 otherwise**. The code `calculate_5up_density` uses the p−2 baseline; it is a lower comparison, not an exact all-target count. For modulus 210, E=30 has 40 survivors while E=64 has 15; the product baseline is 15 in both cases. The physical short-interval phase and endpoint corrections remain separate.

## Verification protocol
**Primary:** deterministic smallest-prime-factor table; exact divisor generation for each N, max divisor ≤√N, every coordinate and classification, every stage. **Secondary:** independently implemented odd trial division for every N; direct descending search for nearest square divisors on 10,449 sampled positions; brute Goldbach comparison for every even E=6…4000; direct local-residue enumeration for E=6…600; wheel CRT example reconciliation. The two scripts share no factorization library or intermediate prime table.

| Audit | Checks | Result |
|---|---:|---|
| Primary full-row factorization and coordinate audit | 3,636,144 | PASS (0 failures) |
| Independent trial division and CRT audit | 1,250,943 | PASS (0 failures) |
| **Total** | **4,887,087** | **PASS** |

## Complete numbered mathematical record

### Dataset

#### PR-088-001 — Finite/source format
The source export is headerless and has one initial blank line. Its 303,012 data rows are consecutive N=182297 through 485308 inclusive, with seven columns per populated row.

*Source registry: S01.*

#### PR-088-002 — Finite checked
The first five fields are N, least prime factor Y, cofactor Z=N/Y, a largest divisor d<=floor(sqrt N), and its complementary divisor N/d. Every source record satisfies both multiplicative recombinations.

*Source registry: S01.*

#### PR-088-003 — Finite checked
Every recorded LPF equals the least prime divisor determined by an independent sieve over its full target interval. All 303,012 LPF and cofactor checks passed.

*Source registry: S01.*

#### PR-088-004 — Finite checked
The square-procession factor d equals max{e|N : e<=sqrt N}; this is a separate coordinate from LPF. Every one of the 303,012 source factor pairs matches an independent complete factorization.

*Source registry: S01.*

#### PR-088-005 — Universal arithmetic
A nonprime may have d>LPF even though LPF is its unique first-owner prime; counting all divisibility rays differs from counting canonical LPF ownership.

*Source registry: S01.*

#### PR-088-006 — Finite checked
Prime-class records total exactly 23,881. The source labels these Unit (Prime), Survived: True Unit; the independent trial-division implementation agrees for every record.

*Source registry: S01.*

#### PR-088-007 — Finite checked
Nonsquare-semiprime records total exactly 63,836 and are assigned Stage 2 Ray Intercept Z>1. The source classification agrees with Ω(N)=2 and N nonsquare throughout the interval.

*Source registry: S01.*

#### PR-088-008 — Finite checked
Square-class records total exactly 270. These can include prime squares and squares of composite integers; the category is geometric, not synonymous with prime square.

*Source registry: S01.*

#### PR-088-009 — Finite checked
Other nonsquare composites total exactly 215,025 and carry the Stage 1 Procession Sweep label. The category agrees with Ω(N)>=3 for nonsquares in the audited interval.

*Source registry: S01.*

#### PR-088-010 — Finite checked
Exactly 215,295 records are Stage 1 (215,025 complex nonsquares plus 270 squares), 63,836 are Stage 2, and 23,881 survive as primes; these three strata partition all 303,012 rows.

*Source registry: S01.*

#### PR-088-011 — Finite checked
A 10,449-position independent sample checked the nearest-square-divisor pair by descending from floor(sqrt N), instead of constructing divisors from factorization. It agreed with every selected source row.

*Source registry: S01.*

#### PR-088-012 — Formal-interface requirement
The export is single-number classification, not a mirrored Goldbach pair census. Population transport to V69 requires attaching N and E−N on one bounded candidate carrier and de-duplicating paired ownership.

*Source registry: S01,S07.*

### LPF

#### PR-088-013 — Universal arithmetic
The universal prime-boundary identity for N>=2 is N/LPF(N)=1 if and only if N is prime. The export gives 23,881 empirical instances, separate from the universal factorization proof.

*Source registry: S01,S07.*

#### PR-088-014 — Universal arithmetic and finite checked
For composite N, LPF(N)<=floor(sqrt N). For nonprime N in this dataset, the numerical inequality LPF(N)<=d<=floor(sqrt N) holds on every row.

*Source registry: S01.*

#### PR-088-015 — Interpretive boundary
The status labels describe algorithmic stages, not a proof that every Goldbach split survives. Track BC must use the same pair carrier on both the survivor and composite-load sides.

*Source registry: S01,S07.*

### CRT

#### PR-088-016 — Universal arithmetic
For an odd prime p, the forbidden residue set for x+(E−x) is {0,E} modulo p. It has cardinality one if p divides E and two otherwise, so the exact survivor factor is p−1 or p−2 respectively.

*Source registry: S06,S08,S12.*

#### PR-088-017 — Source-code/math comparison
The historical mantissa generator uses local factor 1 at p=2 and p−2 at every odd prime, including p=3. This yields a valid nonnegative *lower baseline* when both forbidden classes are distinct; it omits the target-specific p−1 boosts.

*Source registry: S06.*

#### PR-088-018 — Finite checked
On P=210, the historical baseline equals 15. Direct CRT enumeration gives 40 paired survivors for E=30 and 15 for E=64. These figures are exact full-period counts, not short-window counts.

*Source registry: S06.*

#### PR-088-019 — Finite checked
For E=30, the local odd-prime factors for p=3,5,7 are 2,4,5, giving 1*2*4*5=40. For E=64 they are 1,3,5, giving 15.

*Source registry: S06.*

#### PR-088-020 — Universal algebra and V69 crosswalk
The difference between the lower baseline and the exact product is target-specific resonance from primes dividing E, and corresponds to the correction behavior retained in V69.

*Source registry: S06,S12.*

#### PR-088-021 — Formal-interface requirement
The CRT full-product is exact for one complete wheel period. The surviving count in a physical Goldbach half-interval also needs a shifted-prefix count and endpoint/self-divisor corrections.

*Source registry: S06,S09,S13.*

#### PR-088-022 — Finite checked
For all tested E=6,8,...,600, explicit residue enumeration agrees with the one-root/two-root local formulas for p in {3,5,7,11,13}.

*Source registry: S06,S12.*

#### PR-088-023 — Universal conditional on proper predicates
The disjoint minimal-owner slice in the later Lean sketch uses least obstruction rather than an unproven global choice of a minimum; its pairwise disjointness is an elementary property of a strict total order.

*Source registry: S08,S09.*

#### PR-088-024 — Source proof status
The source lpfSlice union and final Goldbach conclusion contain sorry placeholders. Both require proof of the exact coverage hypotheses and preservation of the physical candidate domain.

*Source registry: S08.*

#### PR-088-025 — Historical source receipt
Historical ZMod/CRTOffsetSemantics exchanges record a type mismatch around product residue transport and an attempt to repair it via ZMod.prodEquivPi_apply and ZMod.castHom_apply. These are source-reported development receipts, not a fresh receiving-kernel build.

*Source registry: S09,S13.*

### Goldbach

#### PR-088-026 — Universal arithmetic
For each even E>=6, the physical odd half-carrier consists of 3<=a<=E/2, a odd, of cardinality floor((E/2−1)/2).

*Source registry: S07,S17.*

#### PR-088-027 — Finite checked
The prime-pair number G(E) is the count of a in that carrier with both a and E−a prime. Independent forward and midpoint enumerations agree for every even E from 6 to 4000.

*Source registry: S07,S17.*

#### PR-088-028 — Universal arithmetic conditional on witness
For every valid unequal pair p1>p2 with p1+p2=E, the gap H=p1−p2=E−2p2; maximizing H is equivalent to minimizing the smaller prime p2 among available witnesses.

*Source registry: S17.*

#### PR-088-029 — Universal conditional with boundary
If E−3 is prime, then 3+(E−3) is a representation and the maximal unequal-pair gap is E−6. E=6 has only the diagonal 3+3, so the strict p1>p2 search needs its diagonal exception.

*Source registry: S17.*

#### PR-088-030 — Definition/normalization
The prime-pair density PDF defines a ratio using E/2 as denominator. This is a different normalization from physical-carrier occupancy G(E)/floor((E/2−1)/2).

*Source registry: S17.*

#### PR-088-031 — Finite checked example
For E=100 the actual unordered odd pairs are (3,97),(11,89),(17,83),(29,71),(41,59),(47,53), giving G=6; G/(E/2)=0.12 while G/24=0.25.

*Source registry: S17.*

#### PR-088-032 — Heuristic distinction
The Hardy–Littlewood singular-series expression in the density document is presented as a large-E expectation; it must not be used as a pointwise lower bound for all even E without a separate theorem.

*Source registry: S17.*

#### PR-088-033 — Data-lineage limitation
The 7-column historical export cannot directly supply a single E-specific pair density, since it contains no reflected partners or midpoint/window metadata.

*Source registry: S01,S17.*

### Lean

#### PR-088-034 — Universal identity after proper specification
The early Lean incidence draft defines m_N(a) as the number of proper-prime obstructions and R_N=Σ_a(m_N(a)−1) over naturals. The intended identity is G_N+I_N=A_N+R_N on the same carrier.

*Source registry: S07.*

#### PR-088-035 — Source proof status
The selected incidence module explicitly contains sorry for obstruction_redundancy. Its set identity was checked independently using finite enumeration in earlier source audits, but this file alone does not establish a completed Lean proof.

*Source registry: S07.*

#### PR-088-036 — Source/type-domain warning
The finite-exception module names midpoints {2,4,5,6,7,9,13,49}, whereas the visible claim still contains sorry. Under an odd lower-half carrier M=2 is empty, so M=2 must use a separate E=4 base case.

*Source registry: S03.*

#### PR-088-037 — Source proof status
The boundary_defect_limit(M) module proposes 13*goldbachBoundaryDefect(M)<=3*correlatedGoldbachMain(M) for M>=50; its proof is sorry and the claimed scaling alone is not a proved uniform comparison.

*Source registry: S04,S10.*

#### PR-088-038 — Source finite proof scope
The shell module uses Ico(k²,(k+1)²) with exact length 2k+1, and defines composite counts by LPF-restricted multipliers. Its k∈[2,50] decide theorem is finite, not an all-k statement.

*Source registry: S05.*

#### PR-088-039 — Universal finite partition
The bipartite sweep prototype partitions x and x+2 or x and 2k−x into MM/MC/CM/CC four species. The four counts sum to the chosen iteration-carrier length by construction.

*Source registry: S02.*

#### PR-088-040 — Operational source compatibility
The bipartite prototype assumes a headered 5up_space.csv and blindly uses parts[2] as cofactor. The Batch 088 exported Results_csv_part1.txt is headerless; substituting it verbatim skips its first data row and needs an explicit schema/limit check.

*Source registry: S01,S02.*

#### PR-088-041 — Historical build receipts
The historical Lean receipts show a successful 8,917-job FiniteExceptions build and an 8,915-job LocalResidueCount build after a simp recursion repair; a separate CorrectionProductPrefix run failed with two unsolved goals. These are log statements, not new builds in this review.

*Source registry: S10,S11,S12.*

#### PR-088-042 — Historical repair
The recursive simplifier failure in LocalResidueCount came from nested rewriting of the collision condition. The follow-up uses finite-set extensionality to restore the exact one-/two-residue count.

*Source registry: S12,S13.*

#### PR-088-043 — V69 handoff
The source CRT product sketch and minimum-owner plans remain formally distinct: local CRT gives periodic candidate mass; first-owner placement bounds are still needed to compare physical composite loss against that mass.

*Source registry: S08,S09,S13.*

### Handoff

#### PR-088-044 — Formalization proposal
Batch 088 recommends importing the source’s corrected single-number LPF/square coordinate classifications as separate finite and universal lemmas, with an explicit proof that they agree on the chosen types.

*Source registry: S01,S07.*

#### PR-088-045 — Formalization proposal
Use the exact resonance factor p−1 when p|E; retain the baseline ∏(p−2) as a lower comparator, never as the exact count at every E.

*Source registry: S06,S12.*

#### PR-088-046 — Formalization proposal
Attach a physical mirrored pair index before applying capacity bounds. In particular distinguish the source’s one-number semiprime count from V69 PP/PS/SP/SS pair sectors.

*Source registry: S01,S02.*

#### PR-088-047 — Formalization proposal
Preserve finite Lean build receipts separately from theorem acceptance in FiberSpace V69; verify declaration types and #print axioms at the receiving kernel.

*Source registry: S09,S10,S11,S12,S13.*

#### PR-088-048 — Mathematical target
Promote the pointwise capacity problem—upper bounds on the actual target-specific blocked pairs—rather than a periodic-product positivity statement. Full-wheel existence alone does not guarantee an admissible physical witness.

*Source registry: S06,S08,S17.*

## Original read-only source registry
| ID | Original source (Drive link) | Bytes | SHA-256 |
|---|---|---:|---|
| S01 | [Results_csv_part1.txt](https://drive.google.com/file/d/1f-lPO0Z1yTnCS-rnoCKkquqy1F6lfGNy/view) | 27,848,707 | `7b7e8e4cfe29a37865a7aea313a0871a45084ab566a7f984b621f5dc8ec8cad1` |
| S02 | [gemini-code-1788908491450.py](https://drive.google.com/file/d/1JiCHvDBrD6-OI3AFlMkrIxQOXTt3gpcd/view) | 3,167 | `9cb14adc6049fb6e92c93036dfe3333738fd4d68dc026362fb87723d1d14ad40` |
| S03 | [gemini-code-1788810081393.txt](https://drive.google.com/file/d/10vYh6QozyS09ma2QIAmAVjjF0jb2G5ks/view) | 767 | `dd52eed250a1958cd10378091d0ba05e10b8f23fe00de3c8913e8267bd78db66` |
| S04 | [gemini-code-1788810076474.txt](https://drive.google.com/file/d/1iNaAYvH-cLMlQQIxYXcIOPE4K1y8aZWb/view) | 1,060 | `79042adf299339a163cfe40b000ea19375d081db2528179eab721e1ce32d180a` |
| S05 | [gemini-code-1788658277440.txt](https://drive.google.com/file/d/1DIHsoCFzjMrYQk1gGZjSptO0YFjfrTBj/view) | 2,083 | `57f688445e1cf96f5e84d45ffbb2fa026bb8c00dfce70b77d49f7a00d46e2f7b` |
| S06 | [gemini-code-1788569889762.py](https://drive.google.com/file/d/1xATkIjheKqaINwrfB8Lmm9Oj6NBVk79h/view) | 2,046 | `aac9d96cd868b706b5ddc1e4302efdd1466a610461445d1d36907e2856f2bf28` |
| S07 | [gemini-code-1788348813468.txt](https://drive.google.com/file/d/1w8Zd8V5WaxqntRAQY3vCDmIdVVO2LhZu/view) | 1,663 | `5099bf5e2a4f6d0c7a22f0c799df46656e54a8772adab3d4ee319053481d2d4f` |
| S08 | [gemini-code-1788826868820.txt](https://drive.google.com/file/d/12U6gEH6ao7N6w70RjdR3dd_GGun8O1R6/view) | 2,213 | `8b370b8345d4f6a8e9acc78c0f09f67f5978f6795c1ab6b5d95c2f3d4b44c378` |
| S09 | [GPT-chat0.txt](https://drive.google.com/file/d/1YAjt8oopap7PEnb9nF314wn3zqyZz7-_/view) | 18,831 | `824d3b2688168bc0170c663c2804458189330e344475a5089032a158a6109ac8` |
| S10 | [gpt-chat.txt](https://drive.google.com/file/d/1vcq0Z3qoxhwiWSdLjIEUbap4Fpzak_is/view) | 11,078 | `7fac4a9d3eb6f6025ced8887c1c62864847f3444d36697f9cdbc1d41e0812760` |
| S11 | [gpt-chat2.txt](https://drive.google.com/file/d/1gQPEHkwr-9BddbR3O1Qy6k8gE-c1teJO/view) | 5,565 | `0c0612715f5bbbd282207c559770677d05c3994f2c17dcfae22365fc3c735806` |
| S12 | [gpt-chat3.txt](https://drive.google.com/file/d/1cuhCF7XHA5WFPu9NMx4sKgX7xGByFQ-0/view) | 5,078 | `3e4a99ad422445fcb519ec625c2883b34989d41fdd6324594f215a49278ec0ce` |
| S13 | [gpt-chat4.txt](https://drive.google.com/file/d/1WR_k9jSMzQQQrUarhVt_EVoRSKhLm6MO/view) | 13,989 | `9c3ca853635e225e3a9497811d81771a02a15eeac13c4a21ee815a6bb1887e55` |
| S14 | [Chat-GPT-Log5.txt](https://drive.google.com/file/d/1_K9ascKUEGcKnkOlgcjrnRSubOPjADeN/view) | 1,374 | `40ff4422451519e410cfbda1c99ade7dba9dd4eb184e722cc7c4625b4bd15f47` |
| S15 | [Prime Gap and Sum Analysis.pdf](https://drive.google.com/file/d/1MQx_LlOH5zHHUnE13hLX1FG1dDRgKgm9/view) | 179,663 | `5d580d6e245384908ff8ab69e7f68b7e4650e31e53c6387a1aace9beddc7938e` |
| S16 | [Evaluating Goldbach's Conjecture and Prime Gaps.pdf](https://drive.google.com/file/d/1ah6pmdoBggzeS6Hqv5zpov5ZH_Iktd7p/view) | 94,117 | `5b083e2cd5fc386ec023d450844b2724c081caa396417f0dd2d51b49128ec61a` |
| S17 | [Calculating Goldbach Prime Pair Density.pdf](https://drive.google.com/file/d/1rpIt2lPOKd4Xu5zIUlhtOe9zH259y_1h/view) | 92,911 | `f06bb66f53d16410027ca1d4207ae6d84d6451a4b89e5492eab01b0bc43c4a70` |

## Lean implementation targets and caution flags
1. Split raw-divisor incidence and proper-divisor LPF ownership; enforce full upper-endpoint square-root horizon from Batch 086. Prove the pair-carrier partition before invoking all-target capacity.
2. Keep local CRT density and primorial-period positivity as exact periodic counts; introduce translated residue-prefix and ownership correction for the shorter physical interval.
3. Formalize the weighted source’s `m−1` redundancy under natural subtraction with an explicit statement that m=0 contributes to G; prove the `Finset` relation without `sorry`.
4. Retain `CorrectionProductPrefix`, finite exceptions, and `LocalResidueCount` historical build receipts only as source-reported checkpoints. Confirm against the current FiberSpace kernel and audit axioms for final acceptance.
5. For V69, seek an independent placement-sensitive upper bound C*(E) satisfying C(E)≤C*(E)<T(E), or the corresponding compensated `G+H+B*=|Q*|+J` ceiling. A proof of the strict inequality is a separate quantified mathematical result.

## Next collection
Batch 089: remaining generated numeric archive fragments, specialized plots/metadata, and s1Gemini prime-gap documents, prioritizing data lineage and formal owner-resonance transfer. The 432 MB mixed-owner file remains indexed for split transfer. No original Google Drive content altered.
