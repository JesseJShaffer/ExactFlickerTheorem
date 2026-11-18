# Batch 099 — Triple-Intersection CRT Geometry and Fourfold Residuals
**2026-10-16 | 5UP-MUR-Space / Tracks C, BC and F | read-only source-preserving research report**

## Executive result
**The universal third-order sufficient condition is exact but stronger than Goldbach.** On the source-defined interior carrier, the tagged endpoint obstruction count is bounded by four. Define `N_ij(E)` to count surviving odd complementary pairs with `i` proper tail factors on their left endpoint and `j` on their right endpoint. Then

\[I_4=N_{22},\qquad I_3=N_{12}+N_{21}+4N_{22},\]
\[\boxed{L_3=T-I_1+I_2-I_3=G-I_4.}\]

Thus **L3(E)>0 if and only if G(E)>I4(E)**. Its positivity would prove Goldbach, but cannot be inferred merely from Goldbach. This makes the proof strength of the Batch 098 proposal explicit.

A different universal fact gives CRT structure: each triple of **three distinct tail primes** has product greater than E, hence **at most one** physical half-carrier placement for each compatible residue triple. A prime repeated on both endpoints instead requires q|E. Both facts were tested using an independent CRT solver.

## Definitions retained from the source and earlier batches
For even `E≥6`, let `z=ceil(E^(1/3))`, `H=floor(sqrt(E−3))`, and `Q={q prime : z<q≤H}`. The **interior physical carrier** `S_z(E)` consists of odd integers `a` with `z<a≤E/2`, such that neither `a` nor `b=E−a` is divisible by a prime at most `z`. The midpoint diagonal remains allowed. The physical carrier differs from full wheel-period residue sets and from narrower hand-selected windows.

For each candidate `a`, an endpoint hit is a pair `(side,q)` where `q∈Q`, `q|endpoint`, and `q<endpoint`. Side labels matter even when `q|E`. Let `h_L(a),h_R(a)` be the two hit counts, `h=h_L+h_R`, `T=|S_z(E)|`, and `I_j=Σ_(a∈S_z) choose(h(a),j)`. Any surviving composite endpoint has a generator in `Q`, since its least prime factor is ≤sqrt(endpoint)≤H; each endpoint has at most two distinct generators because three factors greater than `z` would have product >E.

## Universal mathematical lemmas — proofs
### 1. The joint endpoint-hit classification
Every survivor lies in exactly one of the nine `(h_L,h_R)` classes (0,1,2)². By the factorial moment definition, the only ways to contribute to `choose(h,3)` are `(1,2),(2,1),(2,2)`, with weights `1,1,4`, respectively. Only `(2,2)` contributes to `choose(h,4)`, with weight 1. This yields the formulas in the executive result. The exact fourth-order inclusion–exclusion formula `G=T−I1+I2−I3+I4` then yields `L3=G−I4`. This is algebraic and valid for every admissible E, not just the observed targets.

### 2. Three-distinct-prime CRT uniqueness
For three **distinct** `q1,q2,q3∈Q`, each `qi>z` and `z³≥E`, hence `M=q1q2q3>E`. Each endpoint-tagged event imposes `a≡0 (mod qi)` on the left, or `a≡E (mod qi)` on the right. CRT gives one residue modulo `M`. Because the candidate interval has length <E≤M, at most one integer in that interval can satisfy the three congruences; imposing oddness, the small-prime sieve and the proper-divisibility rule can only reduce this count.

### 3. Repeated-generator triples
When the same prime `q` occurs on both endpoints, `q|a` and `q|E−a`, so `q|E`. If the residue prescriptions disagree (`E mod q !=0`), such a triple is impossible. With `c(a)` the number of tail primes common to the two endpoint-hit sets, the number of repeated-generator triples on a candidate is `c(a)*(h(a)−2)` for `h≥3`, and zero for `h<3`: each shared generator selects both its endpoint events and one of the other `h−2` events. It follows that

\[I_3^{\mathrm{repeat}}=\sum_{a\in S_z(E),\;h(a)\ge3} c(a)(h(a)-2),\qquad I_3^{\mathrm{distinct}}=I_3-I_3^{\mathrm{repeat}}.\]

In particular, `gcd(E,∏_(q∈Q) q)=1` implies `I3_repeat=0`. This simplifies many targets but does not remove fourfold intersections: a fourth-order pair may have four distinct generators.

### 4. A computable raw CRT triple upper bound
For each compatible triple of tagged events, solve its CRT congruences without requiring the small-prime survivor test or proper-divisor self-exclusion. Let `R3(E)` be the total number of **odd** positions in the interval `z<a≤E/2` across those triple congruences, counting multiplicity. Every actual triple intersection is among those positions, so

\[I_3(E)\le R_3(E),\qquad G(E)\ge T-I_1+I_2-R_3(E).\]

`R3` is independent of primality of paired endpoints and can be computed by pure CRT arithmetic. It is also potentially very loose because the small-prime filter is omitted. If the reduced CRT modulus is `M` and the first admissible odd point is `a0`, all further odd points have form `a0+2kM` and their count is `max(0, 1+floor((E/2−a0)/(2M)))`.

### 5. Infinite narrow-window counterfamily
For every prime `p≥7`, let `q` be the next prime and `E=2pq`. The diagonal `a=b=pq` has two proper tail-generator hits on each endpoint, and it survives the small-prime sieve. In the *singleton* window consisting only of this midpoint, `T=1, I1=4, I2=6, I3=4, I4=1, G=0`, so `L3=−1`. This does not contradict the positive **full interior carrier** observations; it establishes that none of these strict inequalities transfers automatically to an arbitrary physical subwindow.

## Executed audits and scope
| Measure | Outcome |
|---|---:|
| Exact target list reconstructed from Batch 098 derived census | 11,705 |
| Physical survivor pairs visited by fresh C++ SPF implementation | 41,500,263 |
| Explicit elementary assertion conditions in primary run | 249,095,218 |
| Independent NumPy sieve/modular target reconstructions | 509 targets |
| Independent fields matched to primary results | 12,216 |
| Earlier Batch 098 census fields reconciled | 105,345 |
| Original cube-depth T/G source fields matched | 16,402 |
| Fresh CRT tagged-triple enumeration cross-checks | 10 targets |
| Finite next-prime diagonal-family cases | 43 |
| Separately instrumented assertion checks in independent audit | 142,589 |
| **Total counted elementary assertion checks** | **249,237,807** |
| Unexpected failures | **0** |

These are finite computer-executed checks, not a Lean kernel proof or an all-target prime-distribution bound. The primary enumerated 41.5 million survivor pairs and checked six elementary assertions for each, plus eight per target; those pair iterations must not be counted again separately. The independent script uses a different Boolean-prime-mask oracle and a literal CRT solver, not the C++ SPF factorizer. A checked historical CSV field is evidence of agreement, not independent rerunning of its original producer.

### Population decomposition across the selected census
| Category | Total number of occurrences summed over 11,705 distinct E |
|---|---:|
| Three-generator-distinct tagged triples | 2,837,191 |
| Repeated-generator tagged triples (necessitates q|E) | 58,686 |
| **All triple-event occurrences I3** | 2,895,877 |
| Fourfold occurrences I4 (sum across targets) | 135,023 |
| Targets with I4>0 | 9,001 |
| Targets with L3>0 | 11,705 |
| Targets without any q∈Q dividing E | 8,318 |

### Selected joint-moment results
| E | T | G | I3 | I4 | L3 | Triple with three distinct q | Repeated-prime triples |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 154 | 8 | 6 | 4 | 1 | 5 | 0 | 4 |
| 182 | 9 | 5 | 4 | 1 | 4 | 0 | 4 |
| 286 | 11 | 10 | 4 | 1 | 9 | 0 | 4 |
| 10,006 | 195 | 92 | 10 | 0 | 92 | 10 | 0 |
| 99,330 | 4,627 | 2,166 | 322 | 21 | 2,145 | 322 | 0 |
| 100,000 | 1,714 | 808 | 111 | 6 | 802 | 111 | 0 |
| 200,000 | 3,177 | 1,417 | 218 | 11 | 1,406 | 218 | 0 |
| 500,000 | 6,898 | 3,049 | 470 | 23 | 3,026 | 470 | 0 |
| 1,000,000 | 12,837 | 5,398 | 974 | 44 | 5,354 | 974 | 0 |
| 1,500,000 | 35,107 | 15,159 | 2,449 | 116 | 15,043 | 2,449 | 0 |

### Raw CRT triple ceiling versus exact filtered triple count
| E | Raw congruent-position upper count R3 | Exact I3 | Raw CRT lower bound for G | Filtered L3 |
|---:|---:|---:|---:|---:|
| 50 | 0 | 0 | 3 | 3 |
| 154 | 4 | 4 | 5 | 5 |
| 182 | 6 | 4 | 2 | 4 |
| 286 | 4 | 4 | 9 | 9 |
| 1,006 | 4 | 1 | 15 | 18 |
| 2,006 | 24 | 5 | 12 | 31 |
| 10,006 | 94 | 10 | 8 | 92 |
| 28,000 | 247 | 58 | 174 | 363 |
| 99,330 | 1,094 | 322 | 1,373 | 2,145 |
| 100,000 | 1,101 | 111 | -188 | 802 |

At `E=100,000`, the raw-CRT sufficient margin is **−188**, despite the exact filtered third-order margin being **+802**. The unfiltered triple count is a true upper bound, but insufficient for a universal positivity proof. At `E=99,330` the raw margin remains positive at 1,373, weaker than the exact 2,145. Do not infer arbitrary physical-prefix placement control from uniqueness of a single CRT residue class.

## V69 Lean and analytical handoff
Implement in this order: (1) `interiorSurvivors E : Finset ℕ`; (2) `endpointTailEvents E a : Finset (Side × ℕ)` with `q<endpoint`; (3) `jointHitPopulation E i j` for i,j≤2; (4) `I3_joint` and `I4_joint`; (5) `tailTripleDistinctModulus_gt_target` using `q1*q2*q3>E`; (6) `tailRepeatedGenerator_dvd_target`; (7) `crtTripleRawCapacity`, with explicit odd-prefix count and `I3≤R3`; (8) a placement-sensitive improvement for the raw CRT triple ceiling. Use `ℤ` for the signed Bonferroni expression rather than `ℕ` truncating subtraction. No Lean source was compiled or altered in this batch.

**Open all-target task:** prove a strict independently bounded `T−I1+I2−I3>0`, or establish a different strict lower bound that remains useful after the physical-prefix correction. The identity `L3=G−I4` highlights that the depth-three statement is stronger than Goldbach, not automatically a shortcut. The `R3` upper bound is independent but sometimes too weak. No all-target closure is claimed.

## Source registry and custody details
| Ref | Original Drive source | Bytes | SHA-256 | Actual new use |
|---|---|---:|---|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | custody-verified, not freshly row audited |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | custody-verified, not freshly row audited |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | source-row reconciled on selected E |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | custody-verified, not freshly row audited |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` | custody-verified, not freshly row audited |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` | custody-verified, not freshly row audited |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | custody-verified, not freshly row audited |

Derived prior audit used for target-list and field reconciliation: `Batch_098_Certificate_Samples.csv` (11,705 rows) from the verified Batch 098 archive; it is not an eighth original Drive source. The owner CSVs are custodially rehashed, **not** exhaustively re-reviewed in Batch 099.

## Findings register
**Evidence key:** `S` = source audit / provenance; `M` = universal derived mathematical fact; `F` = finite executed result; `R` = research or formalization item. Universal facts and finite observations must remain distinct.

#### PR-099-001 · S
Seven original owner and cube-depth source datasets match the custody hashes archived in Batch 098. This is byte integrity, not a fresh audit of every old source field.

#### PR-099-002 · S
The new independent source-level check covers T and G fields on 8,201 overlapping interior targets, 16,402 verified source cells.

#### PR-099-003 · S
All 11,705 Batch 098 selected target rows were reconciled for nine moment and population fields, yielding 105,345 field checks.

#### PR-099-004 · S
Batch 099 uses the physical interior odd half-carrier. Other carrier variants are not silently substituted.

#### PR-099-005 · M
The cube cutoff is z=ceil(cuberoot E), the last tail generator H=floor(sqrt(E−3)), and tail primes are z<q≤H.

#### PR-099-006 · M
A member of the interior carrier is an odd lower endpoint a with z<a≤E/2 and b=E−a, with both endpoints free of factors p≤z.

#### PR-099-007 · M
An endpoint event is tagged by both side (left/right) and tail generator q and is proper only when q divides that endpoint and q is strictly less than the endpoint.

#### PR-099-008 · M
Three prime factors each >z cannot multiply to an integer ≤E; thus each endpoint has at most two distinct tail generators.

#### PR-099-009 · M
Let h_L and h_R count endpoint events. Their values belong to {0,1,2}, and the pair multiplicity is h=h_L+h_R≤4.

#### PR-099-010 · M
Define N_{ij} as the number of physical survivors with h_L=i and h_R=j. These nine cells form a disjoint partition of T.

#### PR-099-011 · M
The prime-prime count equals N_{00}. Every composite endpoint in the survivor carrier admits at least one proper tail generator ≤H.

#### PR-099-012 · M
The fourth moment I4 equals N22; a fourth-order term counts exactly survivors with two tail events on each endpoint.

#### PR-099-013 · M
The third moment equals N12+N21+4N22. The 4 multiplier reflects the four triples among four endpoint-tagged events.

#### PR-099-014 · M
Writing R=N12+N21 gives the universal identity I3=R+4I4, with R nonnegative.

#### PR-099-015 · M
The exact depth-four identity G=T−I1+I2−I3+I4 is a per-candidate binomial theorem and does not depend on a prime-distribution hypothesis.

#### PR-099-016 · M
The depth-three truncation L3=T−I1+I2−I3 equals G−I4 exactly.

#### PR-099-017 · M
Therefore the statement L3>0 is equivalent to the stronger inequality G>I4. It is sufficient for Goldbach, but Goldbach alone does not imply it.

#### PR-099-018 · M
The first moment I1 counts all endpoint-tagged proper divisibility events, not the number of composite-contaminated pairs.

#### PR-099-019 · M
The second moment splits into same-endpoint double hits D and cross-endpoint hits K: I2=D+K.

#### PR-099-020 · M
Any tagged triple contains at least two events on one endpoint, so the triple types are (2,1) and (1,2), or a selection from a (2,2) pair.

#### PR-099-021 · M
For three different tail primes q1,q2,q3, their product exceeds z³≥E. Their CRT congruence class modulo q1q2q3 has at most one candidate in the physical half-carrier.

#### PR-099-022 · M
The preceding uniqueness holds whether or not the CRT residue actually passes the small-prime filter; filtering can only remove candidates.

#### PR-099-023 · M
If a tail prime q occurs in events on both endpoints, then q divides E, since it divides both a and E−a.

#### PR-099-024 · M
A triple with exactly two different generators must therefore repeat a prime on opposite endpoints, and that repeated generator divides E.

#### PR-099-025 · M
Let c(a) count common endpoint generators. On an h=3 candidate, there are c(a) repeated-generator triples; on an h=4 candidate there are 2c(a).

#### PR-099-026 · M
Accordingly I3_repeated=Σ_{a∈S} c(a)(h(a)−2) for h≥3, with zero contribution from h<3.

#### PR-099-027 · M
The remaining triples involve three distinct generators: I3_distinct=I3−I3_repeated.

#### PR-099-028 · M
If no tail prime divides E, all I3 triples use three different generators and every compatible CRT triple has at most one physical location.

#### PR-099-029 · M
For each tagged triple, impose a≡0 (mod q) on left events and a≡E (mod q) on right events; two sides with the same q are compatible exactly when q|E.

#### PR-099-030 · M
After CRT, the admissible odd positions are a0+2kM, where M is the product of distinct triple generators, with explicit midpoint and lower-bound restrictions.

#### PR-099-031 · M
The raw CRT triple count R3 obtained before small-prime filtering and self-divisor removal is an upper bound for I3.

#### PR-099-032 · M
This yields a valid modular-only lower bound G≥T−I1+I2−R3, but positivity is a separate inequality that may fail.

#### PR-099-033 · F
The primary SPF audit reconstructed all 11,705 previous target positions, visiting 41,500,263 admitted physical candidates.

#### PR-099-034 · F
The primary audit passed 249,095,218 explicit per-candidate and per-target conditions.

#### PR-099-035 · F
The independent Boolean-prime-mask audit reconstructed 509 selected targets and checked 12,216 freshly generated field values.

#### PR-099-036 · F
Independent CRT combination enumeration exactly reproduced I3 and its distinct/repeated decomposition for ten specified targets.

#### PR-099-037 · F
The independent program reconciled 105,345 earlier census fields and 16,402 original source T/G fields.

#### PR-099-038 · F
Among the 11,705 targets, 8,318 have no tail generator dividing E; all have I3_repeated=0 as predicted.

#### PR-099-039 · F
Across the census, distinct-generator triple occurrences total 2,837,191 and repeated-generator triple occurrences total 58,686.

#### PR-099-040 · F
The total recorded third moment is 2,895,877, equal to the sum of distinct and repeated categories.

#### PR-099-041 · F
Fourfold terms occur at 9,001 of 11,705 tested targets; only 2,704 tested targets have I4=0.

#### PR-099-042 · F
The sum of fourth moments over the 11,705 rows is 135,023 (a sum of populations across different target values, not distinct integer pairs).

#### PR-099-043 · F
All 11,705 census targets have L3>0; the minimum recorded L3 value is 1 at E=6.

#### PR-099-044 · F
For E=154, the diagonal 77+77 contributes h=4, I4=1, and four repeated-generator triples.

#### PR-099-045 · F
For E=100,000, I3=111 consists of 111 distinct-generator triples and zero repeated-generator triples.

#### PR-099-046 · F
At E=99,330, I3=322 also has zero repeated-generator triples; E has no tail-prime factor in the active generator range.

#### PR-099-047 · F
At E=100,000 the raw CRT triple bound R3=1,101 yields T−I1+I2−R3=−188, while the exact filtered L3 is 802.

#### PR-099-048 · F
At E=99,330 the raw CRT upper bound is 1,094, yielding the still-positive but weaker lower margin 1,373 versus filtered L3=2,145.

#### PR-099-049 · F
The midpoint-only carrier at E=154 contains 77+77 with h=4, hence its third-order lower count is −1 and it has no Goldbach pair.

#### PR-099-050 · M
More generally, for p≥7 prime and next prime q, E=2pq produces the same midpoint singleton obstruction to transferring L3 positivity to an arbitrary narrowed carrier.

#### PR-099-051 · F
The independent audit tested 43 such (p,next prime) midpoint examples with no discrepancy.

#### PR-099-052 · R
A proof of all-target L3>0 must control genuine prime-pair abundance relative to four-hit composite pairs; rewriting L3=G−I4 cannot independently supply that control.

#### PR-099-053 · R
A CRT-based proof can instead bound triple classes before enumerating their actual locations, but must preserve small-prime prefix filtering to avoid the E=100,000 negative raw bound.

#### PR-099-054 · R
Track C should introduce endpoint-tagged event finsets, the 3×3 joint multiplicity table, and the I3 distinct/repeated partition before attempting a global capacity inequality.

#### PR-099-055 · R
Track BC should prove the triple CRT uniqueness lemma, the repeated-prime-divides-E exception, and a physical-prefix bound stronger than unfiltered CRT intersections.

#### PR-099-056 · R
Track F should compare exact I4 placement bounds against prime-pair lower bounds without assuming independent residue phases or complete primorial-period coverage.

