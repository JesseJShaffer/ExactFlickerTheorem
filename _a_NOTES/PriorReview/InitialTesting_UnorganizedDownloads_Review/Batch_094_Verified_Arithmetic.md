# Batch 094 — CRT-filtered tail incidence and exact depth-two owner capacity
**2026-10-15 | ProjectReview / InitialTesting_UnorganizedDownloads_Review | Source-preserving review**

**Scope:** 7 original Drive dataset sources, 54 numbered source-linked findings, 3,934,464 explicitly instrumented checks/rule evaluations across five runnable audits; zero unexpected failures.

## Executive mathematical conclusion

The new filtered-tail incidence upper bound is **not the historical raw U0**. It is computed *after* exact small-prime CRT survivor filtering, and before deduplicating large-prime endpoint ownership.

For even E >= 6, choose z = ceil(E^(1/3)), H = floor(sqrt(E-3)), a odd with 3<=a<=E/2, b=E-a. Let S_z be the candidates with no **proper** divisibility obstruction by primes <=z; T_z=|S_z|. Put k_z(x)= number of distinct primes q with z<q<=H and q|x and x>q. Define:

$$B_z=\sum_{a\in S_z}[k_z(a)+k_z(b)], \quad D_z=\sum_{a\in S_z}\left[\binom{k_z(a)}2+\binom{k_z(b)}2\right].$$

Since all surviving composite endpoints have at most two prime factors, the following are *exact* for every admissible E:

$$\boxed{U_z=B_z-D_z=C_z+SS_z},\qquad \boxed{G(E)=T_z-B_z+D_z+SS_z\ge T_z-B_z}. $$

**New all-target conditional theorem:** If `T_z(E) > B_z(E)` then `G(E)>=1`. The finite tests below demonstrate this premise on selected carriers through E=10,000,000, but they do not establish it for all E.

### Why this is genuinely independent of the Goldbach witness oracle
The right side `T_z-B_z` is computed solely from finite modular residue conditions and proper endpoint divisibility. No primality predicate of either whole complementary endpoint and no previously measured PP/G population is needed to form it. The result remains *conditional* because no uniform analytic/Lean theorem presently guarantees its positivity. Small-prime CRT full periods must be transferred to the exact physical prefix, not replaced by mean-density heuristics.

## Source custody (Drive originals unmodified)

| ID | Original source and Drive link | Bytes | SHA-256 |
|---|---|---:|---|
| S01 | [crt_owner_proxy_by_owner.csv](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` |
| S02 | [crt_owner_proxy_targets.csv](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` |
| S03 | [cube_depth_capacity_targets.csv](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` |
| S04 | [cube_depth_summary.csv](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` |
| S05 | [cube_depth_owner_capacity.csv](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) | 39,657,363 | `247b5d4a7a1e0ccca85b0c8ee7c5541ab252f04283220eb2faa8554fb87ec788` |
| S06 | [cube_depth_exclusive_coverage.csv](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) | 9,153,997 | `d11a74ce1938baa6936c0e46f2f62ffe7bfc16853645eaaf9649257f85f0f90e` |
| S07 | [cube_depth_capacity_extrema.csv](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` |

## New exact arithmetic bridge

1. **Interior carrier:** `a>z` means `b>=a>z`, so all small-prime strikes are proper and periodic. For each odd prime p<=z, the number of allowed residues in a full p-period is p−1 when p|E, otherwise p−2. Parity contributes one allowed residue modulo 2. The full CRT wheel gives an exact period count; the physical interval requires a separate exact residue-prefix count.
2. **Large-prime endpoint incidences:** After sieving the two endpoints by primes <=z, for each q in (z,H] count separately the remaining a and b divisible by q with endpoint>q. The total across q is B_z; this uses no Goldbach oracle.
3. **Depth-two deduplication:** Because (z+1)^3>E, every remaining composite endpoint is a semiprime, so at most two distinct eligible q divide it. The correction D_z removes only *same-endpoint* duplicate q hits. Even when q|E makes a and b simultaneously divisible, these are genuinely two endpoint incidences.
4. **Union bound and exact compensation:** C_z<=U_z<=B_z, and G=T_z-C_z. Thus G>=T_z-B_z unconditionally; also G=T_z-B_z+D_z+SS_z. Showing T_z>B_z uniformly is a concrete new sufficient proof obligation.

## Fresh independent finite verification

| Audit | Scope | Instrumented evaluations | Outcome |
|---|---|---:|---|
| Full original owner table | 776,669 owner rows; 28,872 targets | 3,366,524 | PASS |
| Full cube-depth source census | 99,996 total+interior carrier rows | 499,980 | PASS |
| Independent NumPy SPF extension | 266 distinct E up to 3,000,000 | 6,384 | PASS |
| Filtered CRT tail plus depth-two correction | 135 distinct E, two carriers, through 10,000,000 | 1,564 | PASS |
| Independent scalar trial-division verifier | 254 distinct E, two carriers | 60,012 | PASS |
| **Total** | **No unexpected failures** | **3,934,464** | **PASS** |

The `checks` column counts explicit instrumented predicates/evaluations. It is **not** a count of independently proven theorems and does not include hidden NumPy vector operations as individual claims.

### Selected independently computed interior certificates
| E | z | T_z | Filtered raw B_z | Duplicate D_z | U=B-D | T-B |
|---:|---:|---:|---:|---:|---:|---:|
| 50 | 4 | 4 | 2 | 0 | 2 | **2** |
| 286 | 7 | 11 | 4 | 2 | 2 | **7** |
| 10,006 | 22 | 195 | 145 | 31 | 114 | **50** |
| 100,000 | 47 | 1,714 | 1,363 | 310 | 1,053 | **351** |
| 100,002 | 47 | 3,068 | 2,480 | 547 | 1,933 | **588** |
| 200,000 | 59 | 3,177 | 2,634 | 536 | 2,098 | **543** |
| 500,000 | 80 | 6,898 | 5,763 | 1,167 | 4,596 | **1,135** |
| 1,000,000 | 100 | 12,837 | 11,224 | 2,177 | 9,047 | **1,613** |
| 2,000,000 | 126 | 23,450 | 20,364 | 3,755 | 16,609 | **3,086** |
| 3,000,000 | 145 | 66,238 | 57,633 | 10,824 | 46,809 | **8,605** |
| 5,000,000 | 171 | 51,765 | 44,994 | 8,048 | 36,946 | **6,771** |
| 10,000,000 | 216 | 95,188 | 83,036 | 14,513 | 68,523 | **12,152** |

The new `B_z` count differs from original `raw_owner_envelope_U0`. For example at E=10,006 (interior), the source has U0=1,250, U=114; the fresh **post-filter, pre-deduplication** B_z=145 and D_z=31. Substituting U0 for B_z would erase the gain and misstate the certificate.

## 5UP/V69 theorem handoff (Lean-style schematic, uncompiled)

```lean
-- Schematic signatures; these identifiers are not verified imports.
-- z(E) := ceil cubeRoot E; H(E) := sqrt(E-3).
-- interior A: odd 3 <= a <= E/2 and z(E) < a
-- properStrike p x := Nat.Prime p ∧ p ∣ x ∧ p < x
-- S_z := A filtered by ¬ ∃ prime p ≤ z, properStrike p a ∨ properStrike p (E-a)
-- k_z x := (prime tail {q | z<q ∧ q≤H ∧ properStrike q x}).card
-- B_z := ∑ a∈S_z, k_z a + k_z (E-a)
-- D_z := ∑ a∈S_z, choose (k_z a) 2 + choose (k_z (E-a)) 2
-- theorem k_z_le_two ... : k_z x ≤ 2
-- theorem endpoint_composite_iff_k_pos ... : Composite x ↔ 0 < k_z x
-- theorem exact_tail_capacity ... : endpointIncidence = B_z - D_z
-- theorem strict_filtered_tail_implies_goldbach ... :
--    B_z < (S_z).card → 0 < goldbachPairCount E
```

**Priority independent estimate:** Bound the *physical-prefix* sum of larger-prime residue incidences B_z relative to the CRT survivor population T_z, using target-specific collapsed residues and exact self-divisor endpoints. Do not insert G, PP, SS, or a measured Goldbach count into the hypothesis of the desired analytic inequality. If T_z>B_z fails outside the sample, the exact second-order condition T_z>B_z-D_z is the next candidate, with D_z computed by CRT intersections rather than post hoc prime-pair counting.

## Detailed numbered findings and qualifications

#### PR-094-001 · S
The target table and by-owner table have disjoint granularity: 28,872 target records versus 776,669 prime-owner rows. The latter rows group exactly to the former by (N,domain).  **Evidence:** S01, S02.

#### PR-094-002 · S
The owner sum is the source-reported sieved endpoint incidence U; it is not the number of composite-contaminated pairs C.  **Evidence:** S01, S02.

#### PR-094-003 · S
The source also retains U0 as a separately defined raw owner envelope. This report does not identify U0 with the new filtered-tail count Bz.  **Evidence:** S01, S02.

#### PR-094-004 · S
The cube-depth survivor species split into PP, PS, SP and SS, with the same mirrored target E for all terms.  **Evidence:** S02, S03.

#### PR-094-005 · S
The cube-depth capacity file has two separate carriers: total and interior. Exactly 49,998 rows are present for each, from even E=6 through E=100,000.  **Evidence:** S03, S04.

#### PR-094-006 · S
The interior carrier excludes all odd lower endpoints a <= z; total includes them. The values z in this source are ceil cuberoot(E).  **Evidence:** S03, S04.

#### PR-094-007 · S
Composite first-owner assignment and exclusive small-prime coverage are different accounting stages; they cannot be added without accounting for the sieve stage.  **Evidence:** S05, S06.

#### PR-094-008 · S
The historical extrema are finite source summaries, not all-target inequalities or kernel-certified theorems.  **Evidence:** S07.

#### PR-094-009 · S
A target may have semiprime–semiprime survivor pairs even though its total Goldbach margin is positive (e.g. E=50 and E=286).  **Evidence:** S02, S03.

#### PR-094-010 · S
The column `critical_gap_D` is a weighted/numeric expression in the historical table and is not automatically the integer PP−PS−SP. The attempted cast was removed before final successful auditing.  **Evidence:** S03.

#### PR-094-011 · M
Define z=ceil(E^(1/3)), H=floor(sqrt(E−3)), and the unordered odd candidate carrier A(E)={a odd:3<=a<=E/2}; its partner is b=E−a.  **Evidence:** independent derivation.

#### PR-094-012 · M
Define the interior carrier by a>z. Then b>=a>z; all small-prime divisibility strikes by p<=z are proper, so the interior CRT sieve has no small-prime self-divisor exceptions.  **Evidence:** independent derivation.

#### PR-094-013 · M
S_z consists of candidates for which no proper endpoint divisibility hit by a prime p<=z exists, and T_z=|S_z|.  **Evidence:** independent derivation.

#### PR-094-014 · M
An endpoint x<=E−3 surviving the small sieve is prime or has every prime factor exceeding z; if composite, its least prime factor lies in (z,H].  **Evidence:** independent derivation.

#### PR-094-015 · M
Because (z+1)^3>E, an endpoint x<=E−3 that survives the small sieve has at most two prime factors (counting multiplicity). Every surviving composite endpoint is therefore a semiprime.  **Evidence:** independent derivation.

#### PR-094-016 · M
For each survivor endpoint x, let k_z(x) count distinct proper prime divisors q with z<q<=H. Then k_z(x) is 0, 1, or 2, and x is composite exactly when k_z(x)>=1.  **Evidence:** independent derivation.

#### PR-094-017 · M
For k in {0,1,2}, 1_{k>0}=k−k(k−1)/2, so the complete endpoint incidence U equals B_z−D_z.  **Evidence:** independent derivation.

#### PR-094-018 · M
The raw *filtered* tail-incidence B_z equals the sum of k_z(a)+k_z(E−a) over surviving candidates. It does not use the prime-pair indicator.  **Evidence:** independent derivation.

#### PR-094-019 · M
The duplicate-intersection D_z sums choose(k_z(a),2)+choose(k_z(E−a),2) over survivors; since k<=2, this exactly removes all within-endpoint tail-owner duplication.  **Evidence:** independent derivation.

#### PR-094-020 · M
No third-order correction is required for a single surviving endpoint under the cube-depth cutoff; this is the exact depth-two overlap closure.  **Evidence:** independent derivation.

#### PR-094-021 · M
Counting composite *endpoints* gives U=PS+SP+2SS, whereas counting composite-contaminated *pairs* gives C=PS+SP+SS.  **Evidence:** independent derivation.

#### PR-094-022 · M
The exact algebra U=C+SS and T=G+C gives T−U=G−SS. This is an identity and not a separate strict-capacity proof.  **Evidence:** independent derivation.

#### PR-094-023 · M
Substituting U=B_z−D_z yields the exact compensated identity G=T_z−B_z+D_z+SS.  **Evidence:** independent derivation.

#### PR-094-024 · M
Since D_z>=0 and SS>=0, the independent modular ceiling implies the universally valid lower bound G(E)>=T_z(E)−B_z(E).  **Evidence:** independent derivation.

#### PR-094-025 · M
Thus B_z(E)<T_z(E) is a sufficient, purely modular finite certificate of at least one Goldbach pair for E; the implication holds for every E>=6 under the defined carrier.  **Evidence:** independent derivation.

#### PR-094-026 · M
In an interior CRT wheel, local admissible residues modulo odd p<=z number p−1 if p|E and p−2 otherwise; p=2 contributes one odd residue.  **Evidence:** independent derivation.

#### PR-094-027 · M
The full-wheel population product counts complete periods exactly, while an arbitrary translated physical prefix requires an explicit residue-prefix count; replacing that prefix by average density is unjustified.  **Evidence:** independent derivation.

#### PR-094-028 · M
Each summand of B_z is a count of physically placed CRT survivors on the two endpoint congruences modulo q, minus proper-endpoint self hits. It can be computed without checking whether any whole pair consists of primes.  **Evidence:** independent derivation.

#### PR-094-029 · M
The depth-two correction is within each endpoint; simultaneous q-divisibility of both endpoints is two distinct endpoint incidences and must not be subtracted as a duplicate.  **Evidence:** independent derivation.

#### PR-094-030 · M
The stronger numeric condition 4U<=3T is equivalent to 3PP>=PS+SP+5SS, not to positivity of G alone.  **Evidence:** independent derivation.

#### PR-094-031 · F
All 776,669 per-owner rows obey q>z, nonnegative and ordered sieved<=raw owner incidences, with group sums matching source U and U0.  **Evidence:** owner full ledger audit.

#### PR-094-032 · F
All 28,872 source target records satisfy T=G+C, U=PS+SP+2SS, T−U=G−SS, and 4U<=3T.  **Evidence:** owner full ledger audit.

#### PR-094-033 · F
All 99,996 cube-depth domain records through E=100,000 pass five independent integer identities and inequalities without exception.  **Evidence:** capacity full-ledger audit.

#### PR-094-034 · F
The smallest 3T−4U margin in the source cube-capacity total carrier is 3 at E=6; the interior minimum is 2 at E=32.  **Evidence:** capacity full-ledger audit.

#### PR-094-035 · F
A new SPF sieve independently reconstructed both survivor carriers at 266 selected even E above 100,000 through E=3,000,000; no 4U<=3T violations occurred.  **Evidence:** extension SPF audit.

#### PR-094-036 · F
For 135 selected even targets through E=10,000,000, the modular-only sieve verified exactly U=B_z−D_z on both carriers with no discrepancies.  **Evidence:** CRT modular second-order audit.

#### PR-094-037 · F
The strict independent modular certificate B_z<T_z held for all 135 selected targets in each of the two carriers. This is finite evidence, not an all-target theorem.  **Evidence:** CRT modular second-order audit.

#### PR-094-038 · F
A separate pure-Python trial-division oracle reproduced G, all four species, B_z, D_z and U for 254 targets (two carriers each), without importing the NumPy audit.  **Evidence:** scalar independent audit.

#### PR-094-039 · F
For E=10,006 interior, the new modular counts are T=195, B_z=145, D_z=31, U=114. Hence B_z<T with margin 50 and T−U=81.  **Evidence:** source reconciliation.

#### PR-094-040 · F
For E=100,000 interior, T=1714, B_z=1363, D_z=310, U=1053. The modular-only witness lower bound is 351, while the complete compensation improves T−U to 661.  **Evidence:** source reconciliation.

#### PR-094-041 · F
For E=1,000,000 interior, T=12837, B_z=11224, D_z=2177, U=9047. Thus the modular-only margin is 1613.  **Evidence:** independent extended CRT test.

#### PR-094-042 · F
For E=10,000,000 interior, the new exact CRT arithmetic finds T=95188 and B_z=83036, so the modular-only margin is 12152. This run is not a prime-pair enumeration.  **Evidence:** independent extended CRT test.

#### PR-094-043 · F
Within the selected CRT sample, both the total and interior carriers had zero modular-certificate misses; neither observation licenses extrapolation to every E.  **Evidence:** independent extended CRT test.

#### PR-094-044 · F
The raw historical U0 is a different and looser pre/post-filter envelope and must not be substituted for B_z in the independent-certificate inequality.  **Evidence:** comparison.

#### PR-094-045 · H
Formalize a physical carrier, a proper small-prime filter, and CRT-tail divisibility sums before relating them to Goldbach witnesses.  **Evidence:** Track BC handoff.

#### PR-094-046 · H
Prove the endpoint at-most-two-divisors lemma from z=ceil cube root E and the endpoint bound E−3; this is the key finite Bonferroni termination step.  **Evidence:** Track BC handoff.

#### PR-094-047 · H
Define B_z and D_z as finite sums over prime-tail residues. Prove U=B_z−D_z by pointwise indicators before taking Finset sums.  **Evidence:** Track C handoff.

#### PR-094-048 · H
Avoid using PP or measured G in constructing a proposed B_z upper bound. Use only translated residue counts, interval endpoints, and proper divisibility predicates.  **Evidence:** Track F handoff.

#### PR-094-049 · H
Target the independent inequality T_z>B_z; proving it for all even E>=6 suffices for Goldbach, but currently only selected finite E have been checked.  **Evidence:** V69 strict capacity handoff.

#### PR-094-050 · H
If T_z>B_z fails for some E, the exact correction T_z>B_z−D_z remains a second, stronger modular certificate. Proving either uniformly would suffice.  **Evidence:** V69 alternatives.

#### PR-094-051 · H
Preserve x=p self-divisor protection on the total carrier; on the interior carrier a>z makes this small-prime exception vacuous.  **Evidence:** small-prime diagonal.

#### PR-094-052 · H
The modular census uses known small primes only up to H; its proof structure does not depend on the fallible historical 12-base high-range Miller-Rabin claim.  **Evidence:** primality certification.

#### PR-094-053 · H
No original CSVs were modified, the full-census original files are hash registered, and the unavailable 432MB mixed-owner detail remains explicitly pending.  **Evidence:** data integrity.

#### PR-094-054 · H
Neither the finite data nor the exact combinatorial identities prove T_z>B_z for all E. No receiving-kernel lake build or Lean axiom check was performed in this batch.  **Evidence:** formal proof status.

## Scope, custody, and pending work
The original source files were read only. All hash digests are available in the Source Registry; scripts and JSON receipts are packaged separately. The 432 MB `cube_depth_mixed_owner_loads.csv` remains outside the single-file retrieval limit, and no partial slice is presented as an exhaustive audit of that source.

The essential unproved uniform step is `forall E even, E>=6: T_z(E)>B_z(E)` (or a weaker compensated inequality). The finite evidence does not establish it. The finite hypotheses can be tested/lean-certified per target independently of prime-pair enumeration, but all-target proof or counterexample remains the closure objective. No new Lean kernel build was performed here.
