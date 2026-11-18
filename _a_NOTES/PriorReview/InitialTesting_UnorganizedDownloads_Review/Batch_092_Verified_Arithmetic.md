# Batch 092 — Cube-Depth Physical Capacity, Two-Stage First Ownership, and V69 Closure Handoff

**Prepared:** 2026-10-15  |  **Review:** read-only, source-preserving  |  **Findings:** 51
**Independent and source-ledger audit comparisons:** 7,385,518 passed (3,202,563 primary; 4,182,955 independent); zero unexpected failures.

## Executive conclusion

The cube-depth data supports a **two-stage, disjoint owner accounting** on specified Goldbach carriers: a smallest-eligible-prime rule eliminates interior candidates using factors at most z, and a left-priority rule assigns remaining composite-contaminated rough survivors to large prime owners. These are different ownership functions. The complete source target files show positive Goldbach margins for all even E=6..100,000. This is substantial finite evidence and exact definitional arithmetic, **not an unconditional proof of an all-target strict capacity inequality.**

**Source completeness alert.** `cube_depth_owner_capacity.csv` ends with an incomplete E=28,864 row group (236 of 246 composite survivors assigned); `cube_depth_exclusive_coverage.csv` ends with an incomplete E=28,850 group (5,826 of 6,592 early exclusions assigned). Never treat the final groups as complete certificates.

## Mathematical theorem interfaces

For even E>=6 put z=ceil(E^(1/3)), let A_tot(E)={odd a:3<=a<=E/2}, b=E-a, and A_int(E)={a in A_tot:a>z}. Proper-prime-strike is p|a and p<a, or p|b and p<b. Define S_int and S_tot by excluding proper strikes from primes <=z. Assign each struck interior candidate to the **minimum eligible small prime**. This gives a disjoint partition

\[|A_{\mathrm{int}}(E)|=|S_{\mathrm{int}}(E)|+\sum_{p\le z} F_p(E).\]

For each composite-contaminated a in S_tot, assign owner LPF(a) if a is composite, otherwise LPF(b). This is a unique **left-priority** owner >z, giving

\[|S_{\mathrm{tot}}(E)|=G_{\mathrm{tot}}(E)+\sum_{q>z} B_q(E).\]

The two identities are universal under the indicated definitions (disjoint partitions), independently of Goldbach. They do **not** imply the strict bound on the right-hand composite capacity needed for universal Goldbach; it would require an independent source-neutral inequality, rather than measuring B_q by classifying actual survivors.

### Owner rule counterexample to conflation

At E=10,006 the 11 semiprime–semiprime pairs may contribute composite incidences on both sides, but each rough-survivor pair receives exactly one late owner using left priority. Assigning the minimum endpoint LPF instead changes the per-prime owner distribution, even though total composite capacity remains 104.

## Source custody registry (originals unchanged)

| Ref | Original source | Rows | Bytes | SHA-256 prefix | Drive link |
|---|---|---:|---:|---|---|
| S01 | `cube_depth_capacity_targets.csv` | 99,996 | 39,262,563 | `51f98f26d904cb91539b` | [Original](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) |
| S02 | `cube_depth_exclusive_coverage.csv` | 107,969 | 9,153,997 | `d11a74ce1938baa6936c` | [Original](https://drive.google.com/file/d/15WZRhzk4wu904e03xc_RnrEo2nGJ55kf/view) |
| S03 | `cube_depth_owner_capacity.csv` | 269,238 | 39,657,363 | `247b5d4a7a1e0ccca85b` | [Original](https://drive.google.com/file/d/1kD80mPmkOBzbfyT0xe4oU_hBkpoIchas/view) |
| S04 | `cube_depth_summary.csv` | 14,401 | 3,636,183 | `82fadcd0694a24f62086` | [Original](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) |
| S05 | `cube_depth_capacity_extrema.csv` | 2 | 1,274 | `42f133ddc6d8fd1dc85f` | [Original](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) |
| S06 | `crt_owner_proxy_targets.csv` | 28,872 | 5,010,947 | `76d55d30c42b0ca9b997` | [Original](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) |
| S07 | `goldbach_extremal_range.csv` | 4,999 | 239,702 | `e5aa87b724d24ccf6a3b` | [Original](https://drive.google.com/file/d/1YlOKMdPixDl47LRkfHnm6LRONoo6mJQA/view) |
| S08 | `goldbach_extremal_residuals.csv` | 21 | 1,118 | `11f9850a5a21024ac5e2` | [Original](https://drive.google.com/file/d/174_gdHK6JMqrcJXt_8S6dRgvtN7eLTOY/view) |
| S09 | `uprst_theoremA_obsC.csv` | 9 | 7,736 | `5970a720a141c0f70ed4` | [Original](https://drive.google.com/file/d/1cI-aGRBB5Fqzd6geZujSP4trzAwwZqlN/view) |
| S10 | `uprst_results.csv` | 7 | 2,527 | `c7d9b15b8da77c5b1927` | [Original](https://drive.google.com/file/d/1XSPduLqABeN9Aw-Nd6Mflq80lwrz4r2g/view) |

**Additional pending source:** `cube_depth_mixed_owner_loads.csv`, Drive ID `1q1U_RAVdxa_St07B8YgfF4-0YEYr2V7P`, 432,246,180 bytes. It was **not** downloaded or hashed due to the connector's 256 MiB limit. Its contents have not been checked; do not infer anything about individual rows from it.

## Verified primary and independent audit scope

* Primary: 3,202,563 source-ledger comparisons, covering 99,996 capacity rows, 269,238 detailed late-owner rows, 107,969 small-prime owner rows, 28,872 proxy rows, 14,401 summary rows, and other source metadata.
* Independent: 4,182,955 comparisons; fresh SPF/prime oracle, 519 separately chosen even targets, 4,039,172 candidate pairs, 10,365 owner field comparisons, 1,130 pre-sieve owner comparisons, and all 4,999 small Goldbach extremal rows.
* Test scripts are rerunnable with `BATCH092_SOURCE_DIR=/your/source/directory python3 Batch_092_Primary_Audit.py` and the same command for `Batch_092_Independent_Audit.py`. Python environment requires only its standard library.

## Detailed numbered findings

#### PR-092-001 — Dataset scope
The capacity-target file contains 99,996 physical-domain rows: 49,998 even targets E=6..100,000, each reported in both total and interior domains. **Source custody:** S01.

#### PR-092-002 — Dataset scope
The 14,401-row cube-depth summary covers even E=6..28,806; it is not interchangeable with the 100,000-target ceiling. **Source custody:** S04.

#### PR-092-003 — Dataset scope
The large-owner capacity file contains 269,238 owner rows and extends into E=28,864, but its final E is incomplete. **Source custody:** S03.

#### PR-092-004 — Dataset scope
The exclusive small-prime coverage file contains 107,969 owner rows and ends mid-target at E=28,850. **Source custody:** S02.

#### PR-092-005 — Dataset scope
The CRT-proxy file contains 28,872 interior-domain targets E=6..57,748; its sample is shorter than the capacity file. **Source custody:** S06.

#### PR-092-006 — Cube-root cutoff
The source uses z=ceil(cuberoot(E)), verified exactly by integer cube inequalities over all 99,996 capacity rows. **Source custody:** S01.

#### PR-092-007 — Physical carrier
The total candidate population is the unordered odd split carrier a=3,5,...,floor(E/2), with b=E-a. **Source custody:** S01,S04.

#### PR-092-008 — Interior carrier
The interior subdomain removes candidate lower endpoints a<=z, including possible prime endpoints; it is not the same set as the total carrier. **Source custody:** S01,S04.

#### PR-092-009 — Exact source partition
For all 99,996 rows T=G+C, where T is rough-survivor count, G is true prime-pair count, and C is composite-contaminated survivor count. **Source custody:** S01.

#### PR-092-010 — Exact species ledger
For all 99,996 rows C=PS+SP+SS, and mixed count equals PS+SP; PP=G. **Source custody:** S01.

#### PR-092-011 — Cubic roughness
For E>=6, an endpoint below E with no prime factor <=ceil(cuberoot(E)) is either prime or has exactly two prime factors with multiplicity; three such factors would exceed E. **Source custody:** S01,S04.

#### PR-092-012 — Integer classification
The independent audit tested the cubic species ledger on 519 selected targets, reconstructing 4,039,172 physical candidate pairs from a fresh smallest-prime-factor table. **Source custody:** S01.

#### PR-092-013 — Finite positivity
The full capacity dataset records G>=1 and C<T for each tested E and in both domains; this does not establish a target-independent strict bound. **Source custody:** S01.

#### PR-092-014 — Finite critical gap
The source records positive critical_gap_D for all 49,998 targets in each domain; the normalized gaps use source-specific weighted definitions. **Source custody:** S01,S05.

#### PR-092-015 — Total survivor aggregate
Across total-domain targets E=6..100,000, the source counts 54,145,847 rough survivors, 25,366,982 prime pairs, and 28,778,865 composite survivors. **Source custody:** S01.

#### PR-092-016 — Interior survivor aggregate
Across interior-domain targets E=6..100,000, the source counts 53,988,132 rough survivors, 25,269,147 prime pairs, and 28,718,985 composite survivors. **Source custody:** S01.

#### PR-092-017 — Endpoint distinction
Subtracting domains leaves 157,715 endpoint survivors, including 97,835 true prime pairs and 59,880 composite-contaminated survivors across the whole target sweep. **Source custody:** S01.

#### PR-092-018 — Semiprime-square invariant
The SS count is unchanged when restricting from total to interior: a semiprime left endpoint cannot be <=z after the cube-depth sieve. **Source custody:** S01.

#### PR-092-019 — Density maximum (total)
The largest recorded normalized mixed load is Q=0.447213595499958 at E=38 for the total domain. **Source custody:** S05.

#### PR-092-020 — Density maximum (interior)
The largest recorded normalized mixed load is Q=0.636195832004572 at E=62 for the interior domain. **Source custody:** S05.

#### PR-092-021 — Minimum critical gap (total)
The minimum source-weighted critical gap in the total domain is 1 at E=6. **Source custody:** S05.

#### PR-092-022 — Minimum critical gap (interior)
The minimum source-weighted critical gap in the interior domain is 0.552786404500042 at E=32. **Source custody:** S05.

#### PR-092-023 — Exact small-prime exclusion
For interior candidate a, an elimination occurs exactly when a composite endpoint has a proper LPF <=z; the first obstruction owner is the minimum of the two eligible endpoint LPFs. **Source custody:** S02,S04.

#### PR-092-024 — Disjoint early ownership
Exclusive per-prime coverage sums to the total eliminated interior candidate count for every complete source target E<=28,848. **Source custody:** S02,S01.

#### PR-092-025 — Early-stage endpoint safety
Proper-divisor semantics means a small prime that is itself an endpoint survives; merely being divisible by itself does not classify it as composite. **Source custody:** S02,S04.

#### PR-092-026 — Exact late ownership
Among surviving pairs with at least one composite endpoint, the owner is LPF(left) when left is composite, otherwise LPF(right). **Source custody:** S03,S04.

#### PR-092-027 — Ordered owner differs from minimum
The late owner can differ from min(LPF(left), LPF(right)) on SS pairs; assigning the smaller across both endpoints does not reproduce the owner CSV. **Source custody:** S03.

#### PR-092-028 — Late owner disjointness
The sum of unique_total for all large owner primes equals total composite capacity for every complete owner target E<=28,862. **Source custody:** S03,S01.

#### PR-092-029 — Owner side identity
Every owner row satisfies unique_total=unique_left+unique_right; component counts are allowed to exceed unique counts because SS overlaps are assigned only once. **Source custody:** S03.

#### PR-092-030 — Zero unique owner rows
2,908 owner-file rows have unique_total=0; these are valid populated component-incidence records, not errors or missing CSV rows. **Source custody:** S03.

#### PR-092-031 — Small vs large allocation
Small-prime elimination uses globally minimal endpoint obstruction, whereas late composite ownership uses left-endpoint priority. These are two distinct but individually disjoint partitions. **Source custody:** S02,S03.

#### PR-092-032 — Source tail gap — large owners
The last owner target E=28,864 has assigned unique_total=236 versus 246 composite survivors in the complete benchmark: 10 unassigned in the truncated tail. **Source custody:** S03,S01.

#### PR-092-033 — Source tail gap — early coverage
The last exclusive target E=28,850 has 5,826 assigned eliminated candidates versus 6,592 in the full benchmark: 766 unassigned in the truncated tail. **Source custody:** S02,S01.

#### PR-092-034 — Ray-count telescope
For every row of the 14,401-target summary, total_ray_strikes − overlap_waste = covered_interior_candidates. **Source custody:** S04.

#### PR-092-035 — Interior fracture
For each complete summary target, covered_interior_candidates + uncovered_interior_candidates = interior_count, and uncovered equals interior rough survivors. **Source custody:** S04,S01.

#### PR-092-036 — Owner count agrees with summary
The left-priority owner sums equal total_composite_capacity, not interior_composite_capacity; the latter can differ because endpoint survivors were excluded. **Source custody:** S03,S04.

#### PR-092-037 — Independent owner reconstruction
The independent selected-target audit reproduced unique-left, unique-right, component-left, component-right, and unique-total allocations, in 10,365 field-level comparisons. **Source custody:** S03.

#### PR-092-038 — Independent early owner reconstruction
The independent selected-target audit reproduced first small-prime elimination owner counts in 1,130 owner-level comparisons. **Source custody:** S02.

#### PR-092-039 — Practical example E=10,006
The total cube-depth ledger has G=92, PS=66, SP=27, SS=11 and C=104; late ownership assigns 38 left-first and 66 right-only candidates. **Source custody:** S01,S03.

#### PR-092-040 — Practical example E=20,006
The total cube-depth ledger has G=201, C=229; its 38 SS candidates produce 38 overlapping right-component incidences but not double-counted owner capacity. **Source custody:** S01,S03,S04.

#### PR-092-041 — Proxy is a distinct upper bound
Across the 28,872 source proxy targets, the finite inequalities C<=U<T and U<=U0 hold, where U is the sieved-owner proxy and U0 the raw envelope. **Source custody:** S06.

#### PR-092-042 — Proxy benchmark and bounds
The proxy file benchmark T=G+C agrees with the interior rows of the long capacity file on all 28,872 overlapping targets. **Source custody:** S06,S01.

#### PR-092-043 — Eight floor-proxy exceptions
floor_proxy_certificate fails at E=10,12,14,16,50,62,98,182, while the actual-survivor proxy flag is true throughout the recorded range. **Source custody:** S06.

#### PR-092-044 — No all-target proxy inequality established
The finite source-flag success does not provide a source-independent universal proof of C<=U<T or of the required V69 strict margin. **Source custody:** S06.

#### PR-092-045 — Extremal independent check
All 4,999 Goldbach extremal-range rows E=4..10,000 were independently checked for exact pair count, most-balanced pair, most-extreme pair, and both widths. **Source custody:** S07.

#### PR-092-046 — Extremal widths
The historical G_min and G_max in the extremal file mean full pair widths q−p; they are twice the midpoint witness radius, not K_min itself. **Source custody:** S07,S08.

#### PR-092-047 — UPRST source separation
The two UPRST datasets contain seven shared cube-depth targets and nine theorem-A targets; shared G_cube, C, P and card fields reconcile. **Source custody:** S09,S10.

#### PR-092-048 — Different UPRST carriers
The UPRST raw-carrier Goldbach count may differ from its cube-carrier count, so raw-versus-cube residual signs must not be combined without carrier transfer. **Source custody:** S09,S10.

#### PR-092-049 — Unretrieved high-volume owner data
The 432,246,180-byte cube_depth_mixed_owner_loads.csv exceeds the current single-fetch size limit, so its individual rows have not been audited here. **Source custody:** S03.

#### PR-092-050 — V69 Lean theorem handoff
Formalize separate SmallStrikeFirstOwner and LargeResidualLeftPriority partitions, then derive the exact two-stage capacity telescope on a common carrier. **Source custody:** S01,S02,S03,S04.

#### PR-092-051 — Strict closure gate remains distinct
The universal Goldbach step would follow from an independently established bound U(E)<T(E) together with C(E)<=U(E); finite successful flag scans do not supply those quantified lemmas. **Source custody:** S01,S06.

## Edge cases and exclusions

1. Zero-unique rows are legitimate: 2,908 owner rows have no first-owner allocation but may still record component incidences. A zero row is not a source-integrity error.
2. The final group in each detailed owner file is only partially present. Full-owner equalities were asserted only for E<=28,862 and early exclusive assignments only for E<=28,848.
3. The source's weighted `critical_gap_D`, singular-series normalized `Q`, and proxy flags are not independently established all-target inequalities. Interpret them as exact source formulas and finite results until the quantifiers and admissibility hypotheses are discharged in Lean.
4. The UPRST historical raw-vs-cube carrier counts are not universally interchangeable without endpoint and rough-cutoff corrections.

## Lean development handoff to Sol (without modifying the kernel)

1. Introduce `smallStrikeOwner(E,a)` selecting the **minimum** proper small obstruction when one exists; prove uniqueness and small-strike disjointness.
2. Introduce `residualLeftOwner(E,a)` selecting left LPF if composite, else right LPF; prove its totality and uniqueness for non-Goldbach cube-depth survivors.
3. Formulate both exact finite-set partitions and the endpoint-preserving total/interior transfer as carrier-indexed theorems.
4. Prove semiprime-or-prime classification from `(ceilCubeRoot E)^3 >= E` and the strict endpoint bound `< E`.
5. Keep `ownerProxyUpperBound` separate from `ownerBenchmarkCount`: the unproved quantified inequality `C(E)<=U(E)<T(E)` must be derived from independent capacity/coset constraints before combining it with `G=T-C`.
6. Preserve incomplete source-tail and eight floor-proxy exception regression tests. Do not use the 432MB unavailable file as an implicit completed certificate.

**Custody:** Read-only access; original source bytes are not changed. The SHA-256 values above are for fetched originals. The generated report and audit ZIP are new, versioned outputs.
