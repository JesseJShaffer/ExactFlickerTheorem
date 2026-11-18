# Batch 093 — CRT Owner Proxy, Endpoint Charge, and Placement-Sensitive Capacity

**Prepared:** 2026-10-15 | **Integrity:** source originals read-only | **New numbered findings:** 47  
**Primary source-ledger comparisons:** 7,925,172; **independent arithmetic comparisons:** 22,883; **combined:** 7,948,055; **unexpected failures:** 0.

## Executive mathematical result

The newly reviewed `crt_owner_proxy_by_owner.csv` has **776,669** per-prime rows on the *interior* physical Goldbach carrier. Each rough survivor pair is either prime–prime (PP), prime–semiprime (PS), semiprime–prime (SP), or semiprime–semiprime (SS). Define T as rough survivors, G as PP, C as PS+SP+SS, and U as the **total composite-endpoint LPF owner incidences**. Then, for every even E>=6 with these definitions,

\[
T=PP+PS+SP+SS,\quad G=PP,\quad C=PS+SP+SS,
\]
\[
\boxed{U=PS+SP+2SS=C+SS},\qquad
\boxed{T-U=G-SS}.
\]

The two equations hold for all admissible E **as exact finite-set counting identities**, independent of any assertion of Goldbach. The source's observed strict `T>U` is therefore logically equivalent to the **stronger** statement `G>SS`, and *cannot be treated as an already-proven all-target capacity estimate*. This is the central finding of Batch 093.

## Exact all-target proof, at the definition level

Let A(E) be the physical unordered odd candidate carrier (total or interior) and let S_z(E) retain only pairs with no **proper** endpoint prime divisor <=z=ceil(E^(1/3)). Because both endpoints are <E, any rough composite has exactly two prime factors (multiplicity counted): if it had three, its size would be at least (z+1)^3>E. Every candidate belongs to exactly one of PP,PS,SP,SS. Define

\[
c_E(a)=\mathbf{1}_{a\text{ composite}}+\mathbf{1}_{E-a\text{ composite}},\qquad U(E)=\sum_{a\in S_z(E)}c_E(a).
\]

The values of c_E are 0,1,1,2 on PP,PS,SP,SS, respectively; summing gives the boxed identities. The proof only classifies endpoint factorization; it provides **no independent upper bound** for U(E).

An informative equivalent statement is the signed endpoint-charge identity

\[
\sum_{a\in S_z(E)}\bigl(1-c_E(a)\bigr)
=PP-SS.
\]

This is the exact bridge from first-owner incidences (Track C) to compensated signed capacity (Tracks BC/F).

## Finite numerical landmarks

| Population or comparison | Verified value | Scope |
|---|---:|---|
| Target rows in original CRT proxy | 28,872 | Interior, E=6..57,748 |
| Per-prime original incidence rows | 776,669 | E=30..57,748 |
| Sieve endpoint-incidence sum (U) | 12,169,804 | CRT proxy sample |
| Pair composite-capacity sum (C) | 10,373,211 | Same sample |
| Semiprime–semiprime sum (SS) | 1,796,593 | Same sample |
| Unsieved owner incidence sum (U0) | 114,040,931 | Same sample |
| Complete capacity rows with G>SS | 99,996 | Total + interior, E=6..100,000 |
| Observed 3/4 upper hypothesis tests passing | 99,996 | **Finite**; 4(C+SS)<=3T |
| Independent trial-division targets | 702 | 2,439,270 candidate pairs |

A **new finite candidate** for subsequent research is `4U<=3T`, found to hold throughout the 99,996 source cube-depth rows; the minimum observed `3T-4U` is 2. This is not established universally. It should not replace a placement theorem. In particular, for the *restricted midpoint-only* E=50 band, the single surviving pair is 25+25, giving T=1, U=2; the strict bound fails. The same occurs at E=286 with 143+143.

## Source custody registry

| Ref | Original source | Rows | Bytes | SHA-256 | Drive original |
|---|---|---:|---:|---|---|
| S01 | `crt_owner_proxy_by_owner.csv` | 776,669 | 61,623,892 | `a6b163630961ba0715210b7613c300f20069f553b30c198e85ae11a736721ed8` | [Original](https://drive.google.com/file/d/1HsXD3wEYRbEpjPWhkecOQXKY7_cJ7eLw/view) |
| S02 | `crt_owner_proxy_targets.csv` | 28,872 | 5,010,947 | `76d55d30c42b0ca9b997e1f9f5e53dc5e97829d160270f0cbbb2197ae313a7fa` | [Original](https://drive.google.com/file/d/1JVYpQZS6tf5nsr1rMg2-wDM_OmNCkYPr/view) |
| S03 | `cube_depth_capacity_targets.csv` | 99,996 | 39,262,563 | `51f98f26d904cb91539be02700b4ddf1b8074ecc545dd8d99c3d4b24941bf740` | [Original](https://drive.google.com/file/d/1X_lgKvaXJM5Xh6CYBgIf4v2HSPsaru7T/view) |
| S04 | `cube_depth_summary.csv` | 14,401 | 3,636,183 | `82fadcd0694a24f62086448b6eaca1cbca41ea6ee6ee0b8f655bb83c37221f1f` | [Original](https://drive.google.com/file/d/1a_MTQqyKrifQlxFAHptpg-HhnDXSMdI5/view) |
| S05 | `cube_depth_capacity_extrema.csv` | 2 | 1,274 | `42f133ddc6d8fd1dc85f9c44739dbfcb2492a109f0738b428d49feaa69efc88e` | [Original](https://drive.google.com/file/d/1H8-TvOcRIy5n3klk7V445HsEABnRt9Gm/view) |

**Not retrieved or reviewed:** `cube_depth_mixed_owner_loads.csv` (432,246,180 bytes, Drive ID `1q1U_RAVdxa_St07B8YgfF4-0YEYr2V7P`). The connector's original single-file transfer limit remains the blocker. No claims are made about its individual rows.

## Audits and exact scope

The primary audit traversed every proxy-target row, every per-prime owner row, and every total/interior capacity row; it checked cube-root bounds, prime owner eligibility, owner-group sums, 0-incidence records, exact species identities, target-crosswalks, and the 15/16 finite proxy indicators. It used independent NumPy primality flags only for source owner prime membership. The secondary audit independently trial-divided physical endpoints for 702 selected targets (including 627 in the proxy sample), reconstructing 2,439,270 candidate pairs and checking original per-prime owner incidences. "Checks" counts explicit assertions, not every integer visited by the underlying loops. Neither audit replays the full historical 432 MB mixed-owner file or proves a universal distribution inequality.

## V69/Lean handoff (specification; not a compiled Lean file)

Define `PhysicalCarrier`, `roughSurvivor`, `primePrimeCount`, `semiprimeSemiprimeCount`, and `endpointCharge` on the **same** total or interior carrier. Then formalize: (a) cube-depth endpoint classification, (b) `sum endpointCharge = PS + SP + 2*SS`, (c) `roughSurvivors - sum endpointCharge = PP - SS`, (d) the equivalence `roughSurvivors > charge ↔ PP > SS`, and (e) any independent placement-sensitive envelope as a **new** theorem requiring real proof, not a re-expression of PP or SS. Carry an explicit `domain` index and preserve midpoint-diagonal cases and proper-divisor exceptions. The strongest useful next claim is an inequality known *without evaluating the prime-pair census*, perhaps a nontrivial bound on signed owner overlap or an independently derivable physical CRT prefix correction. Do not assign universal theorem status to the observed finite 3/4 ratio.

## Numbered findings, source-linked

#### PR-093-001 — Source scope

S01 has 776,669 per-prime owner rows, spanning E=30 through 57,748; it was not included in the earlier detailed source review. **Source custody:** S01.

#### PR-093-002 — Source scope

S02 has 28,872 consecutive even targets from E=6 through E=57,748, restricted to the **interior** carrier. **Source custody:** S02.

#### PR-093-003 — Source scope

S03 has 99,996 rows, consisting of both total and interior carriers for 49,998 even targets E=6 through 100,000. **Source custody:** S03.

#### PR-093-004 — Source scope

S04 contains 14,401 earlier detailed cube-depth summaries and is a separate finite coverage ceiling from S02 and S03. **Source custody:** S04.

#### PR-093-005 — Source custody

Each available original dataset is retained read-only and addressed by exact Drive ID and current SHA-256. The archive stores registry and verifiers, **not rewritten original data**. **Source custody:** S01,S02,S03,S04,S05.

#### PR-093-006 — Cutoff semantics

S02 and S03 use the cube cutoff z=ceil(E^(1/3)), verified for all S02 rows via integer inequalities (z-1)^3<E<=z^3. **Source custody:** S02,S03.

#### PR-093-007 — Carrier semantics

In the interior domain, candidate lower endpoint a is odd and z<a<=E/2, with complementary endpoint b=E-a. The total domain permits a>=3. **Source custody:** S02,S03.

#### PR-093-008 — Proper obstruction

A prime p equal to a or b is not a composite obstruction; an endpoint is struck as composite only by a proper prime divisor. **Source custody:** S02,S03.

#### PR-093-009 — Cubic species theorem

When E>=6 and both endpoints are rough to z, each endpoint is prime or semiprime (with multiplicity). Three factors >z would yield a product >E. **Source custody:** S02,S03.

#### PR-093-010 — Species labels

S02 fields p1_p2, p2_p1, and p2_p2 are respectively prime–semiprime, semiprime–prime, and semiprime–semiprime pair counts on its interior carrier. **Source custody:** S02.

#### PR-093-011 — Pair partition

All 28,872 S02 rows satisfy T=G+C exactly, where G is prime–prime and C all composite-contaminated rough survivors. **Source custody:** S02.

#### PR-093-012 — Composite species partition

All S02 rows satisfy C=PS+SP+SS, assigning each composite-contaminated *pair* once. **Source custody:** S02.

#### PR-093-013 — Endpoint charge

A prime–prime rough pair contributes 0 composite endpoint incidences, a mixed pair contributes 1, and a semiprime–semiprime pair contributes 2. **Source custody:** S01,S02.

#### PR-093-014 — Exact incidence identity

All 28,872 rows satisfy **U=PS+SP+2SS=C+SS**; this is an exact species charge, not a probabilistic upper-envelope estimate. **Source custody:** S01,S02.

#### PR-093-015 — Exact signed identity

Consequently **T-U=G-SS** for every target under the given source definitions, not merely in the checked finite sample. **Source custody:** S01,S02.

#### PR-093-016 — Capacity upper bound

The elementary inequality C<=U holds universally because each contaminated pair has at least one composite endpoint; equality holds iff SS=0. **Source custody:** S01,S02.

#### PR-093-017 — Sharpness cases

In the 28,872-row source sample, U=C exactly for 268 targets and strictly exceeds C for the other 28,604. **Source custody:** S01,S02.

#### PR-093-018 — Excess endpoint charge

Across S02, U-C sums to **1,796,593**, exactly the aggregate SS count. This is endpoint multiplicity, not a newly discovered population of composite pairs. **Source custody:** S01,S02.

#### PR-093-019 — Aggregate volume

Across S02: sum(U)=12,169,804; sum(C)=10,373,211; sum(SS)=1,796,593. Their arithmetic difference is exact. **Source custody:** S01,S02.

#### PR-093-020 — Incidence vs pair capacity

A semiprime diagonal such as 25+25 at E=50 contributes U=2 but C=1. Collapsing both endpoint incidences to one owner loses the distinction needed for the signed gap. **Source custody:** S01,S02.

#### PR-093-021 — Strict capacity equivalence

For any target with this source carrier, **T>U if and only if G>SS**. It therefore implies Goldbach but is stronger than the mere existence of a prime pair. **Source custody:** S01,S02.

#### PR-093-022 — Finite positivity

All 28,872 S02 targets satisfy T>U, or equivalently G>SS; their minimum recorded gap is 1. **Source custody:** S02.

#### PR-093-023 — Extended finite positivity

All 99,996 S03 total/interior rows through E=100,000 satisfy G>SS; no universal all-target proof follows from the finite record. **Source custody:** S03.

#### PR-093-024 — Max finite species ratio

Among S03 interior rows the maximum SS/G is 0.4 at E=182 (G=5, SS=2); among total rows it is 1/3 at E=98 (G=3, SS=1). **Source custody:** S03.

#### PR-093-025 — Observed 3/4 ceiling

Every one of the 99,996 S03 rows satisfies **4(C+SS)<=3T**, and in fact 3T-4(C+SS)>=2. This is a new finite pattern, not a universal theorem. **Source custody:** S03.

#### PR-093-026 — Fractional ceiling caution

A universal 4U<=3T together with T>=1 would imply T-U>=ceil(T/4)>0; neither universal premise is established by these source files. **Source custody:** S03.

#### PR-093-027 — Raw envelope looseness

Across S02 the unsieved envelope U0 totals 114,040,931, versus 12,169,804 for U; U0 is not a usable strict capacity bound on most targets. **Source custody:** S01,S02.

#### PR-093-028 — Raw finite failures

Raw U0 satisfies U0>=C on all 28,872 targets, yet strict T>U0 holds on only 123 targets; equality at 21 and violation at 28,728. **Source custody:** S02.

#### PR-093-029 — By-owner aggregation

The sum of per-prime sieved incidence values in S01 reproduces S02 U for every group represented in S01. **Source custody:** S01,S02.

#### PR-093-030 — Raw owner aggregation

The per-prime raw incidence rows in S01 also sum to S02 U0 for every represented target. **Source custody:** S01,S02.

#### PR-093-031 — Owner-prime range

Every S01 owner prime q is actually prime, satisfies q>z, and q^2<=E-3; these bounds are necessary for proper composite endpoints within the physical carrier. **Source custody:** S01.

#### PR-093-032 — Zero recorded owners

27,340 S01 rows have zero sieved incidence but nonzero raw incidence; they are legitimate rows representing locally eliminated owner opportunities. **Source custody:** S01.

#### PR-093-033 — Float metadata

Owner/z and sqrt(E)/owner floating metadata match independent arithmetic to 1e-12; numerical trigonometric/real metadata is not necessary for the exact combinatorial identities. **Source custody:** S01.

#### PR-093-034 — Original 15/16 prediction

The 15/16 adjusted proxy prediction is <=T and strictly >U on all 28,872 S02 targets. This is finite evidence only; its interval-placement lower-bound premise needs independent proof. **Source custody:** S02.

#### PR-093-035 — Original floor failures

The original floor-proxy certificate is false at exactly E=10,12,14,16,50,62,98,182. Retain their original classification rather than substituting a different test predicate. **Source custody:** S02.

#### PR-093-036 — Original floor as lower bound

The unadjusted floor prediction is <=T on only 24,145 of 28,872 S02 rows, so it cannot be used as an unconditional lower bound even within that finite sample. **Source custody:** S02.

#### PR-093-037 — E=50 exact ledger

For E=50 interior, z=4, T=4, G=3, C=1, SS=1, U=2, so T-U=2=G-SS. **Source custody:** S01,S02.

#### PR-093-038 — E=286 midpoint obstruction

At E=286 the midpoint a=b=143=11*13 survives z=7, producing one SS diagonal; full interior has G=10, SS=1. **Source custody:** S02,S03.

#### PR-093-039 — Narrow-band counterexample

Restrict the E=50 carrier to the single midpoint split 25+25. Then T=1 and U=2, so T-U=-1: a positive full-carrier capacity margin cannot be inherited by arbitrary subwindows. **Source custody:** S02.

#### PR-093-040 — Second narrow-band counterexample

Restrict E=286 to midpoint split 143+143. The analogous restricted rough-survivor charge again has T=1 and U=2. **Source custody:** S03.

#### PR-093-041 — Cross-file source match

For all 28,872 S02 targets, T,G,C,SS,z agree exactly with the corresponding *interior* row in S03. Do not conflate total/interior populations. **Source custody:** S02,S03.

#### PR-093-042 — Independent selected reconstruction

A separate cached trial-division oracle reconstructed both species partitions on 702 selected targets, covering 2,439,270 physical candidate pairs. **Source custody:** S02,S03.

#### PR-093-043 — Independent owner reconstruction

For 627 selected S02 targets, the independent oracle reconstructed LPF composite-endpoint incidence totals and every supplied positive/zero q-owner allocation. **Source custody:** S01,S02.

#### PR-093-044 — Sample E=10006

Independent interior reconstruction at E=10,006 gives T=195, G=92, SS=11, U=114; hence T-U=81=G-SS. **Source custody:** S01,S02,S03.

#### PR-093-045 — Last source target

At E=57,748, the interior data reconstructs T=855, G=393, SS=80, U=542, leaving signed margin 313. **Source custody:** S01,S02,S03.

#### PR-093-046 — Lean theorem interface

Formalize endpointCharge(a,b):=(if Composite a then 1 else 0)+(if Composite b then 1 else 0), then sum it over the exact rough physical carrier before attempting any analytic envelope. **Source custody:** S01,S02.

#### PR-093-047 — V69 open dependency

The tautological endpoint-charge decomposition does not establish a universal strict margin. A genuinely independent inequality requires a placement-sensitive upper bound on U or another mechanism proving G>SS without assuming Goldbach. **Source custody:** S01,S02,S03.

## Completion and chain-of-custody

All source input files were opened read-only. Output files contain only research findings, programmatic SHA-256 provenance, test scripts, test results, and a batch manifest. The independent `Batch_093_Independent_Audit.py` and complete `Batch_093_Primary_Audit.py` are rerunnable with `BATCH093_SOURCE_DIR=/path/to/originals python3 ...`; the original research data is not modified.
