# CatalanConstant — Additive Compatibility Note 03/05
## Count Semantics and LPF/GPF Ownership Dictionary

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Status:** `ADDITIVE_COMPATIBILITY_NOTE / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Companions:** `CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md`; `CatalanConstant_Additive_02_SQ_C_Source_Relations_and_Construction_History_2026-10-19.md`  
**Canonical authority:** The Director-approved five `CatalanRefocus` guidance documents, locally canonical within the Catalan project and this conversation. Wider 5UP canonicalization awaits external review.  
**Change control:** This dictionary adds interpretation and reference names only. All accepted run rows, exact fractions, counts, source signatures, theorem IDs, historic labels, and existing files remain unchanged.

## 1. Purpose: identify the object before its count

CatalanConstant (CC/SE), CatalanRefocus (B02–B05/D6), and the predecessor CatalanResearch (T/CF) all count valid but different objects. For accurate comparisons, record **what is being counted**, **which population is selected**, **which ownership rule applies**, **what weights are used**, and **whether a value is exact or an archived finite observation**. An equality between two numbers is meaningful only after those objects and selection rules are matched.

This is a non-destructive terminology crosswalk. It does not rename any historical schema field or equate records from different experimental carriers. Mathematical definitions in Sections 2–5 are universal within their declared domains; the figures in Section 6 are accepted **finite-domain** checkpoint values; optional crosswalk columns in Section 7 are proposed documentation fields, not directives to change producer programs.

## 2. Canonical objects and basic integer counts

For `N >= 1`, let `e_p = v_p(N)`, with finite prime support `Supp(N)={p:e_p>0}`. Then:

| Name / optional reference symbol | Exact object | What one unit means |
|---|---|---|
| Canonical integer `N` | `N=∏_p p^{e_p}` with its unique valuation map | One **distinct positive integer**, independently of how many factor groupings are recorded |
| Integer occurrence in a selected set `F` | `1_{N∈F}` | One canonical member of the expressly defined **set** `F` |
| Prime-source count `ω(N)` | `#Supp(N)` | One **distinct prime**, regardless of exponent |
| Total prime-factor count `Ω(N)` | `Σ_p e_p` | One prime factor **with multiplicity** |
| Singleton-source count | `#{p:e_p=1}=ω(R)` | One prime with exponent exactly 1 |
| Square-bearing-source count `A(N)` | `#{p:b(e_p)≥1}` | One prime with a positive canonical square backbone |
| Square-block count `B(N)` | `Σ_p b(e_p)=Ω(S)` | One elementary `p²` block (prime powers counted by depth) |
| Cube-correction-source count `C_#(N)` | `#{p:c(e_p)=1}=ω(C)` | One prime with a canonical cube correction |
| Positive-even-exponent-source count | `#{p:e_p≥2,\ e_p\text{ even}}` | One prime whose **total** exponent is positive and even |
| Prime-source *identity* | Sorted list of actual pairs `(p,e_p)` | The named source and its exact depth, preserved for reconstructing `N` |

Here `b(e)` is `0` for `e∈{0,1,3}`, `e/2` for positive even `e`, and `(e-3)/2` for odd `e≥5`; `c(e)=1` exactly for odd `e≥3`. For the singleton flag `a(e)=1_{e=1}`, the accepted identities are

\[
 e=a(e)+2b(e)+3c(e),\quad N=RS^2C^3,\quad \Omega(N)=\omega(R)+2\Omega(S)+3\omega(C).
\]

**Important:** `A(N)` counts prime *sources*, whereas `B(N)=Ω(S)` counts square *blocks*. At `N=7^6`, `A=1` but `B=3`. An exponent-five prime is square-bearing and cube-bearing, but its total exponent is odd. Therefore `positive-even-exponent-source count` and `square-bearing-source count` are different statistics.

For `N=1`, all positive-source sets are empty, `ω=Ω=A=B=C_#=0`, and the canonical empty product has exactly one admissible history. `N=0` remains the additive/modular zero anchor, outside multiplicative prime-factor counts, LPF/GPF ownership, and reciprocal-square Catalan sums.

## 3. SQ/C source-pair counts, labels, and history counts

Define the **sets** of actual prime sources

\[
Q(N)=\{p:b(e_p)>0\},\qquad C_s(N)=\{p:c(e_p)=1\},\qquad J(N)=Q(N)\cap C_s(N).
\]

With `A=|Q(N)|`, `C_#=|C_s(N)|`, `I=|J(N)|`, the exact source-relationship counts are:

\[
\boxed{I=\#\text{ same-source SQ/C prime correspondences}},\qquad
\boxed{D=A C_\#-I=\#\text{ distinct-source SQ/C ordered source pairs}}.
\]

The `AA`/`AB`/`BOTH`/`NONE` **label** of one canonical source signature is determined by whether `I` and `D` are positive:

| Exclusive CC-07 relational label | Test | One counted label represents |
|---|---|---|
| `NONE` | `I=0,D=0` | A canonical integer/selected occurrence with neither relationship |
| `SQ/C-AA` | `I>0,D=0` | One with only shared-prime SQ/C relationships |
| `SQ/C-AB` | `I=0,D>0` | One with only distinct-prime SQ/C relationships |
| `BOTH` | `I>0,D>0` | One displaying both relationship types |

The **label count** in a dataset and the **sum of source-pair multiplicities** are separate totals: one AB-labeled integer can have several `D` source pairs. E.g., `7²·11³·13³` has `I=0`, `D=2`, and **one** AB label. The source index is an actual prime, not a count of repeated square blocks. Generic CatalanRefocus A/B links between other contributor roles (`P/SQ`, `SQ/SQ`, `P/C`) are separate from the CC-07 *SQ-to-C-specific* label.

Construction histories introduce a third count. Under the approved unordered same-prime square-block grouping / single-cube grammar, define

\[
 h_p(e)=\operatorname{part}(b(e)),\qquad
 \boxed{m(N)=\prod_{p\mid N}h_p(e_p)},\qquad
 \text{history surplus}(N)=m(N)-1.
\]

- **Unique integer count:** `1` per distinct `N`.
- **Construction-history count:** `m(N)` per `N`, potentially greater than one.
- **Extra histories:** `m(N)-1`, counting beyond the unique canonical outcome.
- **Number of history-positive integers:** `#{N:m(N)>1}` over a stated finite set; this can differ from `Σ_N(m(N)-1)`.
- **Alternate-history prime-source incidence:** `H(N)={p:h_p(e_p)>1}`; `|H(N)|` counts primes enabling alternatives, not all histories.

For example, `N=7⁴·11⁴` has one unique integer, two alternate-history prime sources, four allowed histories, and three surplus histories. The D5 product expansion and D6 LPF-ordered telescoping give two exact accounting schemes for the same surplus:

\[
 m(N)-1=\sum_{\varnothing\ne T\subseteq\mathrm{Supp}(N)}\prod_{p\in T}(h_p(e_p)-1)
 =\sum_{i=1}^k(h_{p_i}(e_{p_i})-1)\prod_{j<i}h_{p_j}(e_{p_j}),\quad p_1<\cdots<p_k.
\]

D6's three binary **location** indicators—alternate history at LPF source, at any interior prime, or at GPF source—are an additional grouping of `H(N)`. For a diagonal owner shell `LPF=GPF`, there is one prime source, and the endpoint/interior three-position classification is handled as a distinct case.

## 4. Ownership dictionary: construction owner, first owner, and physical endpoint

For `N>1`, let

\[
 r=\mathrm{LPF}(N)=\min\{p:p\mid N\},\qquad
 g=\mathrm{GPF}(N)=\max\{p:p\mid N\}.
\]

| Ownership name | Operational meaning | Applicable arithmetic |
|---|---|---|
| `GPF` combinatorial construction owner `g` | Greatest participating source prime. Eligible source alphabet is `≤g`, with source exponents of arbitrary positive depth | Finite source alphabet; stage-by-stage GPF species combinatorics |
| `LPF` arithmetic/calculation owner `r` | Least participating source prime. LPF-first traversal uses ascending `2,3,5,...` (odd Catalan support begins at 3) | Infinite forward cofactor possibilities for fixed LPF |
| Joint integer owner `(r,g)` | Both endpoints of the integer's actual prime support | Disjoint shell `J_{r,g}={N>1:LPF(N)=r,GPF(N)=g}` |
| Composite first-sieve owner | Least prime causing the **eligible composite** to enter the first-owner strike population | Requires compositeness and its chosen physical sieve/domain membership |
| Exact owner-prime exponent `v_r(N)` | Multiplicity of the LPF prime in `N` | Separate from knowing merely that `r\mid N` |
| SQ/C or alternative-history *source location* | Whether a contributing prime equals LPF, lies strictly between LPF and GPF, or equals GPF | Source-specific incidence, independently of the owner assignment |
| Mirrored or shifted **physical endpoint owner** | LPF (if composite) of an actual physical endpoint whose value is selected by the native MUR/Wave/Shear geometry | The endpoint must be factored independently of any Catalan root/index used to label or weight the observation |

The universal multiplication identities are `v_p(ab)=v_p(a)+v_p(b)`, `LPF(ab)=min(LPF(a),LPF(b))` and `GPF(ab)=max(GPF(a),GPF(b))` for `a,b>1`. A completed integer is counted once in exactly one joint owner fiber. In a product with `r<g`, the minimum and maximum sources coexist; for `r=g`, the integer is a positive prime power. The prime singleton is separated from the composite first-owner strike class where required.

**Finite GPF constructions versus infinite LPF forward sets.** A fixed GPF `g=p_n` offers finitely many source primes `≤g`, but has infinitely many integers across unbounded exponent depth. A fixed LPF `r` permits arbitrary larger prime cofactors. Neither description introduces a universal exponent cutoff. At a declared finite interval, exact power-activation or cofactor bounds instead determine the local admissible depth.

**Semiprime horizon.** Including prime squares, the GPF-`p_n` two-prime-factor family is exactly `{p_i p_n : 1≤i≤n}`, of cardinality `n`, ending at `p_n²`. The first distinct-prime extension `p_n p_{n+1}` changes GPF to `p_{n+1}` and retains LPF `p_n`. Higher Exact Species retain GPF `p_n` beyond `p_n²` when exponents/source patterns warrant. For any composite `N` with LPF `r`, `N≥r²`; this is the composite first-owner square-activation bound.

**Fixed-pattern GPF count.** For a fixed exponent multiset `E={e_1,...,e_k}` assigned to `k` distinct sources, with `m` eligible smaller primes than fixed GPF `g` and `c_j` multiplicities of equal exponent roles, the canonical distinct-integer count is

\[
\boxed{D_g(E)=\binom{m}{k-1}\frac{k!}{\prod_j c_j!}},\quad 1\le k\le m+1.
\]

Here `m=n-1` in the full prime sequence and `m=n-2` for the odd-prime Catalan support when `g=p_n`. The corresponding *grammar-specific history count* is `P_g(E)=D_g(E)∏_i part(b(e_i))`. These are combinatorial shell counts for a **specified exponent pattern**, not counts of physical window strikes and not total cardinalities of unbounded GPF populations.

## 5. Data-carrier dictionary: which historical unit is being counted?

| Carrier / measurement unit | Definition or selection requirement | Aggregation guard |
|---|---|---|
| Distinct canonical integer | Set member `N` identified by its numeric value (or full prime-exponent vector) | Deduplicate by integer only when studying a declared integer set |
| Physical window **occurrence** | One indexed event attached to a run, wave/window, position, endpoint, and applicable owner selection | The same integer may appear in multiple windows/roles; preserve native event keys and multiplicity |
| Grouped owner/species row | One row of a native grouped fine-owner or species-signature table | A group row can summarize multiple physical occurrences; its count is not automatically the number of distinct integers |
| Selected GPF-cap covered occurrence | An occurrence satisfying a run's source-ownership/key-selection and prime-cap conditions | Cap-coverage denominator is the declared fixed physical population, not the whole integer universe |
| Exact rational coefficient record | An indexed sum/coefficient for a stated `(owner,signature,alphabet,depth/weight)` key | One coefficient can aggregate multiple integers; `full`, `depth4` and `tail` remain separate rational fields |
| Construction path | One permitted unordered square-block grouping at each actual prime source | History count may exceed canonical integers; does not create a new occurrence or Catalan term |
| SQ/C source pair | One selected `(square-source,cube-source)` pair | Count `I` or `D`, not merely the binary relation label |
| LPF/GPF joint shell | Set of integers with a fixed ordered owner pair `(r,g)` | Exact integer membership; physical sample is a separately selected subset |
| Signed integer **character count** | `Σ_{N∈F} χ₄(N)` over a declared set or occurrence carrier | Integer sum of signs, distinct from rational reciprocal-square mass |
| Signed Catalan **mass** | `Σ_{N∈F} χ₄(N)/N²` with the particular selection and multiplicity explicitly stated | An exact rational for finite `F`; intrinsic Euler terms counted once per canonical integer unless separately labeled otherwise |
| Unsigned reciprocal-square mass | `Σ_{N∈F}1/N²` under the same selection rule | Tracks magnitude independently of cancellation |
| History-weighted signed mass | `Σ_{N∈F}m(N)χ₄(N)/N²` for a declared integer set | Comparison statistic kept apart from ordinary Catalan mass |
| Physical paired `+2` mass | Existing CC/CF paired formula indexed by physical `x` and its selected occurrences | Use native physical `x`, not a substituted source-root `N`; preserve its original sign and denominator |

**Recommended descriptive practice (additive only):** every displayed table or derived analysis should state `source_run`, `population`, `count_unit`, `selection_condition`, `owner_axis`, `species_representation`, `weight`, `exact_domain`, and `verification_receipt`. These are metadata suggestions, not a request to alter accepted output schemas.

### Physical first-owner and power-exponent distinctions

For an explicitly defined physical interval `I`, define `E_p(I)={n∈I:n composite, p\mid n, n≥p²}` and, for earlier primes `S`, the newly prevented set `New_p(I;S)=E_p(I) \setminus \bigcup_{q∈S}E_q(I)`. When `S` comprises *all* primes smaller than `p`, `New_p` selects the physical composite integers with `LPF=p`. Without a complete predecessor alphabet, the first-sieve owner is relative to the chosen sieve, not automatically the absolute LPF.

At a factorial anchor `B=m!` with previous-prime primorial `W_m` and next prime `r`, the `CatalanRefocus` accepted finite owner population uses `n=B+s`, `1≤s≤L`, `r\mid n`, `gcd(s,W_m)=1`, `n≥r²`. Exact owner exponent is obtained from nested divisibility counts (`K_e-K_{e+1}`), not by counting all divisible-by-`r^e` numbers as newly owned. This preserves the historical B02 distinction among divisor, owner, exponent, and cofactor.

For a paired MUR/Catalan physical study, the integer used in the Euler coefficient, the paired physical coordinate `x`, and left/right mirrored endpoints may all be different values; their owners are calculated on the appropriate value, with native Wave/Shear/Prefix placement kept as separate coordinates.

## 6. Historical checkpoint arithmetic: explicit units and domains

### CatalanConstant CC-07 / SE-02-X1

**Fixed selected physical carrier:** `1,152` sampled windows across the declared waves and scale families. It contains **3,249,964 obstruction occurrences**, partitioned as follows:

| Exclusive SQ/C occurrence label | Occurrences |
|---|---:|
| `NONE` | 3,249,458 |
| `SQ/C-AA` | 150 |
| `SQ/C-AB` | 356 |
| `BOTH` | 0 |
| **Total** | **3,249,964** |

The same lineage reports **783,980 grouped fine-owner rows**. These are a different carrier; no equality with unique-integer cardinality is presumed.

**Accepted SE-02-X1 cap-997 subset:** **122,390 covered physical occurrences** in its specified cap-selected support, with exclusive labels `NONE=122,178`, `AA=54`, `AB=158`, `BOTH=0`. Its **7,443 fine physically targeted rational coefficient records** are coefficient-key records rather than occurrence counts. The quotient `122,390/3,249,964` corresponds to about `3.7659%` coverage of the frozen fixed occurrence denominator. `GPF≤997` and any other actual selection criteria remain those of the accepted run manifest; this dictionary does not broaden them.

### CatalanRefocus B02–D4

**Separate factorial-anchor carrier:** `B=10!=3,628,800`, `L=2,000,000`, owner `r=11`, physical integers in `(B,B+L]` selected by the accepted first-owner predicate. The B02/D3 checkpoint records:

| Measurement | Exact accepted count |
|---|---:|
| Distinct physical first-owner-11 integers | 41,559 |
| Allowed construction histories across those integers | 41,588 |
| Surplus histories | 29 |
| Integers with more than one history in this cohort | 29 |
| Integers with exactly one history in this cohort | 41,530 |

In this particular finite cohort, every one of the 29 integers with alternatives has exactly two histories; the equality between `#alternate-history integers` and `#surplus histories` is a *dataset-specific property*. D4 identifies **28** eligible first-owner `11⁴a` integers plus **one** cross-source `11·13⁴·17`. The D6 source-location split assigns **28** to an LPF-source alternate-history incidence and **one** to an interior-source incidence. These figures are not added to the CC-07 obstruction population.

### Signed sums must retain their units

The same B02 finite integer carrier has an accepted *signed integer character count* of `−1`, while its *signed reciprocal-square Catalan mass* is approximately `−7.593742563676762 × 10^-14`, with its exact rational saved in the original reducer results. D3's signed **history surplus mass** is a distinct weighted sum, approximately `−3.1197755480 × 10^-14`. These three statistics share a selected integer population but are different functions of that population.

## 7. Proposed reference fields and a non-destructive reconciliation procedure

These are **proposed documentation columns**, not mandatory modifications of historical files:

| Proposed reference field | Value to record | Native source to preserve |
|---|---|---|
| `source_run` / `source_file` | Accepted run ID, file, and original row or event key | Existing immutable manifest / receipt |
| `population_domain` | Integer set, wave/window selection, or owner shell | Existing experiment definition |
| `count_unit` | Integer / occurrence / source pair / group row / coefficient key / history | Original numeric count |
| `canonical_exponents` | Ordered actual `(p,e_p)` map if available | Canonical species source data |
| `owner_pair` | `(LPF,GPF)` of the actual integer | Native owner definitions |
| `physical_endpoint_owner` | LPF of a separate endpoint when selected | Native physical coordinate / endpoint source |
| `sq_c_pair_multiplicity` | `(I,D)` | Derived from actual prime sources or verified five-state signature |
| `sq_c_label` | `NONE,AA,AB,BOTH` | Existing CC/SE occurrence field where present |
| `history_multiplicity` / `alt_source_set` | `m(N)` and `H(N)` under accepted CatalanRefocus grammar | B05/D5/D6 definitions |
| `weight_semantics` | `chi4`, `chi4/n²`, `1/n²`, history-weighted, or physical paired `+2` | Original source equation |
| `evidence_class` | `UNIVERSAL_EXACT`, `EXACT_DOMAIN_RESTRICTED`, `EXACT_FINITE_COUNT`, etc. | CatalanRefocus living registry and source audit |

A future reconciliation **if separately authorized** can proceed in read-only order: (1) identify the exact historical carrier; (2) transcribe its original count and weight meaning; (3) derive deterministic crosswalk coordinates from available canonical exponents; (4) compare additive totals **only inside the same carrier and weight**; (5) keep all historic IDs, source bytes and original theorem claims; (6) write any new output under a new filename. No computation or data migration is included in Step 03.

## 8. Evidence hierarchy and source references

**Catalan-local canonical guidance:**

1. `01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md` — owner definitions, semiprime horizon, fixed-pattern bounds, physical first-owner distinction. [Drive source](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view)
2. `02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md` — source-indexed grammar, exact species, fixed-GPF counts, histories. [Drive source](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view)
3. `03_Catalan_Connection_Research_and_Test_History_2026-10-19.md` — B02–D6 finite historical evidence and signed mass. [Drive source](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view)
4. `04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md` — optional target-dependent physical owner projections. [Drive source](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view)
5. `05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md` — domain/evidence status and stable theorem references. [Drive source](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view)

**Earlier additive compatibility documents:**

- Step 01: [Canonical-to-Historical Exact Species Crosswalk](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view).
- Step 02: [SQ/C Source Relationships and Construction-History Classification](https://drive.google.com/file/d/1wURJ14ByJV8ze89dcIb26C6d1TUa-ZW9/view).

**Historical research receipts:** Accepted CC-07 / SE-02-X1 exact-owner/source records and rational coefficient archives; CatalanRefocus `runs/B02-m10-L2m-v1/`, `runs/B05-D3-B02-m10-L2m-v1/`, D4 exact fourth-power reconstruction, and D6 source-incidence research notes. Source-specific values above retain their accepted provenance and domains. This note is a dictionary and introduces no new independent experiment or kernel certification.

## 9. Completion / stop boundary

This is **Document 03 of 05 only**. It is additive to the previous two compatibility notes. **Document 04 (intrinsic-versus-physical weighting/domain crosswalk)** and **Document 05 (theorem/evidence/adoption index)** require subsequent explicit user continuations. No existing canonical guidance, historical output, research plan, or Lean file is altered by this step.

---

## Additive canonical clarification — Indexed contributors and source subscripts (2026-10-19)

**Record class:** `CANONICAL_CATALAN_LOCAL / APPEND_ONLY_CLARIFICATION`. This appendix records the Director's previously resolved source-index rule. Its authority is within the Catalan project and this conversation; broader 5UP adoption awaits the separate external review. All earlier source statements, theorem IDs, formulas, acceptance receipts, physical data and research decisions above remain intact.

### Original Director instruction and resolved notation

The original Part 2 instruction, preserved in `02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md`, Section 1, states:

> “You can add subscript to denote which field corresponds to which contributor. Contributors are noted on the left and assigned a subscript, then on the right these are matched A is same B is different.”

**Canonical interpretation:** An indexed contributor is `P_i`, `SQ_i`, or `C_i`, where the **subscript identifies the underlying actual prime source**; equal subscripts indicate one shared prime, and unequal subscripts indicate distinct primes. The indices are chosen consistently within each expression and tied to the original prime-exponent vector. For example, after assigning source `1 ↦ 7`, `2 ↦ 11`, `3 ↦ 13`, the indexed expression `SQ₁/SQ₂/C₁` means `7² · 11² · 7³ = 7⁵ · 11²`.

Use the left-hand indexed contributor expression to preserve construction/source correspondence, and the historical A/B same/different-source annotation on the right where that annotation is relevant. The **complete subscript map is the authoritative combinatorial correspondence**. A/B relational shorthand is a projection of the indexed information and can be extended to longer combinations. A/B suffixes for relations must remain distinct from the local prime-power species names `P-A`, `P-B`, `SQ-A`, `SQ-B` and `C-A`.

### Exact source-normalized cases

| Indexed contributor pattern | Integer using sources 7, 11, 13 | Source relationship | Canonical normalized exponent species |
|---|---|---|---|
| `P₁` | `7` | One prime source | P-A, `v₇=1` |
| `P₁/P₂` | `7·11` | Two distinct singleton sources | P-B (squarefree/K-like), `v₇=v₁₁=1` |
| `SQ₁` | `7²` | One square block at one source | SQ-A, `v₇=2` |
| `SQ₁/SQ₁` | `7²·7²=7⁴` | Two square blocks at one source | SQ-B, `v₇=4`, depth 2 |
| `SQ₁/SQ₂` | `7²·11²` | One square block at each of two sources | Two indexed SQ-A sources; do not reinterpret the whole product as one local SQ-B |
| `C₁` | `7³` | One cube correction at one source | C-A, `v₇=3` |
| `SQ₁/C₁` | `7²·7³=7⁵` | SQ/C same-source (AA relation) | Local SQ-A/C-A; historic five-state `SQ_C` |
| `SQ₁/C₂` | `7²·11³` | SQ/C different-source (AB relation) | Local SQ-A at 7, C-A at 11 |
| `SQ₁/SQ₂/C₁` | `7²·11²·7³=7⁵·11²` | SQ/C same at 7 and different between 11 and 7: BOTH | Local SQ-A/C-A at 7, SQ-A at 11 |
| `SQ₁/SQ₂/C₂` | `7²·11²·11³=7²·11⁵` | SQ/C same at 11 and different between 7 and 11: BOTH | Local SQ-A at 7, SQ-A/C-A at 11 |
| `SQ₁/SQ₂/C₃` | `7²·11²·13³` | SQ/C all different: AB | Two local SQ-A sources; local C-A at 13 |
| `SQ₁/SQ₁/C₁` | `7²·7²·7³=7⁷` | Two square blocks and cube, all from same source: AA | Local SQ-B/C-A, `v₇=7`, depth 2 |
| `SQ₁/SQ₁/C₂` | `7⁴·11³` | Two square blocks at source 7; cube at source 11: AB | Local SQ-B at 7, C-A at 11 |
| `P₁/P₂/SQ₃/C₃` | `7·11·13²·13³=7·11·13⁵` | Singleton sources 7, 11; shared SQ/C source 13 | P-A at 7 and 11; SQ-A/C-A at 13 |

**Multiplicity and normalization:** `SQ_i/SQ_i` is a contributor-level description of the *same* canonical integer `p_i⁴`; a higher power such as `p_i⁶` or `p_i⁷` remains one normalized source-exponent state with square-block depth. Permitted unordered same-prime square-block groupings are separately counted by `part(b(e))`; they do not create additional canonical integers or physical occurrences. If contributors share a prime, **sum their exponents first**, then classify the resulting `v_p(N)`.

**P/SQ/C naming:** `P-B` is a K-like product of **different exponent-one sources**. `SQ-B` is a **single source with at least two elementary square blocks**, corresponding to even exponents 4, 6, ... before any cube correction; a same-source cube extension of such a backbone gives exponent 7, 9, ... and is normalized as `SQ-B/C-A`. The proposed name `C-B` is resolved at the *relationship* level by e.g. `SQ₁/C₂` or an `SQ/C-AB` annotation; the local cube contribution remains `C-A`, with one cube flag per odd-power source. The accepted CC-07/SE-02 `SQ_C` already denotes a same-source odd exponent at least 5, and that historic five-state label is preserved. Distinct-source multi-square products are expressed by `SQ₁/SQ₂/...`, with no conflicting reassignment of `SQ_C`.

### General source rule and owner coordinates

For `N=∏_p p^{e_p}`, normalize all indexed contributions by adding exponents at the *same prime*, retain the actual `(p,e_p)` map, and use the unique `N=RS²C³` reconstruction (and the source-specific depth and cube flag). Source-label equality is an equivalence relation on contributor occurrences; different index labels refer to different actual primes. For any number of P, SQ and C contributors, this rule keeps both the canonical integer and its full source-construction correspondence.

For example, `7⁵·11²` has indexed form `SQ₁/SQ₂/C₁`, `LPF=7` (arithmetic traversal / composite first-prime owner), and `GPF=11` (combinatorial stage owner with finite eligible prior primes). The square-first representation and LPF-first calculation are retained, while GPF continues to organize fixed-stage combinatorial enumeration. For `7⁴` both LPF and GPF are 7. The presence of same/different relationships is independent of history multiplicity and independent of the finite physical paired-weight carrier.

### Relationship count projection (SQ/C only)

With `Q(N)={p:b(v_p(N))>0}` and `C(N)={p:c(v_p(N))=1}`, the legacy SQ/C relational counts are `I=|Q∩C|` (same-source) and `D=|Q||C|−I` (different-source ordered SQ/C pairs). `NONE`, `AA`, `AB`, and `BOTH` retain their original predicates: respectively `I=D=0`, `I>0,D=0`, `I=0,D>0`, and `I>0,D>0`. One integer or physical occurrence receives one *classification label*, even if it has multiple different-source pairs; these counts and its `m(N)` construction histories are separate variables. This is the **SQ/C projection** of the fuller contributor subscript grammar, which also supports P/P, P/SQ, SQ/SQ, P/C and longer expressions.

### Research and review boundary

This clarification is **additive documentation**, rather than a new experiment, a changed computational classification, or a new Lean dependency. CC-07/SE-02-X1 historical AA/AB/BOTH counts and exact signed physical enclosures keep their original source definitions and caps. The next phase-conditioned signed AA/AB mass / LPF–GPF source-placement study can retain the complete source-index map while reporting the historic SQ/C projection for regression. A separate mathematical review precedes any proposed higher-cap expansion or Lean integration. The 2026-10-19 Catalan-local canonical authority and pending whole-5UP external review remain unchanged.

**Source anchors:** `CatalanRefocus/02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md`, §§1–4; `CatalanRefocus/05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md`, `CR-SPC-001–004`, `CR-COM-001–007`; `CatalanConstant_Additive_01` and `_02`, 2026-10-19; accepted `SE02_X1_Mathematical_Acceptance_2026-10-19.md`. Earlier source text and register identifiers remain intact above this appendix.
