# CatalanConstant — Additive Compatibility Note 02/05
## SQ/C Source Relationships and Construction-History Classification

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Status:** `ADDITIVE_COMPATIBILITY_NOTE / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Companion:** `CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md`  
**Canonical authority:** The Director-approved CatalanRefocus guidance documents 01–05, canonical within the Catalan project and this chat. Wider 5UP adoption awaits external review.  
**Change control:** Historical source files, finite results, run receipts, theorem IDs, research directions, and the Lean kernel remain untouched.

## 1. Purpose and precise comparison

This note makes explicit two **independent** coordinates already present in the Catalan research:

1. **SQ/C source relationships**: whether a prime carrying a square backbone is the same as, or different from, a prime carrying a cube correction. CatalanConstant CC-07/SE-02 stores the exclusive `NONE`, `SQ/C-AA`, `SQ/C-AB`, `BOTH` classification, defined on the specified *source/physical-occurrence carrier*.
2. **Alternative square-block construction histories**: how many allowed unordered groupings of elementary square blocks produce one *canonical integer*. CatalanRefocus B05-D3/D5/D6 records `m(N)`, source-specific alternative-history incidence, and history surplus.

These coordinates can be attached to the **same canonical prime-exponent vector** without identifying their counts or replacing historical weights. Their joint classification is a proposed *derived crosswalk*, not a rewrite of either accepted analysis.

For every finite dataset, state its carrier (distinct integers, grouped source rows, physical occurrences, or rational coefficients) before aggregating classifications. Exact carrier distinctions are reserved for companion note 03/05.

## 2. Immutable canonical source representation

For `N >= 1`, write `N = ∏_p p^{e_p}`, `e_p = v_p(N)`, with unique finite prime support. The CatalanRefocus canonical local exponent partition is

\[
e=0,\quad e=1,\quad e=2k\ (k\ge1),\quad e=2k+3\ (k\ge0).
\]

At each prime, define the elementary square-block depth and cube-correction flag

\[
b(e)=\begin{cases}0,& e\in\{0,1,3\},\\ e/2,&e\ge2\text{ even},\\(e-3)/2,&e\ge5\text{ odd},\end{cases}
\qquad c(e)=\mathbf 1_{\{e\ge3\text{ odd}\}}.
\]

The singleton flag `a(e)=1` exactly for `e=1`; thus `e=a(e)+2b(e)+3c(e)`. Define `R=∏_{e_p=1}p`, `S=∏_p p^{b(e_p)}`, and `C=∏_{c(e_p)=1}p`. The universal exact identity is `N=RS²C³`, with `R,C` squarefree; `S,C` may share sources. For `N=1`, all contributor-source sets below are empty, the history count is one, and the SQ/C relation is `NONE`.

**Naming guard:** Local `SQ-A` (`e=2`), `SQ-B` (`e>=4` even), `C-A` (`e=3`), and same-source `SQ/C` (`e>=5` odd) are *prime-exponent species*. Relational `SQ/C-AA` and `SQ/C-AB` are *source correspondences*. The letter `A` in `SQ-A` is not the same kind of index as the `AA` relation.

## 3. SQ/C relations at the level of actual prime sources

For one canonical integer `N`, define the following **sets of distinct prime sources**:

\[
\mathcal Q(N)=\{p:b(e_p)\ge1\}\quad\text{(square-bearing sources)},
\]
\[
\mathcal C(N)=\{p:c(e_p)=1\}\quad\text{(cube-correction sources)},
\qquad \mathcal J(N)=\mathcal Q(N)\cap\mathcal C(N).
\]

Write `A=|Q(N)|`, `C_#=|C(N)|`, and `I=|J(N)|` (the subscript distinguishes the *number* of cube sources from the `C` factor in `RS²C³`). Two exact relationship counts are

\[
\boxed{\text{AA-source count}=I},
\qquad
\boxed{\text{AB-source-pair count}=D=A\,C_\#-I}.
\]

**Why the subtraction is exact.** There are `A*C_#` ordered selections `(square-source p, cube-source q)`. Precisely `I` of them satisfy `p=q`; the remaining `D` have distinct prime sources. These are selections of **distinct prime sources**, not a weighted count of individual square blocks. A prime with `p^6` carries three square blocks but is one square-bearing source.

Define four *exclusive* occurrence labels:

| CC-07 label | Predicate | Meaning for that canonical source signature |
|---|---|---|
| `NONE` | `I=0` and `D=0` | No square/cube source correspondence |
| `SQ/C-AA` | `I>0` and `D=0` | Same-source correspondence only |
| `SQ/C-AB` | `I=0` and `D>0` | Distinct-source correspondence only |
| `BOTH` | `I>0` and `D>0` | Both correspondences occur |

The predicates are jointly exhaustive and pairwise exclusive for every `N>=1`.

**Relation to CC-07's five present-prime state counts.** If `(n_P,n_SQ_A,n_SQ_B,n_C_A,n_SQ_C)` is the saved source-count signature, then

\[
A=n_{SQ_A}+n_{SQ_B}+n_{SQ_C},\quad
C_\#=n_{C_A}+n_{SQ_C},\quad I=n_{SQ_C},\quad D=A\,C_\#-I.
\]

`SQ_C` (`e=5,7,9,...`) is simultaneously square-bearing and cube-bearing at **one** prime; `SQ_B` (`e=4,6,8,...`) contributes to the square-bearing set with no local cube correction. This formula reproduces CC-07's relational labels using the retained **counts**, while the complete canonical source map supplies the underlying named primes and depths.

**Scope of A/B annotations.** CatalanRefocus's source-index grammar may annotate arbitrary contributor pairs `P/P`, `P/SQ`, `SQ/SQ`, `P/C`, or `SQ/C` as same/different sources. The CC-07 `SQ/C-AA` and `SQ/C-AB` fields are the **SQ-to-C restriction** of that wider grammar. Generic all-role A/B link counts are not interchangeable with CC-07's SQ/C relation.

## 4. Derivation-history multiplicity is an independent coordinate

The approved CatalanRefocus B05 history grammar allows:

- an **unordered integer partition** of the `b(e_p)` elementary square blocks at each prime source `p`;
- exactly one canonical cube correction for local odd exponent `e_p>=3`;
- no separate count for multiplication order, arbitrary source relabeling, inserted factors `1`, or additional same-source cubes.

Let `part(k)` denote the integer partition number with `part(0)=1`. Then

\[
\boxed{h_p(e)=\operatorname{part}(b(e)),\qquad
m(N)=\prod_{p\mid N}h_p(e_p)}.
\]

The *canonical integer* remains a single integer regardless of `m(N)`. Its **extra** allowed histories are `m(N)-1`. Source-local history multiplicity first exceeds one exactly when

\[
\boxed{e\in\{4\}\cup\{6,7,8,\ldots\}};
\]

`e=5` has one square block plus one cube correction and exactly one allowed history.

For the full source set, the exact multi-source inclusion expansion is

\[
\boxed{m(N)-1=\sum_{\varnothing\ne T\subseteq\operatorname{Supp}(N)}
\ \prod_{p\in T}\left(h_p(e_p)-1\right).}
\]

For ascending sources `p_1<...<p_k`, the D6 source-ordered alternative is

\[
\boxed{m(N)-1=\sum_{i=1}^k\bigl(h_{p_i}(e_{p_i})-1\bigr)
\prod_{j<i}h_{p_j}(e_{p_j}).}
\]

These are `UNIVERSAL_EXACT` identities **under the specified construction-history grammar**. They describe history surplus, not additional canonical integers, source-pair relations, physical strikes, or terms of Catalan's constant.

## 5. Eight examples demonstrate independent coordinates

The following table crosses the four CC-07 SQ/C relations with the two incidence classes `m(N)=1` and `m(N)>1`. The table contains **illustrative arithmetic examples**, not sampled physical occurrences.

| SQ/C relation | One history (`m=1`) | Alternate histories (`m>1`) |
|---|---|---|
| `NONE` | `7²`: `I=D=0, m=1` | `7⁴`: `I=D=0, m=2` |
| `SQ/C-AA` | `7⁵`: `I=1,D=0,m=1` | `7⁷`: `I=1,D=0,m=2` |
| `SQ/C-AB` | `7²·11³`: `I=0,D=1,m=1` | `7⁴·11³`: `I=0,D=1,m=2` |
| `BOTH` | `7⁵·11³`: `I=1,D=1,m=1` | `7⁷·11³`: `I=1,D=1,m=2` |

These eight configurations establish at the *arithmetic classification level* that neither axis determines the other. The zero `BOTH` count in the accepted CC-07 physical population is a **domain-specific observation** and leaves the universal `BOTH` classification available.

### Multiplicity of AB source pairs versus classification of one integer

Take `N=7²·11³·13³`. Then `Q={7}`, `C={11,13}`, `I=0`, `D=2`; `N` has **one** `SQ/C-AB` label, **two** AB source-pair relationships, and **one** permitted derivation history. For `N=7⁴·11³·13³`, the AB pair count remains two and the canonical integer count remains one, while its history multiplicity becomes two.

This illustrates why a relational label, a relationship-pair count, and a history multiplicity must remain separate fields.

## 6. D6 source-incidence location is finer than `m(N)>1`

Define the **alternative-history source set**

\[
\mathcal H(N)=\{p\mid N:h_p(e_p)>1\}.
\]

For a joint prime-owner shell `r=LPF(N)<g=GPF(N)`, the D6 eight binary incidence states record whether `H(N)` meets (i) the LPF source `{r}`, (ii) any interior prime source `r<p<g`, and (iii) the GPF source `{g}`. The three flags are therefore

\[
\eta_r=\mathbf1_{r\in\mathcal H(N)},\quad
\eta_{\rm interior}=\mathbf1_{\exists\ p\in\mathcal H(N):r<p<g},\quad
\eta_g=\mathbf1_{g\in\mathcal H(N)}.
\]

**These are incidence flags, not history-multiplicity values.** The exact source set `H(N)` can be retained in addition to the three summarized flags. For the diagonal shell `r=g`, there is one source rather than three positions.

The canonical guide's first alternate-history positions in a joint shell are

\[
\boxed{r^4g\quad (\text{LPF}),\qquad r p^4 g\quad (r<p<g,\ \text{specified interior source}),\qquad r g^4\quad (\text{GPF}).}
\]

When `r<p<g`, the three exact thresholds satisfy `r^4g < rp^4g < rg^4`. These are the already documented **source-specific** D6 onset theorems, with no numerical survey added here.

### Two distinct generating-function markings

With `z_p=χ₄(p)p^{-s}` for odd primes and `Re(s)>1`, the unique-integer local factor, the one-history incidence factor, and the alternative-history incidence factor are

\[
U_p(z)=\frac1{1-z},\qquad W_p(z)=1+z+z^2+z^3+z^5,\qquad
A_p(z)=z^4+\frac{z^6}{1-z},\qquad U_p=W_p+A_p.
\]

Here **`A_p(z)` names the alternative-history incidence factor** in CatalanRefocus D6; it is unrelated to the CC-07 variable `A=|Q(N)|` for square-bearing source count. Source-marked `K_p(z;t_p)=W_p(z)+t_pA_p(z)` tracks *which integers contain an alternative-history source*, assigning canonical integer weight once. The path-weighted `V_p(z)` uses `part(b(e))` and tracks *how many permitted histories* are attached to those integers.

This distinction is essential whenever CC-07 relations and D6 source incidence are displayed in one output.

## 7. Accepted finite results stay in their original domains

### CatalanConstant CC-07 / SE-02-X1

Within the accepted physical source population of **3,249,964 obstruction occurrences**, the exclusive SQ/C occurrence labels are

| Label | Whole accepted physical population | Accepted `GPF<=997` covered subset |
|---|---:|---:|
| `SQ/C-AA` | 150 | 54 |
| `SQ/C-AB` | 356 | 158 |
| `BOTH` | 0 | 0 |
| `NONE` | 3,249,458 | 122,178 |
| **Total** | **3,249,964** | **122,390** |

The cap-997 expansion is the accepted checkpoint with **167 prime stages**, **7,443 exact targeted rational coefficient records**, and **122,390 physical occurrences** in the selected support. These relational counts apply to the physical *occurrence carrier*. The separate CC-07 grouped-row total (**783,980**) is another aggregation unit.

### CatalanRefocus B05-D3 / D4 / D6

In its factorial-anchored first-owner-11 interval, D3 records **41,559 distinct canonical integers** and **41,588 allowed histories**, i.e. **29 surplus histories**. The D4 source reconstruction identifies **28** integers of form `11⁴a` in the eligible exact cofactor band and **one** cross-source integer `11·13⁴·17`, all with one additional allowed history. D6 partitions those surplus cases by **LPF-source** versus **interior-source** incidence, with the reported finite source-location outcomes `28` and `1` respectively.

**Population separation:** The CatalanRefocus LPF-11 factorial-anchor integers and CC-07's plus-two physical window occurrences are distinct archived populations with distinct experimental conditions. The exact source-level grammar supports a common *classification*, while any cross-population relationship requires an explicit matching carrier and selection rule.

## 8. Proposed additive cross-tab (future use; no implementation authorized)

For an explicitly defined study population of canonical integers or tagged physical occurrences, the derived comparison may use:

| Derived column | Definition | Arithmetic/certificate status |
|---|---|---|
| `sq_source_count` | `A=|Q(N)|` | Deterministic from canonical source exponents |
| `cube_source_count` | `C_#=|C(N)|` | Deterministic |
| `shared_sq_cube_sources` | `I=|Q∩C|` | Deterministic |
| `distinct_sq_cube_source_pairs` | `D=A*C_#-I` | Deterministic |
| `sq_cube_relation` | `NONE/AA/AB/BOTH` predicates | Deterministic |
| `history_count` | `m(N)` | Exact under D5 grammar |
| `history_surplus` | `m(N)-1` | Exact under D5 grammar |
| `alternate_history_source_primes` | `H(N)` | Exact under D6 definition |
| `alt_at_lpf/interior/gpf` | Three D6 incidence flags | Exact for `LPF<GPF`; diagonal handled separately |
| `canonical_identity` | Full sorted `(p,v_p(N))` map | Fundamental theorem of arithmetic |
| `carrier_and_source_id` | Original run identity + native row/occurrence ID where available | Historical provenance, rather than a new mathematical count |

**Join rule:** Preserve the original source dataset and carrier identity. If a physical occurrence carries a canonical endpoint or selected integer, attach the derived coordinate to that same already recorded object. Never coerce an occurrence-frequency count into a distinct-integer count, nor multiply accepted Euler coefficients by `m(N)` under their original identifier. New analytical outputs would require their own version and independent review.

## 9. Mathematical alignment and approval boundary

**Aligned at the Catalan-local level:**

1. A canonical integer has one prime-exponent vector and one normalized `RS²C³` construction.
2. `SQ/C-AA`, `SQ/C-AB`, `BOTH`, `NONE` describe *SQ-source to C-source relationships*; their exact counts are `I` and `D`.
3. The additional B05/D5/D6 history count uses the **approved unordered square-block grouping grammar**, independently of the relation label.
4. The D6 alternative-history *source incidence* and the total history multiplicity are independent diagnostic coordinates.
5. Ordinary signed Catalan terms remain `χ₄(N)/N²` once per canonical integer; history-weighted terms remain a separately named analytic observable.
6. Source indices, exponent depths, LPF, GPF, and observed physical carriers remain available for downstream projections without altering any original record.

**Proposed documentation improvement:** When future researchers refer to "AA/AB duplication", require them to specify whether the subject is (a) same/different prime-source relationships, (b) the number of SQ/C source pairs, (c) permitted square-block construction histories, or (d) repeated physical occurrences. Each quantity has its own exact definition and archival carrier.

**No adoption beyond Catalan:** This document inherits the Director's Catalan-local canonical decision. The external wider-5UP review remains the separate approval gate.

## 10. Source anchors and preservation register

- **Step 01/05 additive crosswalk:** [`CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md`](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view).
- **Canonical Exact Species guidance:** [`02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md`](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view).
- **LPF/GPF and source horizons:** [`01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md`](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view).
- **CatalanRefocus research history:** [`03_Catalan_Connection_Research_and_Test_History_2026-10-19.md`](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view).
- **Living theorem and evidence registry:** [`05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md`](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view) — particularly `CR-SPC-001–004`, `CR-COM-003,005–007`, `CR-HOR-005–006`, `CR-CAT-014–018`, and `CR-DATA-005–009`.
- **D6 source-incidence derivation:** [`math/31_B05_D6_SOURCE_MARKED_CANONICAL_SHELLS_2026-10-19.md`](https://drive.google.com/file/d/100oZATC7k7MGgcsWRddoooBbFFqHxo5a/view).
- **Historical CatalanConstant checkpoint:** [`SE-02-X1 mathematical acceptance`](https://drive.google.com/file/d/1X4VQwoauUK38uphzRTHRdO1U8NZGHZop/view).
- **Historical CatalanConstant running ledger:** [`Running Research Ledger v19`](https://drive.google.com/file/d/1q7x4QZoZJrJXF7j704fra3qi7lU1Y2Id/view).

### Remaining separately authorized steps

- **03/05:** Count semantics and LPF/GPF ownership dictionary.
- **04/05:** Intrinsic Euler, path-weighted, and physical paired mass/domain crosswalk.
- **05/05:** Append-only theorem/evidence index and external-review adoption boundary.

**Completion rule:** This is document **02 of 05** only. Subsequent documents require a separate explicit Director continuation. No other file is created or changed by this step.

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
