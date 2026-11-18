# CatalanConstant — Additive Compatibility Note 01/05
## Canonical-to-Historical Exact Species Crosswalk

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Status:** `ADDITIVE_COMPATIBILITY_NOTE / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Scope:** CatalanConstant CC-00–CC-07 and SE-01 / SE-02 / SE-02-X1; CatalanResearch T-series, CatalanRefocus B01–B05/D6 and CF-series as separately scoped comparison sources.  
**Project-wide adoption:** Deferred until the Director's independent external review.  
**Change policy:** Read-only references to every earlier result. No retroactive replacement of labels, counts, theorem identifiers, source data, programs, or acceptance certificates.

## 1. Purpose and source-of-authority boundaries

The Director confirmed on 2026-10-19 that the five consolidated `CatalanRefocus` guidance documents contain the Director's direct prompts, are accurate, and are **canonical within the Catalan project and this conversation**. This note supplies an *additional, non-destructive crosswalk* to the already accepted `CatalanConstant` computational lineage. The guidance is pending external review before any canonical adoption throughout the wider 5UP project.

**This document makes no historical edit.** All existing CatalanRefocus source-indexed descriptions, CatalanConstant five-state descriptions, coarse seven-mask tables, native Prefix/Wave/Shear placements, mathematical proofs, finite certificates, and experimental populations retain their own original definitions and provenance. The crosswalk states when a mapping is exact, when it is a projection, and which extra fields recover greater resolution.

Evidence and terminology are separated into:

- `UNIVERSAL_EXACT`: algebraic results on every stated input in their domain;
- `EXACT_DOMAIN_RESTRICTED`: rigorous identities under stated alphabet/window/anchor assumptions;
- `EXACT_FINITE_COUNT`: accepted bounded source populations and arithmetic certificates;
- `PROPOSED_CROSSWALK`: new documentation/interpretive mapping requiring no change to source records;
- `DEFERRED`: potential future project-wide transfer or extra research.

## 2. Authority: canonical integer/source-level Exact Species

Let `N >= 1` be a positive integer and let `e_p = v_p(N)` for each prime `p`, with finite nonzero support. The authoritative arithmetic object is the **prime-indexed valuation map**

\[
N=\prod_p p^{e_p},\qquad e_p\in\mathbb N.
\]

The normalized local source classification is the following disjoint partition, as recorded in `CatalanRefocus/02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md`:

| Exponent at a fixed prime `p` | CatalanRefocus canonical source class | Square-block depth `b(e)` | Cube flag `c(e)` |
|---|---|---:|---:|
| `e = 0` | Absent source / empty factor | 0 | 0 |
| `e = 1` | `P-A` source | 0 | 0 |
| `e = 2` | `SQ-A` | 1 | 0 |
| `e = 2k`, `k >= 2` | `SQ-B` at depth `k` | `k` | 0 |
| `e = 3` | `C-A` | 0 | 1 |
| `e = 5` | same-source `SQ-A/C-A` | 1 | 1 |
| `e = 2k+3`, `k >= 2` | same-source `SQ-B/C-A` at depth `k` | `k` | 1 |

Equivalently, each local exponent is uniquely in `{0,1} ∪ {2k:k>=1} ∪ {2k+3:k>=0}`. Define the singleton flag `a(e)=1` exactly at `e=1`, and `0` otherwise. Then

\[
e=a(e)+2b(e)+3c(e),\qquad c(e)\in\{0,1\}.\]

Define

\[
R=\prod_{e_p=1}p,\qquad
S=\prod_p p^{b(e_p)},\qquad
C=\prod_{e_p\ge3,\ e_p\ \mathrm{odd}}p.
\]

The canonical reconstruction is

\[\boxed{N=RS^2C^3.}\]

`R` and `C` are squarefree; `gcd(R,SC)=1`; prime sources may appear in **both `S` and `C`** when their total exponent is odd and at least five. The full `(p,e_p)` map remains retained, including prime names and exact depths.

**Whole-integer composite families.** The canonical grammar also includes `P-B` for products of at least two distinct `P-A` singleton sources (K-like products); arbitrary ordered combinations of source-local P, SQ and C classes; and source-indexed same/different contributor relations. The per-source classification and the whole-integer family designation are separate levels of description.

**Neutral elements.** `1` is the multiplicative identity/empty prime product (all exponent states absent); `0` is the additive zero and modular zero anchor, outside the positive-integer prime-factor product and inverse-square Catalan contribution.

## 3. Exact mapping into the CC-07 / SE-02 five present-prime states

The accepted `CatalanConstant` five-state **present-prime** coordinate is

\[
\sigma_5(N)=(n_P,n_{SQ_A},n_{SQ_B},n_{C_A},n_{SQ_C}).
\]

The map from the full canonical prime-exponent vector is:

| Canonical local state | Valuation predicate | CC-07 local state | Corresponding local signed Euler series (`z_p=χ₄(p)/p²`, odd `p`) |
|---|---|---|---|
| `P-A` | `e=1` | `P` | `z_p` |
| `SQ-A` | `e=2` | `SQ_A` | `z_p²` |
| `SQ-B` | `e=4,6,8,...` | `SQ_B` | `z_p⁴/(1-z_p²)` |
| `C-A` | `e=3` | `C_A` | `z_p³` |
| `SQ-A/C-A` or `SQ-B/C-A` | `e=5,7,9,...` | `SQ_C` | `z_p⁵/(1-z_p²)` |
| Absent | `e=0` | no present-prime count | `1` |

**Precision of this mapping.** Every local exponent has exactly one CC-07 state. The five counts preserve the number of contributing prime *sources* in each state, but, by themselves, they do not identify the actual source primes or distinguish, for example, exponents four and six in `SQ_B` or exponents five and seven in `SQ_C`. Full source indices and depths continue to be stored in the canonical record and, where available, in the physical source-signature ledger.

At a fixed odd prime, the disjoint Euler alternatives sum exactly:

\[
1+z_p+z_p^2+\frac{z_p^4}{1-z_p^2}+z_p^3+\frac{z_p^5}{1-z_p^2}
=\frac1{1-z_p}.
\]

Thus the finite-alphabet Euler model using these five classes includes *all* exponents through exact geometric tails. The `full`, `depth4`, and `tail = full-depth4` fields in SE-02 retain their own recorded meaning; the five-state crosswalk changes none of those fractions.

### Derived whole-integer counts

For a record with the complete five-state population counts:

\[
\omega(N)=n_P+n_{SQ_A}+n_{SQ_B}+n_{C_A}+n_{SQ_C},
\]

\[
\omega(R)=n_P,\quad
\omega(C)=n_{C_A}+n_{SQ_C},\quad
\#\{\text{positive-even-exponent prime sources}\}=n_{SQ_A}+n_{SQ_B}.
\]

Square-**bearing** prime sources include `SQ_C` because the `SQ_C` exponent has a square backbone:

\[
A=n_{SQ_A}+n_{SQ_B}+n_{SQ_C}.
\]

The **total square-block count** `Ω(S)=Σ_p b(e_p)` and the **total exponent count** `Ω(N)=Σ_p e_p` require exact depth information from the full exponent map. Neither total is generally recoverable from the five-state counts alone.

### Important projection rule

An exponent-five `SQ_C` source **bears square blocks and a cube correction**, but its *total exponent is odd*. It therefore contributes to the `SQ_C` / odd-deep channel, not the **positive-even-total-exponent** channel in the legacy coarse mask. This separation protects the original T19–T22 / CC coarse-mask semantics.

## 4. Coarse signature and historical mask relationship

The earlier exponent-mask taxonomy groups each present source according to:

1. `e=1` (singleton source);
2. `e>=2` and even (positive-even total exponent);
3. `e>=3` and odd (odd-deep source).

The historical seven nonempty three-bit union masks represent the presence combinations of these three channels. Their projection from `σ5` is exactly the triple of predicates:

\[
\bigl(n_P>0,\ n_{SQ_A}+n_{SQ_B}>0,\ n_{C_A}+n_{SQ_C}>0\bigr).
\]

This is a **coarse classification** of the same integer support. It records presence, not source counts, exact exponent depths, same/different square/cube source links, or construction histories. Preserve the original bit assignments and mask IDs in each historical file; only the logical predicate correspondence is recorded here.

The marked CatalanRefocus factor

\[
L_p(u,v,w,t)=1+uz_p+\frac{tvz_p^2+wz_p^3}{1-vz_p^2}
\]

adds source-level information: `u` marks exponent-one sources, `v` elementary square-block depth, `w` cube-correction source count, and `t` positive-even-total-exponent sources. The formal coefficient extraction is exact for its declared finite alphabet and species markers. It is a complementary **higher-resolution marker system**, rather than a replacement for the historical mask tables.

## 5. Source correspondence: AA, AB and BOTH are relational annotations

CatalanRefocus source subscripts refer to actual prime sources: `SQ₁/C₁` is the same prime, whereas `SQ₁/C₂` involves different primes. These relations are separate from the `SQ_A` and `SQ_B` local prime-power names.

Using five-state counts, let

\[
A=n_{SQ_A}+n_{SQ_B}+n_{SQ_C},\quad
C=n_{C_A}+n_{SQ_C},\quad
I=n_{SQ_C},\quad
D=AC-I.
\]

Here `I` counts shared square/cube **prime sources** and `D` counts ordered selections of one square-bearing and one cube-bearing prime source with distinct primes. Hence:

| CC-07 relation | Exact condition | Meaning |
|---|---|---|
| `NONE` | `I=0, D=0` | Neither relation occurs |
| `SQ/C-AA` | `I>0, D=0` | Same-source relationship only |
| `SQ/C-AB` | `I=0, D>0` | Different-source relationship only |
| `BOTH` | `I>0, D>0` | Both types occur in one integer |

The four relation labels form an exact disjoint partition of canonical source signatures. They **classify one canonical integer/physical owner occurrence**; the integer values `I` and `D` separately count source relationships. One AB-labeled integer can contain more than one distinct-source SQ/C pair. This difference is kept for the separate count-semantics note (planned step 03/05).

Full-source accepted CC-07 occurrence totals (physical selected-owner *window occurrences*, not distinct integers) are: `AA 150`, `AB 356`, `BOTH 0`, `NONE 3,249,458` across `3,249,964` occurrences. SE-02-X1's **GPF≤997** selected source subset contains `AA 54`, `AB 158`, `BOTH 0`, `NONE 122,178` among `122,390` occurrences. Both sets retain their original wave/owner/sign scope.

## 6. Canonical integer identity versus optional derivation histories

CatalanRefocus B05/D5 introduces an independent, grammar-dependent measure of **unordered square-block groupings**:

\[
h_p(e)=\operatorname{part}(b(e)),\quad \operatorname{part}(0)=1,\qquad
m(N)=\prod_{p\mid N}h_p(e_p).
\]

Under this specified one-cube, unordered square-grouping grammar:

| Same canonical integer | Five-state CC-07 signature | Canonical depth | Histories |
|---|---|---|---:|
| `p²` | one `SQ_A` | 1 | 1 |
| `p⁴` | one `SQ_B` | 2 | 2 |
| `p⁶` | one `SQ_B` | 3 | 3 |
| `p⁵` | one `SQ_C` | 1 + cube | 1 |
| `p⁷` | one `SQ_C` | 2 + cube | 2 |
| `p⁴q⁴`, `p≠q` | two `SQ_B` sources | 2 + 2 | 4 |

Therefore **construction-history multiplicity is an additional coordinate**, not a replacement for canonical identity, source relation, or a historical Catalan coefficient. The ordinary Catalan/Dirichlet contribution of odd `N` remains `χ₄(N)/N²`, counted once per integer in its specified arithmetic population. The separately defined path-weighted diagnostic uses `m(N)χ₄(N)/N²`.

The historical `CC-07/SE-02` Euler coefficients retain their one-per-integer arithmetic weighting. Introducing history weights into those already accepted fractions would produce a **different measurement**. This note authorizes neither such substitution nor recomputation.

## 7. Worked example with explicit source indices

Consider the odd integer

\[
N=3\cdot 5^2\cdot 7^5\cdot 11^3.
\]

Its canonical source list in increasing prime order is:

| Prime source | Exponent | CatalanRefocus class | CC-07 local state | Square blocks | Cube flag |
|---|---:|---|---|---:|---:|
| `3` | 1 | `P-A` | `P` | 0 | 0 |
| `5` | 2 | `SQ-A` | `SQ_A` | 1 | 0 |
| `7` | 5 | `SQ-A/C-A` | `SQ_C` | 1 | 1 |
| `11` | 3 | `C-A` | `C_A` | 0 | 1 |

The recorded five-category counts are `(P,SQ_A,SQ_B,C_A,SQ_C)=(1,1,0,1,1)`. The canonical `RS²C³` coordinates are

\[
R=3,\quad S=5\cdot7,\quad C=7\cdot11.
\]

Here `LPF(N)=3` and `GPF(N)=11`. The square-bearing source set is `{5,7}`; cube-bearing source set `{7,11}`; the shared source set is `{7}`. Therefore `A=2`, `C=2`, `I=1`, `D=3`, and the relation label is **BOTH**. The construction-history multiplicity is `part(1)part(1)=1`.

In contrast, the canonical integer `3⁴·5³` has `(0,0,1,1,0)`, relation **AB**, and history count `part(2)=2`. This illustrates the independent information carried by source relation and alternative square-block histories.

## 8. Ownership and physical transport boundaries

For `N>1`:

\[
LPF(N)=\min\{p:p\mid N\},\qquad
GPF(N)=\max\{p:p\mid N\}.
\]

The Director's convention is **LPF-forward calculation/traversal**, **GPF combinatorial construction ownership**. In a fixed GPF `g` shell, prime sources are drawn from primes at most `g` while exponents remain unlimited; in an LPF `r` shell, larger prime cofactors can extend without a finite prime-source ceiling.

A physical selected endpoint `x` may have its own LPF first-composite owner and GPF owner. The paired Catalan weight

\[
B(x)=\frac{4(x+1)\chi_4(x)}{x^2(x+2)^2}
\]

is attached to the physical pair coordinate `x`, whereas intrinsic Euler coefficients sum `χ₄(N)/N²` over signed integer roots grouped by a specified owner/species alphabet. Matching group labels **does not identify these distinct weights or automatically identify their populations**.

Historical native Prefix/Wave/Shear physical placement and signed interval records are preserved. A future explicit weighting/domain crosswalk will document those joins in greater detail (planned step 04/05).

## 9. Historical results and precise non-destructive interpretation

The following accepted checkpoint facts retain their established finite scope:

| Program/checkpoint | Accepted scope relevant to this crosswalk | Interpretation |
|---|---|---|
| CatalanRefocus B05-D3 | 41,559 canonical physical LPF-11 integers and 41,588 permitted histories | Unique and path measures are distinct |
| CC-07 physical census | 783,980 refined owner rows; 3,249,964 selected physical obstruction occurrences | Whole-source physical population; a row can represent multiple occurrences |
| SE-02 cap 211 | 46 prime stages; 1,109 targeted fine rational records; 20,511 covered occurrences | Historical frozen prime-stage coefficients |
| SE-02-X1 cap 509 | 96 prime stages; 3,592 targeted fine rational records; 63,082 covered occurrences | Accepted staged continuation |
| SE-02-X1 cap 997 | 167 prime stages; 7,443 targeted fine rational records; 122,390 covered occurrences | Current accepted scaling checkpoint |

At cap 997, the independent acceptance report separately recomputed 5,377 full and depth-four Euler coefficient pairs and structurally/historically checked the remaining 2,066. The present crosswalk makes **no new claim of a fresh coefficient recalculation**.

These distinct study universes are retained: CatalanRefocus's factorial-anchored first-owner domain is not the same set as CC-07's 1,152-window plus-two physical paired universe. The common source-level grammar enables comparisons only after defining the corresponding domain and mapping.

## 10. Invariants for any later downstream adoption

1. Preserve original canonical-source notes, user prompts, versioned theorem identifiers, and all accepted CC/CF/SE artifacts unchanged.
2. Keep `0` outside multiplicative Catalan roots and `1` as the unique empty-product term.
3. Treat the full prime-indexed exponent map as the richest canonical integer identity; historical masks and five-state signatures remain named projections.
4. Preserve source indices, exponent depths, `ω` and `Ω` conventions, and both owners when they occur in available data.
5. Distinguish `SQ-B` (even exponent ≥4) from `SQ/C` (odd exponent ≥5) and distinguish local SQ-A/B names from relational SQ/C-AA/AB names.
6. Distinguish canonical integer count, source-relation pair count, derivation-history multiplicity, grouped-row count, and physical window-occurrence count.
7. Preserve the `χ₄(N)/N²` intrinsic weighting, the separately defined path-weighted diagnostic, and physical `B(x)` weighting as distinct observables.
8. Preserve full/depth-four/tail rational exactness and historic per-prime source hashes; do not rewrite previously accepted numerical or theorem statements.
9. Maintain `UNIVERSAL_EXACT`, `EXACT_DOMAIN_RESTRICTED`, `EXACT_FINITE_COUNT`, `OPEN_TARGET`, and `DEFERRED` evidence boundaries as originally recorded.
10. **Catalan-local canonical authority only.** Broader 5UP canonical adoption is reserved for the Director's subsequent external-review decision.

## 11. Reference documents and existing archival anchors

### CatalanRefocus five canonical guidance documents (2026-10-19)

1. [`01_LPF_GPF_Ownership_and_Species_Horizons`](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view)
2. [`02_Canonical_Exact_Species_Combinatorics_and_Ordering`](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view)
3. [`03_Catalan_Connection_Research_and_Test_History`](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view)
4. [`04_Goldbach_Connections_and_Deferred_Research`](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view)
5. [`05_Living_Equation_Theorem_and_Bounds_Registry`](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view)

### Accepted CatalanConstant archives

- [`CatalanConstant — Running Research Ledger v19`](https://drive.google.com/file/d/1q7x4QZoZJrJXF7j704fra3qi7lU1Y2Id/view)
- [`SE-02-X1 staged 509/997 mathematical acceptance`](https://drive.google.com/file/d/1X4VQwoauUK38uphzRTHRdO1U8NZGHZop/view)

### Planned independent additive companions — *not yet created by this operation*

- **02/05:** SQ/C source relationships versus alternative square-block histories.
- **03/05:** Count semantics and LPF/GPF ownership dictionary.
- **04/05:** Intrinsic signed Euler / path-weighted / physical paired mass and domain crosswalk.
- **05/05:** Append-only theorem, evidence, and external-review adoption index.

**Completion rule:** This is document **01 of 05** only. Subsequent documents require a separate explicit user continuation. No original research file, theorem registry, script, run result, or Lean kernel was altered.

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
