# CatalanRefocus — Step 02: Canonical Exact Species, contributor combinatorics, and ordering resolution

**Date:** 2026-10-19  
**Record class:** Comprehensive specification and change history of the Director's P/SQ/C combinatorics.  
**Certainty:** `UNIVERSAL_EXACT` for normalized source exponents and grammar-dependent construction multiplicity; `EXACT_FINITE_COUNT` for finite-owner combinatorics and B05 D3–D4 records; historical terminology and design decisions identified explicitly.  
**Related:** [Step 01 — Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [Step 03 — Catalan](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [Step 05 — Registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's prompts and terminology: the development record

### Original comprehensive species proposal — Part 1, final Director message

> “Can we add an additional test - without removing anything from the current test line - to split the exponent species? Consider a cube species. Then the Combitorics,Primes and the products of primes (Prime, Prime/Prime, Prime/Prime/Prime/...); Squares and the products of Squares( Square, Square/Square/....); Cubes, then combinations Prime/Square, Prime/Prime/.../Square, Prime/Cube, Prime/Square/Cube, ...”
>
> “Base species: Neutral Elements: Zero - 0 (Additive Neutral element - Modulo neutral Zero Anchor); Monad? - 1 (Multiplicative Neutral element). Primes: P-A Primes; P-B ... Composite 'Singletons' ... Squares: SQ-A Squares - one per prime ... SQ-B Single-Prime- Exponents ... Cubes: C-A Prime Cubes. These are singular per prime.”
>
> “P-A - 1; P-B - (n-1) or (n-1)*(n-2) or (n-1)(n-2)(n-3) depending on the number of prime factors ... SQ/SQ-AA - (n-1)(n-2) because the prime contributors must be unique ...”
>
> “I do not want to formalize this in LEAN or anything else so formal at this point ... the inquiry is based on this conversation and our research into the ExactSpecies contribution to the exponent based partitions from the Catalan Constant.”

### Resolution of source ambiguity — Part 2

> “There is one SQ/C-AA? Because 1 Square time 1 Cube is one X^5. There is only one.”
>
> “I see the issue perhaps SQ/C-AB ... SQ/C-AA for 7^5 and SQ/C-AB for (7^2*11^3) - does that resolve the issue?”
>
> “You can add subscript to denote which field corresponds to which contributor. Contributors are noted on the left and assigned a subscript, then on the right these are matched A is same B is different.”

**Resolution:** Actual prime-source subscripts are the definitive correspondence. `SQ₁/C₁` denotes the same prime, producing `p⁵`; `SQ₁/C₂` denotes distinct primes, producing `p²q³`. The A/B same/different indication is retained as a **relational annotation** of the indexed contributors. The interim C-B proposal describes a different source relationship; the final local cube state continues to be one C-A cube correction per prime.

### Two counts and subsequent canonicalization — Part 2

> “both counts, we can address computational issues through design.”
>
> “I had intended just using SQ-B as the canonical single contribution but - lets investigate the best path ... Lets go with the three derivation paths so we can investigate. Better to have more information and see the duplication, then coarse information and miss an important detail.”
>
> “Duplicate representations mean it is a coarse solution and the definitions are not pinned down yet. -- There has to be a way to always order the terms to prevent this.”
>
> Asked whether SQ-B should absorb all higher even powers with one cube correction for odd exponent ≥3, the Director answered: **“yes exactly.”**
>
> “... we use the LPF as the ordering in the terms ... but the OWNER for the Combinatorics is the GPF ... for the purposes of this semantic calculation and set ordering, we use LPF ordering with Powers of 2 first, then 3, then 5 etc.”

**Final agreement:** One canonical arithmetic classification per integer; optional historical derivation multiplicity as an independent measurement; ascending LPF-first calculation traversal; descending GPF-owned construction among eligible prime sources. This governs every later equation and regression.

## 2. Elementary species dictionary and neutral elements

| Term | Canonical role | Prime-exponent interpretation | Example |
|---|---|---|---|
| **0** | Additive zero / modular zero anchor | Outside multiplicative positive-integer support | `0` |
| **1 / Monad** | Multiplicative identity / empty product | all `v_p=0`; exactly one canonical empty product | `1` |
| **P-A** | Prime singleton source | `v_p=1` for one prime | `7` |
| **P-B** | Composite of distinct singleton sources (K-like) | at least two distinct primes, each exponent one | `3·5·7` |
| **SQ-A** | Pure prime square | one source `v_p=2` | `7²` |
| **SQ-B** | Higher even prime power as a **single normalized source contributor**, with depth | one source `v_p=2k`, `k≥2` | `7⁴, 7⁶, 7⁸` |
| **C-A** | One pure cube correction from a prime source | one source `v_p=3` | `7³` |
| **SQ-A/C-A** | One square and one cube from the same source | `v_p=5` | `7⁵` |
| **SQ-B/C-A** | Higher square backbone and one cube from the same source | `v_p=2k+3`, `k≥2` | `7⁷, 7⁹` |
| **Mixed indexed sources** | Finite product of normalized local species on distinct primes | arbitrary finite-support exponent vector | `3·5²·7⁵·11³` |

A prime-square source such as `7²` is elementary SQ-A. A composite square such as `(7·2)²=7²·2²` decomposes into two source-indexed prime squares. The square-backbone count and the set of prime sources remain separate fields.

## 3. Universal canonical local exponent normal form

Every `e=v_p(n)≥0` has exactly one normalized case:

\[
\boxed{e=0,\quad e=1,\quad e=2k\ (k\ge1),\quad e=2k+3\ (k\ge0).}
\]

This partition of nonnegative integer exponents is disjoint. Define the square-block depth

\[
b(e)=\begin{cases}
0,&e=0,1,3,\\
e/2,&e\ge2\text{ even},\\
(e-3)/2,&e\ge5\text{ odd},
\end{cases}
\]

and a cube flag `c(e)=1` if `e≥3` is odd, zero otherwise. A singleton flag equals one exactly for `e=1`.

| Local exponent | Local canonical family | Square-block depth | Cube flag | Representative grouped derivations |
|---:|---|---:|---:|---|
| `0` | neutral/absent | 0 | 0 | empty |
| `1` | P-A | 0 | 0 | `p` |
| `2` | SQ-A | 1 | 0 | `p²` |
| `3` | C-A | 0 | 1 | `p³` |
| `4` | SQ-B | 2 | 0 | `p⁴`, `p²·p²` |
| `5` | SQ-A/C-A, shared source | 1 | 1 | `p²·p³` |
| `6` | SQ-B, depth 3 | 3 | 0 | `p⁶`, `p⁴·p²`, `(p²)³` |
| `7` | SQ-B/C-A, depth 2 | 2 | 1 | `p⁴·p³`, `p²·p²·p³` |
| `8` | SQ-B, depth 4 | 4 | 0 | square-block partitions of 4 |
| `9` | SQ-B/C-A, depth 3 | 3 | 1 | square-block partitions of 3 with one `p³` |

### Canonical `N=R S² C³`

For `N=∏_p p^{e_p}`, set

\[
R=\prod_{e_p=1}p,\qquad
S=\prod_p p^{b(e_p)},\qquad
C=\prod_{e_p\ge3\text{ odd}}p.
\]

Then

\[
\boxed{N=R S^2 C^3.}
\]

`R` and `C` are squarefree, `gcd(R,SC)=1`; `S` and `C` may share prime sources exactly when one source has both square blocks and a cube correction, e.g., `p⁵,p⁷`. The full exponent vector remains the canonical underlying identity. The complete species signature may retain `(ω(R), Ω(S), ω(C), count of positive-even-exponent sources, modulo-4 sign-source counts)` and the actual source-indexed exponent map.

**Proof of uniqueness (`UNIVERSAL_EXACT`):** the Fundamental Theorem of Arithmetic determines every `v_p(N)` uniquely; the displayed exponent cases partition the possible valuations; their product reconstructs `N`. The number `1` is the empty-source case.

## 4. Contributor index notation and combination generator

The Director's base grammar generates longer constructions using source-indexed multiplication. A source index is a referent to an actual prime. For example:

| Indexed contributors | Arithmetic realization | Source relationship |
|---|---|---|
| `SQ₁/C₁` | `7²·7³=7⁵` | cube shares SQ source |
| `SQ₁/C₂` | `7²·11³` | two distinct sources |
| `SQ₁/SQ₂/C₁` | `7²·11²·7³=7⁵·11²` | cube joins first square |
| `SQ₁/SQ₂/C₂` | `7²·11²·11³=7²·11⁵` | cube joins second square |
| `SQ₁/SQ₂/C₃` | `7²·11²·13³` | cube at third source |
| `SQ₁/SQ₁/C₁` | `7²·7²·7³=7⁷` | two square blocks and cube at one source |
| `P₁/P₂/SQ₃/C₃` | `3·5·7²·7³=3·5·7⁵` | separate singleton sources, shared SQ/C source |

This grammar reproduces the original P/SQ-AA, P/SQ-AB, P/C-AA, P/SQ/SQ-AAB, SQ/SQ/C and arbitrary P/P/.../SQ/SQ/.../C families. The A/B relational annotation remains readable, while numbered subscripts resolve the actual shared-source links in longer products.

**Algorithmic construction:** (1) select a finite set of actual prime sources; (2) add the exponents of contributors carrying the same source index; (3) order the source primes in the canonical factorization; (4) classify each accumulated exponent by the map in §3; (5) form the composite species as the ordered vector of its normalized source-local classes. This supplies one canonical outcome for every integer and supports any finite number of contributors.

## 5. Ordering: LPF traversal and GPF owner

For an integer such as `N=3²·7⁵·11`, the *arithmetic identity* can be written in descending source order `11¹·7⁵·3²`, which identifies GPF ownership as 11 and the eligible prior-source construction. The *calculation partition* places `N` in the LPF-3 cohort, traversed in ascending owner order `2,3,5,7,11,…`. The source `7` carries normalized same-source `SQ-A/C-A`. Both traversals refer to exactly the same canonical `N`.

The GPF `p_n` source alphabet has `n` eligible primes (or `n−1` eligible smaller sources); in the odd Catalan universe its smaller eligible prime count is `m=n−2` for `p_n≥3`. The LPF `r` population extends across arbitrarily many larger prime sources and is handled symbolically or with selected finite cutoffs.

## 6. Evolution of the combinatorial counting formulas

### 6.1 Original Director counts and source-order correction

The original falling-factorial expressions `(n−1)(n−2)···` enumerate **ordered choices** of distinct earlier sources. For unordered multiplication of sources bearing equivalent roles, divide by their permutation symmetry. For example, among `m` smaller eligible primes, two identical square roles have `binom(m,2)` selections, while singleton and square roles are different and can be assigned in multiple ways.

Fix `GPF=g=p_n`, and let `m` be the number of **eligible smaller prime sources** (`m=n−1` in the full prime universe, `m=n−2` for odd-only Catalan contributors). For a multiset `E={e₁,…,e_k}` of positive source exponents, with `c_j=#{i:e_i=j}`, the exact number of distinct products is

\[
\boxed{D_g(E)=\binom m{k-1}\frac{k!}{\prod_{j\ge1}c_j!}},\qquad 1\le k\le m+1.
\]

**Proof (`UNIVERSAL_EXACT`, finite GPF fixed-source pattern):** choose `k−1` smaller sources, retain `g`, and assign the exponent multiset to the `k` labeled prime sources. Divide by permutations of identical exponent roles. Unique factorization yields distinct products across distinct assignments.

| Fixed GPF `g` pattern | Distinct products |
|---|---:|
| P-A `{1}` | `1` |
| P-B squarefree with `k` distinct sources, `{1}^k` | `binom(m,k−1)` |
| All squarefree sources containing `g` | `2^m` (including P-A); `2^m−1` P-B |
| P/P `{1,1}` | `m` |
| P/P/P `{1,1,1}` | `binom(m,2)` |
| SQ-A `{2}` or C-A `{3}` | `1` each |
| Distinct SQ/SQ `{2,2}` | `m` |
| Three distinct SQ/SQ/SQ `{2,2,2}` | `binom(m,2)` |
| Mixed P/SQ `{1,2}` or SQ/C `{2,3}` | `2m` |
| SQ/SQ/C `{2,2,3}` with three distinct sources | `3 binom(m,2)` |
| SQ/SQ/C with cube joining one of two squares: `{5,2}` | `2m` |
| Same-source SQ/C `{5}` | `1` |
| SQ-B at a fixed even exponent `2k` | `1` |

**Owner-11 example:** prior odd sources `{3,5,7}`, so `m=3`. P/P=3, mixed P/SQ=6, SQ/SQ=3, same-source SQ/C=1, SQ/C distinct sources=6, SQ/SQ/C with `{2,2,3}`=9. These are exact finite-stage populations with GPF 11 and specified exponent patterns.

### 6.2 Source local construction histories: integer partitions

The Director originally intended SQ-B to be canonical and explicitly approved retaining grouped-square derivation histories for investigation. Under the agreed **unordered, same-prime, one-cube** construction grammar, the local history count is

\[
\boxed{h_p(e)=\operatorname{part}(b(e))},\qquad \operatorname{part}(0)=1,
\]

where `part(k)` is the number of integer partitions of the `k` elementary square blocks. A positive part `j` denotes the grouped factor `p^{2j}`; a source of odd exponent `2k+3` adds exactly one cube correction `p³`. Histories count square-block groupings; the canonical SQ-B outcome remains one source-local class at its specific exponent.

`p⁴` gives partitions `[2],[1,1]` and hence two histories; `p⁶` gives `[3],[2,1],[1,1,1]` and hence three; `p⁷` gives `[2]+cube,[1,1]+cube` and hence two. Higher odd powers follow the same rule using the cube flag. Source choices multiply independently:

\[
\boxed{m(N)=\prod_{p\mid N}\operatorname{part}(b(v_p(N)))}.
\]

For a fixed exponent multiset `E` assigned across any `k` prime sources, the total number of unordered derivations across its GPF stage is

\[
\boxed{P_g(E)=D_g(E)\prod_{i=1}^{k}\operatorname{part}(b(e_i)).}
\]

**Examples:** `p⁴q⁴` has `2·2=4` histories and one canonical integer; `p⁶q⁴` has `3·2=6` histories; `p⁴q⁴r⁴` has 8 histories and seven additional histories relative to its one canonical integer. The exact surplus inclusion expansion is

\[
\boxed{m(N)-1=\sum_{\emptyset\ne S\subseteq\operatorname{Supp}(N)}\ \prod_{p\in S}\bigl(h_p(v_p(N))-1\bigr).}
\]

This is the `UNIVERSAL_EXACT` D5 overlap identity. The D6 source-ordered telescoping version provides an alternative allocation of the same surplus:

\[
\boxed{m(N)-1=\sum_{i=1}^k\bigl(m_i-1\bigr)\prod_{j<i}m_j},\qquad p_1<\cdots<p_k.
\]

### 6.3 Local incidence classes versus total surplus

The D6 local incidence classification separates **one-history exponents** `{0,1,2,3,5}` from **alternate-history exponents** `{4}∪{6,7,…}`. The formal power series are

\[
W_p(z)=1+z+z²+z³+z⁵,\quad A_p(z)=z⁴+\frac{z⁶}{1-z},\quad U_p(z)=W_p(z)+A_p(z).
\]

A source-incidence marker records *which primes* support alternative histories, one integer per exponent vector. The derivation factor `V_p` weights each exponent by its *number* of histories. This precise distinction supports the D6 eight-class LPF/interior/GPF design.

## 7. Counting in physical owner populations

The formula `D_g(E)` concerns GPF-owned products made from primes at most `g`. A physical `LPF=r` class instead requires every participating prime source to be at least `r`; in a finite interval additional placement bounds and the composite first-strike threshold apply. Consequently the natural ledger axes are:

1. canonical integer identity and normalized P/SQ/C type;
2. GPF construction owner;
3. LPF calculation/first composite owner;
4. actual source indices and exponent depths;
5. construction-history count and source-incidence flags;
6. signed Catalan weight `χ₄(N)/N²` counted once, plus independent unsigned and derivation-weighted controls.

The accepted B05-D3 physical first-owner-11 dataset has 41,559 distinct integers, 41,588 recorded histories, and exactly 29 extra histories. D4 reconstructed 28 `11⁴a` integers plus `11·13⁴·17`; those are arithmetic population observations under the general counting grammar.

## 8. Historical checkpoints and retained representations

- **T19–T22:** three-bit exponent-species masks (`exponent=1`, positive even, odd≥3) and bounded-depth coefficient approximations; retained in historical research as earlier coarse coordinates.
- **B01–B03:** complete marked singleton/square-block/cube-correction coefficients; B03 introduces collision-correct exponent addition before classification.
- **B04:** power-of-two squaring levels `2^X` as a separate exponent-construction coordinate; cube-presence is a binary state. The binary profile records repeated-squaring information independently of the canonical exponent and the partition-counted histories.
- **B05 D1–D3:** indexed P/SQ/C grammar and separate unique/history counts; 41,559-to-41,588 dual ledger.
- **B05 D4–D5:** exact square-block surplus and general GPF/LPF owner-transfer formulas.
- **D5 canonicalization:** SQ-B definitively fixed as one normalized contributor for each higher even source exponent; alternate grouped squares remain derivation history.
- **B05 D6:** one-history/alternate-history incidence, source-specific onset horizons, and LPF-first source allocation.

## 9. Continuation rules

Retain the canonical integer/species ledger, historical path ledger, source index semantics, and existing run identifiers separately. New source-incidence findings should attach to these agreed structures and use the exact GPF/LPF ownership axes. Subsequent experiments may compare population counts, absolute Catalan mass, signed contribution, and path surplus on the *same* owner/species cohorts.

**Primary sources:** `notes/18_B05_INFINITE_EXACT_SPECIES_DUAL_COUNT_DESIGN_2026-10-19.md`; `notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `math/22_B05_D3_DUAL_LEDGER_FORMULAS_2026-10-19.md`; `math/26_B05_D5_UNIVERSAL_OWNER_TRANSFER_IDENTITIES_2026-10-19.md`; Part 1's original comprehensive species proposal and Part 2's Director clarification sequence.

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
