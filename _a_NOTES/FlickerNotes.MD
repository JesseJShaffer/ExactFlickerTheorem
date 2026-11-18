==> 01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md <==
# CatalanRefocus — Step 01: LPF–GPF ownership, square-root horizon, and higher-species horizons

**Date:** 2026-10-19  
**Record class:** Consolidated mathematical research record; additive to the uploaded `CatalanResearch/CatalanRefocus` research tree.  
**Status:** `UNIVERSAL_EXACT` for integer identities, ownership and fixed-pattern horizon bounds; `EXACT_DOMAIN_RESTRICTED` for physical anchored sieves; `EXACT_FINITE_COUNT` for B02–D4 specializations.  
**Navigation:** [Step 02 — Exact Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [Step 03 — Catalan](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [Step 04 — Goldbach](04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md) · [Step 05 — Equation registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's governing prompts, preserved from the conversation

The wording below is selected from the original Director messages; the full source text and intervening discussion are retained in `ChatGPT-CatalanPart1.md` and `PART 2 Consider this.md`.

> **Part 1, final Director prompt:** “Consider the counts - For Pn using GPF-type ownership of 'singleton' or 'k-like primes' and LPF ownership for Squares and Exponents ... with the combitorics such as SQ/SQ-AA or SQ/SQ-AB using GPF ownership for the whole.”
>
> **Part 2, canonicalization clarification:** “There has to be a way to always order the terms to prevent this. I thought GPF ownership would do this, though LPF ownership is mathematically helpful it does not have the same limits. GPF shows from Pn down to zero. LPF gives bounds to infinity after the start point.”
>
> **Part 2, final operating convention:** “Because of the efficiency of calculation we use the LPF as the ordering in the terms (so we start with powers of 2, 3 etc) but the OWNER for the Combinatorics is the GPF so we can calculate from that number, downward, as long as it will remain the GPF.”
>
> **Part 2, square-horizon observation:** “The Combinatorics are based on GPF ownership by looking at primes from P(1) to P(n), so it is maintained to P(n)^2 ... LPF ownership is used for calculation and ordering within the set because it projects the prime forward.”
>
> **Part 2, accepted resolution:** “I believe your p_n^2 horizon is precisely the semiprime ownership boundary, which naturally extends to species-specific numerical horizons when we admit additional prime contributors or higher exponents.” — Director: “I believe this is the correct construction.”
>
> **Part 2, subsequent confirmation:** “Crucially, GPF ownership remains attached to the greatest prime source even when a higher-order species extends beyond p_n^2.” — Director: “True for non-semiprimes. Good point. -- Lets document this and continue :).”

These exchanges fix **calculation traversal**, **combinatorial owner**, **canonical exponent normalization**, and **numerical-horizon type** as independent coordinates. Earlier conversations explored each separately; the final agreement coordinates all four.

## 2. Definitions and the two directed traversals

Write the primes in order `p₁=2<p₂=3<...`. For every integer `n>1` define:

\[
\operatorname{LPF}(n)=\min\{p:p\mid n\},\qquad
\operatorname{GPF}(n)=\max\{p:p\mid n\},\qquad
v_p(n)=\max\{e:p^e\mid n\}.
\]

**LPF-first calculation / set ordering:** process the prime-source partitions in ascending order `2,3,5,7,…`. A given LPF owner `r` admits arbitrarily large prime cofactors and hence an infinite forward population. The ordinary Catalan character is supported on odd integers, whose first eligible LPF is `3`; the LPF-2 branch remains in the full 5UP arithmetic universe.

**GPF combinatorial ownership:** a completed product belongs to the shell of its greatest participating prime. For GPF `g=p_n`, all contributing prime sources belong to `{p₁,…,p_n}`. This is a finite source alphabet supporting arbitrarily large exponent depths; species construction can be traversed from `p_n` downward.

**Canonical arithmetic identity:** collect all contributions bearing the same prime-source index, add their valuations, order distinct prime sources uniquely, and classify the resultant source exponents. Multiplication of source-indexed components gives a single positive integer; the construction-history ledger separately records permitted groupings.

### Universal owner-transfer identities

For all `a,b>1`,

\[
\boxed{\operatorname{LPF}(ab)=\min(\operatorname{LPF}(a),\operatorname{LPF}(b))},\qquad
\boxed{\operatorname{GPF}(ab)=\max(\operatorname{GPF}(a),\operatorname{GPF}(b))},
\]

\[
\boxed{v_p(ab)=v_p(a)+v_p(b)\quad\text{for every prime }p.}
\]

**Proof:** the prime-divisor support of `ab` is the union of the prime-divisor supports of `a` and `b`; valuations add under multiplication. These are `UNIVERSAL_EXACT` identities.

The positive integers greater than one consequently admit a disjoint joint-owner partition:

\[
\boxed{\mathbb N_{>1}=\bigsqcup_{\substack{r,g\text{ prime}\\r\le g}}
\mathcal J_{r,g}},\qquad
\mathcal J_{r,g}=\{n>1:\operatorname{LPF}(n)=r,\operatorname{GPF}(n)=g\}.
\]

Each joint owner fiber admits a further disjoint canonical Exact Species partition. The `r=g` fiber consists of positive powers of a single prime; a mixed product with `r<g` is composite.

## 3. Semiprime square / square-root horizon

**Theorem S01.1 — fixed GPF semiprime family (`UNIVERSAL_EXACT`).** For every `n≥1`, the two-prime-factor products (with prime-square repetition admitted) owned by `p_n` are exactly

\[
\boxed{\mathcal{PP}(p_n)=\{p_i p_n:1\le i\le n\}}.
\]

Each term has GPF `p_n`; every semiprime with that GPF has one other factor `p_i≤p_n`. Thus

\[
\boxed{|\mathcal{PP}(p_n)|=n,\quad
\max \mathcal{PP}(p_n)=p_n^2,\quad
p_n p_{n+1}>p_n^2.}
\]

At the square endpoint `p_n²`, both LPF and GPF equal `p_n`. The next mixed-prime product `p_n p_{n+1}` is assigned LPF `p_n` and GPF `p_{n+1}`. The transfer is exact for **the two-prime-factor family** across all prime stages.

**Worked owner-11 shell:** `2·11,3·11,5·11,7·11,11²` are the five GPF-11 semiprimes. The square endpoint is `121`. The next mixed-prime extension involving 11 and its prime successor is `11·13=143`; LPF 11, GPF 13.

**Square-root interpretation:** a composite with least prime factor `r` has at least two prime factors counted with multiplicity, so `n≥r²`. Equivalently, for a composite `n`, `LPF(n)≤√n`. At `n=r²`, a new `r`-owned composite first becomes possible. This is the physical first-owner activation threshold; its special value `r²` also closes the fixed-GPF semiprime stage. They are two compatible views of one square boundary, with different ownership axes.

## 4. Higher Exact Species: source ownership and numerical horizons

A completed higher-order product may retain GPF `p_n` at numerical positions above `p_n²`. For fixed distinct prime sources `q₁>q₂>···>q_k` and a **specified exponent assignment** `(e₁,…,e_k)` with `q₁=p_n`,

\[
N=\prod_{j=1}^k q_j^{e_j},\qquad
\boxed{N\le\prod_{j=1}^k p_{n-j+1}^{e_j}\le p_n^{E}},\quad E=\sum_j e_j.
\]

For the displayed exponent-to-descending-source assignment, the sharper bound is attained using the `k` largest eligible primes. If the exponent roles are interchangeable, sort exponents in descending order alongside descending primes to maximize the product. This yields the sharpest stage ceiling for an unordered exponent multiset.

| Fixed GPF `p_n` family | General upper bound | Example with GPF 7 and distinct sources | Sharp maximum in example |
|---|---:|---|---:|
| PP semiprimes (two factors) | `p_n²` | `7·7` | `49` |
| Distinct P/P/P (three exponent-one sources) | `p_n³` | `7·5·3` | `105` |
| Distinct SQ/SQ, exponents `{2,2}` | `p_n⁴` | `7²·5²` | `1,225` |
| Distinct SQ/C, exponents `{2,3}` | `p_n⁵` | `7³·5²` | `8,575` |
| Same-source SQ/C, exponent 5 | `p_n⁵` | `7⁵` | `16,807` |
| Fixed exponent multiset `E` | `p_n^{ΣE}` | chosen source/exponent assignment | rearrangement maximum |

These numerical horizons are `UNIVERSAL_EXACT` **fixed-pattern bounds**. The entire GPF-`p_n` population contains arbitrarily high prime powers and therefore admits a sequence of such stage ceilings indexed by exponent depth.

**Source-specific debut of alternate construction histories (`UNIVERSAL_EXACT` under Branch 05 grammar):** In a joint shell `r<g`, the earliest source exponent supporting an alternate square-block derivation is four. Consequently,

\[
\boxed{N_{\min}(r,g)=r^4g}
\]

is the smallest shell integer with at least one alternate construction history. If the alternate-history source `p` is specified, its first possible location is

\[
\boxed{N_{\min}(r,g\mid p)=\begin{cases}
r^4g,&p=r,\\rg^4,&p=g,\\rp^4g,&r<p<g.
\end{cases}}
\]

For `r<p<g`, the onsets satisfy `r⁴g < rp⁴g < rg⁴`. For the diagonal shell `r=g`, the first onset is `r⁴`. This universal result directly predicts the D4 middle-source configuration `11·13⁴·17=5,340,907` as the first intermediate-source alternative-history integer in its owner shell.

## 5. LPF physical ownership versus GPF participation

Consider `11²=121`, `11²·3=363`, `11²·5=605`, and `11³=1331`. The products `363` and `605` retain GPF 11 but have LPFs 3 and 5 respectively; `121` and `1331` have LPF=GPF=11.

More generally, for every prime `p` and integer `1<k<p`, `LPF(kp²)=LPF(k)<p`, because every prime factor of `k` is below `p`. The owner-`p` physical strike cohort begins at `p²` and its `p`-divisible composites can later have arbitrarily large greatest prime factors. This explicitly describes the direction change at the square stage.

### Exact anchored first-owner reduction (Branch 02)

Let `B=m!`, `W=∏_{q≤m, q prime}q`, and `r` be the **next prime strictly exceeding** `m`. For `n=B+s`, `1≤s≤L`, the divisibility identity is

\[
\boxed{q\mid(B+s)\iff q\mid s\quad(q\le m)}.
\]

The new physical first-owner population is exactly

\[
\boxed{\{B+s:1\le s\le L,\ r\mid B+s,\ \gcd(s,W)=1,\ B+s\ge r^2\}}
\]

and coincides with the composite integers in the interval having `LPF=r` because the predecessor sieve alphabet contains every prime below `r`. This is `EXACT_DOMAIN_RESTRICTED` with explicit factorial-anchor and next-prime hypotheses.

For each exponent `e≥1`, let the least positive offset `s_e=(-B) mod r^e`, with `1≤s_e<r^e`. Since `r` is coprime to `B`, the exact placements are

\[
\boxed{s=s_e+jr^e\ (j\ge0),\qquad
s_{e+1}=s_e+t_e r^e,\ 0\le t_e<r.}
\]

If `s_e>L`, the nested divisibility rays provide an exact local termination of all higher powers. The number of raw `r^e` multiples is

\[
\boxed{C_e=\left\lfloor\frac{B+L}{r^e}\right\rfloor-\left\lfloor\frac B{r^e}\right\rfloor.}
\]

After applying the earlier-owner gcd filter, denote the surviving divisible-by-`r^e` count by `K_e`; then exact-exponent populations are `K_e−K_{e+1}`. These formulas distinguish exponent placement, earlier-owner interference, and the canonical cofactor species.

**Example:** for `B=120`, `W=30`, `r=7`, `L=250`, the offset `s=223` yields `343=7³` in the prefix, with `7³=343>L`. The local ray calculation detects this cube-stage physical contribution exactly.

## 6. Scope of certainty and connection to later stages

- `UNIVERSAL_EXACT`: owner minimum/maximum, valuations, disjoint owner fibers, GPF semiprime count, fixed-pattern horizon inequalities, and D6 alternate-history onsets.
- `EXACT_DOMAIN_RESTRICTED`: factorial-anchor first-owner populations, power-offset rays, and finite physical strike partitions under the stated anchor conditions.
- `EXACT_FINITE_COUNT`: LPF-11 B02–D4 physical records, summarized in [Step 03](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md).
- **Research application:** LPF-first traversal organizes Catalan contributor sets; GPF-owned construction organizes the exponent species; both axes can be projected into MUR/Goldbach domains when selected.

**Primary source files:** `notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `math/26_B05_D5_UNIVERSAL_OWNER_TRANSFER_IDENTITIES_2026-10-19.md`; `math/30_B05_D6_FIRST_ALTERNATE_SOURCE_HORIZONS_2026-10-19.md`; `math/04_FACTORIAL_ANCHOR_OWNER_SPECIES_WAVE_THEOREM.md`; Parts 1–2 of the conversation.

==> 02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md <==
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

==> 03_Catalan_Connection_Research_and_Test_History_2026-10-19.md <==
# CatalanRefocus — Step 03: Catalan connection, exact methods, and historical test record

**Date:** 2026-10-19  
**Record class:** Analytic connection and reproducibility chronology across CatalanRefocus Branches 01–05/D6.  
**Status:** `UNIVERSAL_EXACT` for specified generating-function, ownership, character, and convergence identities; `EXACT_DOMAIN_RESTRICTED` for anchored finite-window formulas; `EXACT_FINITE_COUNT` for audited B02–D4 populations; `DEFERRED` for explicitly parked control experiments; `DEVELOPMENT_TESTED` for D6 software stage preceding its new real-data run.  
**Related:** [Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [Goldbach](04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md) · [Registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's research prompts and preserved study boundaries

> **Part 1, creation directive:** “Make a folder in the `~/Development/CatalanResearch/` folder called ‘CatalanRefocus’ ... This way we can look at the research in a bubble or incorporate it at a later time. There is definatly Goldbach proof related discovery, but there may be other usefull connections that we should explore.”
>
> **Part 1, primary algebraic question:** “Exact algebraic bridge: prime sieve PIE vs signed Catalan ownership” — expanded by the Director to “with(or in relation to) Exact Species Partitions.”
>
> **Part 1, additional test:** “Can we add an additional test - without removing anything from the current test line - to split the exponent species? Consider a cube species.”
>
> **Part 2, breadth and computational discipline:** “both counts, we can address computational issues through design.”
>
> **Part 2, infinite-set revision:** “I guess the window step was only for the goldbach relationship thinking about it. As we are using sets having infinite sequences is still valid as long as the operation maintains the well ordered state.”
>
> **Part 2, ancillary experiments:** “three thoughts cross my mind as side tests - 1 testing different exponents for Catalans function, so instead of the squares take the cubes. - 2 Test Catalan function for even numbers. - 3 Same formula but instead of odd numbers, prime numbers. ... I want this to derail the main research in no way.”
>
> **Part 2, deferred-control decision:** “Agreed. Create a future path for these so we can evaluate it against the results later. Just add them as a note to test later in the documentation and lets proceed.”
>
> **Part 2, evidence methodology:** “Stop conflating technical restrictions with mathimatical analysis” and “New evidence does not necessarily require ChatGPT to recreate a specific research project.”
>
> **Part 2, documentation directive:** “Neutral language documentation of all theorems proofs and identities that we have proven arithmetically to infinity, or within specific bounds those can be stated as well. ... Clearly state anything that has been determined ‘to infinity’ or with some arithmetic certainty.”

These are operative research and archival instructions. CatalanRefocus is a self-contained research branch, its canonical species exist independently of a Goldbach window, and its accepted evidence is preserved as historical data with explicit result domains.

## 2. Catalan's constant and the species-PIE bridge

For odd positive integers, let `χ₄(n)=+1` when `n≡1(mod 4)`, `−1` when `n≡3(mod 4)`; for even integers `χ₄(n)=0`. For complex `s` with `Re(s)>1`, define

\[
\boxed{\beta(s)=\sum_{n\ge1}\frac{\chi_4(n)}{n^s}
=\prod_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1}},
\qquad \boxed{G=\beta(2)}.
\]

Absolute convergence follows from `Σ_n n^{-Re(s)}<∞`. It validates rearrangement by disjoint prime-exponent species, LPF or GPF shells, and source-incidence classes. A fixed GPF shell uses a **finite prime-source alphabet** with **infinite exponent depth**; a fixed LPF shell admits infinitely many larger sources, and its Euler product converges for `Re(s)>1`.

### 2.1 The exact finite-alphabet signed owner identity (`UNIVERSAL_EXACT` for finite alphabet)

For finite odd-prime alphabet `P`, write `z_p=χ₄(p)/p²` and `G_P=∏_{p∈P}(1−z_p)^{-1}`. The signed LPF-`p` contribution within this alphabet is

\[
\boxed{F_p^{\rm LPF}(P)=(U_p-1)\prod_{q\in P,\,q>p}U_q
=G_P z_p\prod_{q\in P,\,q<p}(1-z_q)},
\quad U_p=(1-z_p)^{-1}.
\]

**Method:** weighted inclusion–exclusion over the smaller sieve primes telescopes to the disjoint assignment by first prime owner. Every integer in the finite alphabet contributes to exactly one `LPF=p` shell. The prime singleton `p` can be separately subtracted when the application is restricted to physical composite strikes.

### 2.2 Complete exponent markers (`UNIVERSAL_EXACT` coefficientwise)

The Branch 01 local marked factor for an odd prime `p` was

\[
\boxed{L_p(u,v,w,t)=1+uz_p+\frac{t v z_p^2+w z_p^3}{1-v z_p^2}}.
\]

Here `u` records singleton exponent-one sources, `v` records the total number of elementary square blocks, `w` records sources with cube corrections, and `t` records sources whose **total exponent** is positive and even. The finite product `Φ_P=∏_{p∈P} L_p` gives the full species-resolved signed Euler algebra. PIE and LPF first-owner partitioning agree coefficientwise after source exponent normalization. Later Branch 04 work also included source-sign markers distinguishing the sign-bearing primes inside `R` and `C` of `N=RS²C³`.

A new **largest allowed prime** `r` produces the smooth-alphabet change

\[
\boxed{\Delta_r\Phi=(L_r-1)\Phi_P}.
\]

This describes introduction of a new GPF-eligible source. Introducing `r` to the **sieve** instead selects a new LPF first-owner composite population and uses the physical conditions summarized below. The same source-indexed species markers can be attached to each selected population.

## 3. Branch 02: actual physical Catalan contributors and exact PIE

Set `m=10`, `B=10!=3,628,800`, `W=2·3·5·7=210`, `r=11`, `L=2,000,000`, and `I=(B,B+L]`. By factorial anchoring, the newly composite-first-owned positions at prime `r` satisfy

\[
\boxed{n=B+s\in I,\quad r\mid n,\quad\gcd(s,W)=1,\quad n\ge r^2.}
\]

For exact `r`-exponent `e`, the cofactor conditions are `n=r^e a`, `gcd(a,rW)=1`, and the finite interval plus square threshold. The exact rational Catalan contribution is

\[
\boxed{C_r(B,L)=\sum_{e\ge1}\frac{\chi_4(r)^e}{r^{2e}}
\sum_{\substack{B<r^e a\le B+L\\ \gcd(a,rW)=1\\r^e a\ge r^2}}
\frac{\chi_4(a)}{a^2}}.
\]

The `r`-adic first-offset lifting rule ends the finite exponent summation at the actual local power horizon. The signed and unsigned owner-exponent counts have exact inclusion–exclusion floor formulations. For example, with `H(x)=Σ_{1≤a≤x}χ₄(a)` and the square activation applied, signed raw `r^e` divisibility counts are recovered through Möbius sums of `H(⌊(B+L)/(r^ed)⌋)−H(⌊B/(r^ed)⌋)` over `d|W`, with the appropriate character factors. Exact exponent populations are obtained by subtraction of adjacent divisibility levels.

### B02 acceptance — finite exact record

The original local run used eight workers, candidate chunks, a maximum runtime argument of 570 seconds, and exact species classification. Its reported acceptance is:

| Owner-11 exact exponent | Physical integers | Signed integer count |
|---:|---:|---:|
| 1 | 37,780 | −2 |
| 2 | 3,435 | +3 |
| 3 | 313 | −3 |
| 4 | 28 | 0 |
| 5 | 3 | +1 |
| ≥6 | 0 | 0 |
| **Total** | **41,559** | **−1** |

The completed exact-rational reduction produced **27 canonical species cells** and five owner-exponent classes. The total physical signed reciprocal-square contribution is approximately

\[
\boxed{C_{11}\approx-7.593742563676762\times10^{-14}.}
\]

The accepted positive mass is approximately `+1.0172881583×10⁻⁹`, with negative mass approximately `−1.0173640957×10⁻⁹`; cancellation was evaluated from exact rational ledger terms, and displayed decimals are presentation values. The data record preserves every physical integer's species and exact signed contribution.

The transcript documents an independent PIE population audit, the capped preliminary reducer, and the successful resuming exact reducer (`EXACT_REDUCTION_COMPLETE 41559 canonical_species_cells 27 owner_exponent_cells 5`). The accepted dataset lives at `runs/B02-m10-L2m-v1/` with raw chunks, analysis, parameters, manifest, and independent verification.

## 4. Branch 03: non-lossy PIE, cofactor anti-periods and species orbits

Let `Q=rW`, which is `2(mod 4)` in the factorial-anchor regime considered. For a cofactor `a` coprime to `Q`,

\[
\boxed{\chi_4(a+Q)=-\chi_4(a)}
\]

and the physical integer `r^e a` has a counterpart `r^e(a+Q)` in the same exact owner-exponent progression when both lie in the selected finite interval. The paired reciprocal-square identity is

\[
\boxed{\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).}
\]

Cofactor square/cube species may transition across the two endpoints; the signed character flip is retained exactly. The Branch 03 marked-PIE implementation was designed to restore species after adding any overlapping sieve divisor's prime exponent, preserving coefficientwise equality.

**Accepted B03 run:** 125 marked-PIE Parts, **166,235 signed PIE overlap terms**, **41,559 physical roots**, 27 nonzero physical joint species coefficients; 91 intermediate joint labels with 64 zero-net rational labels; **20,235 opposite-character pairs** and **1,089 unpaired positions** across 1,304 cofactor orbits. The verified orbit data recorded **139** transition types in the first B03 classification. Independent prime rechecks completed.

**Historical repair:** the producer's first finalization attempted to index an absent owner-exponent class `6` in the B02 aggregate. The repaired finalizer treated an absent accepted class as zero, reused all 125 saved Parts, and completed `B03_PIE_COMPLETE ... B02 EXACT_ALL_CLASSES_MATCH zero_owner_exponents ['6']`. A multiple of `11⁶` can occur in the physical interval while remaining earlier-owned by prime 3; this is a concrete illustration of the exponent-versus-first-owner distinction.

## 5. Branch 04: symbolic source projectors, binary squaring and native wave transport

Branch 04 derived a local prime-power progression projector. For `a_k=a₀+kQ`, `p∤Q`, and `h≥1`, there is a unique residue `k_{p,h} (mod p^h)` satisfying `p^h|a_k`; these residues lift via

\[
\boxed{k_{p,h+1}=k_{p,h}+t_{p,h}p^h,\quad 0\le t_{p,h}<p.}
\]

If `M_p(h)` denotes the complete local Exact Species marker of exponent `h`, the telescoping projector is

\[
\boxed{\mathcal P_p(k)=1+\sum_{h\ge1}\bigl(M_p(h)-M_p(h-1)\bigr)
\mathbf1_{p^h\mid a_k}.}
\]

It equals the exact marker at `v_p(a_k)` and has an explicit local termination condition in any finite orbit. The three-way equivalence was derived between collision-correct PIE, the first-owner physical population, and prime-power-ray projectors, coefficient by coefficient. The symbolic fixture produced 72 physical positions, 212 PIE terms and six matching species coefficients.

The Director additionally proposed repeated-squaring levels using `2^X`; the developed representation retains these binary squaring levels alongside the canonical square-block depth and an independent cube-presence flag. This distinguishes **how an exponent can be constructed** from **the unique normalized exponent**.

**B04 real-data acceptance:** 32 shards, **41,559** positions, **1,304** orbits, **20,235** opposite-sign pairs, **1,089** unpaired positions, **27/27** matched exact rational joint classes, **186** full-signature transition types, and ten checked nonzero native host-wave changes. The log reports `B04_INDEPENDENT_VERIFIED ... binary_changes 12369`.

The corrected binary measurement decomposes all 20,235 pairs as:

| Binary-profile comparison | Pairs |
|---|---:|
| Singleton level changed only | 11,540 |
| Higher squaring levels changed only | 315 |
| Both changed | 514 |
| Profile unchanged | 7,866 |
| **Total** | **20,235** |

Thus 829 pairs changed higher squaring levels; all 829 also changed square-block count in this cohort. Another 43 pairs changed cube-correction presence. The six-dimensional signature includes modulo-4 sign-source counts, so the corrected measurement compares the intended level coordinates directly.

**Historical computational repair:** a Python 3.12 integer-to-string digit limit interrupted the first exact-rational serialization; the resumed run with `PYTHONINTMAXSTRDIGITS=0` completed and was independently verified. This repair preserved rational values, owner/species identities and accepted earlier datasets.

**Signed orbit boundary measurement:** paired mass approximately `−4.2545895951×10⁻¹⁵`; unpaired boundary mass `−7.1682836042×10⁻¹⁴`; total `−7.5937425637×10⁻¹⁴`. Roughly 94.4% of the final residue's magnitude lay in the unpaired component of this specific finite window. This is a finite exact-data decomposition reported by the Branch 04 analysis.

## 6. Branch 05: infinite canonical populations, construction paths and the Catalan product

The Director's indexed source design yields two separate measures on every population `F`:

\[
\boxed{C_F=\sum_{n\in F}\frac{\chi_4(n)}{n^2}},\qquad
\boxed{C_F^{\rm paths}=\sum_{n\in F}m(n)\frac{\chi_4(n)}{n^2}},\qquad
\boxed{\Delta_F=C_F^{\rm paths}-C_F}.
\]

Catalan's constant is the ordinary unique-integer series over all odd positive integers. The path-weighted series is a separately defined, convergent combinatorial diagnostic. For each odd prime, with `z=χ₄(p)/p²` and `Part(t)=∏_{j≥1}(1−t^j)^{-1}`:

\[
\boxed{U_p(z)=\frac1{1-z}},\qquad
\boxed{V_p(z)=z+(1+z^3)\operatorname{Part}(z^2)},
\]

\[
\boxed{D_p(z):=V_p-U_p
=(1+z^3)\left[\operatorname{Part}(z^2)-\frac1{1-z^2}\right]}. 
\]

At real `z=±p⁻²`, `D_p(z)>0`; it begins at `z⁴` and is `O(p⁻⁸)`. The infinite products converge absolutely at `s=2`, and with `d_p=(1-z_p)D_p(z_p)>0`,

\[
\boxed{G_{\rm paths}=G\prod_{p>2}(1+d_p)>G.}
\]

Within individual signed owner shells the surplus is determined by an exact difference of their `V` and `U` factors, and may exhibit character-dependent signs. An unsigned companion evaluation replaces each `z_p` by `p⁻²`.

**D3 full finite ledger:** 41,559 canonical integers, 41,588 permitted histories, 29 extra histories. There were 41,530 integers with one history and 29 with two. The finite signed ordinary total was approximately `−7.5937425637×10⁻¹⁴`; path-weighted total `−1.0713518112×10⁻¹³`; extra-history signed surplus `−3.1197755480×10⁻¹⁴`; unsigned surplus `+1.3875634080×10⁻¹²`. D3 reported 18 contributor-family classes and 18,833 GPF groups; the verification receipt reconciles exactly with B02 and the optional B04 cross-check.

**D4 finite reconstruction:** 28 extra-history integers `11⁴a`, with `a` ranging over the exact 28-value cofactor set, and the cross-source integer `11·13⁴·17=5,340,907`. The 29 integers were independently reconstructed from 263 candidate fourth-power configurations and reconciled with the D3 aggregate's exact rational totals. There were 14 positive-character and 15 negative-character extra-history integers. This demonstrates source location as a distinct arithmetic coordinate: in 28 cases the repeated-square source equals the LPF owner; in the one cross-source case it is strictly between LPF and GPF.

**D5 universal transfer:** prime-source partition counts multiply; source cofactor bands extend to arbitrary odd LPF `r` and fourth-power source `p≥r`; the signed owner-shell sums are exact:

\[
\boxed{J^U_{r,g}(s)=(U_r-1)(U_g-1)\prod_{r<p<g}U_p},\qquad
\boxed{J^V_{r,g}(s)=(V_r-1)(V_g-1)\prod_{r<p<g}V_p},\ \ r<g.
\]

**D5 canonicalization:** one normalized SQ-B higher-even-power contributor per source, one cube correction for odd exponent ≥3, explicit LPF-forward traversal and GPF combinatorial ownership. Historical square-block grouping multiplicities remain an independent comparison.

## 7. D6 mathematical results and the next targeted study

Define the ordinary one-history and alternate-history local factors

\[
\boxed{W_p=1+z_p+z_p^2+z_p^3+z_p^5},\qquad
\boxed{A_p=z_p^4+\frac{z_p^6}{1-z_p}},\qquad U_p=W_p+A_p.
\]

For fixed odd LPF `r` and GPF `g>r`, define `R₀=W_r−1,R₁=A_r`, `G₀=W_g−1,G₁=A_g`, `I₀=∏_{r<p<g}W_p`, `I₁=∏_{r<p<g}U_p−I₀`. Then

\[
\boxed{J_{abc}=R_a I_b G_c\quad(a,b,c\in\{0,1\})},
\quad
\boxed{\sum_{a,b,c}J_{abc}=(U_r-1)(U_g-1)\prod_{r<p<g}U_p}.
\]

These eight incidence classes partition **canonical occurrences** by whether alternate histories exist at the LPF, at one or more interior primes, and at the GPF. For real `s>1` and every nonempty class, the signed classification theorem is

\[
\boxed{\operatorname{sgn}J_{abc}=\chi_4(r)^{1-a}\chi_4(g)^{1-c}}.
\]

An independent source-marker `K_p(z;t_p)=W_p(z)+t_p A_p(z)` identifies exact alternate-history **source sets**. The D6 LPF-first telescoping identity assigns the total extra-history multiplicity to successive ascending prime sources:

\[
\boxed{m(n)-1=\sum_{i=1}^k(m_i-1)\prod_{j<i}m_j}.
\]

**D6 D4 specialization:** class `100` contains 28 integers/28 extra histories with signed surplus `+3.85886×10⁻¹⁵`; class `010` contains one integer/one extra history with `−3.50566×10⁻¹⁴`; their sum is the accepted `−3.11978×10⁻¹⁴`. These are finite signed surplus figures attached to the accepted D4 cohort. The universal incidence-class identity itself weights each canonical integer once.

**D6 execution checkpoint:** the package `5UP_CatalanRefocus_B05_D6_ExactIncidenceAndLPFFirstSurplus_2026-10-19_v1.zip` supplied a new source-incidence producer, independent verifier and three passing development tests. Its requested full-data inputs are the existing `runs/B05-D3-B02-m10-L2m-v1/parts/` shards. The recorded launch commands are:

```bash
cd ~/Development/CatalanResearch/CatalanRefocus
python3 scripts/run_b05_d6_source_incidence.py \
  --d3-run runs/B05-D3-B02-m10-L2m-v1 \
  --run-id B05-D6-source-incidence-v1 \
  --max-seconds 570
# after B05_D6_SOURCE_COMPLETE
python3 scripts/verify_b05_d6_source_incidence.py \
  --d3-run runs/B05-D3-B02-m10-L2m-v1 \
  --d6-run runs/B05-D6-source-incidence-v1
```

**Next evidence field:** record the new D6 full-run producer receipt and independent verification alongside the existing 41,559-integer cohort. Existing D3 Parts are already present in the uploaded `CatalanRefocus/runs/B05-D3-B02-m10-L2m-v1/parts/` folder; its Parts remain part of the historical evidence archive.

## 8. Deferred Catalan controls (Director-authorized future path)

1. **Denominator exponent:** compare `β(2)=G`, `β(3)=π³/32`, and `β(4)` with the same source/species taxonomy. For general real `s>1`, weights change as `χ₄(n)/n^s`, while ownership and source exponents remain fixed.
2. **Even-number extension:** the original character vanishes at even integers. With `n=2^j m` (`j≥1,m` odd), an odd-part-character extension has exact sum `β(s)/(2^s−1)`, equal to `G/3` at `s=2`.
3. **Prime-only population:** `P_χ(s)=Σ_{p>2}χ₄(p)p^{-s}`, selecting the P-A prime singleton family. Euler logarithms give `log β(s)=P_χ(s)+Σ_{p>2}Σ_{j≥2}χ₄(p)^j/(jp^{js})` for real `s>1`.

These three are stored in `notes/19_B05_DEFERRED_BETA_POPULATION_CONTROLS_2026-10-19.md` with status `DEFERRED / DESIGN NOTE` and a future comparison gate after primary D6 work.

## 9. Research evidence methodology and data integrity

The research retains three independently labeled types of evidence: (a) symbolic universal mathematical identities with explicit domain hypotheses, (b) exact bounded arithmetic counts and rational certificates, and (c) execution or verification receipts from local computational runs. Historical fixes are recorded as software provenance. The data-access state of any particular assistant session is a separate archival fact from the existence or arithmetic status of a user-owned completed run.

**Primary source tree:** `CatalanRefocus/math/01,02,04,08,09,13,15,20,22,25,26,30,31` and `CatalanRefocus/notes/03,05,06,10,11,14,16,18,19,21,23,24,27,28,29,32`; `CatalanRefocus/runs/B02-m10-L2m-v1`, `B03-local-MarkedPIE-v1`, `B03-local-OrbitSpecies-v1`, `B04-real-m10-L2m-v1`, `B05-D3-B02-m10-L2m-v1`; original Part 1 and Part 2 transcripts. The predecessor `CatalanResearch` workspace retains its separate T-stage research history.

==> 04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md <==
# CatalanRefocus — Step 04: Goldbach interfaces, MUR projections, and preserved follow-up research

**Date:** 2026-10-19  
**Research mode:** Independent Catalan/Exact Species theory, with explicit optional Goldbach interfaces.  
**Statuses:** `UNIVERSAL_EXACT` for arithmetic identities and logical translations; `CONDITIONAL_THEOREM` for proposed transfer arguments with stated premises; `RESEARCH_DIRECTION` for Goldbach surjectivity, Track A/C, secant–parabola, and gap questions; `DEFERRED` for optional Catalan controls.  
**Related:** [Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [Catalan testing](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [Registry](05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md).

## 1. Director's original prompts and subsequent scope decisions

> **Part 1, initial independent-branch directive:** “This way we can look at the research in a bubble or incorporate it at a later time. There is definatly Goldbach proof related discovery, but there may be other usefull connections that we should explore.”
>
> **Part 2, exponent spacing:** “... we can force the different exponents into differently spaced windows along the numberline. I believe it was even one of Catalans conjectures proven ...”
>
> **Part 2, application-specific window distinction:** “I guess the window step was only for the goldbach relationship thinking about it. As we are using sets having infinite sequences is still valid as long as the operation maintains the well ordered state.”
>
> **Part 2, Track A:** “For a 'TrackA' the valid window is simply reducible to the MUR window. And the invalid window would be outside of that And we can also use the SEcant-parabola as a boolean.”
>
> **Part 2, Track C:** “For TrackC its irrelevant to have the window other then to create the gaps necessary. In that case we are looking for the necessary conditions for the Goldbach-False even. So the spacing would be relevant to the gaps left behind that allow the proper prime states.”
>
> **Part 2, set structure:** “Going to infinity is acceptable because its a generated set, so the set just has to be consistent, well ordered, and follow the basic rules of set/group theory so we can make the necessary relationships to the other sets.”
>
> **Part 2, semiprime-witness mapping:** “One possible proof path is two sets. One that contains the semiprime witness's and the other is all even numbers. Of coarse semiprime witnesses can be solutions for the same even so the surjective relationship is the key. -- That is where spacing comes it because is forces values of the specific semiprimes. -- But lets not get to distracted with Goldbach -- Follow your recommendation.”

The Director selected **infinite, canonical Exact Species arithmetic as the primary Catalan investigation**. Goldbach windows, MUR projections, secant–parabola predicates, semiprime witnesses and countercase gaps are retained as optional downstream applications to the completed species/ownership universe.

## 2. The infinite Exact Species algebra: general-purpose interface

Every positive integer admits unique prime-source valuations `v_p(n)`. The multiplication law `v_p(ab)=v_p(a)+v_p(b)` and the identity `1` make `N_{>0}` a commutative monoid. Every nonempty subset of positive integers has a least element in its natural ordering. Canonical P/SQ/C classes are subsets of this well-ordered universe and may be infinite.

The species arithmetic therefore exists independently of a numerical interval, a Goldbach target, a MUR window or a chosen maximum exponent. A fixed GPF stage has finitely many eligible prime sources and unlimited exponent depth; a fixed LPF stage admits unbounded larger cofactors. Within a finite physical interval, the exact prime-power ray calculation supplies a local terminal exponent and source-specific upper bounds.

For signed Catalan analysis, the further analytic property `Σ_{n≥1}n^{-σ}<∞` for `σ>1` justifies regrouping the weighted series by species and joint owner shells. For pure set constructions, membership follows the canonical integer factorization independently of any weighting function.

## 3. The exact semiprime witness-set projection

### 3.1 Two arithmetic sets and the sum map

The Director proposed relating a semiprime witness set to the set of even target integers by a surjective map. A precise candidate is

\[
\mathcal S_{\rm even}=\{4\}\cup\{pq:p,q\ge3\text{ odd primes}\},\qquad
\mathcal E=\{E\in\mathbb N:E\ge4,\ E\equiv0\pmod2\}.
\]

Since semiprime factorization into two primes is unique up to swapping, the function

\[
\boxed{\Sigma:\mathcal S_{\rm even}\longrightarrow\mathcal E,
\quad\Sigma(pq)=p+q,\quad\Sigma(4)=4}
\]

is well-defined. A single even target may have multiple distinct semiprime preimages; this is exactly the many-witness feature noted in the Director's prompt. For example, `E=10` has prime pairs `(3,7)` and `(5,5)`, corresponding to semiprime witnesses `21` and `25`.

**Universal logical equivalence (`UNIVERSAL_EQUIVALENCE`):**

\[
\boxed{\Sigma(\mathcal S_{\rm even})=\mathcal E
\quad\Longleftrightarrow\quad
\forall E\in\mathcal E,\ \exists\text{ primes }p,q\text{ with }p+q=E.}
\]

**Proof:** every source semiprime has two prime factors whose sum equals its image; conversely, for each valid pair `(p,q)` the product `pq` belongs to the source set and maps to `E`, with `(2,2)` represented by `4`. Thus universal surjectivity is the exact Goldbach research target for this mapping. The next proof-design question is how species-based restrictions, owner assignments, and gap/spacing relations constrain the image and preimage fibers of `Σ`.

### 3.2 Semiprime GPF square horizon applied to the witness domain

At each prime `p_n`, the GPF-owned semiprime products form `p_n p_i` for `i≤n`, exactly `n` products ending at `p_n²`. The next mixed-prime product `p_np_{n+1}` belongs to GPF `p_{n+1}` and LPF `p_n`. This produces a source-based ordering of possible semiprime *witness integers*, while `Σ(pq)=p+q` projects each product to an even target. An exact map of a GPF semiprime stage is therefore

\[
\boxed{\Sigma(\mathcal{PP}(p_n))=\{p_n+p_i:1\le i\le n\}}
\]

restricted to pairs with both factors odd, together with `4` at the even base. This provides a stage-by-stage finite set of target contributions. Repeated target images across different GPF stages correspond to multiple Goldbach representations of the same even integer.

### 3.3 Distinct roles of multiplication and addition

GPF/LPF ownership and Exact Species classify the **product** `pq`; Goldbach targets arise from the **sum** `p+q`. The surjection requires an explicit transport from the multiplicative owner/species structure to the additive even-target fibers. The semiprime image formula above supplies an exact basic transport for every finite GPF semiprime shell. Higher-species classification can be retained as a supplementary sieve, gap, or obstruction coordinate when the Goldbach projection is activated.

## 4. Track A: MUR admissible windows and geometric predicates

For an even `E=2M≥6`, use the odd-endpoint midpoint-offset window

\[
\boxed{\mathcal W_E=\{t\in\mathbb Z_{\ge0}:M-t\ge3,\quad M-t\text{ odd}\}.}
\]

The paired endpoints are `a=M−t` and `b=M+t`; the exact witness condition is

\[
\boxed{\exists t\in\mathcal W_E:\operatorname{Prime}(M-t)\land
\operatorname{Prime}(M+t).}
\]

Every odd-prime Goldbach pair for `E≥6` has a unique nonnegative orientation `t=(b−a)/2` after ordering `a≤b`; conversely every valid midpoint offset yields a prime pair. The even base `E=4` has the separate witness `2+2`.

This is a universal **MUR-window equivalence** for the stated domain. The Director proposed using the secant–parabola construction as an additional Boolean predicate. Preserve it as a named function on the MUR candidate set, provisionally written `SecantParabola(E,t)`; its geometry and truth-condition correspondence are to be taken from the project's native Track A/Abelian-surface discussion before selecting any filtering rule.

**Follow-up research fields:** derive the native predicate directly from its geometric definitions; classify whether it acts as a necessary condition, equivalent condition, or an informative auxiliary coordinate; compare it against the MUR admissibility and Exact Species owner projections on the same `E`-indexed candidate set.

## 5. Track C: countercase, composite strikes, and gaps

For `E=2M≥6`, the strong Goldbach countercase is precisely

\[
\boxed{\forall t\in\mathcal W_E:
\neg\operatorname{Prime}(M-t)\ \lor\ \neg\operatorname{Prime}(M+t).}
\]

The composite-strike perspective asks how the LPF-owned composite populations on the left and right endpoints can cover all candidate offsets. This is a target-dependent coverage condition defined on the same MUR window. Its complementary target is a surviving simultaneous prime-prime offset.

**Connection to the Exact Species branch:** every composite endpoint has one canonical P/SQ/C exponent structure, an LPF physical first-owner prime, and a GPF combinatorial owner. Its prime-square and higher-power source conditions can be located on the number line by exact divisibility rays. The original B02–B04 signed orbit analysis supplies examples of the difference between cofactor placement, source multiplicity, and actual first-owner exclusion; Track C can select its own target-dependent paired-endpoint population.

The project also retains the Perfect Anti-Shield countercase, semiprime-owner/second-strike ledgers, CRT/wheel coverage, and residual-slack development as complementary Track C mechanisms. A research projection can map these already-defined composite-strike classes to the canonical Exact Species coordinates and then compare their paired-endpoint gaps.

**Follow-up research fields:** (i) exact conditional paired owner count in a selected MUR domain; (ii) overlap and prior-owner removal; (iii) prime-power second-strike placement and species-aware gaps; (iv) secant–parabola Boolean crosswalk; (v) universal or domain-restricted coverage certificates in the project's existing tracks.

## 6. Intrinsic exponent spacing, perfect-power adjacency, and numerical horizons

For a fixed prime `p` and consecutive pure powers,

\[
\boxed{p^{e+1}-p^e=p^e(p-1)}
\quad(e\ge1),
\]

so each successive exponent layer has an exact increasing spacing scale. Mixed products such as `p²q`, `p²q²`, `p³q` occupy additional positions between pure powers, with ownership determined by their complete factorization. The D6 alternate-history source onset `rp⁴g` introduces a further **source-dependent first-placement threshold** within a joint owner shell.

The Director referred to Catalan's conjecture in connection with power spacing. The classical perfect-power adjacency result (Mihăilescu's theorem) states that the only consecutive positive perfect powers greater than 1 are `2³=8` and `3²=9`, a cube and a square. Its generality makes it a possible ancillary spacing comparator for the project's higher-power species layers. The research relationship to Catalan's *constant* is studied through explicit species and weight identities rather than shared terminology.

The director-approved window decision is: **intrinsic exponent spacing belongs to the infinite species arithmetic; numerical windows become optional projections for specific Goldbach targets or bounded tests.** This permits symbolic treatment of infinite sets and targeted selection of finite MUR domains when a coverage question is posed.

## 7. Suggested optional transport specifications, derived from the transcript

The following are **research design fields**; they provide a consistent notation for future experiments or symbolic theorems.

| Interface | Input | Output / exact comparison |
|---|---|---|
| `Species(n)` | positive integer and valuation map | unique canonical P/SQ/C exponent vector; indexed source relation |
| `Owners(n)` | `n>1` | `(LPF(n), GPF(n))` |
| `SemiprimeShell(g)` | prime `g=p_n` | `n` GPF-owned semiprimes ending at `g²` |
| `Sigma(pq)` | semiprime Goldbach witness | even sum `p+q` |
| `MUR(E)` | even `E≥6` | finite midpoint-offset candidate set `W_E` |
| `PairedComposite(E,t)` | selected MUR offset | endpoint strike/source/collision signature |
| `SecantParabola(E,t)` | Track A geometric definition | Boolean geometric coordinate |
| `GoldbachWitness(E)` | even `E≥4` | nonempty preimage fiber under `Σ`, with MUR witness equivalence for `E≥6` |

An optional paired-prime set map may also record `GoldbachSet(E)={ (p,q):p≤q primes, p+q=E }` and compare its cardinality with the associated semiprime preimage fiber. Unique semiprime factorization supplies a bijection between these two sets at each `E` when `E≥4`, including `4=2+2`.

## 8. Unpursued questions retained for the broader project

1. **Surjectivity path:** connect source-ordered semiprime GPF shells, their even-sum images, and owner-sensitive spacing to a statement covering the entire even target set. Status: `OPEN_TARGET`.
2. **Cross-track MUR/species equivalence:** define source-preserving maps to the MUR window and paired-strike countercase, with exact domain conditions. Status: `RESEARCH_DIRECTION`.
3. **Track A secant–parabola boolean:** recover native formula from the project's geometry, then determine its role in a target-bound witness set. Status: `DEFINITION_RECONCILIATION`.
4. **Track C residual gap capacity:** investigate whether species-specific square/cube power rays sharpen paired-strike coverage or surviving witness bounds. Status: `RESEARCH_DIRECTION`.
5. **Square horizon versus higher-species placement:** compute sharper fixed-pattern maxima and D6 first-onset thresholds for mixed source configurations. Mathematical bounds are `UNIVERSAL_EXACT`; target-gap consequences are `RESEARCH_DIRECTION`.
6. **Signed-to-unsigned bridge:** compare Catalan's `χ₄(n)/n²` on the exact same populations as unsigned physical strike indicators, retaining character and multiplicity as independent variables. Status: `RESEARCH_DIRECTION`.
7. **Optional β-function controls:** denominator powers, even odd-part character, and prime-only populations are retained as `DEFERRED`, for comparison after the current D6 source-incidence study.
8. **Data and formalization:** optional Lean implementation and integration with Track A/B/C/BC/F to be initiated by a separate explicit project decision; canonical arithmetic and already accepted datasets remain the definitions and regression source.

## 9. Status guide and source hierarchy

`UNIVERSAL_EXACT` = identity true for all arguments in its stated domain; `UNIVERSAL_EQUIVALENCE` = exact logical equivalence over the full target domain; `CONDITIONAL_THEOREM` = conclusion derived from explicitly identified premises; `EXACT_FINITE_COUNT` = finite numerical population and rational result with accepted run evidence; `OPEN_TARGET` and `RESEARCH_DIRECTION` = named research continuations; `DEFERRED` = approved future side test.

**Direct sources:** Part 1's creation directive and initial PIE/species bridge; Part 2's window revision, Track A/C framing, semiprime-surjectivity prompt, source-index and canonicalization decisions; `CatalanRefocus/notes/18_B05_INFINITE_EXACT_SPECIES_DUAL_COUNT_DESIGN_2026-10-19.md`; `CatalanRefocus/notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `CatalanRefocus/notes/32_B05_D6_RESEARCH_CONTINUATION_OBJECTIVE_2026-10-19.md`. Related prior work exists in the separately uploaded `CatalanResearch` T-series and the broader `5UP-MUR-Space` project kernel.

==> 05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md <==
# CatalanRefocus — Step 05: Living equation, theorem, bounds, and evidence registry

**Registry version:** `CR-EQR-2026-10-19-v1`  
**Initial date:** 2026-10-19  
**Project:** `5UP-MUR-Space / CatalanResearch / CatalanRefocus`  
**Research responsibility:** Preserve theorem scope, Director decisions, proof methods, finite certificates and downstream interfaces in an **append-friendly registry**.  
**Related:** [01 — Ownership](01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md) · [02 — Canonical Species](02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md) · [03 — Catalan](03_Catalan_Connection_Research_and_Test_History_2026-10-19.md) · [04 — Goldbach](04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md).

## A. Director's requirements and registry conventions

> **Part 2, mathematical documentation directive:** “Neutral language documentation of all theorems proofs and identities that we have proven arithmetically to infinity, or within specific bounds those can be stated as well. ... Include methods and relationships to the project. -- Clearly state anything that has been determined 'to infinity' or with some arithmetic certainty.”
>
> **Part 2, methodology clarification:** “Stop conflating technical restrictions with mathimatical analysis” and “New evidence does not necessarily require ChatGPT to recreate a specific research project.”
>
> **Part 2, canonical identity decision:** “Do you intend SQ-B to absorb all higher even powers of a single prime into one canonical contributor, with one C-A correction for odd exponents of at least 3” — Director: “yes exactly.”
>
> **Part 2, ordering decision:** “... we use the LPF as the ordering in the terms ... but the OWNER for the Combinatorics is the GPF.”
>
> **Part 2, horizon clarification:** “I believe your p_n² horizon is precisely the semiprime ownership boundary, which naturally extends to species-specific numerical horizons when we admit additional prime contributors or higher exponents.” — Director: “I believe this is the correct construction.”
>
> **Part 2, research independence:** “But lets not get to distracted with Goldbach -- Follow your recommendation.”

### Classification vocabulary

| Status code | Meaning and record format |
|---|---|
| `UNIVERSAL_EXACT` | Proven algebraic/arithmetic identity for **every** input in its explicit domain; symbolic proof or standard theorem cited |
| `UNIVERSAL_EQUIVALENCE` | Two formulations are logically equivalent for all inputs in a stated universe; includes an open surjectivity target as one side |
| `EXACT_DOMAIN_RESTRICTED` | Rigorous identity for **every** input meeting specified assumptions, such as factorial anchoring or selected prime alphabets |
| `MATHEMATICALLY_DERIVED` | Derived structural consequence, proof or calculation identified; may precede inclusion in a versioned theorem register |
| `EXACT_FINITE_COUNT` | Exact bounded population, rational sum, or verification result from an accepted finite research dataset |
| `CERTIFIED_BOUND` | Explicit inequality, termination threshold, or analytic majorant, true for its specified domain |
| `DEVELOPMENT_TESTED` | Implementation accepted on named development fixtures/unit tests |
| `REQUIRES_RECONCILIATION` | Historical/evolving definition or result to be compared with the final canonical convention and source files |
| `FORMAL_VERIFIED` | Explicit proof-assistant/kernel acceptance with named source and audit (reserved for records furnishing that evidence) |
| `OPEN_TARGET` | Precisely identified mathematical objective awaiting a separate derivation or certificate |
| `DEFERRED` | Director-approved future ancillary analysis, with trigger and scope recorded |

**Evidence key:** `CHAT-I` = `ChatGPT-CatalanPart1.md`; `CHAT-II` = `PART 2 Consider this.md`; `B02`–`B04`, `D1`–`D6` refer to the matching `CatalanRefocus/math`, `notes`, `runs`, and theorem-register files. The uploaded `CatalanResearch` parent tree also retains the predecessor `T01–T31` mathematical library.

### Symbol table

- `p₁=2<p₂=3<...`: full increasing prime sequence; `r` usually LPF owner, `g` GPF owner, `p` intermediate/source prime.
- `v_p(N)`: exponent of `p` in `N`; `b(e)`: canonical number of elementary square blocks; `c(e)`: binary cube-correction flag.
- `part(k)`: integer partition number, `part(0)=1`; `m(N)`: number of accepted unordered same-source square-block derivations for one canonical integer.
- `χ₄`: Dirichlet character modulo 4; `β(s)`: Dirichlet beta function; `G=β(2)`: Catalan's constant.
- `z_p=χ₄(p)p^{-s}` for odd `p`; default `s=2` when stating the original Catalan reciprocal-square contribution.
- `U,V,W,A`: unique-integer, derivation-weighted, one-history, and alternate-history local factors respectively; `P` may denote a finite prime alphabet, distinguished from `part(k)`.
- `B=m!`, `W_m=∏_{q≤m}q`, `I=(B,B+L]`: factorial-anchor prefix and earlier-prime primorial; `Q=rW_m` for the cofactor-orbit setup.

## B. Universal integer ownership, canonical species and combinatorics

### CR-OWN-001 — Unique valuations and multiplicativity

**Status:** `UNIVERSAL_EXACT` · **Domain:** positive integers; `a,b>1` for LPF/GPF.  
\[
\boxed{N=\prod_p p^{v_p(N)},\quad v_p(ab)=v_p(a)+v_p(b),\quad
\operatorname{LPF}(ab)=\min(\operatorname{LPF}(a),\operatorname{LPF}(b)),\quad
\operatorname{GPF}(ab)=\max(\operatorname{GPF}(a),\operatorname{GPF}(b)).}
\]
**Proof:** uniqueness of prime factorization and prime-divisor union. **Source:** D5.4, Step 01 §2, CHAT-II canonicalization.

### CR-OWN-002 — Disjoint LPF–GPF fibers

**Status:** `UNIVERSAL_EXACT` · **Domain:** `N>1`.  
\[
\boxed{\mathbb N_{>1}=\bigsqcup_{r\le g\ \mathrm{prime}}
\{N:\operatorname{LPF}(N)=r,\operatorname{GPF}(N)=g\}.}
\]
**Proof:** each integer has a unique least and greatest prime divisor. **Application:** ordered first-owner traversal and fixed GPF construction shells. **Source:** D5 canonical ordering, Step 01.

### CR-HOR-001 — GPF semiprime square horizon

**Status:** `UNIVERSAL_EXACT` · **Domain:** every prime index `n≥1`; primes counted with multiplicity in semiprimes.  
\[
\boxed{\mathcal{PP}(p_n)=\{p_n p_i:1\le i\le n\},\quad
|\mathcal{PP}(p_n)|=n,\quad \max\mathcal{PP}(p_n)=p_n^2.}
\]
**Proof:** in `pq` with GPF `p_n`, the other prime is one of the first `n` primes; every such choice gives a distinct semiprime. **Source:** CHAT-II semiprime clarification; notes/29.

### CR-HOR-002 — First larger-source PP extension

**Status:** `UNIVERSAL_EXACT` · **Domain:** every prime `p_n`.  
\[
\boxed{p_n p_{n+1}>p_n^2,\quad
\operatorname{LPF}(p_np_{n+1})=p_n,\quad
\operatorname{GPF}(p_np_{n+1})=p_{n+1}.}
\]
**Proof:** strict prime successor ordering. **Application:** semiprime ownership turnover. **Source:** CHAT-II, notes/29.

### CR-HOR-003 — Square-root activation of composite first ownership

**Status:** `UNIVERSAL_EXACT` · **Domain:** composite `N`, prime `r=LPF(N)`.  
\[
\boxed{N\ge r^2,\quad r\le\sqrt N.}
\]
**Proof:** a composite contains at least two prime factors counted with multiplicity, and each is ≥r. **Application:** native physical first-owner activation. **Source:** B02, Step 01.

### CR-HOR-004 — Fixed-pattern higher numerical horizon

**Status:** `CERTIFIED_BOUND / UNIVERSAL_EXACT` · **Domain:** distinct sources `q₁>···>q_k`, `q₁=p_n`, fixed positive exponents `e_j`, `k≤n`.  
\[
\boxed{N=\prod_{j=1}^k q_j^{e_j}
\le\prod_{j=1}^k p_{n-j+1}^{e_j}
\le p_n^{\sum_j e_j}.}
\]
For exponent roles free to permute, the sharp fixed-multiset maximum assigns the largest exponents to the largest eligible source primes. **Proof:** coordinate monotonicity plus rearrangement. **Source:** notes/29; Step 01 §4.

### CR-SPC-001 — Canonical local prime-exponent grammar

**Status:** `UNIVERSAL_EXACT` · **Domain:** all `e≥0` and every prime `p`.  
\[
\boxed{e\in\{0,1\}\ \cup\ \{2k:k\ge1\}\ \cup\ \{2k+3:k\ge0\},}
\]
with SQ-A at `e=2`, SQ-B at even `e≥4`, C-A at `e=3`, same-source SQ-A/C at `e=5`, and SQ-B/C at odd `e≥7`. **Proof:** disjoint exponent parity normal form. **Source:** CHAT-II Director's final SQ-B clarification; notes/29.

### CR-SPC-002 — Square-block depth and cube flag

**Status:** `UNIVERSAL_EXACT` · **Domain:** every `e≥0`.  
\[
\boxed{b(e)=\begin{cases}0&e\in\{0,1,3\},\\e/2&e\ge2\text{ even},\\(e-3)/2&e\ge5\text{ odd},\end{cases}
\qquad c(e)=\mathbf1_{\{e\ge3\text{ odd}\}}.}
\]
**Proof:** canonical exponent cases. **Source:** D5.1, D6.1, Step 02.

### CR-SPC-003 — Unique `N=RS²C³` representation

**Status:** `UNIVERSAL_EXACT` · **Domain:** all `N≥1`.  
\[
\boxed{R=\prod_{v_p(N)=1}p,\ S=\prod_p p^{b(v_p(N))},\ C=\prod_{v_p(N)\ge3\text{ odd}}p,
\quad N=RS^2C^3.}
\]
`R,C` squarefree; `gcd(R,SC)=1`; `S` and `C` may share sources. **Proof:** compare `p`-valuations on both sides. **Source:** B05 design, notes/18; Step 02.

### CR-SPC-004 — Source-indexed multiplication

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite products of source-labeled prime powers.  
\[
\boxed{\prod_{i=1}^h p_{s_i}^{e_i}=\prod_p p^{\sum_{i:s_i=p}e_i}.}
\]
Matching source labels aggregate exponents before canonical classification; distinct labels preserve independent prime sources. **Example:** `SQ₁/C₁=p⁵`, `SQ₁/C₂=p²q³` for `p≠q`. **Source:** CHAT-II subscript clarification; Step 02.

### CR-COM-001 — Exact fixed-GPF distinct integer combinatorics

**Status:** `UNIVERSAL_EXACT` for each fixed finite exponent multiset · **Domain:** GPF `g=p_n`, `m` eligible smaller primes, exponent multiset `E={e₁,…,e_k}`, multiplicities `c_j`, `1≤k≤m+1`.  
\[
\boxed{D_g(E)=\binom{m}{k-1}\frac{k!}{\prod_j c_j!}.}
\]
`m=n−1` with all primes; `m=n−2` in the odd-prime Catalan subuniverse. **Proof:** select smaller prime sources, then assign exponent roles modulo identical-role permutations. **Source:** CHAT-II design step 2; notes/18.

### CR-COM-002 — Squarefree product count at fixed GPF

**Status:** `UNIVERSAL_EXACT` · **Domain:** GPF `g` and `m` smaller eligible sources.  
\[
\boxed{|\{\text{squarefree }N:\operatorname{GPF}(N)=g\}|=2^m,\quad
\#\mathrm{P\!\!\text{-}\!B}=2^m-1.}
\]
**Proof:** independently include or omit each smaller prime, while always including `g`. **Source:** CHAT-II Step 2.

### CR-COM-003 — Local history multiplicity

**Status:** `UNIVERSAL_EXACT` relative to agreed unordered grouping grammar · **Domain:** all `e≥0`, all primes `p`.  
\[
\boxed{h_p(e)=\operatorname{part}(b(e)),\quad
m(N)=\prod_{p\mid N}h_p(v_p(N)).}
\]
**Proof:** bijection of grouped square-block choices with integer partitions; source choice sets multiply. **Examples:** `m(p⁴)=2`, `m(p⁵)=1`, `m(p⁶)=3`, `m(p⁷)=2`, `m(p⁴q⁴)=4`. **Source:** D5.1–D5.2; CHAT-II Director's dual-count decision.

### CR-COM-004 — Fixed GPF history population

**Status:** `UNIVERSAL_EXACT` relative to the same grammar · **Domain:** CR-COM-001 hypotheses.  
\[
\boxed{P_g(E)=D_g(E)\prod_{i=1}^k\operatorname{part}(b(e_i)).}
\]
**Proof:** each prime-source assignment supports the same product of local history counts determined by its exponent multiset. **Source:** notes/18; Step 02.

### CR-COM-005 — Multi-source surplus inclusion formula

**Status:** `UNIVERSAL_EXACT` · **Domain:** every positive integer.  
\[
\boxed{m(N)-1=\sum_{\varnothing\ne S\subseteq\operatorname{Supp}(N)}
\prod_{p\in S}\left(\operatorname{part}(b(v_p(N)))-1\right).}
\]
**Proof:** expand `∏_p(1+d_p)` and remove the empty subset. **Source:** D5.3.

### CR-COM-006 — LPF-first telescoping assignment of extra histories

**Status:** `UNIVERSAL_EXACT` · **Domain:** ascending prime sources `p₁<···<p_k`, local multiplicities `m_i≥1`.  
\[
\boxed{\prod_{i=1}^k m_i-1=\sum_{i=1}^k(m_i-1)\prod_{j<i}m_j.}
\]
**Proof:** telescope consecutive prefix products. **Examples:** local multiplicities `(2,2)` allocate `(1,2)` extra histories; `(2,2,2)` allocate `(1,2,4)`. **Source:** D6 final handoff, CHAT-II.

### CR-COM-007 — First alternate-history exponent

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** `e≥0`.  
\[
\boxed{h_p(e)>1\iff e\in\{4\}\cup\{6,7,8,\ldots\}.}
\]
**Proof:** `part(k)>1` exactly when `k≥2`; substitute CR-SPC-002. **Source:** D6.1; math/30.

### CR-HOR-005 — First alternate-history integer in joint owner shell

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** primes `r<g`.  
\[
\boxed{N_{\min}(r,g)=r^4g.}
\]
For diagonal `r=g`, `N_min=r⁴`. **Proof:** place the minimum needed fourth-power exponent at the smallest permitted prime, then include the greatest owner. **Source:** D6.1 / math/30.

### CR-HOR-006 — Source-specified alternate-history onset

**Status:** `UNIVERSAL_EXACT` relative to accepted grammar · **Domain:** primes `r≤p≤g`, with endpoints `r<g`.  
\[
\boxed{N_{\min}(r,g\mid p)=\begin{cases}r^4g,&p=r,\\rg^4,&p=g,\\rp^4g,&r<p<g.\end{cases}}
\]
For `r<p<g`, the exact ordered thresholds satisfy `r⁴g<rp⁴g<rg⁴`. **Source:** D6.3 and D6 continuation note/32.

### CR-HOR-007 — Pure prime-power spacing

**Status:** `UNIVERSAL_EXACT` · **Domain:** prime `p`, exponent `e≥1`.  
\[
\boxed{p^{e+1}-p^e=p^e(p-1).}
\]
**Proof:** factor `p^e`. **Application:** intrinsic exponent placement and optional Track C gap projections. **Source:** CHAT-II window discussion.

## C. Anchored physical sieves, finite inclusion–exclusion, and native waves

### CR-PHY-001 — Factorial-anchor congruence

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** `B=m!`, any prime `q≤m`, any integer offset `s`.  
\[
\boxed{q\mid(B+s)\iff q\mid s.}
\]
**Proof:** `q|m!`. **Source:** B02.1.

### CR-PHY-002 — Exact first-owner composite sieve

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** `B=m!`, earlier complete prime alphabet `q≤m`, `r=nextprime(m)`, interval `I=(B,B+L]`.  
\[
\boxed{\mathrm{New}_r(I)=\{B+s:1\le s\le L,\ r\mid B+s,\ \gcd(s,W_m)=1,\ B+s\ge r^2\}.}
\]
**Proof:** CR-PHY-001 removes all earlier prime factors, and the square threshold selects composites. **Source:** B02.1 / math/04.

### CR-PHY-003 — Exact local power offsets and termination

**Status:** `EXACT_DOMAIN_RESTRICTED / CERTIFIED_BOUND` · **Domain:** CR-PHY-002 and `e≥1`.  
\[
\boxed{s_e=(-B)\bmod r^e\in\{1,\ldots,r^e-1\},\quad
s_{e+1}=s_e+t_e r^e,\ 0\le t_e<r.}
\]
When `s_e>L`, every subsequent first offset is beyond the selected interval. **Proof:** congruence lifting and monotonic residues. **Source:** B02.2.

### CR-PHY-004 — Power-divisibility population and exact exponent subtraction

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-002.  
\[
\boxed{C_e=\left\lfloor\frac{B+L}{r^e}\right\rfloor-\left\lfloor\frac B{r^e}\right\rfloor,\quad
\#\{n\in\mathrm{New}_r:v_r(n)=e\}=K_e-K_{e+1}.}
\]
Here `K_e` is the divisible-by-`r^e` count **after** applying the LPF-first-owner filter. **Proof:** floor counts and difference of nested divisibility sets. **Source:** B02.3.

### CR-PHY-005 — Physical signed Catalan cofactor sum

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-002 and odd `r` (the original character).  
\[
\boxed{C_r(B,L)=\sum_{e\ge1}\frac{\chi_4(r)^e}{r^{2e}}
\sum_{\substack{B<r^e a\le B+L\\ \gcd(a,rW_m)=1\\r^ea\ge r^2}}
\frac{\chi_4(a)}{a^2}.}
\]
**Proof:** partition actual new-owner integers by their exact owner exponent and coprime cofactor. **Source:** B02 mathematics / math/04.

### CR-PHY-006 — Exact fourth-power cofactor bands

**Status:** `UNIVERSAL_EXACT / EXACT_DOMAIN_RESTRICTED` · **Domain:** interval `I=(B,B+L]`, odd primes `r≤p`, source exponent `v_p(n)=4`.  
\[
\boxed{\left\lfloor\frac B{p^4}\right\rfloor+1\le a\le
\left\lfloor\frac{B+L}{p^4}\right\rfloor,\quad n=p^4a,\quad\gcd(a,p)=1.}
\]
When `p=r`, eligible cofactors have all prime factors above `r` (with `a=1` permitted); when `p>r`, require `LPF(a)=r`. **Proof:** divide by `p⁴` and apply unique source exponent plus LPF conditions. **Source:** D5.8 / math/26.

### CR-PHY-007 — Fourth-power signed and unsigned source measures

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-006 at `s=2`.  
\[
\boxed{H_{r,p}^{(4)}(I)=p^{-8}\sum_{a\ \mathrm{eligible}}\frac{\chi_4(a)}{a^2},\quad
H_{r,p}^{(4),+}(I)=p^{-8}\sum_{a\ \mathrm{eligible}}\frac1{a^2}.}
\]
**Proof:** `χ₄(p⁴)=1` for odd primes. **Source:** D5.8, D4.

### CR-PHY-008 — Signed character anti-period

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** odd cofactor `a`, `gcd(a,Q)=1`, `Q=rW_m≡2(mod 4)` from the factorial-anchor setup.  
\[
\boxed{\chi_4(a+Q)=-\chi_4(a).}
\]
**Proof:** addition by `2(mod 4)` swaps the odd residues `1` and `3`. **Source:** B02/B03.

### CR-PHY-009 — Exact signed cofactor-pair contribution

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** CR-PHY-008; exact owner exponent `e`, with both cofactor positions admitted in the same physical interval.  
\[
\boxed{\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).}
\]
**Proof:** pair two reciprocal-square terms using CR-PHY-008. **Source:** B03, math/08.

### CR-PHY-010 — Prime-power-ray marker projector

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** cofactor progression `a_k=a₀+kQ` and prime `p∤Q`.  
\[
\boxed{\mathcal P_p(k)=1+\sum_{h\ge1}\bigl(M_p(h)-M_p(h-1)\bigr)\mathbf1_{p^h\mid a_k}
=M_p(v_p(a_k)).}
\]
**Proof:** nested divisibility and telescoping. A finite orbit supplies an exact local terminating depth by its first power-hitting index. **Source:** B04.1 / math/13.

### CR-PHY-011 — Native quotient-wave occupancy and shear flux

**Status:** `EXACT_DOMAIN_RESTRICTED` · **Domain:** host `N≥1`, divisor coordinate `n≥1`, fixed selected physical population `F`.  
\[
\boxed{c_N(n)=\left\lfloor\frac Nn\right\rfloor-\left\lfloor\frac N{n+1}\right\rfloor.}
\]
For `T_N=Σ_{n∈F}χ₄(n)(n+1)c_N(n)/n`, the exact change under integer host shear `δ≥0` is the difference of counts of crossings `j n` and `j(n+1)` in `(N,N+δ]`, each weighted by `χ₄(n)(n+1)/n`. **Proof:** expand the floor differences as progression crossings. **Source:** B02/Branch 04 wave transport / math/04,13.

## D. Catalan signed series, source markers and infinite shells

### CR-CAT-001 — Dirichlet beta and Catalan value

**Status:** `UNIVERSAL_EXACT` · **Domain:** `Re(s)>1`.  
\[
\boxed{\beta(s)=\sum_{n\ge1}\frac{\chi_4(n)}{n^s}
=\prod_{p>2}(1-\chi_4(p)p^{-s})^{-1},\quad G=\beta(2).}
\]
**Proof:** complete multiplicativity of `χ₄` on odd numbers and absolute convergence of the Dirichlet series. **Source:** B01–B05.

### CR-CAT-002 — Signed squarefree-only series

**Status:** `UNIVERSAL_EXACT` · **Domain:** at `s=2`, odd squarefree positive integers, including the identity.  
\[
\boxed{\sum_{\substack{n\ge1\text{ odd}\\ n\text{ squarefree}}}\frac{\chi_4(n)}{n^2}
=\prod_{p>2}\left(1+\frac{\chi_4(p)}{p^2}\right)
=\frac{16G}{15\zeta(4)}.}
\]
The squarefree-only subpopulation above `1` has sum `16G/(15ζ(4))−1`. **Proof:** `(1+z)=(1−z²)/(1−z)`, `z_p²=p⁻⁴`, and the Euler products. **Source:** CHAT-II original singleton-contribution clarification.

### CR-CAT-003 — Complete local Exact Species marker

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite odd-prime alphabet, formal markers `u,v,w,t`.  
\[
\boxed{L_p(u,v,w,t)=1+uz_p+\frac{tvz_p^2+wz_p^3}{1-vz_p^2}.}
\]
**Proof:** disjoint expansion by exponent `1`, positive even exponent, and odd exponent ≥3, tracking square-block number. **Source:** B01 / math/01.

### CR-CAT-004 — Weighted first-owner PIE identity

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite odd-prime alphabet `P`, signed reciprocal-square weights and `p∈P`.  
\[
\boxed{F_p^{\mathrm{LPF}}(P)
=(U_p-1)\prod_{q\in P,\,q>p}U_q
=G_P z_p\prod_{q\in P,\,q<p}(1-z_q),\quad G_P=\prod_{q\in P}U_q.}
\]
**Proof:** disjoint LPF factorization or PIE telescoping. **Source:** B01 / math/01.

### CR-CAT-005 — New GPF smooth-alphabet increment

**Status:** `UNIVERSAL_EXACT` · **Domain:** finite allowed prime alphabet `P`, new largest prime `r`.  
\[
\boxed{\Phi_{P\cup\{r\}}-\Phi_P=(L_r-1)\Phi_P,\qquad\Phi_P=\prod_{p\in P}L_p.}
\]
**Proof:** factor product and subtract old alphabet product. **Source:** B01 / math/01.

### CR-CAT-006 — Unweighted and path-weighted local factors

**Status:** `UNIVERSAL_EXACT` relative to accepted path grammar · **Domain:** odd prime `p`, `z=χ₄(p)p^{-s}`, `Re(s)>1`.  
\[
\boxed{U_p(z)=\frac1{1-z},\qquad
V_p(z)=z+(1+z^3)\operatorname{Part}(z^2),\quad
\operatorname{Part}(t)=\prod_{j\ge1}(1-t^j)^{-1}.}
\]
**Proof:** ordinary geometric exponent series versus partition-counted square blocks with one optional cube. **Source:** D1–D2 / math/20.

### CR-CAT-007 — Exact path surplus and its onset

**Status:** `UNIVERSAL_EXACT` · **Domain:** CR-CAT-006.  
\[
\boxed{D_p(z)=V_p(z)-U_p(z)
=(1+z^3)\left(\operatorname{Part}(z^2)-\frac1{1-z^2}\right).}
\]
For real `z=±p⁻²`, `D_p(z)>0` and its series begins with `z⁴`, followed by `2z⁶` and `z⁷` contributions. **Proof:** extract coefficients `part(k)−1` from `k≥2`. **Source:** D2 / math/20.

### CR-CAT-008 — Uniform local path-surplus majorant

**Status:** `CERTIFIED_BOUND` · **Domain:** `a=|z|≤1/9` with `z=±a`, `a>0`.  
\[
\boxed{0<D_p(z)\le \frac{2(1+a^3)a^4}{1-2a^2}.}
\]
**Method:** bound `part(k)≤2^{k−1}` and the resulting geometric tail; at `s=2` this is an `O(p⁻⁸)` correction. **Source:** D2 / math/20.

### CR-CAT-009 — Universal signed infinite product comparison

**Status:** `UNIVERSAL_EXACT` relative to accepted history grammar · **Domain:** original Catalan exponent `s=2`, all odd primes.  
\[
\boxed{G_{\rm paths}=\prod_{p>2}V_p(z_p)
=G\prod_{p>2}(1+d_p)>G,\quad
 d_p=(1-z_p)D_p(z_p)>0.}
\]
**Proof:** absolute convergence of the Euler products and positivity of every local factor correction. **Source:** D2 / math/20.

### CR-CAT-010 — Signed character-dependent relative correction

**Status:** `UNIVERSAL_EXACT` · **Domain:** formal equal-magnitude local comparisons at `a=1/p²`, real `0<a≤1/9`.  
\[
\boxed{d(-a)-d(+a)=2a(1-a^2)\left(\operatorname{Part}(a^2)-\frac1{1-a^2}\right)>0.}
\]
**Proof:** algebraic subtraction of the local factors. **Source:** D2 / math/20.

### CR-CAT-011 — Exact GPF shell factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd GPF `g`, `Re(s)>1`.  
\[
\boxed{G_g^U=(U_g-1)\prod_{p<g,\,p>2}U_p,\qquad
G_g^V=(V_g-1)\prod_{p<g,\,p>2}V_p.}
\]
**Proof:** require positive exponent at `g` and arbitrary exponents at smaller odd primes. **Source:** D2/D5.

### CR-CAT-012 — Exact joint LPF–GPF signed shells

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`.  
\[
\boxed{J_{r,g}^U=(U_r-1)(U_g-1)\prod_{r<p<g}U_p,\qquad
J_{r,g}^V=(V_r-1)(V_g-1)\prod_{r<p<g}V_p.}
\]
For `r=g` use `U_r−1` and `V_r−1`. **Proof:** endpoint source inclusion and arbitrary intermediate exponents. **Source:** D5.6.

### CR-CAT-013 — Exact LPF shell factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd prime `r`, `Re(s)>1`.  
\[
\boxed{L_r^U=(U_r-1)\prod_{p>r}U_p,\qquad
L_r^V=(V_r-1)\prod_{p>r}V_p.}
\]
The composite-only first-owner shell subtracts the singleton term `z_r` in each case. **Source:** D5.5.

### CR-CAT-014 — Canonical one-history and alternate-history factors

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd prime source and `|z|<1`.  
\[
\boxed{W_p=1+z+z^2+z^3+z^5,\quad
A_p=z^4+\frac{z^6}{1-z},\quad U_p=W_p+A_p.}
\]
**Proof:** disjoint partition of local exponents into the sets `{0,1,2,3,5}` and `{4,6,7,…}`. **Source:** D6 math/31.

### CR-CAT-015 — Exact source-index incidence generating product

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`, formal markers `t_p`.  
\[
\boxed{K_p(z_p;t_p)=W_p(z_p)+t_p A_p(z_p),\quad
\mathcal J_{r,g}(s;\boldsymbol t)=
(K_r-1)(K_g-1)\prod_{r<p<g}K_p.}
\]
A marker monomial indexes the exact set of alternate-history prime sources for each canonical integer. **Source:** D6 math/31.

### CR-CAT-016 — Eight LPF/interior/GPF incidence classes

**Status:** `UNIVERSAL_EXACT` · **Domain:** odd primes `r<g`, `Re(s)>1`.  
\[
\boxed{R_0=W_r-1,\ R_1=A_r,\ I_0=\prod_{r<p<g}W_p,\ 
I_1=\prod_{r<p<g}U_p-I_0,\ G_0=W_g-1,\ G_1=A_g,}
\]
\[
\boxed{J_{abc}=R_aI_bG_c,\qquad
\sum_{a,b,c\in\{0,1\}}J_{abc}=(U_r-1)(U_g-1)\prod_{r<p<g}U_p.}
\]
**Proof:** `U=W+A` at both endpoints and partition of intermediate-source configurations. **Source:** D6 handoff and math/31.

### CR-CAT-017 — Universal real signed source-incidence rule

**Status:** `UNIVERSAL_EXACT` · **Domain:** `r<g` odd primes, real `s>1`, nonempty D6 incidence class.  
\[
\boxed{\operatorname{sgn}(J_{abc})=\chi_4(r)^{1-a}\chi_4(g)^{1-c}.}
\]
**Proof:** at `z_p=±p^{-s}`, `A_p>0` and `W_p>0`, while `W_p-1` has sign `χ₄(p)`; all nonempty intermediate factors `I_b` are positive. **Source:** D6 final handoff.

### CR-CAT-018 — Exact unique, path and surplus measures on a population

**Status:** `UNIVERSAL_EXACT` · **Domain:** any specified finite subset of odd integers, or any infinite subset with absolutely convergent indicated weighted series.  
\[
\boxed{C_F=\sum_{n\in F}\frac{\chi_4(n)}{n^2},\quad
C_F^{\rm paths}=\sum_{n\in F}m(n)\frac{\chi_4(n)}{n^2},\quad
\Delta_F=\sum_{n\in F}(m(n)-1)\frac{\chi_4(n)}{n^2}.}
\]
**Proof:** linearity and separate counting conventions. The unsigned reference replaces `χ₄(n)` by `1`. **Source:** D3–D5.

## E. Exact finite empirical and computational certificates

### CR-DATA-001 — B02 complete physical first-owner population

**Status:** `EXACT_FINITE_COUNT` · **Domain:** `B=10!=3,628,800`, `L=2,000,000`, LPF `r=11`.  
\[
\boxed{\#\mathrm{New}_{11}=41,559,
\quad(\#_{e=1},\ldots,\#_{e=5})=(37,780,3,435,313,28,3).}
\]
The sum of signed character values is `−1`. Source: B02 independent PIE and finite root ledger.

### CR-DATA-002 — B02 exact rational signed owner contribution

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-001.  
\[
\boxed{C_{11}\approx-7.593742563676762\times10^{-14}.}
\]
The accepted exact rational is stored in `runs/B02-m10-L2m-v1/analysis/exact_reduction_species_v2/EXACT_CONTRIBUTIONS.json`; displayed decimal is a presentation approximation. The reducer reconciles **27 canonical species cells**.

### CR-DATA-003 — B03 PIE and orbit reconciliation

**Status:** `EXACT_FINITE_COUNT` · **Domain:** accepted B02 physical cohort and B03 fixed cofactor-orbit convention.  
\[
\boxed{166,235\ \mathrm{PIE\ terms},\quad
20,235\ \mathrm{opposite\!\!\text{-}\!sign\ pairs},\quad
1,089\ \mathrm{unpaired},\quad 27\ \mathrm{nonzero\ joint\ species\ classes}.}
\]
Historical producer repair handled zero-valued owner exponent class `6`. Source: B03 marked-PIE exact aggregate and orbit independent verification.

### CR-DATA-004 — B04 verified binary exponent and wave comparisons

**Status:** `EXACT_FINITE_COUNT` · **Domain:** accepted B04 real-data run.  
\[
\boxed{1,304\ \mathrm{orbits},\quad186\ \mathrm{transition\ types},\quad
12,369\ \mathrm{binary\!\!\text{-}\!profile\ changes},\quad
829\ \mathrm{pairs\ with\ higher\ squaring\ changes}.}
\]
The corrected breakdown is singleton-only `11,540`, higher-only `315`, both `514`, unchanged `7,866` out of `20,235` pairs. B04 independently verified **ten** nonzero wave-host transitions. Source: accepted B04 output and corrected diagnostic.

### CR-DATA-005 — D3 dual-count acceptance

**Status:** `EXACT_FINITE_COUNT` · **Domain:** same 41,559 physical owner-11 integers, accepted source grammar.  
\[
\boxed{\#\mathrm{unique}=41,559,\quad
\#\mathrm{histories}=41,588,\quad
\#\mathrm{extra}=29.}
\]
Of the 41,559 integers, 41,530 have one history and 29 have two. Source: `runs/B05-D3-B02-m10-L2m-v1/DUAL_SPECIES_EXACT.json` and `B05_INDEPENDENT_VERIFICATION.json`.

### CR-DATA-006 — D4 exact fourth-power surplus population

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-001.  
\[
\boxed{T=\{11^4a:a\in K\}\cup\{11\cdot13^4\cdot17\},\quad|K|=28,\quad |T|=29,}
\]
where

\[
K=\{251,257,263,269,271,277,281,283,289,293,299,307,311,313,
317,323,331,337,347,349,353,359,361,367,373,377,379,383\}.
\]
Of the 28 cofactors, 23 are prime and five composite. Each member of `T` has one extra accepted derivation. Source: D4/math/25, D4 reconstruction and secondary verification.

### CR-DATA-007 — D4 exact signed and unsigned surplus rational reconstruction

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-006.  
\[
\boxed{\Delta=\frac1{11^8}\sum_{a\in K}\frac{\chi_4(a)}{a^2}
-\frac1{11^2 13^8 17^2}\approx -3.1197755480\times10^{-14},}
\]
\[
\boxed{\Delta^+=\frac1{11^8}\sum_{a\in K}\frac1{a^2}
+\frac1{11^2 13^8 17^2}\approx1.3875634080\times10^{-12}.}
\]
Exact reduced fractions are recorded in the D4/D3 JSON evidence. Source: D4/math/25 and accepted 29-position reconstruction.

### CR-DATA-008 — D6 source-location partition of D4 surplus

**Status:** `EXACT_FINITE_COUNT` · **Domain:** CR-DATA-006 under D6 incidence flags.  
\[
\boxed{\text{LPF-source `100`: }28\text{ integers / 28 extra histories},
\quad\Delta_{100}\approx+3.85886\times10^{-15},}
\]
\[
\boxed{\text{interior-source `010`: }1\text{ integer / 1 extra history},
\quad\Delta_{010}\approx-3.50566\times10^{-14}.}
\]
Sum reproduces CR-DATA-007. Source: D6 handoff and D4 exact cofactor reconstruction.

### CR-DATA-009 — D6 development and full-data continuation gate

**Status:** `DEVELOPMENT_TESTED` for 3/3 development tests; `OPEN_TARGET` for the new full D6 run/independent verifier receipt.  
**Domain:** D3 Parts at `CatalanRefocus/runs/B05-D3-B02-m10-L2m-v1/parts/`.  
**Producer:** `scripts/run_b05_d6_source_incidence.py` with `--run-id B05-D6-source-incidence-v1`; **verifier:** `scripts/verify_b05_d6_source_incidence.py`. The D6 ZIP was supplied with those tools and the full historical D3 Parts are present in the uploaded research tree. Record the actual execution result and reconciliation fields when the new run completes.

## F. Goldbach translations and deferred Catalan controls

### CR-GLD-001 — Semiprime-to-even sum map

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** `S_even={4}∪{pq:p,q odd primes}`, `E={even integers ≥4}`.  
\[
\boxed{\Sigma(pq)=p+q,\quad\Sigma(4)=4,\qquad
\Sigma(S_{\rm even})=E\iff\text{strong even Goldbach on }E.}
\]
**Proof:** unique unordered semiprime factorization and the prime pair sum definition. **Research target:** universal surjectivity of `Σ`. **Source:** CHAT-II Director's semiprime-witness proposal; Step 04.

### CR-GLD-002 — MUR midpoint Goldbach witness equivalence

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** `E=2M≥6`, `W_E={t≥0:M−t≥3, M−t odd}`.  
\[
\boxed{E=p+q\text{ for odd primes }p\le q
\iff\exists t\in W_E:\operatorname{Prime}(M-t)\land\operatorname{Prime}(M+t).}
\]
The base `E=4` is `2+2`. **Proof:** substitute `t=(q−p)/2`. **Source:** CHAT-II Track A discussion, Step 04.

### CR-GLD-003 — Universal countercase predicate

**Status:** `UNIVERSAL_EQUIVALENCE` · **Domain:** same `E,W_E` as CR-GLD-002.  
\[
\boxed{\forall t\in W_E:\neg\operatorname{Prime}(M-t)\ \lor\ \neg\operatorname{Prime}(M+t).}
\]
**Interpretation:** exact universal negation of the MUR witness condition for the selected even target; used to structure Track C countercase coverage. **Source:** CHAT-II and Step 04.

### CR-CTL-001 — Denominator-exponent control

**Status:** `DEFERRED` · **Domain:** `s>1`, same canonical species and owner partitions.  
\[
\boxed{\beta(2)=G,\quad\beta(3)=\pi^3/32,\quad\beta(4)=\sum_{n\ge1}\chi_4(n)/n^4.}
\]
**Purpose:** compare inverse-square, inverse-cube, and inverse-fourth-power weight effects at fixed arithmetic populations. **Source:** CHAT-II Director's three ancillary tests; notes/19.

### CR-CTL-002 — Even-number odd-part extension

**Status:** `UNIVERSAL_EXACT` analytic identity; proposed physical comparison `DEFERRED` · **Domain:** `s>1`, `n=2^j m` with odd `m` and `j≥1`.  
\[
\boxed{\sum_{n\text{ even}}\frac{\chi_4(\operatorname{oddpart}(n))}{n^s}
=\frac{\beta(s)}{2^s-1};\quad s=2:\ \frac G3.}
\]
**Proof:** sum geometric series over `j` and the odd beta series. **Source:** notes/19; CHAT-II.

### CR-CTL-003 — Prime-only signed population

**Status:** `UNIVERSAL_EXACT` analytic identity for real `s>1`; comparative research `DEFERRED`.  
\[
\boxed{P_\chi(s)=\sum_{p>2}\frac{\chi_4(p)}{p^s},\quad
\log\beta(s)=P_\chi(s)+\sum_{p>2}\sum_{j\ge2}
\frac{\chi_4(p)^j}{jp^{js}}.}
\]
**Proof:** absolutely convergent Euler-product logarithmic expansion. **Source:** notes/19; CHAT-II.

## G. Evidence lineage and living-registry maintenance

### G.1 Primary source paths within uploaded `CatalanRefocus`

- **Ownership and horizons:** `notes/29_B05_D5_CANONICAL_ORDERING_AND_TWO_HORIZONS_2026-10-19.md`; `math/30_B05_D6_FIRST_ALTERNATE_SOURCE_HORIZONS_2026-10-19.md`.
- **Canonical species and original marked PIE:** `math/01_PIE_OWNER_SPECIES_BRIDGE.md`; `math/02_COMPLETE_SPECIES_COEFFICIENTS.md`; `notes/18_B05_INFINITE_EXACT_SPECIES_DUAL_COUNT_DESIGN_2026-10-19.md`.
- **Physical and wave identities:** `math/04_FACTORIAL_ANCHOR_OWNER_SPECIES_WAVE_THEOREM.md`; `math/08_B03_SPECIES_RESOLVED_ANTIPERIOD_AND_POWER_RAYS.md`; `math/09_B03_NONLOSSY_MARKED_PIE_OPERATOR.md`; `math/13_B04_SYMBOLIC_JOINT_SPECIES_LOCAL_RAY_THEOREMS.md`.
- **Signed unique/path shells:** `math/20_B05_D2_SIGNED_UNIQUE_VS_DERIVATION_GPF_LPF_SHELLS_2026-10-19.md`; `math/22_B05_D3_DUAL_LEDGER_FORMULAS_2026-10-19.md`; `math/26_B05_D5_UNIVERSAL_OWNER_TRANSFER_IDENTITIES_2026-10-19.md`.
- **D4/D6:** `math/25_B05_D4_EXACT_FOURTH_POWER_COFACTOR_IDENTITY_2026-10-19.md`; `math/31_B05_D6_SOURCE_MARKED_CANONICAL_SHELLS_2026-10-19.md`; `notes/32_B05_D6_RESEARCH_CONTINUATION_OBJECTIVE_2026-10-19.md`.
- **Accepted data:** `runs/B02-m10-L2m-v1`; `runs/B03-local-MarkedPIE-v1`; `runs/B03-local-OrbitSpecies-v1`; `runs/B04-real-m10-L2m-v1`; `runs/B05-D3-B02-m10-L2m-v1`.
- **Director's prompts:** Parts 1 and 2 of the CatalanRefocus chat, including naming conventions, canonicalization decisions, scope/direction and evidence/documentation instructions.
- **Predecessor workspace:** complete `CatalanResearch` folder in Google Drive retains `T01–T31` research documents, scripts, test records and theorem indexes for their native historical context.

### G.2 Rules for continuing this registry

1. Assign new `CR-<DOMAIN>-###` identifiers; maintain existing identifiers as stable downstream references.
2. For each theorem record supply: statement, mathematical domain, proof method, certainty code, relevant exact bound, and a source filename plus theorem/register identifier where available.
3. For each finite observation supply: anchor/window, prime owners, run ID, exact input data location, signed/unsigned count or rational expression, and verification receipt.
4. For an evolving definition, record the Director's clarifying prompt and explicitly identify the **current canonical** convention before extending formulas.
5. Keep **one canonical occurrence**, **number of derivation histories**, **alternate-history source incidence**, **LPF physical owner** and **GPF combinatorial owner** as separate columns in future data.
6. Add new findings as versioned sections or new registry versions, preserving earlier research records and existing Drive files; use source hashes and immutable run identifiers for acceptance continuity.
7. Apply the approved **affirmative, neutral proof language** with mathematical scope stated explicitly. Classify universal algebra, finite exact research, bounds, and intended future research by their own statuses.

### G.3 Version ledger

| Date | Version | Change |
|---|---|---|
| 2026-10-19 | `CR-EQR-2026-10-19-v1` | Consolidated ownership, canonical species, combinatorics, horizons, signed Catalan identities, verified B02–D4 finite data, D5 universal theorems, D6 source incidence, and retained Goldbach/control pathways from both chat transcripts and the uploaded CatalanRefocus records. |

**End of initial living registry.**

==> CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md <==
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

==> CatalanConstant_Additive_02_SQ_C_Source_Relations_and_Construction_History_2026-10-19.md <==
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

==> CatalanConstant_Additive_03_Count_Semantics_and_LPF_GPF_Ownership_Dictionary_2026-10-19.md <==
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

==> CatalanConstant_Additive_04_Intrinsic_vs_Physical_Catalan_Weighting_and_Domain_Crosswalk_2026-10-19.md <==
# CatalanConstant — Additive Compatibility Note 04/05
## Intrinsic-versus-Physical Catalan Weighting and Domain Crosswalk

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Status:** `ADDITIVE_COMPATIBILITY_NOTE / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Companions:** `CatalanConstant_Additive_01_Canonical_Historical_ExactSpecies_Crosswalk_2026-10-19.md`; `CatalanConstant_Additive_02_SQ_C_Source_Relations_and_Construction_History_2026-10-19.md`; `CatalanConstant_Additive_03_Count_Semantics_and_LPF_GPF_Ownership_Dictionary_2026-10-19.md`.  
**Authority:** The five Director-confirmed CatalanRefocus guidance documents are canonical in the Catalan project and this chat; project-wide 5UP adoption awaits external review.  
**Change policy:** Source formulas, receipts, fractions, sign enclosures, window coordinates, native arithmetic, original files, and theorem identifiers are **preserved unchanged**. This is a companion interpretation/reference document and includes no new research execution.

## 1. Purpose and governing distinction

The Catalan investigations share prime-indexed Exact Species, LPF/GPF coordinates, signed modulo-4 characters and native Wave/Prefix/Shear placements, but they apply those coordinates to **different carriers** with **different weights**. The same label `(LPF, GPF, species)` can group several mathematical measures without identifying their summands.

In particular:

1. **Intrinsic signed Euler/Dirichlet arithmetic** weights a canonical odd integer `N` by `χ₄(N)/N²`, with one term per integer in a declared arithmetic shell.
2. **Construction-history arithmetic** optionally weights the **same** integer by `m(N)χ₄(N)/N²`, under the CatalanRefocus B05 accepted unordered square-block / one-cube grammar. Its extra-history component is `(m(N)−1)χ₄(N)/N²`.
3. **Physical paired +2 arithmetic** weights the selected *pair position* `x` by `B(x) = 4(x+1)χ₄(x)/(x²(x+2)²)`. Native physical events are assigned to a selected composite endpoint and first-owner/species class under the historical run's rule; their weight remains evaluated at the original physical pair coordinate `x`.
4. **Factorial-anchored physical Catalan arithmetic** (CatalanRefocus B02–B04) selects actual integers `N=m!+s` in an explicit first-owner interval and sums `χ₄(N)/N²`, with a separate `Q=rW` cofactor anti-period pairing. These events have their **own finite population**, distinct from the CC/CF plus-two pair census.

**Principle:** A common source-exponent classification licenses a shared *grouping axis*. Equality, comparison or transport of weighted sums additionally requires an explicit population, member/pair map, endpoint role and weight definition. The native physical first-owner assignment remains governed by the original research implementation and mathematical conditions.

## 2. Source domains and universal Catalan identities

For positive odd `N`, the Dirichlet character modulo four is `χ₄(N)=+1` for `N≡1 (mod 4)` and `χ₄(N)=−1` for `N≡3 (mod 4)`; for even `N`, `χ₄(N)=0`. The multiplicative unit `N=1` contributes `+1` to the Dirichlet series, while `0` is the additive/modular zero anchor outside reciprocal-square weights.

For `Re(s)>1`, absolute convergence gives the exact series and Euler product

\[
\beta(s)=\sum_{N\ge1}\frac{\chi_4(N)}{N^s}
=\prod_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1},
\qquad G=\beta(2).
\]

For a finite odd-prime alphabet `P`, define `z_p=χ₄(p)/p²` and the unique-integer factor `U_p(z_p)=1/(1−z_p)`. For a prescribed canonical species pattern `σ` and exact odd-prime owners `(r,g)` within that finite alphabet, the **intrinsic rational coefficient** is the signed sum over its corresponding `P`-smooth canonical integers:

\[
F_{P;r,g,\sigma}
=\sum_{\substack{N>1\ \mathrm{odd},\ \operatorname{Supp}(N)\subseteq P\\
\operatorname{LPF}(N)=r,\ \operatorname{GPF}(N)=g,\ \sigma(N)=\sigma}}
\frac{\chi_4(N)}{N^2}.
\]

The permitted local exponent states are the exact five CC-07 classes, including their geometric infinite-depth tails. `F` is rational for the **finite prime-source alphabet** and a supported finite-state signature; the underlying exponent depths may be unlimited. The historically recorded `full`, `depth4`, and `tail=full−depth4` are separate exact rational fields under the original SE definition and source version. No new interpretation of the depth-four truncation is introduced here.

For an unrestricted odd integer set `F⊆{1,3,5,…}`, the ordinary signed and unsigned intrinsic measures are, respectively,

\[
C(F)=\sum_{N\in F}\frac{\chi_4(N)}{N^2},\qquad
C^+(F)=\sum_{N\in F}\frac{1}{N^2}.
\]

They converge absolutely when `F` is any subset of the positive odd integers. For a finite `F`, they are exact rational numbers. The signed integer-character count `\sum_{N∈F} χ₄(N)` is another distinct statistic, having no reciprocal-square denominator.

### 2.1 Owner-shell Euler factors

At `s=2`, with `U_p=1/(1−χ₄(p)/p²)`, the intrinsic exact LPF and joint LPF–GPF shell identities (for odd primes) are

\[
L_r^{U}=(U_r-1)\prod_{q>r}U_q,
\]

\[
J_{r,g}^{U}=(U_r-1)(U_g-1)\prod_{r<q<g}U_q\quad(r<g),
\qquad J_{r,r}^{U}=U_r-1.
\]

The LPF first-composite shell subtracts the singleton prime term `z_r=χ₄(r)/r²`, as recorded in CatalanRefocus D5. For each fixed joint `(r,g)` shell, the prime alphabet is finite even though exponent depth is infinite; for fixed LPF `r`, larger prime cofactors are unbounded and the product converges absolutely. A physical sieve population remains a separately selected subset of the corresponding integer shell.

## 3. The independent construction-history measure

Let `N=∏_p p^{e_p}` and let `b(e)` be the canonical square-block depth: `b(0)=b(1)=b(3)=0`, `b(2k)=k (k≥1)`, and `b(2k+3)=k (k≥1)`. Under the canonical one-cube-correction and unordered square-block grouping grammar,

\[
m(N)=\prod_{p\mid N}\operatorname{part}(b(e_p)),\qquad m(1)=1.
\]

The path-weighted and extra-history signed observables on a specified odd integer population `F` are

\[
C^{\rm paths}(F)=\sum_{N\in F}m(N)\frac{\chi_4(N)}{N^2},
\qquad
\Delta(F)=\sum_{N\in F}(m(N)-1)\frac{\chi_4(N)}{N^2}.
\]

`C^{paths}(F)=C(F)+Δ(F)` by termwise addition. A **source-incidence** marker independently records which actual primes have local history multiplicity above one; it assigns one canonical occurrence per exponent vector, rather than multiplying by `m(N)`.

The CatalanRefocus local history-weighted factor is

\[
V_p(z)=z+(1+z^3)\operatorname{Part}(z^2),\quad
\operatorname{Part}(t)=\prod_{j\ge1}(1-t^j)^{-1},
\]

and the source-incidence split is `U_p=W_p+A_p`, with `W_p=1+z+z²+z³+z⁵` and `A_p=z⁴+z⁶/(1−z)`. The factors `V_p`, `W_p` and `A_p` answer **different** multiplicity questions. The D5/D6 owner-shell products apply to the same source-indexed canonical integer populations as the ordinary `U_p` products, but with these separate weights/markers.

**Guard:** An accepted CC-07/SE-02 intrinsic `F_{P;r,g,σ}` coefficient remains a **unique-integer Euler coefficient**. History-weighting defines another observable with its own identifier, selection and certificate; it is never silently substituted for the accepted original fraction.

## 4. Physical +2 pair weight: the index is `x`

For **odd** `x≥1`, `χ₄(x+2)=−χ₄(x)`. Consequently the two-endpoint pair identity is universally exact:

\[
\begin{aligned}
B(x)&=\frac{\chi_4(x)}{x^2}+\frac{\chi_4(x+2)}{(x+2)^2}\\
&=\chi_4(x)\left(\frac1{x^2}-\frac1{(x+2)^2}\right)
=\boxed{\frac{4(x+1)\chi_4(x)}{x^2(x+2)^2}}.
\end{aligned}
\]

Its **sign** is `χ₄(x)`, and its absolute magnitude equals `4(x+1)/(x²(x+2)²)`. The identity concerns the signed sum of the odd pair terms, independently of whether either endpoint is prime or composite. The *physical event selection* in CF/CC separately asks which pair positions are included and how they are assigned to a composite first owner.

For an accepted physical event `o`, retain the historical native data (where stored):

- Run, Wave, window, host/Prefix/Shear location and any mirrored-side/endpoint-role information;
- Original odd pair coordinate `x(o)` and its physical pair `(x(o),x(o)+2)`;
- Selected composite endpoint `e(o)`, its prime-exponent/species description and LPF first-composite owner, GPF and source relationships;
- Original native event identity and occurrence frequency/aggregation unit.

Then its original weighted contribution is `w_physical(o)=B(x(o))` under the run's accepted event-weighting convention. In particular, **substituting `e(o)` or a source root `N` for `x(o)` in this formula changes the observable**. Repeated physical occurrences of the same canonical endpoint (across distinct windows or roles) retain the original event multiplicity.

A selected physical cohort `O_{r,g,σ}` can be *described* by the owner/species labels of `e(o)`, and its physical signed mass is

\[
S^{\rm pair}(O_{r,g,\sigma})=\sum_{o\in O_{r,g,\sigma}} B(x(o))
\]

when each original event contributes once in the cohort. If a historical row stores compressed occurrence counts, use the archived per-row signed mass/positive-negative channels and its exact frequency instead of treating one grouped row as one event. The equality above is the expanded mathematical description of the same event selection; source tables remain authoritative for their native aggregation convention.

### 4.1 Historical exact scaled signed mass

The accepted CC/SE physical source preserves nonnegative positive and negative mass enclosures at integer scale `10^48`. If `P_L≤P≤P_U` and `N_L≤N≤N_U` are the original **scaled** positive/negative bounds for one physical cohort, its signed mass is enclosed by

\[
\boxed{\frac{P_L-N_U}{10^{48}}\le S^{\rm pair}\le\frac{P_U-N_L}{10^{48}}}.
\]

The recorded integer endpoints, scale, Wave breakdown, and source identifiers supply the finite certificate. A decimal midpoint is a **presentation approximation to the stored interval**, rather than a replacement for the exact enclosure or an independent rational Euler coefficient. Physical sign conclusions are drawn from the actual interval endpoints, not from rounding or cancellation of displayed decimals.

### 4.2 Same owner labels, independent weighted totals

For `(r,g,σ)`, define separately:

- `Intrinsic(r,g,σ;P)`: one term `χ₄(N)/N²` for each canonical integer in the stated finite-alphabet Euler shell.
- `Physical(r,g,σ;O)`: original `B(x)` over selected physical **occurrences**, using selected endpoint species/owners and the original native Wave/window criteria.
- `Paths(r,g,σ;F)`: `m(N)χ₄(N)/N²` over a stated integer population (including a physically selected integer set only when that set is defined and deduplicated as intended).

The matching `(r,g,σ)` key is an **index alignment**. Each total retains its own unit, domain, multiplicity and denominator. Comparing their values or signs creates a comparison statistic; any deeper correspondence requires a separately stated theorem or experiment. This prevents a projection between owner keys from being mistaken for an equality of the underlying masses.

## 5. Factorial-anchor CatalanRefocus is a fourth, distinct physical selection

CatalanRefocus B02 selects the factorial-anchored interval

\[
B=10!=3{,}628{,}800,\quad W=210,\quad r=11,\quad I=(B,B+2{,}000{,}000].
\]

Its first-composite-owner population is exactly the integers

\[
F_{11}(I)=\{N=B+s\in I:\ 11\mid N,\ \gcd(s,210)=1,\ N\ge11^2\}.
\]

The historically accepted **41,559 distinct integers** carry the signed weight `χ₄(N)/N²`. The B02 exact-rational aggregate is approximately `−7.593742563676762×10⁻¹⁴`. Its B05 D3 extension retains the same 41,559 canonical integer terms and, as an independent statistic, 41,588 construction histories (29 extras); its signed history surplus is approximately `−3.1197755480×10⁻¹⁴`. These values are within the specified **finite factorial-anchor** domain and are not CC/SE physical `+2` window values.

For the B03 signed cofactor-orbit construction, `Q=rW=2310≡2 (mod 4)` and `a` an eligible odd cofactor, the exact anti-period property is

\[
\chi_4(a+Q)=-\chi_4(a).
\]

When `r^e a` and `r^e(a+Q)` both lie in the prescribed owner-exponent population, their signed reciprocal-square pair is

\[
\frac{\chi_4(r)^e\chi_4(a)}{r^{2e}}
\left(\frac1{a^2}-\frac1{(a+Q)^2}\right).
\]

This is a `Q`-spaced **cofactor pair in a factorial-anchored run**, whereas `B(x)` is the `+2`-spaced **physical pair coordinate** in the CC/CF research. The two identities use related mod-four character arithmetic but refer to different indexed objects and different selections. CatalanRefocus B03's recorded 20,235 opposite-character pairs and 1,089 unpaired positions belong to its own accepted 41,559-integer cohort.

## 6. Historical carrier-and-weight comparison table

| Study / source family | Underlying selected carrier | Arithmetic weight or recorded measurement | Selection and provenance condition | Accepted scope |
|---|---|---|---|---|
| Dirichlet beta / Catalan | Odd integers `N≥1`, unit included | `χ₄(N)/N²` once per `N` | Infinite canonical integer support | Universal exact series (absolute convergence) |
| CC-06 / CC-07 / SE-02 intrinsic Euler | Odd `P`-smooth integers with named `(LPF,GPF,mask/species)` | Rational coefficient `full`, original depth-four companion and `tail=full−depth4` | Finite prime alphabet / exact source and owner signature; infinite exponent depth in `full` | Universal exact algebra; accepted finite tables |
| CatalanRefocus B05 D5/D6 path measure | Odd canonical integer population `F` | `m(N)χ₄(N)/N²`, surplus `(m(N)−1)χ₄(N)/N²` | Approved unordered grouping grammar; source-incidence separately indexed | Universal grammar-relative identities; D3/D4 accepted finite observations |
| CC / CF physical paired study | Accepted +2 pair **occurrences** `o` | `B(x(o))`; signed `10^48` scaled mass interval | Original selected composite endpoint / first-owner assignment, Wave/window/Prefix/Shear and event frequency | Exact domain identities; accepted finite census |
| CatalanRefocus B02–B04 | Distinct factorial-anchored first-owner-11 integers | `χ₄(N)/N²`; optional signed/unsigned orbit and history diagnostics | `B=10!`, `W=210`, `r=11`, `L=2,000,000`; B03 uses `Q=2310` cofactor pairing | Exact finite first-owner population and rational certificates |
| Signed character count | Explicit integer set or occurrence cohort | `χ₄(N)` or native `χ₄(x)`, according to source schema | State whether root, physical coordinate or selected endpoint is signed | Separate integer-valued statistic |
| Unsigned physical mass/count | Same physical event cohort as corresponding signed study | Event count or sum of original absolute pair weights | Event-indexed; native positive/negative channels and denominator retained | Accepted finite observation |

**Weights never determine population membership.** Native physical inclusion conditions select the physical cohort first; signed arithmetic then weights that cohort. An intrinsic owner/species Euler shell selects an arithmetic set independently of any finite physical window.

## 7. Preservation checks on accepted finite checkpoints

All figures below are **historical accepted checkpoint values** with their original source populations. They are comparison anchors, not fresh experimental findings.

| Checkpoint | Original carrier and size | Relevant weight / comparison observation | Preservation rule |
|---|---|---|---|
| CC-07 whole physical source | 1,152 windows; 3,249,964 first-owner obstruction **occurrences** in 783,980 grouped source rows | Physical +2 signed mass in native owner/Wave/source groups | Fixed physical denominator and original `10^48` intervals retained |
| Whole source SQ/C relations | `NONE=3,249,458`, `AA=150`, `AB=356`, `BOTH=0` occurrence labels | Signed AA and AB pair mass belong to physical events | Relations label events once; actual source-pair counts `I,D` separate |
| SE-02 cap 211 | 46 odd-prime stages; 1,109 targeted fine rational records; 20,511 covered physical occurrences | Intrinsic `full/depth4/tail` coefficients plus physical signed enclosures | Original prime stage / hash / owner key and signed source kept |
| SE-02-X1 cap 509 | 96 odd-prime stages; 3,592 targeted rational rows; 63,082 covered occurrences | Selected physically targeted **keys**, intrinsic coefficient calculation | Reused accepted earlier stages; original receipts kept |
| SE-02-X1 cap 997 | 167 odd-prime stages; 7,443 targeted rational rows; 122,390 covered occurrences (3.7659% of fixed physical population) | AA 54, AB 158, BOTH 0 occurrence labels; Wave-specific signs | Exact scaled signed intervals at `10^48` retained, not replaced by displayed midpoints |
| CatalanRefocus B02/D3 | 41,559 factorial-anchor distinct integers; 41,588 admitted histories | Ordinary finite exact rational sum vs independent history surplus | Original B02 and D3 receipts/canonical integers unchanged |

The accepted **SE-02-X1 cap-997** signed physical AA/AB midpoint display, backed by stored integer-scale intervals, is:

| Wave | AA occurrences | AA signed midpoint | AB occurrences | AB signed midpoint |
|---|---:|---:|---:|---:|
| 30 | 48 | `+7.2328701390×10⁻²⁰` | 122 | `−5.3287365773×10⁻²⁰` |
| 210 | 1 | `−3.1833806557×10⁻²³` | 21 | `−3.6116361922×10⁻²⁰` |
| 2310 | 5 | `+1.6020851554×10⁻²⁰` | 15 | `−3.6709080616×10⁻²¹` |
| Combined | **54** | `+8.8317719138×10⁻²⁰` | **158** | `−9.3074635757×10⁻²⁰` |

As observed, the full cap-997 AA subtotal has a positive sign while the Wave-210 AA subgroup is negative. Any future phase-conditioned comparison should retain individual Wave and phase selection, original signed integer endpoints and owner/source placement keys, instead of replacing them with the combined midpoint.

**SE-02-X1 rational verification tiers:** The independent acceptance checked every one of the 7,443 coefficient key/source correspondences and exact `tail=full−depth4` identities. It separately recomputed 5,377 full and 5,377 depth-four coefficients; the remaining 2,066 are supported by the recorded generator/consistency/source/hash checks at their explicitly documented verification level. This note performs no new rational recalculation.

## 8. Optional *documentation-only* weight/domain join schema

The fields below are **suggested companion metadata** when a future cross-dataset comparison is expressly authorized. They are not edits to CC-07, SE-02, B02–D6 programs or file formats.

| Field | Meaning and compatible values |
|---|---|
| `source_project`, `source_run`, `source_file`, `source_hash` | Trace an original accepted source / manifest / immutable receipt |
| `carrier_type` | `canonical_integer`, `physical_pair_occurrence`, `grouped_physical_row`, `intrinsic_rational_coefficient`, or `cofactor_orbit` |
| `population_predicate` | Exact arithmetic support, physical event selection, factorial-anchor interval or owner-cap stage |
| `native_event_id`, `wave`, `window`, `host`, `prefix`, `shear`, `phase` | Historical physical coordinate and multiplicity when present |
| `pair_x`, `pair_x_plus_2`, `selected_endpoint`, `endpoint_side` | Keep physical weighting coordinate distinct from selected composite integer |
| `root_N`, `cofactor_a`, `cofactor_Q` | Arithmetic source integer(s), if the named study records them |
| `lpf`, `gpf`, `owner_axis`, `first_composite_owner` | Explicit integer source owner vs physical event owner |
| `species_full`, `species_5`, `historical_mask`, `sq_c_relation` | Source-indexed canonical exponents and verified projections |
| `square_cube_pair_counts`, `history_count`, `alternate_source_set` | Relational multiplicity, construction history and incidence are separate |
| `weight_kind`, `weight_argument`, `term_convention` | `intrinsic_chi4_over_N2`, `path_weighted`, `physical_B_at_pair_x`, `cofactor_pair`, `unsigned` etc. |
| `measurement_kind`, `count_unit` | Exact rational, signed character integer count, scaled interval, occurrence count, grouped coefficient |
| `scale`, `positive_lower`, `positive_upper`, `negative_lower`, `negative_upper` | Original integer enclosure certificate when physical signed mass is used |
| `evidence_class`, `verification_receipt`, `review_status` | Mathematical domain, historical acceptance and separate external-review status |

**Illustrative guard, not a fabricated joined observation:** if an intrinsic Euler coefficient and a physical owner row both carry `(r,g,σ)=(3,11,σ₀)`, record two rows with distinct `carrier_type`, `weight_argument` and source IDs. A third history-weighted row requires its own integer population and `m(N)` grammar. The shared owner/species label can then be compared as a deliberate multi-measure key, with no implicit equality between sums.

### 8.1 Optional read-only comparison order (future authorization only)

1. Identify the original dataset's carrier and verify run ID, source fingerprint and acceptance scope.
2. Record its native population predicate, owner assignment, event frequency and sign/weight argument.
3. Project **full source-exponent vectors** into the requested historical five-state/coarse-mask or D6 history coordinates without changing the source record.
4. Compare exact totals or enclosures **within the same selected carrier and weight** as a consistency/regression check.
5. When comparing distinct carriers or distinct weights, state the relationship as a separately named diagnostic and preserve the input totals as independent measurements.
6. Save any later analysis under a new versioned identifier following the Director's step authorization and review rule.

This Step 04 carries out the **documentation crosswalk only**. It neither launches new computations nor replaces native Prefix/Wave/Shear mathematics with a CRT-first surrogate. The earlier catalan series, accepted exact-rational coefficients, factorial-anchored proofs, and physical-event signed interval evidence stay in their original source systems.

## 9. Evidence classification and source index

### Catalan-local canonical guidance (unchanged)

- [01 — LPF/GPF Ownership and Species Horizons](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view) — ownership, square/higher horizons and first-composite conditions.
- [02 — Canonical Exact Species, Combinatorics and Ordering](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view) — full source indexing and one canonical exponent construction.
- [03 — Catalan Connection and Research/Test History](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view) — B02–D6 records, signed infinite products and historical physical datasets.
- [04 — Goldbach Interfaces and Deferred Research](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view) — optional target-dependent projection; remains outside this operation.
- [05 — Living Equation, Theorem and Bounds Registry](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view) — CR-CAT-001,003–018 and CR-PHY-001–011, CR-DATA-001–009.

### Accepted CatalanConstant checkpoint sources

- [CatalanConstant Running Research Ledger v19](https://drive.google.com/file/d/1q7x4QZoZJrJXF7j704fra3qi7lU1Y2Id/view) — CC/CF physical signed `B(x)`, native Prefix/Wave/Shear owner assignment, original `10^48` positive/negative enclosures, CC-07/SE accepted source counts.
- [SE-02-X1 mathematical acceptance](https://drive.google.com/file/d/1X4VQwoauUK38uphzRTHRdO1U8NZGHZop/view) — accepted cap509/997 rows, coefficient recomputation tiers and Wave-specific AA/AB signed midpoints.

### Earlier additive crosswalk notes (unchanged)

- [01/05 — Canonical-to-Historical Exact Species](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view).
- [02/05 — SQ/C Sources versus Histories](https://drive.google.com/file/d/1wURJ14ByJV8ze89dcIb26C6d1TUa-ZW9/view).
- [03/05 — Count Semantics and Owner Dictionary](https://drive.google.com/file/d/1fHfwTYl7BxJPRe9C7pfhBAuIq4VyrNrH/view).

**Evidence classes:** Universal series/pair identities are `UNIVERSAL_EXACT` within their stated domains; physical first-owner and cofactor transport are `EXACT_DOMAIN_RESTRICTED`; accepted counts, signed integer intervals and rational reductions are `EXACT_FINITE_COUNT`; new suggested comparison metadata are `PROPOSED_CROSSWALK`; any later execution or 5UP-wide adoption remains separately reviewed/deferred.

## 10. Completion and stop boundary

This is **Document 04 of 05 only**. The next separately authorized step, **05/05**, is the append-only theorem/evidence index and external-review adoption boundary. No canonical guidance, historical run data, stage receipts, output source, research plan or Lean kernel was edited or replaced in this step.

==> CatalanConstant_Additive_05_Theorem_Evidence_and_External_Review_Adoption_Index_2026-10-19.md <==
# CatalanConstant — Additive Compatibility Note 05/05
## Theorem, Evidence, and External-Review Adoption Index

**Date:** 2026-10-19 (America/Phoenix)  
**Research home:** `5UP-Project-Coordination-Folders/LedgerLog/CatalanConstant/`  
**Record status:** `ADDITIVE_COMPATIBILITY_INDEX / CATALAN_LOCAL_CANONICAL_REFERENCE`  
**Authority:** The five Director-accepted CatalanRefocus guidance documents are canonical within the Catalan project and this conversation. Any extension of that authority to the wider 5UP project awaits the Director's separate external review and adoption decision.  
**Operation:** Document **05 of 05**; complete the previously authorized additive-document series, with no original-file replacement.  
**Scope:** Catalog and cross-reference existing theorem/equation records, historical finite evidence, provenance, and suggested review fields. The classifications and numerical values below are transcribed from their named existing source domains; this operation performs no fresh arithmetic experiment, independent source-byte audit, or Lean/kernel build.

---

## 1. Purpose and precedence

The Director requested that proposed improvements be **additive**, preserving all earlier research, and authorized five documents to be produced sequentially. Notes 01–04 supply a non-destructive interpretation layer; the present Note 05 indexes those layers against the canonical CatalanRefocus registry and accepted CatalanConstant historical records.

### 1.1 Source-of-authority layers

| Layer | Status in this operation | Controlling rule |
|---|---|---|
| Director's original Part 1/Part 2 prompts and clarifications preserved in CatalanRefocus | `CATALAN_LOCAL_CANONICAL` | Preserve the actual agreed terminology, source-indexing grammar, LPF traversal and GPF combinatorial owner |
| CatalanRefocus five consolidated guidance documents, dated 2026-10-19 | `CATALAN_LOCAL_CANONICAL` | Keep their exact statements and their own domain/evidence classifications |
| Accepted CatalanRefocus mathematical notes and B02–B05/D6 receipts | `EXISTING_SOURCE_RECORD` | Cite the native theorem/receipt and its domain; distinguish full accepted runs, symbolic identities, and staged development tests |
| Accepted CatalanConstant CC/CF, SE-01, SE-02, SE-02-X1 and CatalanResearch T-series | `HISTORICAL_ACCEPTED_AT_RECORDED_SCOPE` | Keep original row/carrier definitions, masks, source signatures, weights, rational fractions, hashes and acceptance levels |
| Compatibility Notes 01–05 | `ADDITIVE_COMPATIBILITY_REFERENCE` | Reference/crosswalk only; no change of status to any source item and no new theorem-registration claim |
| Wider 5UP / FiberSpace/Lean integration | `EXTERNAL_REVIEW_PENDING` | Separate review and explicit Director adoption before adding shared canonical constraints |

**Precedence when a description differs in level of detail:** retain the complete canonical prime-exponent map as the integer identity; retain the historical five-state and seven-mask fields as their originally defined projections; retain all historical result IDs, denominators, computational domains, and certificate names. A proposed crosswalk is annotated and versioned, rather than substituted for an existing result.

### 1.2 Status vocabulary retained from the living registry

- `UNIVERSAL_EXACT`: arithmetic or algebraic identity across every input in its recorded domain.
- `UNIVERSAL_EQUIVALENCE`: logical equivalence across the stated universe, including equivalences whose research objective is to establish one side.
- `EXACT_DOMAIN_RESTRICTED`: identity valid with the specified sieve, alphabet, progression, interval or other hypotheses.
- `CERTIFIED_BOUND`: explicit valid inequality/majorant/finite termination rule at its stated scope.
- `MATHEMATICALLY_DERIVED`: structural consequence with its derivation/source stated.
- `EXACT_FINITE_COUNT`: bounded population, rational sum, or computational certificate from an accepted specified dataset.
- `DEVELOPMENT_TESTED`: implemented source with accepted named development tests/fixtures.
- `FORMAL_VERIFIED`: reserved by the canonical registry for an explicit proof-assistant/kernel acceptance and named audit.
- `REQUIRES_RECONCILIATION`: historical or evolving convention awaiting comparison against the canonical definitions.
- `OPEN_TARGET`: precisely formulated objective for future research.
- `DEFERRED`: approved future ancillary study with its own research gate.
- `PROPOSED_CROSSWALK` / `ADDITIVE_COMPATIBILITY_REFERENCE`: **companion documentation classifications** used in Notes 01–05; neither modifies a `CR-*` status.

**Precision rule:** mathematical derivation, finite verification, source audit, and formal kernel acceptance are recorded as separate kinds of evidence. A status applies to its named object and domain rather than to all nearby open research objectives.

---

## 2. Immutable source inventory: five canonical guidance documents

The following are the Director-accepted local authority, retained at their original filenames and Drive items.

| Original guidance | Primary content | Source |
|---|---|---|
| `01_LPF_GPF_Ownership_and_Species_Horizons_2026-10-19.md` | LPF-forward calculation, GPF owner, joint fibers, semiprime square horizon, fixed-species horizons, factorial-anchor ownership | [Guidance 01](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view) |
| `02_Canonical_Exact_Species_Combinatorics_and_Ordering_2026-10-19.md` | Prime-indexed P-A/P-B/SQ-A/SQ-B/C-A, `N=RS²C³`, same/different source labels, distinct counts and histories | [Guidance 02](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view) |
| `03_Catalan_Connection_Research_and_Test_History_2026-10-19.md` | Signed beta series, PIE and rays, accepted B02–B04 finite run results, B05 D3/D4 and D5/D6 source work | [Guidance 03](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view) |
| `04_Goldbach_Connections_and_Deferred_Research_2026-10-19.md` | Optional semiprime-to-even sum interface, MUR midpoint window and countercase equivalences, deferred external applications | [Guidance 04](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view) |
| `05_Living_Equation_Theorem_and_Bounds_Registry_2026-10-19.md` | `CR-*` identifiers, equations, scope, proofs, finite receipts, developmental status and follow-up gates | [Guidance 05 — CR-EQR-2026-10-19-v1](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view) |

The canonical source lives within `CatalanResearch/CatalanRefocus`. The separately maintained `CatalanConstant` history and its own accepted native `Prefix/Wave/Shear` measurements remain independent historical resources; this index does not consolidate or move those branches.

---

## 3. The existing `CR-*` theorem/evidence identifier index

**Index method:** These are **existing identifiers**, transcribed from `CR-EQR-2026-10-19-v1`. The parent registry is the authoritative source for each complete theorem statement, domain, proof method, and status. Ranges below list **all** existing IDs in each family; proposed companion notes do not allocate replacements or renumber them.

### 3.1 Owner, horizon, canonical species, and combinatorics

| Registry reference | Recorded topic | Registry certainty/scope |
|---|---|---|
| `CR-OWN-001–002` | Prime factor valuations, LPF/GPF product identities, disjoint joint-owner fibers | `UNIVERSAL_EXACT`; `N>1` where owners are defined |
| `CR-HOR-001–003` | Fixed-GPF semiprime family of cardinality `n` with maximum `p_n²`; next mixed-owner extension; composite square-root first-owner activation | `UNIVERSAL_EXACT`; prime-stage/composite hypotheses |
| `CR-HOR-004` | Fixed-exponent-pattern numerical ceiling for distinct sources and owner `p_n` | `CERTIFIED_BOUND / UNIVERSAL_EXACT`; fixed pattern, assigned prime sources |
| `CR-HOR-005–006` | First joint-owner alternate-history integer and source-specific fourth-power placement | `UNIVERSAL_EXACT` **relative to the accepted construction grammar** |
| `CR-HOR-007` | Successive pure prime-power spacing `p^(e+1)−p^e` | `UNIVERSAL_EXACT`; `e≥1` |
| `CR-SPC-001–004` | Local exponent species, square-block/cube flags, unique `RS²C³`, indexed-source multiplication | `UNIVERSAL_EXACT`; finite prime support, with `1` empty product |
| `CR-COM-001–002` | Fixed-GPF distinct products and squarefree populations | `UNIVERSAL_EXACT`; finite source alphabet and a fixed exponent multiset |
| `CR-COM-003–004` | Local integer-partition histories and fixed-GPF history population | `UNIVERSAL_EXACT` **relative to the agreed unordered grouping grammar** |
| `CR-COM-005–006` | Multi-source history-surplus inclusion and LPF-first telescoping assignment | `UNIVERSAL_EXACT`; products of local history multiplicities |
| `CR-COM-007` | First local exponent that supports more than one grouped-square history | `UNIVERSAL_EXACT` **relative to the accepted grammar** |

Key preserved equations (exact within the source conditions):

\[
N=RS^2C^3,\quad
D_g(E)=\binom{m}{k-1}\frac{k!}{\prod_j c_j!},\quad
m(N)=\prod_{p\mid N}\operatorname{part}(b(v_p(N))).
\]

For fixed GPF `g=p_n`, `m=n−1` eligible smaller primes in the full prime universe, or `m=n−2` in the odd-only Catalan universe. The `D_g(E)` construction counts **distinct integers**; the product with local partition counts describes **histories** and is recorded as `CR-COM-004`. These are two separate count units.

### 3.2 Physical owner, PIE, cofactor orbit and native rays

| Registry reference | Existing named contents | Scope |
|---|---|---|
| `CR-PHY-001–002` | Factorial-anchor congruence and exact next-prime first-owner sieve | `EXACT_DOMAIN_RESTRICTED`; `B=m!`, complete predecessor-prime alphabet, declared interval |
| `CR-PHY-003–004` | Nested first power offsets, finite termination, raw divisibility counts and exact-exponent subtraction | `EXACT_DOMAIN_RESTRICTED`; `CR-PHY-003` also carries `CERTIFIED_BOUND` |
| `CR-PHY-005` | Exact finite signed Catalan owner/cofactor sum | `EXACT_DOMAIN_RESTRICTED`; odd owner and anchored selected population |
| `CR-PHY-006–007` | Fourth-power cofactor bands and signed/unsigned source measures | `UNIVERSAL_EXACT / EXACT_DOMAIN_RESTRICTED` as individually recorded |
| `CR-PHY-008–009` | `Q≡2 (mod 4)` signed character anti-period and pair contribution | `EXACT_DOMAIN_RESTRICTED`; eligible cofactor progression, paired interval membership |
| `CR-PHY-010` | Prime-power-ray local Exact Species marker projector | `EXACT_DOMAIN_RESTRICTED`; prime coprime to progression step |
| `CR-PHY-011` | Native quotient-wave occupancy and host-shear crossing expression | `EXACT_DOMAIN_RESTRICTED`; declared physical population and host/divisor bounds |

**Projection guard:** a CatalanRefocus `Q=rW` cofactor anti-period and a CatalanConstant physical `+2` pair are distinct operations with different coordinates and denominator arguments. Physical endpoint owner fields also depend on the original selected carrier/strike convention.

### 3.3 Signed Catalan, source markers and infinite owner shells

| Registry reference | Existing named contents | Recorded certainty |
|---|---|---|
| `CR-CAT-001–002` | Dirichlet beta product and signed squarefree-only subseries | `UNIVERSAL_EXACT`, with the original convergence hypotheses |
| `CR-CAT-003–005` | Marked local Euler factor, weighted LPF first-owner PIE, new-GPF smooth-alphabet increment | `UNIVERSAL_EXACT`; finite alphabet/marker hypotheses |
| `CR-CAT-006–007` | Unique-integer versus history-weighted local factors and path surplus | `UNIVERSAL_EXACT` relative to the agreed grouping grammar where specified |
| `CR-CAT-008` | Local history-surplus analytic majorant | `CERTIFIED_BOUND`; `|z|≤1/9` at stated real comparison |
| `CR-CAT-009–010` | Signed infinite-product comparison and character-dependent local correction | `UNIVERSAL_EXACT` at the recorded real/signed conditions and grouping convention |
| `CR-CAT-011–013` | GPF, joint LPF–GPF, and LPF Euler source-shell factors | `UNIVERSAL_EXACT`; odd-prime domains and `Re(s)>1` |
| `CR-CAT-014–016` | One-history versus alternate-history exponent factors, exact source marker, eight source-incidence classes | `UNIVERSAL_EXACT`; source-index and owner domain hypotheses |
| `CR-CAT-017` | Signed real incidence-class rule | `UNIVERSAL_EXACT`; `r<g` odd primes, real `s>1`, nonempty class |
| `CR-CAT-018` | Separate ordinary, history-weighted and history-surplus measures | `UNIVERSAL_EXACT`; finite/infinite sets with stated absolute convergence |

The canonical ordinary Catalan value remains

\[
G=\beta(2)=\sum_{\substack{N\ge1\\N\,\mathrm{odd}}}\frac{\chi_4(N)}{N^2}.
\]

A history-weighted sum attaches `m(N)` as a **new diagnostic**, while D6 incidence markers identify prime sources supporting histories without replacing the ordinary unit weight. Intrinsic finite-alphabet exact Euler coefficients (`full`, historical `depth4`, `tail`) remain recorded in their original CC/SE source tables.

### 3.4 Accepted finite evidence, open continuation, Goldbach and deferred controls

| Registry reference | Named research object | Native registry classification |
|---|---|---|
| `CR-DATA-001–002` | B02 LPF-11 finite first-owner cohort and exact rational signed mass | `EXACT_FINITE_COUNT` |
| `CR-DATA-003` | B03 marked PIE, character-orbit reconciliation | `EXACT_FINITE_COUNT` |
| `CR-DATA-004` | B04 binary exponent and native-wave comparisons | `EXACT_FINITE_COUNT` |
| `CR-DATA-005–007` | D3 unique/history cohort; D4 29-surplus reconstruction and signed/unsigned exact rational sums | `EXACT_FINITE_COUNT` |
| `CR-DATA-008` | D6 source-location reclassification of the accepted D4 29-surplus cohort | `EXACT_FINITE_COUNT` **for this D4 specialization** |
| `CR-DATA-009` | D6 new producer/verifier package and future full cohort receipt | `DEVELOPMENT_TESTED` **3/3 fixtures**; full production/verifier receipt remains `OPEN_TARGET` in the cited registry |
| `CR-GLD-001–003` | Semiprime-to-even surjectivity equivalence, MUR witness equivalence, MUR countercase predicate | `UNIVERSAL_EQUIVALENCE`; universal surjectivity is the stated Goldbach research target |
| `CR-CTL-001` | Compare alternative Dirichlet beta exponents | `DEFERRED` |
| `CR-CTL-002` | Even-number odd-part character extension | Analytic identity `UNIVERSAL_EXACT`; physical side study `DEFERRED` |
| `CR-CTL-003` | Signed prime-only beta subpopulation | Analytic identity `UNIVERSAL_EXACT`; comparative study `DEFERRED` |

**Theorem reference rule:** a `CR-*` ID is an archival reference to its source statement. No ID in this index is relabeled as `FORMAL_VERIFIED` absent the explicit named kernel acceptance record required by the canonical source registry. In particular, Goldbach translation identities and the open surjectivity target keep their respective, specifically recorded scopes.

---

## 4. Accepted historical computational evidence: non-interchangeable populations

The values below are **reported existing checkpoints**, not new finite tests. Each source contains additional certificates and selection conditions; this table preserves the main evidence boundaries needed for external review.

| Historical checkpoint | Selected carrier and finite size | Evidence and preservation point |
|---|---|---|
| CatalanRefocus B02 | `B=10!=3,628,800`, `L=2,000,000`, `LPF=11`, **41,559 distinct integers** | Exact first-owner class; B02 exact rational signed reciprocal-square value approximately `−7.593742563676762×10⁻¹⁴` (`CR-DATA-001–002`) |
| CatalanRefocus B03 | Same selected 41,559 integer roots; **166,235** marked PIE overlap terms; **20,235** opposite-character pairs and **1,089** unpaired positions | Marked PIE / cofactor-orbit reconciliation (`CR-DATA-003`) |
| CatalanRefocus B04 | Same 41,559 physical roots in **1,304** cofactor orbits; **186** full-signature transition types; **829** higher-squaring-level changed pairs | Accepted B04 independent finite binary/wave checks (`CR-DATA-004`) |
| CatalanRefocus B05 D3 | **41,559** distinct integers and **41,588** grouped-square derivation histories | **29** history surplus; ordinary unique-integer Catalan sum and history-weighted diagnostic recorded independently (`CR-DATA-005`) |
| CatalanRefocus D4 / D6 finite specialization | **28** surplus integers of form `11⁴a` plus `11·13⁴·17`, totaling **29** | D4 source reconstruction and D6 LPF/interior source-location split **28 / 1**; exact signed/unsigned surplus documented (`CR-DATA-006–008`) |
| CatalanRefocus D6 new full-run gate | Producer and verifier with **3/3 development tests** recorded in the canonical registry | Development-tested source and open full cohort receipt are separately represented (`CR-DATA-009`); no assumption of a later result |
| CC-07 complete selected physical source | **1,152** experimental windows; **3,249,964** obstructed `+2` **occurrences**; **783,980** refined grouped rows | Original native physical `B(x)` and Wave/owner sign channels; count unit is occurrence or grouped row as stated, and the CC-07 source fingerprints remain in its acceptance ledger |
| CC-07 complete SQ/C relation labels | `NONE=3,249,458`, `AA=150`, `AB=356`, `BOTH=0` across the same **3,249,964 occurrences** | Exclusive **occurrence labels**, separately from pair multiplicities `I` and `D` |
| SE-02 cap 211 | **46** odd-prime stages; **1,109** targeted exact-rational fine rows; **20,511** covered physical occurrences | Original `full`, `depth4`, `tail` coefficient semantics, physical indexed coverage, exact original stage receipts |
| SE-02-X1 cap 509 | **96** prime stages; **3,592** targeted rational rows; **63,082** covered physical occurrences | Original 509 stage receipts, and preserved earlier cap-211 files |
| SE-02-X1 cap 997 | **167** prime stages; **7,443** targeted exact-rational rows; **122,390** covered physical occurrences; SQ/C `AA=54`, `AB=158`, `BOTH=0` | `full/depth4/tail` exact equality checks; 5,377 full/depth-four coefficient pairs independently recomputed and 2,066 remaining coefficients checked at their separately recorded scope; original native scaled signed mass intervals retained |

For the cap-997 signed AA/AB result, the accepted source reports **AA combined positive, AB combined negative, and Wave 210 AA negative**. The quoted scientific-notation values in source summaries are **rounded midpoints of exact integer intervals scaled at `10^48`**, whose endpoints live in the accepted control CSV. That finite Wave-specific observation is preserved with its full physical population domain.

**Do not merge denominators across studies:** the CC-07 `+2` physical `B(x)` occurrence census, SE-02 intrinsic finite-prime-alphabet rational coefficients, and CatalanRefocus factorial-anchor root population measure different indexed objects. A species/owner label is a permissible shared descriptor; it does not by itself identify their carriers, absolute weights, or multiplicities.

---

## 5. Crosswalk-document release index: all five additive notes

Every link below identifies its own standalone Markdown file in `LedgerLog/CatalanConstant`. The four previously completed files are preserved unchanged; this fifth file is only the new index.

| Additive note | Intended interface | Principal source references | Drive |
|---|---|---|---|
| **01/05 — Canonical-to-Historical Exact Species Crosswalk** | Full `(p,v_p(N))` map → CC-07 five-state classes → historical 7-mask projection; `RS²C³`; neutral elements | `CR-SPC-001–004`, `CR-CAT-003–005`, CC-07/SE-02 accepted sources | [Note 01](https://drive.google.com/file/d/1m7EazDfJqzckLiTCCbRfaJCymxJhYZIJ/view) |
| **02/05 — SQ/C Source Relationships and Construction-History Classification** | AA/AB/NONE/BOTH source-pair relationships; source-pair counts vs `m(N)` vs alternate-history incidence | `CR-COM-003–007`, `CR-CAT-014–018`, `CR-DATA-005–009`, SE-02-X1 | [Note 02](https://drive.google.com/file/d/1wURJ14ByJV8ze89dcIb26C6d1TUa-ZW9/view) |
| **03/05 — Count Semantics and LPF/GPF Ownership Dictionary** | Distinct integer, physical occurrence, grouped row, rational coefficient, source-pair and history units; LPF/GPF/first owner | `CR-OWN-001–002`, `CR-HOR-001–007`, `CR-COM-001–007`, B02, CC-07 | [Note 03](https://drive.google.com/file/d/1fHfwTYl7BxJPRe9C7pfhBAuIq4VyrNrH/view) |
| **04/05 — Intrinsic-versus-Physical Catalan Weighting and Domain Crosswalk** | Ordinary `χ₄(N)/N²`, path measure, CC/CF pair `B(x)`, B02 cofactor-pair and `10^48` physical enclosures | `CR-CAT-001–018`, `CR-PHY-001–011`, `CR-DATA-001–009`, CC-06/CC-07/SE-02 | [Note 04](https://drive.google.com/file/d/1KgH2s7flUHKG5GH_xoS1mKbuNCtPgPSW/view) |
| **05/05 — Theorem, Evidence, and External-Review Adoption Index** | Existing theorem-ID catalog, historical receipts, immutable source references, local vs project-wide decision gates | This document; `CR-EQR-2026-10-19-v1`; accepted CatalanConstant v19 and SE-02-X1 | Present document; Drive link supplied after upload |

The first four documents remain compatibility references. This fifth document is an **index** of already recorded equations, finite certificates, and review requirements. All five are additive to — rather than replacements for — the accepted CatalanRefocus and CatalanConstant sources.

---

## 6. External-review adoption boundary and suggested review worksheet

The user has confirmed the underlying CatalanRefocus documents as **canonical locally** and requested external review before adopting their definitions throughout 5UP. The following **documentation-only review fields** are proposed to support that decision; they are not new requirements imposed on any running project.

### 6.1 Independent review decision states

| Review state | Meaning | Authorized outcome now |
|---|---|---|
| `CATALAN_LOCAL_CANONICAL` | The five CatalanRefocus guidance documents govern this Catalan branch and conversation | **Already accepted by Director** |
| `CATALAN_COMPATIBILITY_REFERENCE` | Notes 01–05 describe reversible, traceable mappings to prior research | **Additive documentation**, with original datasets untouched |
| `EXTERNAL_REVIEW_PENDING` | Broader 5UP-wide canonical adoption is under independent assessment | Preserve proposal and source hierarchy; **no automatic project-wide changes** |
| `EXTERNALLY_REVIEWED` | External reviewer returns explicit assessment with source/domain comparison | Log original review text, date and reviewer source when supplied |
| `DIRECTOR_ADOPTED_PROJECT_WIDE` | The Director explicitly selects which definitions/interfaces enter the broader project | Later, separately authorized versioned adoption and review record |
| `FORMAL_INTEGRATION_REVIEWED` | A distinct Lean/kernel integration receives its own named proof/axiom/dependency acceptance | Record only after that separately requested review and native evidence |

### 6.2 Suggested review fields per candidate mapping

| Field | Review purpose |
|---|---|
| `crosswalk_reference` | Exact Note 01–05 section and expression being evaluated |
| `canonical_source_ref` / `director_prompt_ref` | Controlling CatalanRefocus guidance and recorded prompt/decision |
| `historical_source_ref` / `native_run_id` | Existing CC/CF/SE/T-stage document and accepted checkpoint |
| `statement_domain` / `input_carrier` | All-integers, odd-only, finite GPF alphabet, factorial interval, physical `+2` occurrence, or grouped row |
| `integer_species_resolution` | Full prime-exponent map, five-state projected signature, seven-mask projection, or source-indexed contributors |
| `owner_semantics` | LPF traversal, GPF combinatorial shell, selected physical first-composite owner, joint `(LPF,GPF)` fiber |
| `count_unit` / `relation_count` / `history_count` | Preserve separate integer, occurrence, pair source, grouped-row and derivation counts |
| `weight_definition` / `weight_argument` | Explicit intrinsic `N`, physical `x`, factorial cofactor `a,Q`, history-weighted or unsigned observable |
| `evidence_status` / `proof_or_receipt` | Copy the native status; show the relevant theorem/proof, finite rational evidence or code-verification receipt |
| `source_integrity_reference` | Existing manifest path, exact file identifiers and recorded hash, when available |
| `review_observation` / `adoption_decision` | External finding, scope of approval, unresolved terminology and explicit Director authorization |

### 6.3 Scope-controlled adoption checklist (for a future approved operation)

1. **Archive sources:** reference the five original guidance files and accepted historical artifacts at existing paths. Record file IDs and supplied checksum manifests where available.
2. **Select interfaces:** identify which of Notes 01–05 are wanted downstream; preserve any intentionally project-specific alternative conventions by name.
3. **Check arithmetic semantics:** canonical `N=RS²C³`, source-indexed AA/AB, fixed GPF counts and history `m(N)` retain their stated domains and distinct count units.
4. **Check weighting semantics:** preserve intrinsic Euler rational series and physical native `B(x)` as two separate functions on two separate carriers. Retain factorial-anchor B02/B03 selection and exact rays independently.
5. **Check formal boundaries:** compare against the selected installed FiberSpace/5iBER native modules only if a kernel/Lean integration task is later authorized; record dependencies and original theorem names without a CRT/native Wave/Shear regression.
6. **Preserve acceptance:** keep all historic file names, theorem IDs, stage counts, SHA-256 receipts, manifest references, `full/depth4/tail` rational fields, signed `10^48` enclosures and local run IDs.
7. **Make a separate adoption record:** only after the Director's explicit wider-project approval; include the exact scope accepted and references to external review findings.

**Change-control commitment:** This document is a review aid, not a request to alter run sources, numerical evidence, project-wide definitions, existing research plans, or any Lean kernel. Future optional improvements remain subject to the Director's instruction-first authorization.

---

## 7. Preservation and source references

### 7.1 Authoritative CatalanRefocus and CatalanConstant references

- [CatalanRefocus 01 — LPF/GPF Ownership](https://drive.google.com/file/d/1MCaSj9wKLOxZ1Nat9G4fPg9JH09kWm_C/view)
- [CatalanRefocus 02 — Canonical Exact Species](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view)
- [CatalanRefocus 03 — Catalan Connection and Testing](https://drive.google.com/file/d/1npcqNyMwhF97JI1LgiARRl43tnVvDI1m/view)
- [CatalanRefocus 04 — Goldbach / Deferred Interface](https://drive.google.com/file/d/1YieSAZatDyqHtAAPWOk8tW4GZn97-RQz/view)
- [CatalanRefocus 05 — Living Registry v1](https://drive.google.com/file/d/1mmmMOZ-HpASqK9k7admF3e_cOS6OliTf/view)
- [CatalanConstant — Running Research Ledger v19](https://drive.google.com/file/d/1q7x4QZoZJrJXF7j704fra3qi7lU1Y2Id/view)
- [SE-02-X1 — Staged 509/997 Mathematical Acceptance](https://drive.google.com/file/d/1X4VQwoauUK38uphzRTHRdO1U8NZGHZop/view)

### 7.2 Retained local primary evidence paths (as recorded in canonical guidance)

- `CatalanRefocus/math/01_PIE_OWNER_SPECIES_BRIDGE.md` and `math/02_COMPLETE_SPECIES_COEFFICIENTS.md` — signed Euler/PIE/species coefficient foundations.
- `CatalanRefocus/math/04_FACTORIAL_ANCHOR_OWNER_SPECIES_WAVE_THEOREM.md`, `math/08_B03_SPECIES_RESOLVED_ANTIPERIOD_AND_POWER_RAYS.md`, `math/09_B03_NONLOSSY_MARKED_PIE_OPERATOR.md`, and `math/13_B04_SYMBOLIC_JOINT_SPECIES_LOCAL_RAY_THEOREMS.md` — native anchored physical/PIE/ray results.
- `CatalanRefocus/math/20_B05_D2_SIGNED_UNIQUE_VS_DERIVATION_GPF_LPF_SHELLS_2026-10-19.md`, `math/22_B05_D3_DUAL_LEDGER_FORMULAS_2026-10-19.md`, `math/26_B05_D5_UNIVERSAL_OWNER_TRANSFER_IDENTITIES_2026-10-19.md` — source-indexed owner arithmetic and dual measures.
- `CatalanRefocus/math/25_B05_D4_EXACT_FOURTH_POWER_COFACTOR_IDENTITY_2026-10-19.md`, `math/30_B05_D6_FIRST_ALTERNATE_SOURCE_HORIZONS_2026-10-19.md`, and `math/31_B05_D6_SOURCE_MARKED_CANONICAL_SHELLS_2026-10-19.md` — accepted D4 reconstruction and D5/D6 analytical source incidence.
- `CatalanRefocus/runs/B02-m10-L2m-v1/`, `runs/B03-local-MarkedPIE-v1/`, `runs/B03-local-OrbitSpecies-v1/`, `runs/B04-real-m10-L2m-v1/`, `runs/B05-D3-B02-m10-L2m-v1/` — archived finite run families described in Guidance 03 and Registry `CR-DATA-*`.
- CatalanConstant CC-07 complete source, SE-02 cap-211 archive, SE-02-X1 cap-509/cap-997 staged archive and `Independent_X1_Audit.json` — accepted historical sources and verified provenance recorded in the v19 ledger and SE-02-X1 acceptance. Actual current storage paths/manifest digests are retained by those original archives; this index records their source names without copying or rewriting them.

### 7.3 End-of-operation record

- **Documents produced in the authorized series:** five distinct additive Markdown notes, 01/05 through 05/05.
- **Files altered by Step 05:** the new Note 05 is created; Notes 01–04 and canonical/historical source files remain unchanged.
- **Acceptance applied by this action:** companion documentation release only. Canonical research results keep their individual accepted/domain-status classifications, and wider 5UP adoption remains pending external review.
- **Research execution:** none; the reported historical checkpoint values are transcribed from the cited sources.
- **Next step:** only a new explicit Director request, if one is desired. There is no automatic sixth operation.

**End of CatalanConstant Additive Compatibility Series — 05/05.**

==> ExactExtract.md <==
Yes. We can write an exact Dirichlet series for every canonical 5UP Exact Species, including the mixed prime, square, and cube populations.

I'll use the same species classification from our Catalan research and keep the exponent \\(s\\) variable. Setting \\(s=2\\) gives each species' contribution to Catalan's constant.

## 1. The master Dirichlet equation

Catalan's constant is the Dirichlet beta function evaluated at \\(s=2\\):

\\[ \boxed{ \beta(s)=\sum\_{n=1}^{\infty}\frac{\chi_4(n)}{n^s} =\prod\_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1} } \\]

where

\\[ \chi_4(n)= \begin{cases} +1,&n\equiv1\pmod4,\\\ -1,&n\equiv3\pmod4,\\\ 0,&n\text{ even}. \end{cases} \\]

For a species population \\(\mathcal S\\), define its Dirichlet contribution:

\\[ \boxed{ D\_{\mathcal S}(s)= \sum\_{\substack{n\in\mathcal S\\\n\text{ odd}}} \frac{\chi_4(n)}{n^s} } \\]

All the following identities converge absolutely for \\(\operatorname{Re}(s)>1\\).

## 2. Individual prime-source Exact Species

Define

\\[ z_p(s)=\frac{\chi_4(p)}{p^s},\qquad p>2. \\]

The complete prime-local exponent classification becomes:

| Exact Species                          | Exponent of prime \\(p\\) | Dirichlet contribution at that prime |
| -------------------------------------- | ------------------------- | ------------------------------------ |
| Neutral / absent                       | \\(0\\)                   | \\(1\\)                              |
| P-A — Prime singleton                  | \\(1\\)                   | \\(z_p\\)                            |
| SQ-A — Prime square                    | \\(2\\)                   | \\(z_p^2\\)                          |
| SQ-B — Higher even powers              | \\(4,6,8,\ldots\\)        | \\(\dfrac{z_p^4}{1-z_p^2}\\)         |
| C-A — Prime cube                       | \\(3\\)                   | \\(z_p^3\\)                          |
| SQ-A/C-A — Same-source square and cube | \\(5\\)                   | \\(z_p^5\\)                          |
| SQ-B/C-A — Higher odd powers           | \\(7,9,11,\ldots\\)       | \\(\dfrac{z_p^7}{1-z_p^2}\\)         |

Their exact combined equation is

\\[ \boxed{ 1+z_p+z_p^2+\frac{z_p^4}{1-z_p^2} +z_p^3+z_p^5+\frac{z_p^7}{1-z_p^2} =\frac1{1-z_p}. } \\]

This includes every nonnegative prime exponent exactly once.

## 3. Dirichlet equations for the complete species populations

First define three aggregate local functions:

\\[ \boxed{ \begin{aligned} P_p(s)&=z_p,\\\ Q_p(s)&=\frac{z_p^2}{1-z_p^2},\\\ C_p(s)&=\frac{z_p^3}{1-z_p^2}. \end{aligned} } \\]

Here \\(P\\) means exponent one, \\(Q\\) means any positive even exponent, and \\(C\\) means an odd exponent at least three, including same-prime square/cube combinations.

### Prime singleton species: P-A and P-B

The individual prime contribution is

\\[ \boxed{ D\_{\mathrm{P-A}}(s)=\sum\_{p>2}z_p. } \\]

All products of two or more distinct singleton primes are

\\[ \boxed{ D\_{\mathrm{P-B}}(s)= \prod\_{p>2}(1+z_p)-1-\sum\_{p>2}z_p. } \\]

For exactly \\(k\\) distinct prime singletons,

\\[ \boxed{ D\_{\mathrm{P}^k}(s)= \sum\_{3\le p_1<\cdots\<p_k} \prod\_{i=1}^{k}z\_{p_i}. } \\]

Thus P/P, P/P/P, and higher singleton products are individually extractable.

### Square species: SQ-A, SQ-B, SQ/SQ

\\[ \boxed{ D\_{\mathrm{SQ-A}}(s)=\sum\_{p>2}z_p^2 =\sum\_{p>2}\frac1{p^{2s}}. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-B}}(s)= \sum\_{p>2}\frac{z_p^4}{1-z_p^2}. } \\]

Products containing positive-even exponents at two or more distinct prime sources are

\\[ \boxed{ D\_{\mathrm{SQ/SQ}}(s)= \prod\_{p>2}(1+Q_p)-1-\sum\_{p>2}Q_p. } \\]

A useful combined identity for all positive odd perfect-square integers is

\\[ \boxed{ D\_{\mathrm{all\ odd\ squares}}(s)= \prod\_{p>2}(1+Q_p) =(1-2^{-2s})\zeta(2s). } \\]

This includes the neutral element \\(1\\). At \\(s=2\\), it equals \\(\pi^4/96\\).

### Cube and same-source square/cube species

\\[ \boxed{ D\_{\mathrm{C-A}}(s)=\sum\_{p>2}z_p^3. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-A/C-A}}(s)=\sum\_{p>2}z_p^5. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-B/C-A}}(s)= \sum\_{p>2}\frac{z_p^7}{1-z_p^2}. } \\]

For at least two distinct sources carrying odd exponents of three or greater:

\\[ \boxed{ D\_{\mathrm{C/C}}(s)= \prod\_{p>2}(1+C_p)-1-\sum\_{p>2}C_p. } \\]

Notice that \\(C_p\\) already includes the same-source square backbone for exponents \\(5,7,9,\ldots\\). This preserves the canonical single cube-correction rule.

## 4. Dirichlet equations for all mixed-source populations

To keep the expressions readable, define

\\[ H_T(s)=\prod\_{p>2} \left(1+\sum\_{t\in T}t_p(s)\right), \\]

for \\(T\subseteq\\{P,Q,C\\}\\), with \\(H\_{\varnothing}=1\\).

We then obtain all four mixed populations.

P/SQ — singleton sources and positive-even sources:

\\[ \boxed{ D\_{\mathrm{P/SQ}} =H\_{P,Q}-H_P-H_Q+1. } \\]

P/C — singleton sources and odd-exponent cube-bearing sources:

\\[ \boxed{ D\_{\mathrm{P/C}} =H\_{P,C}-H_P-H_C+1. } \\]

SQ/C — distinct even-exponent and cube-bearing sources:

\\[ \boxed{ D\_{\mathrm{SQ/C}} =H\_{Q,C}-H_Q-H_C+1. } \\]

P/SQ/C — all three source families present:

\\[ \boxed{ \begin{aligned} D\_{\mathrm{P/SQ/C}}={}&H\_{P,Q,C} -H\_{P,Q}-H\_{P,C}-H\_{Q,C}\\\ &+H_P+H_Q+H_C-1. \end{aligned} } \\]

These formulas select exactly the named source-family combinations. The SQ/C case here uses distinct prime sources; same-source SQ/C is already classified under the local odd-exponent species.

## 5. Semiprimes as a comparison population

The complete odd-semiprime Dirichlet series, allowing repeated primes \\(p=q\\), is

\\[ \boxed{ D\_{\mathrm{SP}}(s)= \frac12\left[ \left(\sum\_{p>2}z_p\right)^2 +\sum\_{p>2}z_p^2 \right]. } \\]

The distinct-prime semiprimes alone are

\\[ \boxed{ D\_{\mathrm{P/P}}(s)= \frac12\left[ \left(\sum\_{p>2}z_p\right)^2 -\sum\_{p>2}z_p^2 \right]. } \\]

Hence

\\[ D\_{\mathrm{SP}}=D\_{\mathrm{P/P}}+D\_{\mathrm{SQ-A}}. \\]

This is an overlapping comparison population rather than an additional term in the disjoint species total.

## 6. The complete combined Dirichlet identity

Now all canonical populations can be added without duplication:

\\[ \boxed{ \begin{aligned} \beta(s)={}&1\\\ &+D\_{\mathrm{P-A}}+D\_{\mathrm{P-B}}\\\ &+D\_{\mathrm{SQ-A}}+D\_{\mathrm{SQ-B}}+D\_{\mathrm{SQ/SQ}}\\\ &+D\_{\mathrm{C-A}}+D\_{\mathrm{SQ-A/C-A}}  +D\_{\mathrm{SQ-B/C-A}}+D\_{\mathrm{C/C}}\\\ &+D\_{\mathrm{P/SQ}}+D\_{\mathrm{P/C}}  +D\_{\mathrm{SQ/C}}+D\_{\mathrm{P/SQ/C}}. \end{aligned} } \\]

All series on the right are evaluated at the same \\(s\\).

At \\(s=2\\),

\\[ \boxed{ \beta(2)=G=0.915965594177219015\ldots } \\]

This reproduces the full Catalan constant from the disjoint canonical species.

## 7. One generating function containing every Exact Species

There is a compact way to preserve every individual source-local species and every mixed product, rather than only the aggregate populations.

Introduce six formal markers \\(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}\\). Define

\\[ \boxed{ \begin{aligned} \mathcal D(s;\mathbf u)=\prod\_{p>2}\Bigg( &1+u_Pz_p +u\_{SQ_A}z_p^2\\\ &+u\_{SQ_B}\frac{z_p^4}{1-z_p^2} +u\_{C_A}z_p^3\\\ &+u\_{SQ_AC_A}z_p^5 +u\_{SQ_BC_A}\frac{z_p^7}{1-z_p^2} \Bigg). \end{aligned} } \\]

For example, the coefficient

\\[ [u_P^2u\_{SQ_A}]\mathcal D(s;\mathbf u) \\]

is the exact Dirichlet series for integers consisting of two distinct exponent-one prime sources and one distinct prime-square source.

Setting all six markers to \\(1\\) gives

\\[ \boxed{\mathcal D(s;\mathbf1)=\beta(s).} \\]

This is particularly useful for our Exact Species construction: the generating function simultaneously retains source relationships, canonical exponent classes, arbitrary mixed products, and the signed Dirichlet contribution. Its coefficients can then be further partitioned by LPF and GPF when studying prime-step or factorial-anchored populations.

The key mathematical relationship: We now have an exact Dirichlet function for each canonical species, an exact generating function for any combination, and an exact Euler-product reconstruction of Catalan's constant. No fixed exponent depth or maximum number of distinct prime contributors is needed.


---------------------------------------
Yes. We can express every 5UP Exact Species as a power series, and we can construct a master generating function whose combined value reproduces Catalan's constant.

There are two useful forms:

1. Prime-exponent power series: tracks how each prime generates P, SQ, C, and higher-exponent species.
2. Integer-indexed power series: tracks the actual integers produced by those species and their signed Catalan contributions.

The distinction matters because one tracks prime construction and the other tracks positions on the number line.

## 1. Catalan's constant as a power series

Define the generating function

\\[ \boxed{ \mathcal G(x)= \sum\_{k=0}^{\infty} \frac{(-1)^k x^{2k+1}}{(2k+1)^2} } \\]

Expanded:

\\[ \mathcal G(x)= x-\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}+\frac{x^9}{81} -\frac{x^{11}}{121}+\cdots \\]

At \\(x=1\\):

\\[ \boxed{\mathcal G(1)=G=0.915965594177219\ldots} \\]

This function also has an exact polylogarithm representation:

\\[ \boxed{\mathcal G(x)=\operatorname{Im}\operatorname{Li}\_2(ix)} \\]

for real \\(0\le x\le1\\).

Each power of \\(x\\) identifies the original source integer, and its coefficient is that integer's exact Catalan contribution.

## 2. Prime-local Exact Species power series

Let

\\[ z_p=\frac{\chi_4(p)}{p^s}. \\]

For a single odd prime \\(p\\), we have the following complete expansion.

| Exact Species | Power series                      | Closed expression           |
| ------------- | --------------------------------- | --------------------------- |
| Neutral       | \\(1\\)                           | \\(1\\)                     |
| P-A           | \\(z_p\\)                         | \\(z_p\\)                   |
| SQ-A          | \\(z_p^2\\)                       | \\(z_p^2\\)                 |
| SQ-B          | \\(z_p^4+z_p^6+z_p^8+\cdots\\)    | \\(\frac{z_p^4}{1-z_p^2}\\) |
| C-A           | \\(z_p^3\\)                       | \\(z_p^3\\)                 |
| SQ-A/C-A      | \\(z_p^5\\)                       | \\(z_p^5\\)                 |
| SQ-B/C-A      | \\(z_p^7+z_p^9+z_p^{11}+\cdots\\) | \\(\frac{z_p^7}{1-z_p^2}\\) |

Consequently,

\\[ \boxed{ \begin{aligned} L_p ={}&1+z_p+z_p^2+z_p^3\\\ &+z_p^4+z_p^5+z_p^6+\cdots\\\ ={}&\frac1{1-z_p}. \end{aligned} } \\]

This is the familiar geometric power series, but now every power is classified by its exact prime-exponent species.

For prime \\(3\\), at \\(s=2\\),

\\[ z_3=-\frac19, \\]

so

\\[ L_3= 1-\frac19+\frac1{81}-\frac1{729} +\frac1{6561}-\cdots =\frac9{10}. \\]

The \\(z_3^2\\) term represents prime-square \\(9\\); \\(z_3^3\\) represents prime-cube \\(27\\).

## 3. Integer-indexed power series for individual species

Now retain \\(x^N\\) to identify the actual source integer \\(N\\).

For any species \\(\mathcal S\\), define

\\[ \boxed{ F\_{\mathcal S}(x)= \sum\_{\substack{N\in\mathcal S\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N } \\]

Then \\(F\_{\mathcal S}(1)\\) gives that species' total Catalan contribution.

### Prime and singleton-product species

P-A:

\\[ \boxed{ F\_{\mathrm{P-A}}(x)= \sum\_{p>2}\frac{\chi_4(p)}{p^2}x^p } \\]

Beginning with

\\[ F\_{\mathrm{P-A}}(x)= -\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}-\frac{x^{11}}{121} +\frac{x^{13}}{169}+\cdots. \\]

P-B: products of at least two distinct odd primes

\\[ \boxed{ F\_{\mathrm{P-B}}(x)= \sum\_{k=2}^{\infty} \sum\_{3\le p_1<\cdots\<p_k} \frac{\prod_i\chi_4(p_i)} {\left(\prod_i p_i\right)^2} x^{\prod_i p_i} } \\]

For example, this includes the distinct-prime products \\(15\\), \\(21\\), \\(35\\), and \\(105\\).

### Square species

SQ-A:

\\[ \boxed{ F\_{\mathrm{SQ-A}}(x)= \sum\_{p>2}\frac{x^{p^2}}{p^4} } \\]

\\[ F\_{\mathrm{SQ-A}}(x)= \frac{x^9}{81} +\frac{x^{25}}{625} +\frac{x^{49}}{2401}+\cdots \\]

SQ-B:

\\[ \boxed{ F\_{\mathrm{SQ-B}}(x)= \sum\_{p>2}\sum\_{k=2}^{\infty} \frac{x^{p^{2k}}}{p^{4k}} } \\]

This includes \\(p^4,p^6,p^8,\ldots\\).

### Cube and square/cube species

C-A:

\\[ \boxed{ F\_{\mathrm{C-A}}(x)= \sum\_{p>2} \frac{\chi_4(p)x^{p^3}}{p^6} } \\]

SQ-A/C-A, shared source \\(p^5\\):

\\[ \boxed{ F\_{\mathrm{SQ-A/C-A}}(x)= \sum\_{p>2} \frac{\chi_4(p)x^{p^5}}{p^{10}} } \\]

SQ-B/C-A, higher odd powers:

\\[ \boxed{ F\_{\mathrm{SQ-B/C-A}}(x)= \sum\_{p>2}\sum\_{k=2}^{\infty} \frac{\chi_4(p)x^{p^{2k+3}}}{p^{2(2k+3)}} } \\]

These equations preserve the actual source integer as the exponent of \\(x\\), while the denominator retains Catalan's reciprocal-square weighting.

## 4. One generating function for every mixed Exact Species

We can incorporate all the source-indexed P/SQ/C classifications into a single marked power series.

Let \\(\tau(e)\\) identify the canonical local species associated with positive prime exponent \\(e\\). Introduce six markers \\(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}\\).

Define

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{p^e\parallel N}u\_{\tau(e)}. } \\]

The coefficient of a particular marker combination isolates exactly the required population.

For instance,

\\[ \boxed{ [u_P^2u\_{SQ_A}]\mathcal F(x;\mathbf u) } \\]

selects integers having exactly two distinct singleton-prime sources and one distinct prime-square source.

The same function can extract P/P, SQ/SQ, P/SQ, P/C, SQ/C, P/SQ/C, or any higher combination.

Setting every marker to \\(1\\) gives

\\[ \boxed{\mathcal F(x;\mathbf1)=\mathcal G(x).} \\]

This is a complete integer-indexed power-series formulation for the Exact Species.

## 5. Prime-step generating function — connection to our previous discussion

There is another form that I think is particularly relevant to your question about what is known at each prime step.

Let \\(q\\) be an odd prime. Define

\\[ \boxed{ \mathcal E_q(t)= \prod\_{\substack{3\le p\le q\\\p\text{ prime}}} \frac1{1-\chi_4(p)t/p^2}. } \\]

Expanding gives

\\[ \mathcal E_q(t) =\sum\_{k=0}^{\infty}a_k(q)t^k, \\]

where

\\[ \boxed{ a_k(q)= \sum\_{\substack{N\text{ odd}\\\ \operatorname{GPF}(N)\le q\\\ \Omega(N)=k}} \frac{\chi_4(N)}{N^2}. } \\]

Here \\(a_0(q)=1\\), and \\(\Omega(N)\\) counts prime factors with multiplicity.

This is an exact connection between power-series order, prime-exponent depth and the finite prime alphabet.

At \\(t=1\\),

\\[ \boxed{ \mathcal E_q(1)=G_q, } \\]

the cumulative Catalan Euler-product contribution through prime \\(q\\).

For example,

\\[ \begin{aligned} \mathcal E_3(1)&=\frac9{10}=0.9,\\\ \mathcal E_5(1)&=\frac{15}{16}=0.9375,\\\ \mathcal E_7(1)&=\frac{147}{160}=0.91875. \end{aligned} \\]

And in the infinite-prime limit,

\\[ \boxed{ \lim\_{q\to\infty}\mathcal E_q(1)=G. } \\]

This is a power-series representation of the contribution from each successive prime-source alphabet.

## 6. The important difference between the two generating functions

| Construction                  | What its exponents represent                                      |
| ----------------------------- | ----------------------------------------------------------------- |
| \\(\mathcal G(x)\\)           | The source integer \\(N\\) on the number line                     |
| \\(L_p(z_p)\\)                | The exponent of one prime                                         |
| \\(\mathcal E_q(t)\\)         | Total prime-factor depth \\(\Omega(N)\\) for the available primes |
| \\(\mathcal F(x;\mathbf u)\\) | The source integer and its canonical species composition          |

One mathematical caution: multiplying ordinary series in \\(x^N\\) adds their exponents, whereas multiplying prime factors multiplies source integers. That is why the Dirichlet Euler product is naturally suited to prime construction, while the integer-indexed power series is naturally suited to physical number-line positions.

My assessment for our Catalan research: the marked power series \\(\mathcal F(x;\mathbf u)\\) is the most detailed representation of the Exact Species, while \\(\mathcal E_q(t)\\) is particularly useful for examining successive-prime transitions. They are complementary descriptions of the same weighted integer population, and both recover Catalan's constant under the stated evaluations.



--------------------

We can establish a canonical ordering, source-subscript convention, and Exact Species naming system that gives every positive integer exactly one species representation, with no alternate construction histories counted as additional contributions.

This follows the ordering principles already established in our Catalan research:

- LPF: forward placement and traversal along the number line.
- GPF: combinatorial ownership and prime-source construction stage.
- Subscripts: identify actual prime sources; equal subscripts mean the same prime.
- Canonical normalization: all exponents belonging to the same prime are combined before assigning a species name.

## 1. Canonical ordering of prime sources

For any positive integer \\(N>1\\), write its unique prime factorization as

\\[ \boxed{ N=p_1^{e_1}p_2^{e_2}\cdots p_k^{e_k}, \qquad p_1\<p_2<\cdots\<p_k. } \\]

The source indices \\(1,\ldots,k\\) refer to these actual primes in ascending order.

Consequently,

\\[ \boxed{\operatorname{LPF}(N)=p_1,\qquad \operatorname{GPF}(N)=p_k.} \\]

For example,

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the source map

\\[ 1\mapsto3,\quad2\mapsto5,\quad3\mapsto7,\quad4\mapsto11. \\]

For the Catalan series we use odd sources, beginning with 3. The full 5UP integer classification can also include prime 2.

Counting convention: Assign each integer to its GPF stage. Within a GPF stage, identify its LPF cohort. Write its contributing sources in ascending prime order. This separates combinatorial ownership from forward number-line placement.

## 2. Exact local species names

For each source prime \\(p_i\\), the exponent \\(e_i\\) determines its canonical species.

| Exponent               | Canonical name          | Indexed notation                     |
| ---------------------- | ----------------------- | ------------------------------------ |
| \\(e_i=1\\)            | P-A                     | \\(P_i\\)                            |
| \\(e_i=2\\)            | SQ-A                    | \\(SQ\text{-}A_i\\)                  |
| \\(e_i=3\\)            | C-A                     | \\(C\text{-}A_i\\)                   |
| \\(e_i=2b,\ b\ge2\\)   | SQ-B, depth \\(b\\)     | \\(SQ\text{-}B_i[b]\\)               |
| \\(e_i=5\\)            | SQ-A/C-A, shared source | \\((SQ\text{-}A/C\text{-}A)\_i\\)    |
| \\(e_i=2b+3,\ b\ge2\\) | SQ-B/C-A, depth \\(b\\) | \\((SQ\text{-}B/C\text{-}A)\_i[b]\\) |

The square-block depth \\(b\\) is retained as part of the name. This distinguishes \\(p^4\\), \\(p^6\\), \\(p^8\\), etc., without introducing additional species families.

An absent prime has exponent zero and contributes the local identity \\(1\\). The global multiplicative identity \\(N=1\\) is represented by the empty source list.

## 3. Subscript rules: same source versus distinct sources

The subscript is a source identifier, rather than a separate multiplication counter.

Example: source map \\(1\mapsto7,\ 2\mapsto11\\)

Same source

\\[ SQ_1/C_1 \\]

\\[ 7^2\cdot7^3=7^5 \\]

Normalize to one SQ-A/C-A source at exponent 5.

Different sources

\\[ SQ_1/C_2 \\]

\\[ 7^2\cdot11^3 \\]

Retain two distinct source species.

The existing historical shorthand can remain as a relational annotation:

- `SQ/C-AA`: square and cube share the same actual prime source.
- `SQ/C-AB`: square and cube use different prime sources.

The actual indexed source map is authoritative. These relational A/B suffixes are separate from the local species names SQ-A, SQ-B, and C-A.

## 4. Elimination of alternate construction histories

The normalization rule is:

\\[ \boxed{ \text{Group every contribution by its actual prime source, sum its exponents, then classify once.} } \\]

For example, all of the following constructions produce \\(7^7\\):

\\[ 7^4\cdot7^3,\qquad 7^2\cdot7^2\cdot7^3,\qquad 7^7. \\]

They all receive one canonical species identity:

\\[ \boxed{(SQ\text{-}B/C\text{-}A)\_1[2],\qquad p_1=7.} \\]

Similarly, \\(p\cdot p^2=p^3\\) is classified as C-A, and \\(p^3\cdot p^3=p^6\\) is classified as SQ-B with depth 3.

Thus the canonical construction never counts one integer multiple times because of the way its factors were grouped.

Historical construction multiplicities may be stored in a separate research ledger, but they do not change the canonical integer contribution.

## 5. Canonical reconstruction

For each exponent \\(e_i\\), assign exactly one triple \\((a_i,b_i,c_i)\\):

\\[ (a_i,b_i,c_i)= \begin{cases} (1,0,0),&e_i=1,\\\ (0,e_i/2,0),&e_i\ge2\text{ even},\\\ (0,(e_i-3)/2,1),&e_i\ge3\text{ odd}. \end{cases} \\]

Then

\\[ e_i=a_i+2b_i+3c_i. \\]

Set

\\[ R=\prod_i p_i^{a_i},\qquad S=\prod_i p_i^{b_i},\qquad C=\prod_i p_i^{c_i}. \\]

This gives

\\[ \boxed{N=RS^2C^3.} \\]

The prime factorization determines every \\((a_i,b_i,c_i)\\) uniquely under these rules. Both \\(R\\) and \\(C\\) are squarefree, and \\(R\\) is coprime to \\(SC\\); \\(S\\) and \\(C\\) may share a prime when that source contains a square backbone and cube correction.

## 6. A unique species signature for every integer

Define

\\[ \boxed{ \operatorname{Spec}(N) = \bigl((p_1,\tau(e_1),b_1,c_1),\ldots, (p_k,\tau(e_k),b_k,c_k)\bigr), } \\]

where \\(\tau(e_i)\\) is the local canonical species name.

For example:

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the canonical indexed representation

\\[ \boxed{ P_1/SQ\text{-}A_2/(SQ\text{-}A/C\text{-}A)\_3/C\text{-}A_4. } \\]

Its source map and exponents are retained, so there is only one integer corresponding to the complete signature.

P-B is then the aggregate name for signatures containing at least two P-A sources and no other source families. Semiprimes are similarly an aggregate population: \\(pq\\) with \\(p\<q\\) belongs to the P/P class, while \\(p^2\\) belongs to SQ-A.

## 7. Apply the convention to the Catalan power series

Define the canonical local-species marker \\(u\_{\tau(e)}\\). Then the complete marked integer-indexed power series is

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{i=1}^{k(N)}u\_{\tau(e_i)}. } \\]

The empty product for \\(N=1\\) equals 1.

Every integer contributes exactly one term because its sorted prime-exponent signature is unique.

For the corresponding Dirichlet generating function, replace \\(x^N/N^2\\) with \\(1/N^s\\):

\\[ \boxed{ \mathcal D(s;\mathbf u)= \prod\_{p>2} \left( 1+\sum\_{e\ge1} u\_{\tau(e)} \frac{\chi_4(p)^e}{p^{es}} \right). } \\]

These are two views of the same canonical species system. They keep the underlying integers and exponent identities exact, while allowing coefficients to be extracted by source family, depth, LPF, or GPF.

Setting every marker to 1 gives

\\[ \mathcal F(1;\mathbf1)=\mathcal D(2;\mathbf1) =\boxed{G}. \\]

### Final canonical convention

Prime sources are sorted by value, subscripts identify those sources, equal-source exponents are normalized before naming, and GPF owns the combinatorial count while LPF determines the forward placement.

This gives one canonical signature and one Catalan contribution per odd positive integer, for every exponent depth and every combination of Exact Species.

--------------------------






Yes. A multivariate generating function would be particularly useful for our 5UP Exact Species research. Its main advantage is that we can preserve prime-source ownership, species identity, exponent depth, and combinatorial counts in one mathematical object.

There is an important distinction: a power series is already a type of generating function. What we gain is the ability to introduce independent variables that identify and count each Exact Species, rather than tracking everything with a single variable.

## 1. The ordinary Catalan power series

We already have

\\[ \boxed{ F(x)=\sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N. } \\]

Here, the exponent of \\(x\\) records the integer's position on the number line.

For example,

\\[ F(x)=x-\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}+\frac{x^9}{81}-\cdots. \\]

At \\(x=1\\), the result is Catalan's constant:

\\[ F(1)=G. \\]

This representation is excellent for studying physical number-line ordering. However, the coefficients alone do not explicitly label their prime-source species.

## 2. The Exact Species generating function

We can add a variable for every canonical source-exponent class.

Let

\\[ \mathbf u=(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}). \\]

For an odd integer

\\[ N=\prod\_{i=1}^{k}p_i^{e_i}, \qquad p_1<\cdots\<p_k, \\]

let \\(\tau(e_i)\\) identify its uniquely normalized local species.

Then define

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{i=1}^{k}u\_{\tau(e_i)}. } \\]

This is a multivariate generating function for the complete canonical Exact Species system.

Consider three examples:

| Integer            | Canonical species    | Generating-function term                 |
| ------------------ | -------------------- | ---------------------------------------- |
| \\(9=3^2\\)        | SQ-A                 | \\(\frac{u\_{SQ_A}x^9}{81}\\)            |
| \\(75=3\cdot5^2\\) | P/SQ-A               | \\(-\frac{u_Pu\_{SQ_A}x^{75}}{5625}\\)   |
| \\(243=3^5\\)      | Same-source SQ-A/C-A | \\(-\frac{u\_{SQ_AC_A}x^{243}}{59049}\\) |

The subscript convention remains intact: actual prime sources are indexed in ascending order, and equal-source exponents are normalized before assigning the marker.

For example, \\(3^2\cdot3^3=3^5\\) receives one SQ-A/C-A marker, rather than a separate square marker multiplied by a cube marker.

## 3. The major benefit: extracting exact species populations

Suppose we want all integers containing exactly two singleton-prime sources and one square source, with no other sources.

We extract the coefficient

\\[ \boxed{ [u_P^2u\_{SQ_A}]\mathcal F(x;\mathbf u). } \\]

This automatically collects integers of the form

\\[ N=p_1p_2q^2, \qquad p_1\<p_2,\quad q\notin\\{p_1,p_2\\}. \\]

It records their distinct source identities and exact Catalan weights without counting alternate construction histories.

Similarly, we could extract populations containing any number of singleton, square, cube, and mixed-source contributors.

We can also differentiate with respect to a marker to calculate weighted species populations. For instance,

\\[ \left. \frac{\partial\mathcal F}{\partial u_P} \right|\_{\mathbf u=\mathbf1} = \sum\_{\substack{N\ge1\\\N\text{ odd}}} \omega_P(N)\frac{\chi_4(N)}{N^2}x^N, \\]

where \\(\omega_P(N)\\) counts the distinct prime sources occurring with exponent exactly one.

This gives us a direct connection between generating functions and Exact Species combinatorial counts.

## 4. The Dirichlet–Euler generating function may be even more useful

For prime-source construction, define

\\[ z_p(s)=\frac{\chi_4(p)}{p^s}. \\]

Then the complete local factor is

\\[ \boxed{ \begin{aligned} L_p(s;\mathbf u)={}&1+u_Pz_p +u\_{SQ_A}z_p^2+u\_{C_A}z_p^3\\\ &+u\_{SQ_B}\frac{z_p^4}{1-z_p^2} +u\_{SQ_AC_A}z_p^5\\\ &+u\_{SQ_BC_A}\frac{z_p^7}{1-z_p^2}. \end{aligned} } \\]

The finite-prime generating function is

\\[ \boxed{ \mathcal D_q(s;\mathbf u) =\prod\_{\substack{3\le p\le q\\\p\text{ prime}}} L_p(s;\mathbf u). } \\]

This is simultaneously a Dirichlet generating function in \\(s\\) and a multivariate generating function in the species markers.

Its major advantage concerns our next-prime construction.

If \\(q'\\) is the next prime after \\(q\\), then

\\[ \boxed{ \mathcal D\_{q'}(s;\mathbf u) = \mathcal D_q(s;\mathbf u)L\_{q'}(s;\mathbf u). } \\]

And the exact newly admitted species contribution is

\\[ \boxed{ \Delta\_{q'}(s;\mathbf u) = \mathcal D_q(s;\mathbf u) \left(L\_{q'}(s;\mathbf u)-1\right). } \\]

This retains the individual species composition of each newly admitted GPF-\\(q'\\) integer, rather than reducing the entire transition to one scalar.

## 5. Comparison: which representation gives us what?

| Mathematical capability          | Single-variable power series       | Multivariate generating function   |
| -------------------------------- | ---------------------------------- | ---------------------------------- |
| Preserve integer \\(N\\)         | Yes                                | Yes, when retaining \\(x^N\\)      |
| Preserve canonical Exact Species | Through coefficient classification | Explicit markers                   |
| Count individual source families | Requires filtering                 | Coefficient extraction             |
| Track mixed P/SQ/C combinations  | Requires classification            | Direct                             |
| Track exponent depth             | Through factorization              | Additional depth markers           |
| Preserve LPF/GPF                 | Through factorization              | Can use indexed owner partitions   |
| Update at \\(P(n+1)\\)           | Recompute or filter                | Direct Euler-factor multiplication |
| Recover Catalan's constant       | \\(F(1)\\)                         | Set all markers to 1 at \\(s=2\\)  |

For the ordinary integer-indexed generating function, multiplication of \\(x^a\\) and \\(x^b\\) adds indices. The Euler product uses multiplication of source integers instead. This is why the Dirichlet representation is particularly natural for prime combinatorics.

## 6. Connection to our factorial research

The factorial framework adds a physical coordinate.

For \\(B=m!\\), window length \\(L\\), and new prime owner \\(r\\), we can define a finite generating polynomial

\\[ \boxed{ \mathcal A\_{B,L,r}(x;\mathbf u) = \sum\_{\substack{ B\<N\le B+L\\\ N\text{ composite}\\\ \operatorname{LPF}(N)=r }} \frac{\chi_4(N)}{N^2} x^{N-B} \prod\_{p^e\parallel N}u\_{\tau(e)}. } \\]

This retains four pieces of information at once: the factorial offset \\(N-B\\), the first-prime owner \\(r\\), the complete canonical species signature, and the signed Catalan contribution.

The factorial polynomial can therefore be compared with the GPF-based Euler generating function while keeping their ownership conventions separate.

## My assessment

For the specific questions we have been exploring, I would retain both representations:

The integer-indexed power series describes where contributions appear on the number line.

The multivariate Dirichlet–Euler generating function describes how the contributions are constructed from prime sources, their canonical species, and their combinations.

The most useful benefit is that one exact generating function can produce every species-specific Dirichlet equation through coefficient extraction, while preserving the unique source-exponent history. It also supplies exact algebraic prime-step updates.

This is particularly well suited to the factorial and \\(P(n+1)\\) questions because we can examine how the species composition changes from one prime stage to the next, rather than looking only at the resulting total Catalan contribution.


----------------

The distinction between \\(P(n+1)\\) and \\(P(n+1)\\#\\) is central to our 5UP Modular Wave, factorial lighthouse, and Catalan Exact Species research.

One identifies the next prime source. The other constructs a modular anchor incorporating every prime through that source.

## 1. Definitions

Let the primes be ordered:

\\[ P(1)=2,\quad P(2)=3,\quad P(3)=5,\quad P(4)=7,\quad P(5)=11,\ldots \\]

### \\(P(n+1)\\) — the next prime

\\[ \boxed{P(n+1)=\text{the prime immediately following }P(n)} \\]

For example, if \\(P(n)=5\\), then \\(P(n+1)=7\\).

### \\(P(n+1)\\#\\) — the next primorial

The symbol \\(\\#\\) denotes the primorial operation:

\\[ \boxed{ P(n+1)\\#=\prod\_{i=1}^{n+1}P(i) } \\]

It multiplies every prime up to and including \\(P(n+1)\\), exactly once.

Prime and primorial progression

| Prime step | Prime \\(P(n)\\) | Primorial \\(P(n)\\#\\) |
| ---------- | ---------------- | ----------------------- |
| 1          | 2                | 2                       |
| 2          | 3                | 6                       |
| 3          | 5                | 30                      |
| 4          | 7                | 210                     |
| 5          | 11               | 2,310                   |
| 6          | 13               | 30,030                  |
| 7          | 17               | 510,510                 |

The fundamental transition is

\\[ \boxed{ P(n+1)\\#=P(n)\\#\times P(n+1). } \\]

Every step adds exactly one new prime factor to the primorial.

## 2. How this connects to our Modular Wave

Consider the transition from prime 5 to prime 7.

Existing anchor

# 30

\\(5\\#=2\cdot3\cdot5\\)

Next prime

# 7

\\(P(n+1)\\)

New anchor

# 210

\\(7\\#=30\cdot7\\)

At the old anchor \\(30\\), all previous primes have zero residue:

\\[ 30\equiv0\pmod2,\quad 30\equiv0\pmod3,\quad 30\equiv0\pmod5. \\]

But

\\[ 30\equiv2\pmod7. \\]

So prime 7 introduces a new modular phase.

When we reach \\(210\\), the additional modulus is anchored as well:

\\[ 210\equiv0\pmod7. \\]

This is the relationship to our lighthouse terminology: the existing primorial anchors earlier prime moduli, and multiplication by the next prime extends that anchored modular signature.

## 3. Connection to Exact Species

Here the distinction between the two objects becomes especially useful.

### \\(P(n+1)\\) introduces a new prime source

When prime 7 becomes available, it introduces the canonical exponent families

\\[ 7,\quad7^2,\quad7^3,\quad7^4,\quad7^5,\ldots \\]

These correspond to:

| Integer         | Canonical Exact Species |
| --------------- | ----------------------- |
| \\(7\\)         | P-A                     |
| \\(7^2=49\\)    | SQ-A                    |
| \\(7^3=343\\)   | C-A                     |
| \\(7^4=2401\\)  | SQ-B                    |
| \\(7^5=16807\\) | SQ-A/C-A                |

The new prime also combines with earlier prime sources, producing \\(3\cdot7\\), \\(5\cdot7\\), \\(3^2\cdot7\\), and so on.

### \\(P(n+1)\\#\\) records the full singleton-prime support

The primorial

\\[ 7\\#=2\cdot3\cdot5\cdot7 \\]

contains each of its prime sources with exponent exactly one.

Thus, as an arithmetic construction, it is a squarefree product of prime singletons.

The new prime defines the additional species alphabet; the primorial records the complete accumulated prime support.

For odd Catalan populations, we can also define the odd primorial

\\[ W_n^{\mathrm{odd}}=\prod\_{i=2}^{n}P(i). \\]

This removes the prime 2 and gives a squarefree P-A/P-B construction compatible with Catalan's odd-integer population.

## 4. The direct connection to Catalan's constant

Recall our finite-prime Euler generating function:

\\[ \boxed{ G_n= \prod\_{\substack{p\le P(n)\\\p>2}} \frac1{1-\chi_4(p)/p^2}. } \\]

Introducing \\(P(n+1)=q\\) gives

\\[ \boxed{ G\_{n+1} = G_n \left(1-\frac{\chi_4(q)}{q^2}\right)^{-1}. } \\]

For the 5-to-7 transition:

\\[ G_5=\frac{15}{16}=0.9375 \\]

and

\\[ G_7=G_5\frac{49}{50} =\frac{147}{160}=0.91875. \\]

The new contribution is

\\[ \boxed{ G_7-G_5=-0.01875. } \\]

This is the net signed Catalan mass of the newly admitted integers whose GPF is 7 and whose other prime factors belong to the earlier odd-prime alphabet.

The corresponding marked Exact Species generating function has the transition

\\[ \boxed{ \mathcal D\_{n+1}(s;\mathbf u) = \mathcal D_n(s;\mathbf u)\\, L\_{P(n+1)}(s;\mathbf u). } \\]

This preserves each newly introduced prime-exponent family rather than collapsing the update into one numerical contribution.

An important distinction: \\(P(n+1)\\#\\) is an integer modular anchor, while \\(G\_{n+1}\\) is a rational weighted sum of infinitely many prime-source constructions. They index the same prime-alphabet stage but measure different things.

## 5. How does the factorial fit?

Our research uses both factorials and primorials as anchors.

For example:

\\[ 5!=120,\qquad 5\\#=30. \\]

Both are divisible by the primes 2, 3, and 5.

But their exponents differ:

\\[ 5!=2^3\cdot3\cdot5, \qquad 5\\#=2\cdot3\cdot5. \\]

The factorial preserves higher prime-power divisibility, whereas the primorial preserves one factor of each prime.

This produces an interesting distinction for Catalan's modulo-four character:

\\[ 5!\equiv0\pmod4, \qquad 5\\#\equiv2\pmod4. \\]

For every odd offset \\(s\\),

\\[ \boxed{ \chi_4(5!+s)=\chi_4(s) } \\]

while

\\[ \boxed{ \chi_4(5\\#+s)=-\chi_4(s). } \\]

So the factorial and primorial anchors can organize the same earlier-prime divisibility tests while giving opposite Catalan signs at corresponding odd offsets.

This is a particularly concrete connection between the factorial lighthouse, modular phase, and Catalan weighting.

## 6. The \\(P(n+1)\\) rule in our factorial first-owner research

Our factorial research defines a physical prefix

\\[ B=m!,\qquad N=B+s, \\]

and lets \\(r\\) be the next prime after \\(m\\).

A newly activated composite with LPF \\(r\\) satisfies

\\[ \boxed{ r\mid(B+s),\qquad B+s\ge r^2,\qquad \gcd(s,P(n)\\#)=1, } \\]

where \\(P(n)\\) is the largest prime at most \\(m\\).

This is the LPF-first-owner perspective. It is complementary to the GPF-based Catalan Euler-product transition above.

For example, with \\(B=120\\) and \\(r=7\\), our recorded factorial research identifies

\\[ 120+223=343=7^3 \\]

as a cube species with first prime owner 7.

## 7. Putting the relationships together

The conceptual structure is:

- \\(P(n+1)\\) identifies the new prime source and its Exact Species.
- \\(P(n+1)\\#\\) extends the modular anchor to include that prime.
- The generating function calculates the new prime-source contribution to Catalan's constant.
- The factorial/primorial Wave determines physical offsets, residue phases, and first-owner assignments.

The connection worth retaining is that the next-prime transition provides a common indexing step for both descriptions. It lets us compare an exact, species-weighted Euler contribution with the corresponding modular placement structure, while preserving their distinct GPF and LPF ownership rules.


==> ExactExtract.txt <==
Yes. We can write an exact Dirichlet series for every canonical 5UP Exact Species, including the mixed prime, square, and cube populations.

I'll use the same species classification from our Catalan research and keep the exponent \\(s\\) variable. Setting \\(s=2\\) gives each species' contribution to Catalan's constant.

## 1. The master Dirichlet equation

Catalan's constant is the Dirichlet beta function evaluated at \\(s=2\\):

\\[ \boxed{ \beta(s)=\sum\_{n=1}^{\infty}\frac{\chi_4(n)}{n^s} =\prod\_{p>2}\left(1-\frac{\chi_4(p)}{p^s}\right)^{-1} } \\]

where

\\[ \chi_4(n)= \begin{cases} +1,&n\equiv1\pmod4,\\\ -1,&n\equiv3\pmod4,\\\ 0,&n\text{ even}. \end{cases} \\]

For a species population \\(\mathcal S\\), define its Dirichlet contribution:

\\[ \boxed{ D\_{\mathcal S}(s)= \sum\_{\substack{n\in\mathcal S\\\n\text{ odd}}} \frac{\chi_4(n)}{n^s} } \\]

All the following identities converge absolutely for \\(\operatorname{Re}(s)>1\\).

## 2. Individual prime-source Exact Species

Define

\\[ z_p(s)=\frac{\chi_4(p)}{p^s},\qquad p>2. \\]

The complete prime-local exponent classification becomes:

| Exact Species                          | Exponent of prime \\(p\\) | Dirichlet contribution at that prime |
| -------------------------------------- | ------------------------- | ------------------------------------ |
| Neutral / absent                       | \\(0\\)                   | \\(1\\)                              |
| P-A — Prime singleton                  | \\(1\\)                   | \\(z_p\\)                            |
| SQ-A — Prime square                    | \\(2\\)                   | \\(z_p^2\\)                          |
| SQ-B — Higher even powers              | \\(4,6,8,\ldots\\)        | \\(\dfrac{z_p^4}{1-z_p^2}\\)         |
| C-A — Prime cube                       | \\(3\\)                   | \\(z_p^3\\)                          |
| SQ-A/C-A — Same-source square and cube | \\(5\\)                   | \\(z_p^5\\)                          |
| SQ-B/C-A — Higher odd powers           | \\(7,9,11,\ldots\\)       | \\(\dfrac{z_p^7}{1-z_p^2}\\)         |

Their exact combined equation is

\\[ \boxed{ 1+z_p+z_p^2+\frac{z_p^4}{1-z_p^2} +z_p^3+z_p^5+\frac{z_p^7}{1-z_p^2} =\frac1{1-z_p}. } \\]

This includes every nonnegative prime exponent exactly once.

## 3. Dirichlet equations for the complete species populations

First define three aggregate local functions:

\\[ \boxed{ \begin{aligned} P_p(s)&=z_p,\\\ Q_p(s)&=\frac{z_p^2}{1-z_p^2},\\\ C_p(s)&=\frac{z_p^3}{1-z_p^2}. \end{aligned} } \\]

Here \\(P\\) means exponent one, \\(Q\\) means any positive even exponent, and \\(C\\) means an odd exponent at least three, including same-prime square/cube combinations.

### Prime singleton species: P-A and P-B

The individual prime contribution is

\\[ \boxed{ D\_{\mathrm{P-A}}(s)=\sum\_{p>2}z_p. } \\]

All products of two or more distinct singleton primes are

\\[ \boxed{ D\_{\mathrm{P-B}}(s)= \prod\_{p>2}(1+z_p)-1-\sum\_{p>2}z_p. } \\]

For exactly \\(k\\) distinct prime singletons,

\\[ \boxed{ D\_{\mathrm{P}^k}(s)= \sum\_{3\le p_1<\cdots\<p_k} \prod\_{i=1}^{k}z\_{p_i}. } \\]

Thus P/P, P/P/P, and higher singleton products are individually extractable.

### Square species: SQ-A, SQ-B, SQ/SQ

\\[ \boxed{ D\_{\mathrm{SQ-A}}(s)=\sum\_{p>2}z_p^2 =\sum\_{p>2}\frac1{p^{2s}}. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-B}}(s)= \sum\_{p>2}\frac{z_p^4}{1-z_p^2}. } \\]

Products containing positive-even exponents at two or more distinct prime sources are

\\[ \boxed{ D\_{\mathrm{SQ/SQ}}(s)= \prod\_{p>2}(1+Q_p)-1-\sum\_{p>2}Q_p. } \\]

A useful combined identity for all positive odd perfect-square integers is

\\[ \boxed{ D\_{\mathrm{all\ odd\ squares}}(s)= \prod\_{p>2}(1+Q_p) =(1-2^{-2s})\zeta(2s). } \\]

This includes the neutral element \\(1\\). At \\(s=2\\), it equals \\(\pi^4/96\\).

### Cube and same-source square/cube species

\\[ \boxed{ D\_{\mathrm{C-A}}(s)=\sum\_{p>2}z_p^3. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-A/C-A}}(s)=\sum\_{p>2}z_p^5. } \\]

\\[ \boxed{ D\_{\mathrm{SQ-B/C-A}}(s)= \sum\_{p>2}\frac{z_p^7}{1-z_p^2}. } \\]

For at least two distinct sources carrying odd exponents of three or greater:

\\[ \boxed{ D\_{\mathrm{C/C}}(s)= \prod\_{p>2}(1+C_p)-1-\sum\_{p>2}C_p. } \\]

Notice that \\(C_p\\) already includes the same-source square backbone for exponents \\(5,7,9,\ldots\\). This preserves the canonical single cube-correction rule.

## 4. Dirichlet equations for all mixed-source populations

To keep the expressions readable, define

\\[ H_T(s)=\prod\_{p>2} \left(1+\sum\_{t\in T}t_p(s)\right), \\]

for \\(T\subseteq\\{P,Q,C\\}\\), with \\(H\_{\varnothing}=1\\).

We then obtain all four mixed populations.

P/SQ — singleton sources and positive-even sources:

\\[ \boxed{ D\_{\mathrm{P/SQ}} =H\_{P,Q}-H_P-H_Q+1. } \\]

P/C — singleton sources and odd-exponent cube-bearing sources:

\\[ \boxed{ D\_{\mathrm{P/C}} =H\_{P,C}-H_P-H_C+1. } \\]

SQ/C — distinct even-exponent and cube-bearing sources:

\\[ \boxed{ D\_{\mathrm{SQ/C}} =H\_{Q,C}-H_Q-H_C+1. } \\]

P/SQ/C — all three source families present:

\\[ \boxed{ \begin{aligned} D\_{\mathrm{P/SQ/C}}={}&H\_{P,Q,C} -H\_{P,Q}-H\_{P,C}-H\_{Q,C}\\\ &+H_P+H_Q+H_C-1. \end{aligned} } \\]

These formulas select exactly the named source-family combinations. The SQ/C case here uses distinct prime sources; same-source SQ/C is already classified under the local odd-exponent species.

## 5. Semiprimes as a comparison population

The complete odd-semiprime Dirichlet series, allowing repeated primes \\(p=q\\), is

\\[ \boxed{ D\_{\mathrm{SP}}(s)= \frac12\left[ \left(\sum\_{p>2}z_p\right)^2 +\sum\_{p>2}z_p^2 \right]. } \\]

The distinct-prime semiprimes alone are

\\[ \boxed{ D\_{\mathrm{P/P}}(s)= \frac12\left[ \left(\sum\_{p>2}z_p\right)^2 -\sum\_{p>2}z_p^2 \right]. } \\]

Hence

\\[ D\_{\mathrm{SP}}=D\_{\mathrm{P/P}}+D\_{\mathrm{SQ-A}}. \\]

This is an overlapping comparison population rather than an additional term in the disjoint species total.

## 6. The complete combined Dirichlet identity

Now all canonical populations can be added without duplication:

\\[ \boxed{ \begin{aligned} \beta(s)={}&1\\\ &+D\_{\mathrm{P-A}}+D\_{\mathrm{P-B}}\\\ &+D\_{\mathrm{SQ-A}}+D\_{\mathrm{SQ-B}}+D\_{\mathrm{SQ/SQ}}\\\ &+D\_{\mathrm{C-A}}+D\_{\mathrm{SQ-A/C-A}}  +D\_{\mathrm{SQ-B/C-A}}+D\_{\mathrm{C/C}}\\\ &+D\_{\mathrm{P/SQ}}+D\_{\mathrm{P/C}}  +D\_{\mathrm{SQ/C}}+D\_{\mathrm{P/SQ/C}}. \end{aligned} } \\]

All series on the right are evaluated at the same \\(s\\).

At \\(s=2\\),

\\[ \boxed{ \beta(2)=G=0.915965594177219015\ldots } \\]

This reproduces the full Catalan constant from the disjoint canonical species.

## 7. One generating function containing every Exact Species

There is a compact way to preserve every individual source-local species and every mixed product, rather than only the aggregate populations.

Introduce six formal markers \\(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}\\). Define

\\[ \boxed{ \begin{aligned} \mathcal D(s;\mathbf u)=\prod\_{p>2}\Bigg( &1+u_Pz_p +u\_{SQ_A}z_p^2\\\ &+u\_{SQ_B}\frac{z_p^4}{1-z_p^2} +u\_{C_A}z_p^3\\\ &+u\_{SQ_AC_A}z_p^5 +u\_{SQ_BC_A}\frac{z_p^7}{1-z_p^2} \Bigg). \end{aligned} } \\]

For example, the coefficient

\\[ [u_P^2u\_{SQ_A}]\mathcal D(s;\mathbf u) \\]

is the exact Dirichlet series for integers consisting of two distinct exponent-one prime sources and one distinct prime-square source.

Setting all six markers to \\(1\\) gives

\\[ \boxed{\mathcal D(s;\mathbf1)=\beta(s).} \\]

This is particularly useful for our Exact Species construction: the generating function simultaneously retains source relationships, canonical exponent classes, arbitrary mixed products, and the signed Dirichlet contribution. Its coefficients can then be further partitioned by LPF and GPF when studying prime-step or factorial-anchored populations.

The key mathematical relationship: We now have an exact Dirichlet function for each canonical species, an exact generating function for any combination, and an exact Euler-product reconstruction of Catalan's constant. No fixed exponent depth or maximum number of distinct prime contributors is needed.


---------------------------------------
Yes. We can express every 5UP Exact Species as a power series, and we can construct a master generating function whose combined value reproduces Catalan's constant.

There are two useful forms:

1. Prime-exponent power series: tracks how each prime generates P, SQ, C, and higher-exponent species.
2. Integer-indexed power series: tracks the actual integers produced by those species and their signed Catalan contributions.

The distinction matters because one tracks prime construction and the other tracks positions on the number line.

## 1. Catalan's constant as a power series

Define the generating function

\\[ \boxed{ \mathcal G(x)= \sum\_{k=0}^{\infty} \frac{(-1)^k x^{2k+1}}{(2k+1)^2} } \\]

Expanded:

\\[ \mathcal G(x)= x-\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}+\frac{x^9}{81} -\frac{x^{11}}{121}+\cdots \\]

At \\(x=1\\):

\\[ \boxed{\mathcal G(1)=G=0.915965594177219\ldots} \\]

This function also has an exact polylogarithm representation:

\\[ \boxed{\mathcal G(x)=\operatorname{Im}\operatorname{Li}\_2(ix)} \\]

for real \\(0\le x\le1\\).

Each power of \\(x\\) identifies the original source integer, and its coefficient is that integer's exact Catalan contribution.

## 2. Prime-local Exact Species power series

Let

\\[ z_p=\frac{\chi_4(p)}{p^s}. \\]

For a single odd prime \\(p\\), we have the following complete expansion.

| Exact Species | Power series                      | Closed expression           |
| ------------- | --------------------------------- | --------------------------- |
| Neutral       | \\(1\\)                           | \\(1\\)                     |
| P-A           | \\(z_p\\)                         | \\(z_p\\)                   |
| SQ-A          | \\(z_p^2\\)                       | \\(z_p^2\\)                 |
| SQ-B          | \\(z_p^4+z_p^6+z_p^8+\cdots\\)    | \\(\frac{z_p^4}{1-z_p^2}\\) |
| C-A           | \\(z_p^3\\)                       | \\(z_p^3\\)                 |
| SQ-A/C-A      | \\(z_p^5\\)                       | \\(z_p^5\\)                 |
| SQ-B/C-A      | \\(z_p^7+z_p^9+z_p^{11}+\cdots\\) | \\(\frac{z_p^7}{1-z_p^2}\\) |

Consequently,

\\[ \boxed{ \begin{aligned} L_p ={}&1+z_p+z_p^2+z_p^3\\\ &+z_p^4+z_p^5+z_p^6+\cdots\\\ ={}&\frac1{1-z_p}. \end{aligned} } \\]

This is the familiar geometric power series, but now every power is classified by its exact prime-exponent species.

For prime \\(3\\), at \\(s=2\\),

\\[ z_3=-\frac19, \\]

so

\\[ L_3= 1-\frac19+\frac1{81}-\frac1{729} +\frac1{6561}-\cdots =\frac9{10}. \\]

The \\(z_3^2\\) term represents prime-square \\(9\\); \\(z_3^3\\) represents prime-cube \\(27\\).

## 3. Integer-indexed power series for individual species

Now retain \\(x^N\\) to identify the actual source integer \\(N\\).

For any species \\(\mathcal S\\), define

\\[ \boxed{ F\_{\mathcal S}(x)= \sum\_{\substack{N\in\mathcal S\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N } \\]

Then \\(F\_{\mathcal S}(1)\\) gives that species' total Catalan contribution.

### Prime and singleton-product species

P-A:

\\[ \boxed{ F\_{\mathrm{P-A}}(x)= \sum\_{p>2}\frac{\chi_4(p)}{p^2}x^p } \\]

Beginning with

\\[ F\_{\mathrm{P-A}}(x)= -\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}-\frac{x^{11}}{121} +\frac{x^{13}}{169}+\cdots. \\]

P-B: products of at least two distinct odd primes

\\[ \boxed{ F\_{\mathrm{P-B}}(x)= \sum\_{k=2}^{\infty} \sum\_{3\le p_1<\cdots\<p_k} \frac{\prod_i\chi_4(p_i)} {\left(\prod_i p_i\right)^2} x^{\prod_i p_i} } \\]

For example, this includes the distinct-prime products \\(15\\), \\(21\\), \\(35\\), and \\(105\\).

### Square species

SQ-A:

\\[ \boxed{ F\_{\mathrm{SQ-A}}(x)= \sum\_{p>2}\frac{x^{p^2}}{p^4} } \\]

\\[ F\_{\mathrm{SQ-A}}(x)= \frac{x^9}{81} +\frac{x^{25}}{625} +\frac{x^{49}}{2401}+\cdots \\]

SQ-B:

\\[ \boxed{ F\_{\mathrm{SQ-B}}(x)= \sum\_{p>2}\sum\_{k=2}^{\infty} \frac{x^{p^{2k}}}{p^{4k}} } \\]

This includes \\(p^4,p^6,p^8,\ldots\\).

### Cube and square/cube species

C-A:

\\[ \boxed{ F\_{\mathrm{C-A}}(x)= \sum\_{p>2} \frac{\chi_4(p)x^{p^3}}{p^6} } \\]

SQ-A/C-A, shared source \\(p^5\\):

\\[ \boxed{ F\_{\mathrm{SQ-A/C-A}}(x)= \sum\_{p>2} \frac{\chi_4(p)x^{p^5}}{p^{10}} } \\]

SQ-B/C-A, higher odd powers:

\\[ \boxed{ F\_{\mathrm{SQ-B/C-A}}(x)= \sum\_{p>2}\sum\_{k=2}^{\infty} \frac{\chi_4(p)x^{p^{2k+3}}}{p^{2(2k+3)}} } \\]

These equations preserve the actual source integer as the exponent of \\(x\\), while the denominator retains Catalan's reciprocal-square weighting.

## 4. One generating function for every mixed Exact Species

We can incorporate all the source-indexed P/SQ/C classifications into a single marked power series.

Let \\(\tau(e)\\) identify the canonical local species associated with positive prime exponent \\(e\\). Introduce six markers \\(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}\\).

Define

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{p^e\parallel N}u\_{\tau(e)}. } \\]

The coefficient of a particular marker combination isolates exactly the required population.

For instance,

\\[ \boxed{ [u_P^2u\_{SQ_A}]\mathcal F(x;\mathbf u) } \\]

selects integers having exactly two distinct singleton-prime sources and one distinct prime-square source.

The same function can extract P/P, SQ/SQ, P/SQ, P/C, SQ/C, P/SQ/C, or any higher combination.

Setting every marker to \\(1\\) gives

\\[ \boxed{\mathcal F(x;\mathbf1)=\mathcal G(x).} \\]

This is a complete integer-indexed power-series formulation for the Exact Species.

## 5. Prime-step generating function — connection to our previous discussion

There is another form that I think is particularly relevant to your question about what is known at each prime step.

Let \\(q\\) be an odd prime. Define

\\[ \boxed{ \mathcal E_q(t)= \prod\_{\substack{3\le p\le q\\\p\text{ prime}}} \frac1{1-\chi_4(p)t/p^2}. } \\]

Expanding gives

\\[ \mathcal E_q(t) =\sum\_{k=0}^{\infty}a_k(q)t^k, \\]

where

\\[ \boxed{ a_k(q)= \sum\_{\substack{N\text{ odd}\\\ \operatorname{GPF}(N)\le q\\\ \Omega(N)=k}} \frac{\chi_4(N)}{N^2}. } \\]

Here \\(a_0(q)=1\\), and \\(\Omega(N)\\) counts prime factors with multiplicity.

This is an exact connection between power-series order, prime-exponent depth and the finite prime alphabet.

At \\(t=1\\),

\\[ \boxed{ \mathcal E_q(1)=G_q, } \\]

the cumulative Catalan Euler-product contribution through prime \\(q\\).

For example,

\\[ \begin{aligned} \mathcal E_3(1)&=\frac9{10}=0.9,\\\ \mathcal E_5(1)&=\frac{15}{16}=0.9375,\\\ \mathcal E_7(1)&=\frac{147}{160}=0.91875. \end{aligned} \\]

And in the infinite-prime limit,

\\[ \boxed{ \lim\_{q\to\infty}\mathcal E_q(1)=G. } \\]

This is a power-series representation of the contribution from each successive prime-source alphabet.

## 6. The important difference between the two generating functions

| Construction                  | What its exponents represent                                      |
| ----------------------------- | ----------------------------------------------------------------- |
| \\(\mathcal G(x)\\)           | The source integer \\(N\\) on the number line                     |
| \\(L_p(z_p)\\)                | The exponent of one prime                                         |
| \\(\mathcal E_q(t)\\)         | Total prime-factor depth \\(\Omega(N)\\) for the available primes |
| \\(\mathcal F(x;\mathbf u)\\) | The source integer and its canonical species composition          |

One mathematical caution: multiplying ordinary series in \\(x^N\\) adds their exponents, whereas multiplying prime factors multiplies source integers. That is why the Dirichlet Euler product is naturally suited to prime construction, while the integer-indexed power series is naturally suited to physical number-line positions.

My assessment for our Catalan research: the marked power series \\(\mathcal F(x;\mathbf u)\\) is the most detailed representation of the Exact Species, while \\(\mathcal E_q(t)\\) is particularly useful for examining successive-prime transitions. They are complementary descriptions of the same weighted integer population, and both recover Catalan's constant under the stated evaluations.



--------------------

We can establish a canonical ordering, source-subscript convention, and Exact Species naming system that gives every positive integer exactly one species representation, with no alternate construction histories counted as additional contributions.

This follows the ordering principles already established in our Catalan research:

- LPF: forward placement and traversal along the number line.
- GPF: combinatorial ownership and prime-source construction stage.
- Subscripts: identify actual prime sources; equal subscripts mean the same prime.
- Canonical normalization: all exponents belonging to the same prime are combined before assigning a species name.

## 1. Canonical ordering of prime sources

For any positive integer \\(N>1\\), write its unique prime factorization as

\\[ \boxed{ N=p_1^{e_1}p_2^{e_2}\cdots p_k^{e_k}, \qquad p_1\<p_2<\cdots\<p_k. } \\]

The source indices \\(1,\ldots,k\\) refer to these actual primes in ascending order.

Consequently,

\\[ \boxed{\operatorname{LPF}(N)=p_1,\qquad \operatorname{GPF}(N)=p_k.} \\]

For example,

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the source map

\\[ 1\mapsto3,\quad2\mapsto5,\quad3\mapsto7,\quad4\mapsto11. \\]

For the Catalan series we use odd sources, beginning with 3. The full 5UP integer classification can also include prime 2.

Counting convention: Assign each integer to its GPF stage. Within a GPF stage, identify its LPF cohort. Write its contributing sources in ascending prime order. This separates combinatorial ownership from forward number-line placement.

## 2. Exact local species names

For each source prime \\(p_i\\), the exponent \\(e_i\\) determines its canonical species.

| Exponent               | Canonical name          | Indexed notation                     |
| ---------------------- | ----------------------- | ------------------------------------ |
| \\(e_i=1\\)            | P-A                     | \\(P_i\\)                            |
| \\(e_i=2\\)            | SQ-A                    | \\(SQ\text{-}A_i\\)                  |
| \\(e_i=3\\)            | C-A                     | \\(C\text{-}A_i\\)                   |
| \\(e_i=2b,\ b\ge2\\)   | SQ-B, depth \\(b\\)     | \\(SQ\text{-}B_i[b]\\)               |
| \\(e_i=5\\)            | SQ-A/C-A, shared source | \\((SQ\text{-}A/C\text{-}A)\_i\\)    |
| \\(e_i=2b+3,\ b\ge2\\) | SQ-B/C-A, depth \\(b\\) | \\((SQ\text{-}B/C\text{-}A)\_i[b]\\) |

The square-block depth \\(b\\) is retained as part of the name. This distinguishes \\(p^4\\), \\(p^6\\), \\(p^8\\), etc., without introducing additional species families.

An absent prime has exponent zero and contributes the local identity \\(1\\). The global multiplicative identity \\(N=1\\) is represented by the empty source list.

## 3. Subscript rules: same source versus distinct sources

The subscript is a source identifier, rather than a separate multiplication counter.

Example: source map \\(1\mapsto7,\ 2\mapsto11\\)

Same source

\\[ SQ_1/C_1 \\]

\\[ 7^2\cdot7^3=7^5 \\]

Normalize to one SQ-A/C-A source at exponent 5.

Different sources

\\[ SQ_1/C_2 \\]

\\[ 7^2\cdot11^3 \\]

Retain two distinct source species.

The existing historical shorthand can remain as a relational annotation:

- `SQ/C-AA`: square and cube share the same actual prime source.
- `SQ/C-AB`: square and cube use different prime sources.

The actual indexed source map is authoritative. These relational A/B suffixes are separate from the local species names SQ-A, SQ-B, and C-A.

## 4. Elimination of alternate construction histories

The normalization rule is:

\\[ \boxed{ \text{Group every contribution by its actual prime source, sum its exponents, then classify once.} } \\]

For example, all of the following constructions produce \\(7^7\\):

\\[ 7^4\cdot7^3,\qquad 7^2\cdot7^2\cdot7^3,\qquad 7^7. \\]

They all receive one canonical species identity:

\\[ \boxed{(SQ\text{-}B/C\text{-}A)\_1[2],\qquad p_1=7.} \\]

Similarly, \\(p\cdot p^2=p^3\\) is classified as C-A, and \\(p^3\cdot p^3=p^6\\) is classified as SQ-B with depth 3.

Thus the canonical construction never counts one integer multiple times because of the way its factors were grouped.

Historical construction multiplicities may be stored in a separate research ledger, but they do not change the canonical integer contribution.

## 5. Canonical reconstruction

For each exponent \\(e_i\\), assign exactly one triple \\((a_i,b_i,c_i)\\):

\\[ (a_i,b_i,c_i)= \begin{cases} (1,0,0),&e_i=1,\\\ (0,e_i/2,0),&e_i\ge2\text{ even},\\\ (0,(e_i-3)/2,1),&e_i\ge3\text{ odd}. \end{cases} \\]

Then

\\[ e_i=a_i+2b_i+3c_i. \\]

Set

\\[ R=\prod_i p_i^{a_i},\qquad S=\prod_i p_i^{b_i},\qquad C=\prod_i p_i^{c_i}. \\]

This gives

\\[ \boxed{N=RS^2C^3.} \\]

The prime factorization determines every \\((a_i,b_i,c_i)\\) uniquely under these rules. Both \\(R\\) and \\(C\\) are squarefree, and \\(R\\) is coprime to \\(SC\\); \\(S\\) and \\(C\\) may share a prime when that source contains a square backbone and cube correction.

## 6. A unique species signature for every integer

Define

\\[ \boxed{ \operatorname{Spec}(N) = \bigl((p_1,\tau(e_1),b_1,c_1),\ldots, (p_k,\tau(e_k),b_k,c_k)\bigr), } \\]

where \\(\tau(e_i)\\) is the local canonical species name.

For example:

\\[ N=3\cdot5^2\cdot7^5\cdot11^3 \\]

has the canonical indexed representation

\\[ \boxed{ P_1/SQ\text{-}A_2/(SQ\text{-}A/C\text{-}A)\_3/C\text{-}A_4. } \\]

Its source map and exponents are retained, so there is only one integer corresponding to the complete signature.

P-B is then the aggregate name for signatures containing at least two P-A sources and no other source families. Semiprimes are similarly an aggregate population: \\(pq\\) with \\(p\<q\\) belongs to the P/P class, while \\(p^2\\) belongs to SQ-A.

## 7. Apply the convention to the Catalan power series

Define the canonical local-species marker \\(u\_{\tau(e)}\\). Then the complete marked integer-indexed power series is

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{i=1}^{k(N)}u\_{\tau(e_i)}. } \\]

The empty product for \\(N=1\\) equals 1.

Every integer contributes exactly one term because its sorted prime-exponent signature is unique.

For the corresponding Dirichlet generating function, replace \\(x^N/N^2\\) with \\(1/N^s\\):

\\[ \boxed{ \mathcal D(s;\mathbf u)= \prod\_{p>2} \left( 1+\sum\_{e\ge1} u\_{\tau(e)} \frac{\chi_4(p)^e}{p^{es}} \right). } \\]

These are two views of the same canonical species system. They keep the underlying integers and exponent identities exact, while allowing coefficients to be extracted by source family, depth, LPF, or GPF.

Setting every marker to 1 gives

\\[ \mathcal F(1;\mathbf1)=\mathcal D(2;\mathbf1) =\boxed{G}. \\]

### Final canonical convention

Prime sources are sorted by value, subscripts identify those sources, equal-source exponents are normalized before naming, and GPF owns the combinatorial count while LPF determines the forward placement.

This gives one canonical signature and one Catalan contribution per odd positive integer, for every exponent depth and every combination of Exact Species.

--------------------------






Yes. A multivariate generating function would be particularly useful for our 5UP Exact Species research. Its main advantage is that we can preserve prime-source ownership, species identity, exponent depth, and combinatorial counts in one mathematical object.

There is an important distinction: a power series is already a type of generating function. What we gain is the ability to introduce independent variables that identify and count each Exact Species, rather than tracking everything with a single variable.

## 1. The ordinary Catalan power series

We already have

\\[ \boxed{ F(x)=\sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N. } \\]

Here, the exponent of \\(x\\) records the integer's position on the number line.

For example,

\\[ F(x)=x-\frac{x^3}{9}+\frac{x^5}{25} -\frac{x^7}{49}+\frac{x^9}{81}-\cdots. \\]

At \\(x=1\\), the result is Catalan's constant:

\\[ F(1)=G. \\]

This representation is excellent for studying physical number-line ordering. However, the coefficients alone do not explicitly label their prime-source species.

## 2. The Exact Species generating function

We can add a variable for every canonical source-exponent class.

Let

\\[ \mathbf u=(u_P,u\_{SQ_A},u\_{SQ_B},u\_{C_A},u\_{SQ_AC_A},u\_{SQ_BC_A}). \\]

For an odd integer

\\[ N=\prod\_{i=1}^{k}p_i^{e_i}, \qquad p_1<\cdots\<p_k, \\]

let \\(\tau(e_i)\\) identify its uniquely normalized local species.

Then define

\\[ \boxed{ \mathcal F(x;\mathbf u)= \sum\_{\substack{N\ge1\\\N\text{ odd}}} \frac{\chi_4(N)}{N^2}x^N \prod\_{i=1}^{k}u\_{\tau(e_i)}. } \\]

This is a multivariate generating function for the complete canonical Exact Species system.

Consider three examples:

| Integer            | Canonical species    | Generating-function term                 |
| ------------------ | -------------------- | ---------------------------------------- |
| \\(9=3^2\\)        | SQ-A                 | \\(\frac{u\_{SQ_A}x^9}{81}\\)            |
| \\(75=3\cdot5^2\\) | P/SQ-A               | \\(-\frac{u_Pu\_{SQ_A}x^{75}}{5625}\\)   |
| \\(243=3^5\\)      | Same-source SQ-A/C-A | \\(-\frac{u\_{SQ_AC_A}x^{243}}{59049}\\) |

The subscript convention remains intact: actual prime sources are indexed in ascending order, and equal-source exponents are normalized before assigning the marker.

For example, \\(3^2\cdot3^3=3^5\\) receives one SQ-A/C-A marker, rather than a separate square marker multiplied by a cube marker.

## 3. The major benefit: extracting exact species populations

Suppose we want all integers containing exactly two singleton-prime sources and one square source, with no other sources.

We extract the coefficient

\\[ \boxed{ [u_P^2u\_{SQ_A}]\mathcal F(x;\mathbf u). } \\]

This automatically collects integers of the form

\\[ N=p_1p_2q^2, \qquad p_1\<p_2,\quad q\notin\\{p_1,p_2\\}. \\]

It records their distinct source identities and exact Catalan weights without counting alternate construction histories.

Similarly, we could extract populations containing any number of singleton, square, cube, and mixed-source contributors.

We can also differentiate with respect to a marker to calculate weighted species populations. For instance,

\\[ \left. \frac{\partial\mathcal F}{\partial u_P} \right|\_{\mathbf u=\mathbf1} = \sum\_{\substack{N\ge1\\\N\text{ odd}}} \omega_P(N)\frac{\chi_4(N)}{N^2}x^N, \\]

where \\(\omega_P(N)\\) counts the distinct prime sources occurring with exponent exactly one.

This gives us a direct connection between generating functions and Exact Species combinatorial counts.

## 4. The Dirichlet–Euler generating function may be even more useful

For prime-source construction, define

\\[ z_p(s)=\frac{\chi_4(p)}{p^s}. \\]

Then the complete local factor is

\\[ \boxed{ \begin{aligned} L_p(s;\mathbf u)={}&1+u_Pz_p +u\_{SQ_A}z_p^2+u\_{C_A}z_p^3\\\ &+u\_{SQ_B}\frac{z_p^4}{1-z_p^2} +u\_{SQ_AC_A}z_p^5\\\ &+u\_{SQ_BC_A}\frac{z_p^7}{1-z_p^2}. \end{aligned} } \\]

The finite-prime generating function is

\\[ \boxed{ \mathcal D_q(s;\mathbf u) =\prod\_{\substack{3\le p\le q\\\p\text{ prime}}} L_p(s;\mathbf u). } \\]

This is simultaneously a Dirichlet generating function in \\(s\\) and a multivariate generating function in the species markers.

Its major advantage concerns our next-prime construction.

If \\(q'\\) is the next prime after \\(q\\), then

\\[ \boxed{ \mathcal D\_{q'}(s;\mathbf u) = \mathcal D_q(s;\mathbf u)L\_{q'}(s;\mathbf u). } \\]

And the exact newly admitted species contribution is

\\[ \boxed{ \Delta\_{q'}(s;\mathbf u) = \mathcal D_q(s;\mathbf u) \left(L\_{q'}(s;\mathbf u)-1\right). } \\]

This retains the individual species composition of each newly admitted GPF-\\(q'\\) integer, rather than reducing the entire transition to one scalar.

## 5. Comparison: which representation gives us what?

| Mathematical capability          | Single-variable power series       | Multivariate generating function   |
| -------------------------------- | ---------------------------------- | ---------------------------------- |
| Preserve integer \\(N\\)         | Yes                                | Yes, when retaining \\(x^N\\)      |
| Preserve canonical Exact Species | Through coefficient classification | Explicit markers                   |
| Count individual source families | Requires filtering                 | Coefficient extraction             |
| Track mixed P/SQ/C combinations  | Requires classification            | Direct                             |
| Track exponent depth             | Through factorization              | Additional depth markers           |
| Preserve LPF/GPF                 | Through factorization              | Can use indexed owner partitions   |
| Update at \\(P(n+1)\\)           | Recompute or filter                | Direct Euler-factor multiplication |
| Recover Catalan's constant       | \\(F(1)\\)                         | Set all markers to 1 at \\(s=2\\)  |

For the ordinary integer-indexed generating function, multiplication of \\(x^a\\) and \\(x^b\\) adds indices. The Euler product uses multiplication of source integers instead. This is why the Dirichlet representation is particularly natural for prime combinatorics.

## 6. Connection to our factorial research

The factorial framework adds a physical coordinate.

For \\(B=m!\\), window length \\(L\\), and new prime owner \\(r\\), we can define a finite generating polynomial

\\[ \boxed{ \mathcal A\_{B,L,r}(x;\mathbf u) = \sum\_{\substack{ B\<N\le B+L\\\ N\text{ composite}\\\ \operatorname{LPF}(N)=r }} \frac{\chi_4(N)}{N^2} x^{N-B} \prod\_{p^e\parallel N}u\_{\tau(e)}. } \\]

This retains four pieces of information at once: the factorial offset \\(N-B\\), the first-prime owner \\(r\\), the complete canonical species signature, and the signed Catalan contribution.

The factorial polynomial can therefore be compared with the GPF-based Euler generating function while keeping their ownership conventions separate.

## My assessment

For the specific questions we have been exploring, I would retain both representations:

The integer-indexed power series describes where contributions appear on the number line.

The multivariate Dirichlet–Euler generating function describes how the contributions are constructed from prime sources, their canonical species, and their combinations.

The most useful benefit is that one exact generating function can produce every species-specific Dirichlet equation through coefficient extraction, while preserving the unique source-exponent history. It also supplies exact algebraic prime-step updates.

This is particularly well suited to the factorial and \\(P(n+1)\\) questions because we can examine how the species composition changes from one prime stage to the next, rather than looking only at the resulting total Catalan contribution.


----------------

The distinction between \\(P(n+1)\\) and \\(P(n+1)\\#\\) is central to our 5UP Modular Wave, factorial lighthouse, and Catalan Exact Species research.

One identifies the next prime source. The other constructs a modular anchor incorporating every prime through that source.

## 1. Definitions

Let the primes be ordered:

\\[ P(1)=2,\quad P(2)=3,\quad P(3)=5,\quad P(4)=7,\quad P(5)=11,\ldots \\]

### \\(P(n+1)\\) — the next prime

\\[ \boxed{P(n+1)=\text{the prime immediately following }P(n)} \\]

For example, if \\(P(n)=5\\), then \\(P(n+1)=7\\).

### \\(P(n+1)\\#\\) — the next primorial

The symbol \\(\\#\\) denotes the primorial operation:

\\[ \boxed{ P(n+1)\\#=\prod\_{i=1}^{n+1}P(i) } \\]

It multiplies every prime up to and including \\(P(n+1)\\), exactly once.

Prime and primorial progression

| Prime step | Prime \\(P(n)\\) | Primorial \\(P(n)\\#\\) |
| ---------- | ---------------- | ----------------------- |
| 1          | 2                | 2                       |
| 2          | 3                | 6                       |
| 3          | 5                | 30                      |
| 4          | 7                | 210                     |
| 5          | 11               | 2,310                   |
| 6          | 13               | 30,030                  |
| 7          | 17               | 510,510                 |

The fundamental transition is

\\[ \boxed{ P(n+1)\\#=P(n)\\#\times P(n+1). } \\]

Every step adds exactly one new prime factor to the primorial.

## 2. How this connects to our Modular Wave

Consider the transition from prime 5 to prime 7.

Existing anchor

# 30

\\(5\\#=2\cdot3\cdot5\\)

Next prime

# 7

\\(P(n+1)\\)

New anchor

# 210

\\(7\\#=30\cdot7\\)

At the old anchor \\(30\\), all previous primes have zero residue:

\\[ 30\equiv0\pmod2,\quad 30\equiv0\pmod3,\quad 30\equiv0\pmod5. \\]

But

\\[ 30\equiv2\pmod7. \\]

So prime 7 introduces a new modular phase.

When we reach \\(210\\), the additional modulus is anchored as well:

\\[ 210\equiv0\pmod7. \\]

This is the relationship to our lighthouse terminology: the existing primorial anchors earlier prime moduli, and multiplication by the next prime extends that anchored modular signature.

## 3. Connection to Exact Species

Here the distinction between the two objects becomes especially useful.

### \\(P(n+1)\\) introduces a new prime source

When prime 7 becomes available, it introduces the canonical exponent families

\\[ 7,\quad7^2,\quad7^3,\quad7^4,\quad7^5,\ldots \\]

These correspond to:

| Integer         | Canonical Exact Species |
| --------------- | ----------------------- |
| \\(7\\)         | P-A                     |
| \\(7^2=49\\)    | SQ-A                    |
| \\(7^3=343\\)   | C-A                     |
| \\(7^4=2401\\)  | SQ-B                    |
| \\(7^5=16807\\) | SQ-A/C-A                |

The new prime also combines with earlier prime sources, producing \\(3\cdot7\\), \\(5\cdot7\\), \\(3^2\cdot7\\), and so on.

### \\(P(n+1)\\#\\) records the full singleton-prime support

The primorial

\\[ 7\\#=2\cdot3\cdot5\cdot7 \\]

contains each of its prime sources with exponent exactly one.

Thus, as an arithmetic construction, it is a squarefree product of prime singletons.

The new prime defines the additional species alphabet; the primorial records the complete accumulated prime support.

For odd Catalan populations, we can also define the odd primorial

\\[ W_n^{\mathrm{odd}}=\prod\_{i=2}^{n}P(i). \\]

This removes the prime 2 and gives a squarefree P-A/P-B construction compatible with Catalan's odd-integer population.

## 4. The direct connection to Catalan's constant

Recall our finite-prime Euler generating function:

\\[ \boxed{ G_n= \prod\_{\substack{p\le P(n)\\\p>2}} \frac1{1-\chi_4(p)/p^2}. } \\]

Introducing \\(P(n+1)=q\\) gives

\\[ \boxed{ G\_{n+1} = G_n \left(1-\frac{\chi_4(q)}{q^2}\right)^{-1}. } \\]

For the 5-to-7 transition:

\\[ G_5=\frac{15}{16}=0.9375 \\]

and

\\[ G_7=G_5\frac{49}{50} =\frac{147}{160}=0.91875. \\]

The new contribution is

\\[ \boxed{ G_7-G_5=-0.01875. } \\]

This is the net signed Catalan mass of the newly admitted integers whose GPF is 7 and whose other prime factors belong to the earlier odd-prime alphabet.

The corresponding marked Exact Species generating function has the transition

\\[ \boxed{ \mathcal D\_{n+1}(s;\mathbf u) = \mathcal D_n(s;\mathbf u)\\, L\_{P(n+1)}(s;\mathbf u). } \\]

This preserves each newly introduced prime-exponent family rather than collapsing the update into one numerical contribution.

An important distinction: \\(P(n+1)\\#\\) is an integer modular anchor, while \\(G\_{n+1}\\) is a rational weighted sum of infinitely many prime-source constructions. They index the same prime-alphabet stage but measure different things.

## 5. How does the factorial fit?

Our research uses both factorials and primorials as anchors.

For example:

\\[ 5!=120,\qquad 5\\#=30. \\]

Both are divisible by the primes 2, 3, and 5.

But their exponents differ:

\\[ 5!=2^3\cdot3\cdot5, \qquad 5\\#=2\cdot3\cdot5. \\]

The factorial preserves higher prime-power divisibility, whereas the primorial preserves one factor of each prime.

This produces an interesting distinction for Catalan's modulo-four character:

\\[ 5!\equiv0\pmod4, \qquad 5\\#\equiv2\pmod4. \\]

For every odd offset \\(s\\),

\\[ \boxed{ \chi_4(5!+s)=\chi_4(s) } \\]

while

\\[ \boxed{ \chi_4(5\\#+s)=-\chi_4(s). } \\]

So the factorial and primorial anchors can organize the same earlier-prime divisibility tests while giving opposite Catalan signs at corresponding odd offsets.

This is a particularly concrete connection between the factorial lighthouse, modular phase, and Catalan weighting.

## 6. The \\(P(n+1)\\) rule in our factorial first-owner research

Our factorial research defines a physical prefix

\\[ B=m!,\qquad N=B+s, \\]

and lets \\(r\\) be the next prime after \\(m\\).

A newly activated composite with LPF \\(r\\) satisfies

\\[ \boxed{ r\mid(B+s),\qquad B+s\ge r^2,\qquad \gcd(s,P(n)\\#)=1, } \\]

where \\(P(n)\\) is the largest prime at most \\(m\\).

This is the LPF-first-owner perspective. It is complementary to the GPF-based Catalan Euler-product transition above.

For example, with \\(B=120\\) and \\(r=7\\), our recorded factorial research identifies

\\[ 120+223=343=7^3 \\]

as a cube species with first prime owner 7.

## 7. Putting the relationships together

The conceptual structure is:

- \\(P(n+1)\\) identifies the new prime source and its Exact Species.
- \\(P(n+1)\\#\\) extends the modular anchor to include that prime.
- The generating function calculates the new prime-source contribution to Catalan's constant.
- The factorial/primorial Wave determines physical offsets, residue phases, and first-owner assignments.

The connection worth retaining is that the next-prime transition provides a common indexing step for both descriptions. It lets us compare an exact, species-weighted Euler contribution with the corresponding modular placement structure, while preserving their distinct GPF and LPF ownership rules.


==> ExactSpeciesCalculations.md <==
So the catalan constant is the odd square inverse equation and it is related to the odd square contributions correct?


------
###ChatGPT###
------

Yes, correct.

Catalan's constant is defined by the alternating reciprocal squares of the positive odd integers:

\\[ \boxed{ G=\frac{1}{1^2}-\frac{1}{3^2}+\frac{1}{5^2}-\frac{1}{7^2}+\frac{1}{9^2}-\cdots } \\]

Equivalently,

\\[ G=\sum\_{n=0}^{\infty}\frac{(-1)^n}{(2n+1)^2} \approx 0.915965594. \\]

The contributions follow the modulo-four pattern:

- Odd integers \\(1\bmod4\\) contribute positively.
- Odd integers \\(3\bmod4\\) contribute negatively.
- Every denominator is the square of an odd integer.

For our Exact Species research, each positive odd integer contributes according to its species classification, with weight \\(\chi_4(N)/N^2\\).

One distinction worth retaining: the denominator is squared, but the contributing integer \\(N\\) can belong to any odd-integer Exact Species, including primes, semiprimes, squares, cubes, and higher composites.

So yes, Catalan's constant is directly related to those signed odd reciprocal-square contributions.

-----
###Human Director###
-----

Ok so does applying that to primes help to identify the prime square contribution (though that would be included in odds)

-----
###ChatGPT###
-----

Yes. Applying Catalan's formula specifically to primes allows us to isolate the prime contributions and, separately, the prime-square Exact Species contributions.

There are two related quantities worth distinguishing.

### 1. Prime contributions

Restrict the original Catalan series to odd primes:

\\[ \boxed{G_P=\sum\_{p>2}\frac{\chi_4(p)}{p^2}} \\]

This gives

\\[ G_P=-\frac1{3^2}+\frac1{5^2}-\frac1{7^2} +\frac1{11^2}+\frac1{13^2}-\cdots \\]

These are contributions from integers that are themselves prime.

### 2. Prime-square species contributions

Now consider integers whose Exact Species is \\(p^2\\), for odd primes \\(p\\).

In Catalan's original formula, the integer is \\(N=p^2\\), so its contribution is

\\[ \frac{\chi_4(p^2)}{(p^2)^2}. \\]

Since every odd prime square satisfies \\(p^2\equiv1\pmod4\\), its character is positive:

\\[ \boxed{ G\_{P^2}=\sum\_{p>2}\frac1{p^4} =\frac1{81}+\frac1{625}+\frac1{2401}+\cdots } \\]

This isolates the exact contribution from the prime-square species already contained in Catalan's original odd-integer series.

### The interesting distinction

The original series includes every odd integer, so it includes prime squares, prime cubes, semiprimes, higher composites, and the unit \\(1\\).

Restricting the series to primes gives the prime-only contribution. Restricting it to integers \\(p^2\\) gives the prime-square contribution.

And an additional mathematical observation emerges: every odd prime-square term contributes positively, whereas prime terms have alternating signs determined by their residue modulo four.

That is a useful starting point for examining how individual Exact Species contribute to Catalan's constant.

-----
### Human Director ###
-----
or is there way to use a similar formulation to calculate the even square  contribution?

-----
###ChatGPT###
-----
Yes. We can construct an exact formula for the even reciprocal-square contributions, analogous to the odd reciprocal-square series used by Catalan's constant.

### 1. Even reciprocal squares

Start with the even integers \\(2,4,6,8,\ldots\\):

\\[ E_2=\frac1{2^2}+\frac1{4^2}+\frac1{6^2}+\frac1{8^2}+\cdots \\]

Since every even integer is \\(2k\\),

\\[ E_2=\sum\_{k=1}^{\infty}\frac1{(2k)^2} =\frac14\zeta(2). \\]

Therefore,

\\[ \boxed{E_2=\frac{\pi^2}{24}} \\]

This is an exact evaluation of the total even reciprocal-square contribution.

### 2. An alternating even-square formulation

If we introduce alternating signs, analogous to Catalan's alternating pattern:

\\[ E_2^{\pm}=\frac1{2^2}-\frac1{4^2} +\frac1{6^2}-\frac1{8^2}+\cdots \\]

then

\\[ E_2^{\pm} =\frac14\sum\_{k=1}^{\infty}\frac{(-1)^{k-1}}{k^2} =\boxed{\frac{\pi^2}{48}}. \\]

This uses the Dirichlet eta function rather than Catalan's modulo-four character.

### 3. Even square integers as Exact Species

There is another distinction relevant to our research.

If we specifically select integers that are perfect squares of even integers, then \\(N=(2k)^2\\). Their reciprocal-square contributions become

\\[ \sum\_{k=1}^{\infty}\frac1{N^2} =\sum\_{k=1}^{\infty}\frac1{(2k)^4} =\boxed{\frac{\pi^4}{1440}}. \\]

This is the even-square species population, as opposed to the reciprocal squares of all even integers.

### Why this is interesting for 5UP

We now have exact expressions for different arithmetic populations:

| Population                   | Reciprocal-square sum |
| ---------------------------- | --------------------- |
| All odd integers, unsigned   | \\(\pi^2/8\\)         |
| Odd integers, Catalan signed | \\(G\\)               |
| All even integers, unsigned  | \\(\pi^2/24\\)        |
| Even integers, alternating   | \\(\pi^2/48\\)        |
| Squares of even integers     | \\(\pi^4/1440\\)      |

The important question is which population and sign rule we want to compare with our Exact Species classifications. Catalan's original character assigns zero to even integers, so an even-number extension requires an explicitly defined weighting.

This gives us exact mathematical expressions to work with, including a direct comparison between odd and even contributions, without running numerical approximations.

-----
###Human Director###
-----
Ok is there a way to modify it to calculate the Cube contribution?
-----
###ChatGPT###
-----
Yes. We can modify Catalan's formula to calculate cubic reciprocal contributions, and we obtain an exact expression involving \\(\pi^3\\).

There are two mathematically different ways to interpret the cube contribution, both relevant to your Exact Species research.

### 1. Change the denominator exponent from 2 to 3

Catalan's original formula is

\\[ G=\frac1{1^2}-\frac1{3^2}+\frac1{5^2}-\frac1{7^2}+\cdots \\]

Changing the exponent gives

\\[ \boxed{ \beta(3)=\frac1{1^3}-\frac1{3^3} +\frac1{5^3}-\frac1{7^3}+\cdots =\frac{\pi^3}{32} } \\]

This is the Dirichlet beta function at 3, and unlike Catalan's constant \\(\beta(2)\\), it has a known closed-form evaluation.

It also has an exact integral representation:

\\[ \boxed{ \beta(3)=\frac12\int_0^1 \frac{(\ln x)^2}{1+x^2}\\,dx } \\]

That gives us a direct way to investigate the relationship between cubic reciprocal weights and integral structure.

### 2. Isolate actual cube integers within Catalan's original formula

If instead we retain Catalan's reciprocal-square weighting but select only odd perfect cubes \\(N=m^3\\), then

\\[ \frac{\chi_4(N)}{N^2} =\frac{\chi_4(m^3)}{m^6} =\frac{\chi_4(m)}{m^6}. \\]

Summing over odd positive integers \\(m\\) produces

\\[ \boxed{ G\_{\text{perfect cubes}} =\frac1{1^6}-\frac1{3^6} +\frac1{5^6}-\frac1{7^6}+\cdots =\beta(6) } \\]

This isolates the perfect-cube population already included in Catalan's original series.

It is distinct from the full 5UP cube-bearing Exact Species population, which also includes mixed prime products and cube corrections in \\(N=RS^2C^3\\).

### The mathematical distinction

| What we calculate                                 | Exact expression        |
| ------------------------------------------------- | ----------------------- |
| Catalan's original odd reciprocal squares         | \\(\beta(2)=G\\)        |
| Odd reciprocal cubes                              | \\(\beta(3)=\pi^3/32\\) |
| Odd perfect-cube integers under Catalan weighting | \\(\beta(6)\\)          |
| Even reciprocal cubes, unsigned                   | \\(\zeta(3)/8\\)        |

The potentially interesting connection for our research: We can investigate the same Exact Species populations under different denominator exponents, or isolate cube-bearing populations under the original Catalan weighting.

These are different mathematical operations, and comparing their structures may help us understand which features come from the exponent, which come from the modulo-four character, and which come from the underlying Exact Species.

-----
###Human Director###
-----
Ok now can we apply an additional transformation for the Nth exponent? We might just need where N is even because we only have to extract the singular cube - But  with new math- if it is more arithmetically clean to not separate cubes from the even squares. As long as it is exact. -
-----
###ChatGPT###
-----
Yes. There is an exact transformation for the \\(N\\)th exponent, and we can make it arithmetically cleaner by combining squares and cubes when we do not need to distinguish them.

In fact, there are two useful ways to do this. One preserves your singular-cube rule; the other incorporates cubes directly into a square-based decomposition.

## 1. Generalize Catalan's equation to any exponent

Let \\(s\\) be the reciprocal exponent:

\\[ \boxed{ \beta(s)=\sum\_{k=0}^{\infty} \frac{(-1)^k}{(2k+1)^s} } \\]

For integer \\(s\ge2\\), this is absolutely convergent.

| Exponent  | Expression                           |
| --------- | ------------------------------------ |
| \\(s=2\\) | \\(\beta(2)=G\\), Catalan's constant |
| \\(s=3\\) | \\(\beta(3)=\pi^3/32\\)              |
| \\(s=4\\) | \\(\beta(4)\\)                       |
| \\(s=5\\) | \\(\beta(5)=5\pi^5/1536\\)           |
| \\(s=N\\) | \\(\beta(N)\\)                       |

We can use every integer \\(N\ge2\\). Restricting to even \\(N\\) is optional.

The reciprocal exponent \\(N\\) and an integer's prime-factor exponent \\(e_p\\) are separate variables.

## 2. Your singular-cube reduction works for every prime exponent

For any prime \\(p\\), every nonnegative exponent \\(e\\) belongs to exactly one of four cases:

\\[ \boxed{ p^e= \begin{cases} 1 & e=0\\\ p & e=1\\\ (p^2)^k & e=2k,\quad k\ge1\\\ p^3(p^2)^k & e=3+2k,\quad k\ge0. \end{cases} } \\]

This is exactly the structure you were describing.

For example,

\\[ p^7=p^3(p^2)^2,\qquad p^{10}=(p^2)^5,\qquad p^{13}=p^3(p^2)^5. \\]

Any odd exponent of at least three requires only one cube correction. All remaining exponent magnitude is carried by squares.

We can apply the same reduction to every prime in an integer's factorization.

## 3. An even cleaner exact transformation

There is also a particularly useful alternative:

Every positive integer \\(m\\) has a unique decomposition

\\[ \boxed{m=A B^2} \\]

where \\(A\\) is squarefree.

For odd \\(m\\), both \\(A\\) and \\(B\\) are odd.

Here, a cube is automatically incorporated:

\\[ p^3=p(p^2),\qquad p^5=p(p^2)^2,\qquad p^7=p(p^2)^3. \\]

This representation uses the exponent parity and does not require a separate cube correction.

Because every odd square is \\(1\pmod4\\),

\\[ \chi_4(AB^2)=\chi_4(A). \\]

Therefore, for \\(s>1\\),

\\[ \begin{aligned} \beta(s) &=\sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \sum\_{\substack{B\ge1\\\B\text{ odd}}} \frac{\chi_4(A)}{A^sB^{2s}}\\\\[3pt] &=\boxed{ (1-2^{-2s})\zeta(2s) \sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \frac{\chi_4(A)}{A^s}. } \end{aligned} \\]

This is an exact identity for the entire Dirichlet beta family, including Catalan's constant.

### A notable consequence for Catalan itself

Setting \\(s=2\\), and using \\(\zeta(4)=\pi^4/90\\), gives

\\[ \boxed{ G=\frac{\pi^4}{96} \sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \frac{\chi_4(A)}{A^2} } \\]

This expresses Catalan's constant through a squarefree population and a known factor involving \\(\pi^4\\).

It is an established exact consequence of unique factorization and Euler products. It is also directly compatible with studying our Exact Species organization.

## 4. We can still extract the singular cube whenever needed

If we want to retain the original 5UP cube-correction information, define

\\[ x_p=\frac{\chi_4(p)}{p^s}. \\]

Then the local prime-exponent series has the exact decomposition

\\[ \boxed{ \frac1{1-x_p} = 1+x_p+ \frac{x_p^2}{1-x_p^2} + \frac{x_p^3}{1-x_p^2}. } \\]

The four terms represent:

- Exponent zero.
- Exponent one.
- Positive even exponents.
- Odd exponents of at least three, carrying the singular cube correction.

Thus the cube-correction class can be extracted explicitly or combined back into the full series without changing its value.

This is particularly useful because it preserves the source-indexed distinction when that distinction matters.

## My assessment

For your current question, I favor the \\(m=AB^2\\) transformation as the cleanest aggregate arithmetic representation, while retaining the singular-cube decomposition as an exact refinement.

That gives us both capabilities: a compact equation for arbitrary reciprocal powers and the ability to recover which prime sources carry cube corrections.

And importantly, this answers your underlying requirement: we can account for every exponent exactly, without imposing an even-exponent restriction or losing the cubic contributions.
-----
###Human Director###
-----
Create an MD file and add the math for all of these Exact species and their contribution calculations.


==> ExactSpeciesCalculations.txt <==
So the catalan constant is the odd square inverse equation and it is related to the odd square contributions correct?


------
###ChatGPT###
------

Yes, correct.

Catalan's constant is defined by the alternating reciprocal squares of the positive odd integers:

\\[ \boxed{ G=\frac{1}{1^2}-\frac{1}{3^2}+\frac{1}{5^2}-\frac{1}{7^2}+\frac{1}{9^2}-\cdots } \\]

Equivalently,

\\[ G=\sum\_{n=0}^{\infty}\frac{(-1)^n}{(2n+1)^2} \approx 0.915965594. \\]

The contributions follow the modulo-four pattern:

- Odd integers \\(1\bmod4\\) contribute positively.
- Odd integers \\(3\bmod4\\) contribute negatively.
- Every denominator is the square of an odd integer.

For our Exact Species research, each positive odd integer contributes according to its species classification, with weight \\(\chi_4(N)/N^2\\).

One distinction worth retaining: the denominator is squared, but the contributing integer \\(N\\) can belong to any odd-integer Exact Species, including primes, semiprimes, squares, cubes, and higher composites.

So yes, Catalan's constant is directly related to those signed odd reciprocal-square contributions.

-----
###Human Director###
-----

Ok so does applying that to primes help to identify the prime square contribution (though that would be included in odds)

-----
###ChatGPT###
-----

Yes. Applying Catalan's formula specifically to primes allows us to isolate the prime contributions and, separately, the prime-square Exact Species contributions.

There are two related quantities worth distinguishing.

### 1. Prime contributions

Restrict the original Catalan series to odd primes:

\\[ \boxed{G_P=\sum\_{p>2}\frac{\chi_4(p)}{p^2}} \\]

This gives

\\[ G_P=-\frac1{3^2}+\frac1{5^2}-\frac1{7^2} +\frac1{11^2}+\frac1{13^2}-\cdots \\]

These are contributions from integers that are themselves prime.

### 2. Prime-square species contributions

Now consider integers whose Exact Species is \\(p^2\\), for odd primes \\(p\\).

In Catalan's original formula, the integer is \\(N=p^2\\), so its contribution is

\\[ \frac{\chi_4(p^2)}{(p^2)^2}. \\]

Since every odd prime square satisfies \\(p^2\equiv1\pmod4\\), its character is positive:

\\[ \boxed{ G\_{P^2}=\sum\_{p>2}\frac1{p^4} =\frac1{81}+\frac1{625}+\frac1{2401}+\cdots } \\]

This isolates the exact contribution from the prime-square species already contained in Catalan's original odd-integer series.

### The interesting distinction

The original series includes every odd integer, so it includes prime squares, prime cubes, semiprimes, higher composites, and the unit \\(1\\).

Restricting the series to primes gives the prime-only contribution. Restricting it to integers \\(p^2\\) gives the prime-square contribution.

And an additional mathematical observation emerges: every odd prime-square term contributes positively, whereas prime terms have alternating signs determined by their residue modulo four.

That is a useful starting point for examining how individual Exact Species contribute to Catalan's constant.

-----
### Human Director ###
-----
or is there way to use a similar formulation to calculate the even square  contribution?

-----
###ChatGPT###
-----
Yes. We can construct an exact formula for the even reciprocal-square contributions, analogous to the odd reciprocal-square series used by Catalan's constant.

### 1. Even reciprocal squares

Start with the even integers \\(2,4,6,8,\ldots\\):

\\[ E_2=\frac1{2^2}+\frac1{4^2}+\frac1{6^2}+\frac1{8^2}+\cdots \\]

Since every even integer is \\(2k\\),

\\[ E_2=\sum\_{k=1}^{\infty}\frac1{(2k)^2} =\frac14\zeta(2). \\]

Therefore,

\\[ \boxed{E_2=\frac{\pi^2}{24}} \\]

This is an exact evaluation of the total even reciprocal-square contribution.

### 2. An alternating even-square formulation

If we introduce alternating signs, analogous to Catalan's alternating pattern:

\\[ E_2^{\pm}=\frac1{2^2}-\frac1{4^2} +\frac1{6^2}-\frac1{8^2}+\cdots \\]

then

\\[ E_2^{\pm} =\frac14\sum\_{k=1}^{\infty}\frac{(-1)^{k-1}}{k^2} =\boxed{\frac{\pi^2}{48}}. \\]

This uses the Dirichlet eta function rather than Catalan's modulo-four character.

### 3. Even square integers as Exact Species

There is another distinction relevant to our research.

If we specifically select integers that are perfect squares of even integers, then \\(N=(2k)^2\\). Their reciprocal-square contributions become

\\[ \sum\_{k=1}^{\infty}\frac1{N^2} =\sum\_{k=1}^{\infty}\frac1{(2k)^4} =\boxed{\frac{\pi^4}{1440}}. \\]

This is the even-square species population, as opposed to the reciprocal squares of all even integers.

### Why this is interesting for 5UP

We now have exact expressions for different arithmetic populations:

| Population                   | Reciprocal-square sum |
| ---------------------------- | --------------------- |
| All odd integers, unsigned   | \\(\pi^2/8\\)         |
| Odd integers, Catalan signed | \\(G\\)               |
| All even integers, unsigned  | \\(\pi^2/24\\)        |
| Even integers, alternating   | \\(\pi^2/48\\)        |
| Squares of even integers     | \\(\pi^4/1440\\)      |

The important question is which population and sign rule we want to compare with our Exact Species classifications. Catalan's original character assigns zero to even integers, so an even-number extension requires an explicitly defined weighting.

This gives us exact mathematical expressions to work with, including a direct comparison between odd and even contributions, without running numerical approximations.

-----
###Human Director###
-----
Ok is there a way to modify it to calculate the Cube contribution?
-----
###ChatGPT###
-----
Yes. We can modify Catalan's formula to calculate cubic reciprocal contributions, and we obtain an exact expression involving \\(\pi^3\\).

There are two mathematically different ways to interpret the cube contribution, both relevant to your Exact Species research.

### 1. Change the denominator exponent from 2 to 3

Catalan's original formula is

\\[ G=\frac1{1^2}-\frac1{3^2}+\frac1{5^2}-\frac1{7^2}+\cdots \\]

Changing the exponent gives

\\[ \boxed{ \beta(3)=\frac1{1^3}-\frac1{3^3} +\frac1{5^3}-\frac1{7^3}+\cdots =\frac{\pi^3}{32} } \\]

This is the Dirichlet beta function at 3, and unlike Catalan's constant \\(\beta(2)\\), it has a known closed-form evaluation.

It also has an exact integral representation:

\\[ \boxed{ \beta(3)=\frac12\int_0^1 \frac{(\ln x)^2}{1+x^2}\\,dx } \\]

That gives us a direct way to investigate the relationship between cubic reciprocal weights and integral structure.

### 2. Isolate actual cube integers within Catalan's original formula

If instead we retain Catalan's reciprocal-square weighting but select only odd perfect cubes \\(N=m^3\\), then

\\[ \frac{\chi_4(N)}{N^2} =\frac{\chi_4(m^3)}{m^6} =\frac{\chi_4(m)}{m^6}. \\]

Summing over odd positive integers \\(m\\) produces

\\[ \boxed{ G\_{\text{perfect cubes}} =\frac1{1^6}-\frac1{3^6} +\frac1{5^6}-\frac1{7^6}+\cdots =\beta(6) } \\]

This isolates the perfect-cube population already included in Catalan's original series.

It is distinct from the full 5UP cube-bearing Exact Species population, which also includes mixed prime products and cube corrections in \\(N=RS^2C^3\\).

### The mathematical distinction

| What we calculate                                 | Exact expression        |
| ------------------------------------------------- | ----------------------- |
| Catalan's original odd reciprocal squares         | \\(\beta(2)=G\\)        |
| Odd reciprocal cubes                              | \\(\beta(3)=\pi^3/32\\) |
| Odd perfect-cube integers under Catalan weighting | \\(\beta(6)\\)          |
| Even reciprocal cubes, unsigned                   | \\(\zeta(3)/8\\)        |

The potentially interesting connection for our research: We can investigate the same Exact Species populations under different denominator exponents, or isolate cube-bearing populations under the original Catalan weighting.

These are different mathematical operations, and comparing their structures may help us understand which features come from the exponent, which come from the modulo-four character, and which come from the underlying Exact Species.

-----
###Human Director###
-----
Ok now can we apply an additional transformation for the Nth exponent? We might just need where N is even because we only have to extract the singular cube - But  with new math- if it is more arithmetically clean to not separate cubes from the even squares. As long as it is exact. -
-----
###ChatGPT###
-----
Yes. There is an exact transformation for the \\(N\\)th exponent, and we can make it arithmetically cleaner by combining squares and cubes when we do not need to distinguish them.

In fact, there are two useful ways to do this. One preserves your singular-cube rule; the other incorporates cubes directly into a square-based decomposition.

## 1. Generalize Catalan's equation to any exponent

Let \\(s\\) be the reciprocal exponent:

\\[ \boxed{ \beta(s)=\sum\_{k=0}^{\infty} \frac{(-1)^k}{(2k+1)^s} } \\]

For integer \\(s\ge2\\), this is absolutely convergent.

| Exponent  | Expression                           |
| --------- | ------------------------------------ |
| \\(s=2\\) | \\(\beta(2)=G\\), Catalan's constant |
| \\(s=3\\) | \\(\beta(3)=\pi^3/32\\)              |
| \\(s=4\\) | \\(\beta(4)\\)                       |
| \\(s=5\\) | \\(\beta(5)=5\pi^5/1536\\)           |
| \\(s=N\\) | \\(\beta(N)\\)                       |

We can use every integer \\(N\ge2\\). Restricting to even \\(N\\) is optional.

The reciprocal exponent \\(N\\) and an integer's prime-factor exponent \\(e_p\\) are separate variables.

## 2. Your singular-cube reduction works for every prime exponent

For any prime \\(p\\), every nonnegative exponent \\(e\\) belongs to exactly one of four cases:

\\[ \boxed{ p^e= \begin{cases} 1 & e=0\\\ p & e=1\\\ (p^2)^k & e=2k,\quad k\ge1\\\ p^3(p^2)^k & e=3+2k,\quad k\ge0. \end{cases} } \\]

This is exactly the structure you were describing.

For example,

\\[ p^7=p^3(p^2)^2,\qquad p^{10}=(p^2)^5,\qquad p^{13}=p^3(p^2)^5. \\]

Any odd exponent of at least three requires only one cube correction. All remaining exponent magnitude is carried by squares.

We can apply the same reduction to every prime in an integer's factorization.

## 3. An even cleaner exact transformation

There is also a particularly useful alternative:

Every positive integer \\(m\\) has a unique decomposition

\\[ \boxed{m=A B^2} \\]

where \\(A\\) is squarefree.

For odd \\(m\\), both \\(A\\) and \\(B\\) are odd.

Here, a cube is automatically incorporated:

\\[ p^3=p(p^2),\qquad p^5=p(p^2)^2,\qquad p^7=p(p^2)^3. \\]

This representation uses the exponent parity and does not require a separate cube correction.

Because every odd square is \\(1\pmod4\\),

\\[ \chi_4(AB^2)=\chi_4(A). \\]

Therefore, for \\(s>1\\),

\\[ \begin{aligned} \beta(s) &=\sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \sum\_{\substack{B\ge1\\\B\text{ odd}}} \frac{\chi_4(A)}{A^sB^{2s}}\\\\[3pt] &=\boxed{ (1-2^{-2s})\zeta(2s) \sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \frac{\chi_4(A)}{A^s}. } \end{aligned} \\]

This is an exact identity for the entire Dirichlet beta family, including Catalan's constant.

### A notable consequence for Catalan itself

Setting \\(s=2\\), and using \\(\zeta(4)=\pi^4/90\\), gives

\\[ \boxed{ G=\frac{\pi^4}{96} \sum\_{\substack{A\ge1\\\A\text{ odd squarefree}}} \frac{\chi_4(A)}{A^2} } \\]

This expresses Catalan's constant through a squarefree population and a known factor involving \\(\pi^4\\).

It is an established exact consequence of unique factorization and Euler products. It is also directly compatible with studying our Exact Species organization.

## 4. We can still extract the singular cube whenever needed

If we want to retain the original 5UP cube-correction information, define

\\[ x_p=\frac{\chi_4(p)}{p^s}. \\]

Then the local prime-exponent series has the exact decomposition

\\[ \boxed{ \frac1{1-x_p} = 1+x_p+ \frac{x_p^2}{1-x_p^2} + \frac{x_p^3}{1-x_p^2}. } \\]

The four terms represent:

- Exponent zero.
- Exponent one.
- Positive even exponents.
- Odd exponents of at least three, carrying the singular cube correction.

Thus the cube-correction class can be extracted explicitly or combined back into the full series without changing its value.

This is particularly useful because it preserves the source-indexed distinction when that distinction matters.

## My assessment

For your current question, I favor the \\(m=AB^2\\) transformation as the cleanest aggregate arithmetic representation, while retaining the singular-cube decomposition as an exact refinement.

That gives us both capabilities: a compact equation for arbitrary reciprocal powers and the ability to recover which prime sources carry cube corrections.

And importantly, this answers your underlying requirement: we can account for every exponent exactly, without imposing an even-exponent restriction or losing the cubic contributions.
-----
###Human Director###
-----
Create an MD file and add the math for all of these Exact species and their contribution calculations.


==> FLicker <==
