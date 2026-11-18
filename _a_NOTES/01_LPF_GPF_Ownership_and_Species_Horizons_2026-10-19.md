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
