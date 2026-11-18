# 5UP Exact Species — Unified P-k / SQ-j / C-ℓ Classification

**Version:** 1.0 — 2026-11-05  
**Companion machine-readable record:** `5UP_ExactSpecies_Indexed_RSC_2026-11-05_v1.json`  
**Scope:** Universal integer arithmetic definitions, canonical LPF/GPF signatures, complete species chart, RSC source normalization, source-sharing and owner/cofactor transitions.  
**Integration status:** Proposed source-aligned replacement layer with adapters for existing historical species names; Lean proof obligations listed below.

## 1. The canonical RSC decomposition

For every integer `n >= 1`, uniquely determine its LPF-ordered factorization

\[
n=\prod_{i=1}^t p_i^{e_i},\qquad p_1<\dots<p_t,\ e_i\ge1.
\]

The **LPF ExactSignature** is `((p₁,e₁), ..., (pₜ,eₜ))` and the **GPF ExactSignature** reverses this order. For `n=1`, both signatures are empty.

Normalize each actual prime source `p` with exponent `e=v_p(n)` into

\[
\boxed{n=R(n)\,S(n)^2\,C(n)^3.}
\]

Here `R` and `C` are squarefree, `gcd(R,S*C)=1`, and `S` and `C` are **permitted to share actual prime sources**. This is a unique *canonical* decomposition because each local exponent has exactly one designated `(r,s,c)` triple as shown below. Different informal groupings of square blocks are supplementary history information, not additional normalized integers.

### Canonical prime-source exponent rule

| Prime exponent `e` | Exponent of `p` in `R` | Exponent in `S` | Exponent in `C` | Local meaning |
|---|---:|---:|---:|---|
| 0 | 0 | 0 | 0 | Absent source |
| 1 | 1 | 0 | 0 | P source |
| `2b`, `b>=1` | 0 | `b` | 0 | SQ source, even exponent |
| `2b+3`, `b>=0` | 0 | `b` | 1 | Cube source; SQ/C shared when `b>=1` |

For instance `p^5=(p)^2*(p)^3` and `p^7=(p^2)^2*(p)^3`. The *same* prime source contributes to `S` and `C` in these cases. The local normalization yields `R` and `C` squarefree and a unique decomposition for each `n`.

## 2. Indexed species: P-k / SQ-j / C-ℓ [shared=s]

Define

\[
\boxed{\mathcal I(n)=\mathrm P_k/\mathrm{SQ}_j/\mathrm C_\ell\,[s]}
\]

where `omega(x)` counts distinct prime divisors, and `Omega(x)` counts prime factors with multiplicity.

| Coordinate | Formula | Exact meaning |
|---|---|---|
| `k` — P-depth | `omega(R)` | Number of exponent-one P source primes |
| `j` — SQ-source count | `omega(S)` | Number of primes with a square-backbone contribution |
| `ell` — C-source count | `omega(C)` | Number of distinct cube-source primes |
| `s` — shared-source count | `omega(gcd(S,C))` | Number of actual primes present in **both** S and C |
| `a` — independent SQ sources | `j-s` | Square-backbone sources absent from C |
| `c` — pure cube sources | `ell-s` | Cube sources absent from S; each has exponent exactly three |
| `B` — SQ block depth | `Omega(S)` | Sum of prime exponents in S; total elementary square blocks |

The validity constraints and universal count identities are

\[
\begin{aligned}
&k,j,\ell,s,B\ge0,\quad 0\le s\le\min(j,\ell),\\
&\boxed{\omega(n)=k+j+\ell-s},\\
&\boxed{\Omega(n)=k+2B+3\ell}.
\end{aligned}
\]

**P-k nomenclature.** `P-k` is the canonical number of *exponent-one contributors* in the complete signature. `PDepth(k)` allows mixed SQ/C factors. `PureP(k)` additionally requires `S=C=1`, making `n` a squarefree product of exactly k distinct primes. Hence historical `P-B = disjoint union(PureP(k), k>=2)`, and historical `P-A = PureP(1)`. The integer `1` is the Monad (`P-0/SQ-0/C-0 [0]`).

**Uniqueness precision.** The *index tuple* `(k,j,ell,s)` identifies a population, not one particular integer. The exact signature, or the actual numerical values of `R,S,C`, identifies the integer uniquely. `B` and per-source exponents further refine all higher-power subfamilies.

## 3. Master indexed species chart

Let `a=j-s` be the number of SQ-only sources. For historical **exclusive source-type** groups, SQ/C shared primes belong to the odd-power C family, while independent SQ sources require `a>=1`.

| P source count | No independent SQ, no C | Independent SQ, no C | C, no independent SQ | Independent SQ and C |
|---|---|---|---|---|
| `k=0` | Monad | SQ-A / SQ-B / SQSQ | C-A / SQ-A/C-A / SQ-B/C-A / CC | SQ/C |
| `k>=1` | P-A or P-B | P/SQ | P/C | P/SQ/C |

This is an exhaustive partition across `k=0/k>=1`, `a=0/a>=1`, and `ell=0/ell>=1` with additional local exponent refinements. No duplicate integer occupation occurs after normalization.

## 4. All historical thirteen species plus Monad

The historical label is a **derived projection** of the indexed record, with finer local tests for a single prime power.

| Historical label | Exact indexed rule | Example | `(k,j,ell,s)` |
|---|---|---|---|
| Monad | `n=1` | `1` | `(0,0,0,0)` |
| P-A | `k=1, a=0, ell=0` | `7` | `(1,0,0,0)` |
| P-B | `k>=2, a=0, ell=0` | `3*5=15` | `(2,0,0,0)` |
| SQ-A | `k=0,a=1,ell=0`, unique exponent 2 | `2²=4` | `(0,1,0,0)` |
| SQ-B | `k=0,a=1,ell=0`, unique even exponent >=4 | `2⁴=16` | `(0,1,0,0)` |
| SQSQ | `k=0,a>=2,ell=0` | `2²*3²=36` | `(0,2,0,0)` |
| C-A | `k=0,a=0,ell=1`, unique exponent 3 | `2³=8` | `(0,0,1,0)` |
| SQ-A/C-A | `k=0,a=0,ell=1,s=1`, unique exponent 5 | `2⁵=32` | `(0,1,1,1)` |
| SQ-B/C-A | `k=0,a=0,ell=1,s=1`, unique odd exponent >=7 | `2⁷=128` | `(0,1,1,1)` |
| CC | `k=0,a=0,ell>=2` | `2³*3³=216` | `(0,0,2,0)` |
| P/SQ | `k>=1,a>=1,ell=0` | `2²*3=12` | `(1,1,0,0)` |
| P/C | `k>=1,a=0,ell>=1` | `2³*3=24` | `(1,0,1,0)` |
| SQ/C | `k=0,a>=1,ell>=1` | `2³*3²=72` | `(0,1,1,0)` |
| P/SQ/C | `k>=1,a>=1,ell>=1` | `2³*3²*5=360` | `(1,1,1,0)` |

For example, `p^5` has indexed type `P-0/SQ-1/C-1 [1]`, while its **exclusive historical** species is SQ-A/C-A; by contrast `p²*q³` with `p!=q` has `P-0/SQ-1/C-1 [0]` and historical SQ/C. The source-sharing coordinate distinguishes them.

### Coarse nine-label GlobalSpecies is a different projection

An older audit uses presence flags `P=(k>0)`, `SQ=(j>0)`, `C=(ell>0)` and distinguishes P-A/P-B in pure P cases, yielding Monad, P-A, P-B, SQ, C, P/SQ, P/C, SQ/C, P/SQ/C. Under this presence-flag view, `p^5` is SQ/C because `S` and `C` are both populated. The exclusive historical fourteen-term algebra groups `p^5` in SQ-A/C-A. Retain *both derived views*, named distinctly, without conflating their grouping conventions.

## 5. Local power table — complete exponent pattern

| `e=v_p(n)` | Local power | Species | `p` in R | `p` in S | `p` in C |
|---|---|---|---|---|---|
| 0 | `1` | Absent | 1 | 1 | 1 |
| 1 | `p` | P | p | 1 | 1 |
| 2 | `p²` | SQ-A | 1 | p | 1 |
| 3 | `p³` | C-A | 1 | 1 | p |
| 4 | `p⁴` | SQ-B | 1 | p² | 1 |
| 5 | `p⁵` | SQ-A/C-A | 1 | p | p |
| 6 | `p⁶` | SQ-B | 1 | p³ | 1 |
| 7 | `p⁷` | SQ-B/C-A | 1 | p² | p |
| `2b`, `b>=1` | `(p^b)²` | Even-power SQ | 1 | p^b | 1 |
| `2b+3`, `b>=0` | `(p^b)²*p³` | Odd-power C; SQ/C shared if `b>=1` | 1 | p^b | p |

## 6. P-k hierarchy and minimal first births

| Pure class | Minimal integer | Source count |
|---|---|---:|
| P-1 | 2 | 1 |
| P-2 | `2*3=6` | 2 |
| P-3 | `2*3*5=30` | 3 |
| P-4 | `2*3*5*7=210` | 4 |
| P-5 | `2*3*5*7*11=2310` | 5 |
| P-k | `p₁*p₂*...*pₖ = pₖ#` | k |

For `k,j,ell,s>=1` as applicable, the **minimum** pure families are:

\[
\begin{array}{rcl}
\min \operatorname{PureP}_k &=& p_k^\#,\\
\min \operatorname{PureSQ}_{j,\mathrm{exponent}=2} &=& (p_j^\#)^2,\\
\min \operatorname{PureC}_{\ell,\mathrm{exponent}=3} &=& (p_\ell^\#)^3,\\
\min \operatorname{AllSharedSQ/C}_{s,\mathrm{exponent}=5} &=& (p_s^\#)^5.
\end{array}
\]

These first births follow from ordering the distinct prime sources and assigning the minimum permitted exponents.

## 7. Worked exact-source examples

| Integer | R | S | C | Indexed species | Distinguished feature |
|---|---:|---:|---:|---|---|
| `30 = 2*3*5` | 30 | 1 | 1 | P-3 / SQ-0 / C-0 [0] | Pure three-source P |
| `60 = 2²*3*5` | 15 | 2 | 1 | P-2 / SQ-1 / C-0 [0] | Two exponent-one P contributors |
| `72 = 2³*3²` | 1 | 3 | 2 | P-0 / SQ-1 / C-1 [0] | Distinct SQ and C source primes |
| `96 = 2⁵*3` | 3 | 2 | 2 | P-1 / SQ-1 / C-1 [1] | Shared SQ/C at 2 |
| `288 = 2⁵*3²` | 1 | 6 | 2 | P-0 / SQ-2 / C-1 [1] | Shared source 2; independent square at 3 |
| `360 = 2³*3²*5` | 5 | 3 | 2 | P-1 / SQ-1 / C-1 [0] | LPF is C source at 2 |
| `540 = 2²*3³*5` | 5 | 2 | 3 | P-1 / SQ-1 / C-1 [0] | LPF is SQ source at 2 |
| `128 = 2⁷` | 1 | 4 | 2 | P-0 / SQ-1 / C-1 [1] | Shared SQ/C, square-block depth B=2 |
| `315 = 3²*5*7` | 35 | 3 | 1 | P-2 / SQ-1 / C-0 [0] | Owner 3; one-step cofactor 105 is pure P-3 |
| `1859 = 11*13²` | 11 | 13 | 1 | P-1 / SQ-1 / C-0 [0] | LPF 11; composite square cofactor 169 |

**Physical placement caution:** 360 and 540 share an index but have different actual prime sources attached to the square/cube roles. Owner accounting must therefore use the actual signature and not only the coarse tuple.

## 8. Universal first-owner / cofactor transitions

For a composite `n`, let `q=LPF(n)`, and set `t=n/q`. Then the prime-source exponent at q changes exactly from `e` to `e-1`, while every other prime-source exponent remains unchanged. Recompute `R,S,C` and the species index of t.

| LPF exponent before | Source class before | Source class after removing one q |
|---:|---|---|
| 1 | P | Absent |
| 2 | SQ-A | P |
| 3 | C-A | SQ-A |
| 4 | SQ-B | C-A |
| 5 | SQ-A/C-A | SQ-B |
| 6 | SQ-B | SQ-A/C-A |
| 7 | SQ-B/C-A | SQ-B |
| 8 | SQ-B | SQ-B/C-A |
| 9 | SQ-B/C-A | SQ-B |
| 10 | SQ-B | SQ-B/C-A |

The change in *global* `(k,j,ell,s)` depends on the other prime sources and is derived by applying the local transition to the normalized full signature. One LPF removal may therefore change the global species family even if it does not alter the set of other occupied source primes.

**Example:** `315 = 3²*5*7` is `(R,S,C)=(35,3,1)` and `P-2/SQ-1/C-0 [0]`. Removing q=3 gives `105=3*5*7`, which is `(R,S,C)=(105,1,1)` and pure P-3.

**Example:** `1859=11*13²` has owner q=11 with exponent one, leaving cofactor 169 (SQ-A). Thus a composite cofactor after one LPF occurrence is broader than a squarefree three-prime species. The exact cofactor signature resolves such cases automatically.


