# 5UP–MUR–Space — Fibonacci Exact Species and Index-Valuation Patterns

**Checkpoint:** 2026-10-24  
**Version:** v1, new additive research entry  
**Destination:** `5UP-MUR-Space/Working/5UP-Project-Coordination-Folders/LedgerLog/`  
**Coverage:** `F_0` through `F_30`, all Fibonacci values `≤ 1,000,000`  
**Arithmetic status:** universal identities identified separately from bounded census  
**Custody:** source data and previously stored research left unchanged

## 1. Definitions and counting conventions

Use `F_0=0`, `F_1=F_2=1`, and `F_{n+2}=F_{n+1}+F_n`. For `N>1`, define the **LPF ExactSignature** as its distinct prime sources in ascending order, retaining the exact exponents: `N = ∏ p_i^{e_i}`, `p_1 < ... < p_k`. The corresponding GPF ExactSignature is the descending reversal of the same source–exponent map. `1` has signature `()` and Global Species `Monad`; `0` is the additive zero, separate from the multiplicative species ledger.

Canonical source-local states follow the **CatalanRefocus** normalized exponent grammar:

| Exponent of a single prime source | Local state |
|---|---|
| `e=1` | `P-A` (prime singleton) |
| `e=2` | `SQ-A` (prime square) |
| `e=3` | `C-A` (prime cube) |
| `e=2b`, `b≥2` | `SQ-B` (higher even prime-power backbone) |
| `e=5` | `SQ-A/C-A` (same source) |
| `e=2b+3`, `b≥2` | `SQ-B/C-A` (same source) |

The **Exact Species** column uses the finer species family where practical: `P-A`, `P-B`, `SQ/SQ`, `C-A`, `P/SQ`, `P/C`, and `P/SQ/C`. In particular, `SQ/SQ` for `F_12=2^4×3^2` has two *distinct square-bearing sources* (`SQ-B` and `SQ-A`); `P/SQ/C` for `F_24=2^5×3^2×7×23` preserves the **same-source** square/cube relation at prime 2 and a separate square source at prime 3. These assignments arise from the normalized prime-exponent map. The nine-family Global Species projection coarsens `SQ/SQ` to `SQ` but leaves the source map intact.

## 2. Complete Fibonacci Exact Species census through 1,000,000

| n | F_n | LPF ExactSignature | Exact Species |
|---:|---:|---|---|
| 0 | 0 | — | Zero |
| 1 | 1 | () | Monad |
| 2 | 1 | () | Monad |
| 3 | 2 | 2 | P-A |
| 4 | 3 | 3 | P-A |
| 5 | 5 | 5 | P-A |
| 6 | 8 | 2^3 | C-A |
| 7 | 13 | 13 | P-A |
| 8 | 21 | 3 × 7 | P-B |
| 9 | 34 | 2 × 17 | P-B |
| 10 | 55 | 5 × 11 | P-B |
| 11 | 89 | 89 | P-A |
| 12 | 144 | 2^4 × 3^2 | SQ/SQ |
| 13 | 233 | 233 | P-A |
| 14 | 377 | 13 × 29 | P-B |
| 15 | 610 | 2 × 5 × 61 | P-B |
| 16 | 987 | 3 × 7 × 47 | P-B |
| 17 | 1,597 | 1597 | P-A |
| 18 | 2,584 | 2^3 × 17 × 19 | P/C |
| 19 | 4,181 | 37 × 113 | P-B |
| 20 | 6,765 | 3 × 5 × 11 × 41 | P-B |
| 21 | 10,946 | 2 × 13 × 421 | P-B |
| 22 | 17,711 | 89 × 199 | P-B |
| 23 | 28,657 | 28657 | P-A |
| 24 | 46,368 | 2^5 × 3^2 × 7 × 23 | P/SQ/C |
| 25 | 75,025 | 5^2 × 3001 | P/SQ |
| 26 | 121,393 | 233 × 521 | P-B |
| 27 | 196,418 | 2 × 17 × 53 × 109 | P-B |
| 28 | 317,811 | 3 × 13 × 29 × 281 | P-B |
| 29 | 514,229 | 514229 | P-A |
| 30 | 832,040 | 2^3 × 5 × 11 × 31 × 61 | P/C |

`F_1=F_2=1` is two sequence occurrences of one canonical positive integer. The value `0` is one additive-zero occurrence. The next Fibonacci number is `F_31=1,346,269`.

### 2.1 Counts by distinct positive Fibonacci values

| Exact Species | Distinct values |
|---|---:|
| Monad | 1 |
| P-A | 9 |
| P-B | 13 |
| C-A | 1 |
| SQ/SQ | 1 |
| P/C | 2 |
| P/SQ | 1 |
| P/SQ/C | 1 |
| **Total** | **29** |

The 29 positive distinct values comprise 22 `P-A/P-B` values and seven other values, including the Monad. **23 distinct positive values are squarefree**, counting the Monad `1` as squarefree; the **six non-squarefree** cases are `F_6`, `F_12`, `F_18`, `F_24`, `F_25`, and `F_30`. Five of these six have indices divisible by six.

## 3. Exact recurrence and index-divisibility structure

### 3.1 Divisibility propagation

For positive `a|b`, the Fibonacci sequence satisfies

\[
F_a\mid F_b.
\]

Consequently, for `n≥5`, a **prime-valued** Fibonacci term must occur at a prime index. `F_4=3` is the exceptional composite-index prime term. Prime index is a necessary condition (from index 5 onward), not a sufficient condition: `F_19=4,181=37×113` is composite.

**Observed P-A index set through F_30:** `{3,4,5,7,11,13,17,23,29}`. The sequence starts with `F_1=F_2=1` as Monad.

### 3.2 Full prime-2 source law

The following valuation identity holds for all `n≥1`:

\[
v_2(F_n)=
\begin{cases}
0,&n\equiv1,2,4,5\pmod 6,\\
1,&n\equiv3\pmod 6,\\
3+v_2(n/6),&6\mid n.
\end{cases}
\]

In the 6-divisible progression `n=6k`, this simplifies to:

\[
\boxed{v_2(F_{6k})=3+v_2(k)}.
\]

**Exact local-state transitions at source 2:**

| Index form | 2-adic exponent | Source-local species |
|---|---:|---|
| `n=6k`, `k` odd | 3 | C-A |
| `n=6k`, `v₂(k)=1` | 4 | SQ-B |
| `n=6k`, `v₂(k)=2` | 5 | SQ-A/C-A |
| `n=6k`, `v₂(k)=3` | 6 | SQ-B |
| `n=6k`, `v₂(k)=4` | 7 | SQ-B/C-A |

The observed sample is:

| Index | Fibonacci | Source-2 power | Full Exact Species |
|---:|---:|---|---|
| 6 | 8 | 2³ | C-A |
| 12 | 144 | 2⁴ | SQ/SQ |
| 18 | 2,584 | 2³ | P/C |
| 24 | 46,368 | 2⁵ | P/SQ/C |
| 30 | 832,040 | 2³ | P/C |

**Interpretation:** the source-2 exponent is dictated by the index arithmetic; the *full* species depends on the exponent structure at every prime dividing the Fibonacci term.

### 3.3 Prime-3 source law

For all positive `n`:

\[
v_3(F_n)=
\begin{cases}
1+v_3(n),&4\mid n,\\
0,&4\nmid n.
\end{cases}
\]

Thus `F_4=3` has a singleton source 3; at index 12, `F_12=144` has `3²`, and at index 24, `F_24=46,368` has `3²`. Indices of the form `4·3^j` control progressively higher 3-adic exponents, e.g. `n=4,12,36,108,...`.

### 3.4 Prime-5 source law

For all positive `n`:

\[
\boxed{v_5(F_n)=v_5(n)}.
\]

Therefore indices divisible by `5,25,125,625,...` increase the 5-adic exponent at the corresponding powers of five. Within the bounded census, `F_25=75,025=5²×3001` contributes the `SQ-A` source at prime 5.

### 3.5 General odd-prime source law (rank of apparition)

For an odd prime `p≠5`, let `z(p)` be the *rank of apparition*: the least positive index for which `p|F_{z(p)}`. Then for every positive `n`:

\[
v_p(F_n)=
\begin{cases}
0,&z(p)\nmid n,\\
v_p(F_{z(p)})+v_p\!\left(n/z(p)\right),&z(p)\mid n.
\end{cases}
\]

For such primes, `p∤z(p)`, so in the second case the last summand equals `v_p(n)`. The constant `v_p(F_{z(p)})` is retained: it may exceed one for exceptional primes, so the rank alone is insufficient to determine the initial local source exponent.

Combined with the separate 2-adic and 5-adic formulas, this gives an **exact rule for each prime source** in the LPF/GPF ExactSignature of any Fibonacci term.

## 4. Structural observations and 5UP connections

1. **Source-local index control.** The 2-, 3-, and 5-adic exponent transitions occur at explicitly described divisibility milestones of the Fibonacci index. More generally, each odd prime source has a rank-of-apparition divisibility condition and a valuation progression.
2. **Observed species concentration.** In the finite census, `P-B` occurs 13 times and `P-A` nine times, while six terms have repeated prime factors; repeated powers appear at indices `{6,12,18,24,25,30}`.
3. **Overlapping valuation waves.** The full Exact Species arises by superposing the local source states (actual prime-exponent signatures). Thus `F_24` combines same-source `SQ-A/C-A` at 2, `SQ-A` at 3, and two singleton sources, while `F_12` combines `SQ-B` at 2 and `SQ-A` at 3.
4. **LPF versus GPF symmetry.** Ascending LPF and descending GPF signatures are reversals of one canonical source-exponent record, so their Global Species projections agree identically. The owner ordering can be changed without altering the integer or its species.
5. **Global pattern qualification.** The valuations provide source-by-source exact laws. A bounded sequence of full Global Species labels need not have a fixed ordinary period, since newly appearing prime sources and their index conditions contribute as indices grow.
6. **Potential research application.** A Fibonacci-indexed ExactSignature ledger can test exponent-wave interactions against the project’s primorial/factorial phase models and Track BC source-owner accounting. A useful record retains `(n,F_n,LPF_signature,GPF_signature,source_local_species,refined_global_species)` without multiplying arithmetic occurrences by construction histories.

## 5. Arithmetic status and reproducibility

**Universal arithmetic identities:** Fibonacci recurrence, `F_a|F_b` for `a|b`, the prime-2/3/5 valuation laws, the rank-of-apparition valuation law, uniqueness of the normalized prime-exponent map, and the reversal relation between LPF and GPF signatures.

**Exact bounded enumeration:** `F_0`–`F_30`; all values at most 1,000,000; prime-exponent factorizations and Exact Species assignments independently recomputed using integer factorization; total of 29 distinct positive values and one additive zero; one repeated positive sequence value (`1`).

**Species semantics:** The P/SQ/C local vocabulary, canonical source normalization, and same-/distinct-source relationship labels follow the research handoff and CatalanRefocus ordering specification. History multiplicity is a separate statistic and was not incorporated into Fibonacci value counts.

### Reproduction outline

1. Generate Fibonacci numbers by integer recurrence, stop before `F_31`.
2. Factor each value `>1` into prime powers; retain ascending primes with full exponents.
3. Apply the normalized local-state exponent mapping from §1 and combine states using actual source identities.
4. Reverse the source list for GPF; confirm reconstruction from each representation.
5. Independently check `v_2`, `v_3`, and `v_5` against the index identities and confirm the counts in §2.1.

## 6. Source registry

- Director-provided handoff: `5UP_LPF_GPF_ExactSignature_GlobalSpecies_Symmetry_HistorySurplus_2026-10-24_v1(1).md` (checkpoint 2026-10-24; normalized LPF/GPF signatures, Global Species, and counting conventions).
- [CatalanRefocus Step 02 — Canonical Exact Species, contributor combinatorics and ordering resolution (2026-10-19)](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view) (source-local grammar, refined 14-term species orientation, ownership conventions).
- Arithmetic cross-check carried out for this note: direct Fibonacci recurrence and complete integer factorizations through `F_30` (`sympy.factorint`), independently comparing all census species to the listed counts.
- Classical Fibonacci divisibility and prime-adic valuation identities, stated explicitly in §3 for independent mathematical use.

**Ledger intent:** self-contained, additive research checkpoint; no modifications to earlier ledgers, scripts, or theorem kernels.
