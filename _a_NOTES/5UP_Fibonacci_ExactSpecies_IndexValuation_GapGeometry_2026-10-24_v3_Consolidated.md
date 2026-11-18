# 5UP–MUR–Space — Fibonacci Exact Species, Index-Valuation Patterns, and Gap Geometry

**Checkpoint:** 2026-10-24  
**Version:** v3 consolidated (v1 + v2 + v3; self-contained)  
**Destination:** `5UP-MUR-Space/Working/5UP-Project-Coordination-Folders/LedgerLog/`  
**Coverage:** Fibonacci `F_0`–`F_100` complete factorizations and Exact Species; v2 modular index-valuation census through 100,000 for 26 prime sources; v3 gap and wave-coordinate formulations.  
**Custody:** newly versioned additive checkpoint; existing v1, v2, source files, logs, kernels, and ledgers unchanged.

## Version lineage and scope

| Checkpoint | Included research | Evidence class |
|---|---|---|
| **v1** (2026-10-24) | `F_0`–`F_30` ExactSignature and species census, 29 distinct positive values, index-divisibility laws, LPF/GPF symmetry, initial Fibonacci / 5UP relationships | Exact finite enumeration; classical universal index identities |
| **v2** (2026-10-24) | Retains v1 and extends full census through `F_100`, 99 distinct positive values; 26 source primes × 100,000 indices = **2,600,000** reported modular prime-valuation checks, **0** mismatches | Exact 101-row Fibonacci value/signature reconstruction independently rechecked for v3; modular audit result inherited from the v2 checkpoint |
| **v3** (2026-10-24) | Species-procession interior gaps; Fibonacci-index gap equations; Binet/Golden Ratio closed form; fixed factorial/primorial wave-coordinates; cross-species transitions; a new 12-index source-2 subsequence gap recurrence | Exact algebraic derivations and specific numerical examples; new infinite recurrence supplied with proof |

**Organization.** Part I reproduces the complete v2 record, which already contains the full v1 bounded census and identities. Part II adds v3 research and calculations. Appendix A additionally preserves the **entire original v1 source text** for version-by-version audit and recoverability. Repeated tables in the source appendix are archival, not additional counted terms.

**Counting convention.** `F_0=0` is an additive zero; `F_1=F_2=1` is one distinct positive integer with two sequence occurrences. No historical construction multiplicity is added to arithmetic-value counts.

---

# Part I — v1 and v2 Exact Species research (v2 source preserved)

# 5UP–MUR–Space — Fibonacci Exact Species and Index-Valuation Patterns

**Checkpoint:** 2026-10-24  
**Version:** v2, additive extended research checkpoint (supersedes census limits of v1; v1 preserved)  
**Destination:** `5UP-MUR-Space/Working/5UP-Project-Coordination-Folders/LedgerLog/`  
**Coverage:** full prime factorization and species census `F_0`–`F_100`; modular index-valuation audit for `n=1`–`100,000` across 26 primes `p≤101`  
**Arithmetic status:** universal algebraic identities; exact factorizations of `F_1`–`F_100`; 2,600,000 modular valuation comparisons with zero discrepancies  
**Custody:** additive v2 file; previous v1, source data, scripts, existing Drive ledgers, and kernels unchanged


**v2 update — 2026-10-24.** The original `F_0`–`F_30` table remains below. This revision adds the complete factorizations and species labels for `F_31`–`F_100`, a cumulative 99-distinct-positive-value census through `F_100`, and an independently rerun **26-prime × 100,000-index** validation of the prime-adic index laws. The largest term fully factored is `F_100 = 354224848179261915075`. For `F_100000`, computations use modular Fibonacci residues rather than construction/factorization of the 20,899-digit integer.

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

### 2.2 Extension: exact factorizations and species, `F_31`–`F_100`

All factors in the table were independently obtained from the Fibonacci recurrence and exact integer factorization. Prime sources are displayed in ascending (LPF) order; source exponent identities are preserved for same-source SQ/C distinctions.

| n | F_n | LPF ExactSignature | Exact Species |
|---:|---:|---|---|
| 31 | 1,346,269 | 557 × 2417 | P-B |
| 32 | 2,178,309 | 3 × 7 × 47 × 2207 | P-B |
| 33 | 3,524,578 | 2 × 89 × 19801 | P-B |
| 34 | 5,702,887 | 1597 × 3571 | P-B |
| 35 | 9,227,465 | 5 × 13 × 141961 | P-B |
| 36 | 14,930,352 | 2^4 × 3^3 × 17 × 19 × 107 | P/SQ/C |
| 37 | 24,157,817 | 73 × 149 × 2221 | P-B |
| 38 | 39,088,169 | 37 × 113 × 9349 | P-B |
| 39 | 63,245,986 | 2 × 233 × 135721 | P-B |
| 40 | 102,334,155 | 3 × 5 × 7 × 11 × 41 × 2161 | P-B |
| 41 | 165,580,141 | 2789 × 59369 | P-B |
| 42 | 267,914,296 | 2^3 × 13 × 29 × 211 × 421 | P/C |
| 43 | 433,494,437 | 433494437 | P-A |
| 44 | 701,408,733 | 3 × 43 × 89 × 199 × 307 | P-B |
| 45 | 1,134,903,170 | 2 × 5 × 17 × 61 × 109441 | P-B |
| 46 | 1,836,311,903 | 139 × 461 × 28657 | P-B |
| 47 | 2,971,215,073 | 2971215073 | P-A |
| 48 | 4,807,526,976 | 2^6 × 3^2 × 7 × 23 × 47 × 1103 | P/SQ |
| 49 | 7,778,742,049 | 13 × 97 × 6168709 | P-B |
| 50 | 12,586,269,025 | 5^2 × 11 × 101 × 151 × 3001 | P/SQ |
| 51 | 20,365,011,074 | 2 × 1597 × 6376021 | P-B |
| 52 | 32,951,280,099 | 3 × 233 × 521 × 90481 | P-B |
| 53 | 53,316,291,173 | 953 × 55945741 | P-B |
| 54 | 86,267,571,272 | 2^3 × 17 × 19 × 53 × 109 × 5779 | P/C |
| 55 | 139,583,862,445 | 5 × 89 × 661 × 474541 | P-B |
| 56 | 225,851,433,717 | 3 × 7^2 × 13 × 29 × 281 × 14503 | P/SQ |
| 57 | 365,435,296,162 | 2 × 37 × 113 × 797 × 54833 | P-B |
| 58 | 591,286,729,879 | 59 × 19489 × 514229 | P-B |
| 59 | 956,722,026,041 | 353 × 2710260697 | P-B |
| 60 | 1,548,008,755,920 | 2^4 × 3^2 × 5 × 11 × 31 × 41 × 61 × 2521 | P/SQ |
| 61 | 2,504,730,781,961 | 4513 × 555003497 | P-B |
| 62 | 4,052,739,537,881 | 557 × 2417 × 3010349 | P-B |
| 63 | 6,557,470,319,842 | 2 × 13 × 17 × 421 × 35239681 | P-B |
| 64 | 10,610,209,857,723 | 3 × 7 × 47 × 1087 × 2207 × 4481 | P-B |
| 65 | 17,167,680,177,565 | 5 × 233 × 14736206161 | P-B |
| 66 | 27,777,890,035,288 | 2^3 × 89 × 199 × 9901 × 19801 | P/C |
| 67 | 44,945,570,212,853 | 269 × 116849 × 1429913 | P-B |
| 68 | 72,723,460,248,141 | 3 × 67 × 1597 × 3571 × 63443 | P-B |
| 69 | 117,669,030,460,994 | 2 × 137 × 829 × 18077 × 28657 | P-B |
| 70 | 190,392,490,709,135 | 5 × 11 × 13 × 29 × 71 × 911 × 141961 | P-B |
| 71 | 308,061,521,170,129 | 6673 × 46165371073 | P-B |
| 72 | 498,454,011,879,264 | 2^5 × 3^3 × 7 × 17 × 19 × 23 × 107 × 103681 | P/SQ/C |
| 73 | 806,515,533,049,393 | 9375829 × 86020717 | P-B |
| 74 | 1,304,969,544,928,657 | 73 × 149 × 2221 × 54018521 | P-B |
| 75 | 2,111,485,077,978,050 | 2 × 5^2 × 61 × 3001 × 230686501 | P/SQ |
| 76 | 3,416,454,622,906,707 | 3 × 37 × 113 × 9349 × 29134601 | P-B |
| 77 | 5,527,939,700,884,757 | 13 × 89 × 988681 × 4832521 | P-B |
| 78 | 8,944,394,323,791,464 | 2^3 × 79 × 233 × 521 × 859 × 135721 | P/C |
| 79 | 14,472,334,024,676,221 | 157 × 92180471494753 | P-B |
| 80 | 23,416,728,348,467,685 | 3 × 5 × 7 × 11 × 41 × 47 × 1601 × 2161 × 3041 | P-B |
| 81 | 37,889,062,373,143,906 | 2 × 17 × 53 × 109 × 2269 × 4373 × 19441 | P-B |
| 82 | 61,305,790,721,611,591 | 2789 × 59369 × 370248451 | P-B |
| 83 | 99,194,853,094,755,497 | 99194853094755497 | P-A |
| 84 | 160,500,643,816,367,088 | 2^4 × 3^2 × 13 × 29 × 83 × 211 × 281 × 421 × 1427 | P/SQ |
| 85 | 259,695,496,911,122,585 | 5 × 1597 × 9521 × 3415914041 | P-B |
| 86 | 420,196,140,727,489,673 | 6709 × 144481 × 433494437 | P-B |
| 87 | 679,891,637,638,612,258 | 2 × 173 × 514229 × 3821263937 | P-B |
| 88 | 1,100,087,778,366,101,931 | 3 × 7 × 43 × 89 × 199 × 263 × 307 × 881 × 967 | P-B |
| 89 | 1,779,979,416,004,714,189 | 1069 × 1665088321800481 | P-B |
| 90 | 2,880,067,194,370,816,120 | 2^3 × 5 × 11 × 17 × 19 × 31 × 61 × 181 × 541 × 109441 | P/C |
| 91 | 4,660,046,610,375,530,309 | 13^2 × 233 × 741469 × 159607993 | P/SQ |
| 92 | 7,540,113,804,746,346,429 | 3 × 139 × 461 × 4969 × 28657 × 275449 | P-B |
| 93 | 12,200,160,415,121,876,738 | 2 × 557 × 2417 × 4531100550901 | P-B |
| 94 | 19,740,274,219,868,223,167 | 2971215073 × 6643838879 | P-B |
| 95 | 31,940,434,634,990,099,905 | 5 × 37 × 113 × 761 × 29641 × 67735001 | P-B |
| 96 | 51,680,708,854,858,323,072 | 2^7 × 3^2 × 7 × 23 × 47 × 769 × 1103 × 2207 × 3167 | P/SQ/C |
| 97 | 83,621,143,489,848,422,977 | 193 × 389 × 3084989 × 361040209 | P-B |
| 98 | 135,301,852,344,706,746,049 | 13 × 29 × 97 × 6168709 × 599786069 | P-B |
| 99 | 218,922,995,834,555,169,026 | 2 × 17 × 89 × 197 × 19801 × 18546805133 | P-B |
| 100 | 354,224,848,179,261,915,075 | 3 × 5^2 × 11 × 41 × 101 × 151 × 401 × 3001 × 570601 | P/SQ |

### 2.3 Cumulative species counts through `F_100`

Deduplicate `F_1=F_2=1` for arithmetic-value counts; `F_0=0` remains the single additive-zero occurrence. The range `F_1`–`F_100` has 99 **distinct positive integer values**; `F_31`–`F_100` adds 70 new distinct positive values.

| Exact Species | Distinct values |
|---|---:|
| Monad | 1 |
| P-A | 12 |
| P-B | 64 |
| C-A | 1 |
| SQ/SQ | 1 |
| P/C | 7 |
| P/SQ | 9 |
| P/SQ/C | 4 |
| **Total** | **99** |


- **Squarefree:** 77 distinct positive values (including Monad 1).
- **Non-squarefree:** 22 distinct positive values, at indices `F_6`, `F_12`, `F_18`, `F_24`, `F_25`, `F_30`, `F_36`, `F_42`, `F_48`, `F_50`, `F_54`, `F_56`, `F_60`, `F_66`, `F_72`, `F_75`, `F_78`, `F_84`, `F_90`, `F_91`, `F_96`, `F_100`.
- **Original `F_0`–`F_30` subcensus:** 23 squarefree and six non-squarefree distinct positive values. Newly added indices contribute 54 squarefree and 16 non-squarefree values.
- **Fibonacci prime entries through `F_100`:** 12 P-A values (`n = 3,4,5,7,11,13,17,23,29,43,47,83`).

### 2.4 Expanded illustrative exponent collisions

| Index | Exact factor source(s) | Structural explanation | Global Exact Species |
|---:|---|---|---|
| 36 | `2^4`, `3^3` | square-only prime 2, cube prime 3, plus singleton sources | P/SQ/C |
| 48 | `2^6`, `3^2` | two square-only sources, with singleton sources | P/SQ |
| 50 | `5^2` | index `5^2` produces 5-adic square | P/SQ |
| 56 | `7^2` | index `7·z(7)=56` produces 7-adic square | P/SQ |
| 72 | `2^5`, `3^3` | prime 2 same-source SQ/C, prime 3 pure cube, plus singletons | P/SQ/C |
| 91 | `13^2` | index `13·z(13)=91` produces 13-adic square | P/SQ |
| 96 | `2^7`, `3^2` | higher same-source SQ/C and another square source | P/SQ/C |
| 100 | `5^2` | 5-adic square at an index divisible by 25 | P/SQ |

These larger cases refine the initial observation that five of the first six non-squarefree terms appear at multiples of six: rank-of-apparition cycles also generate repeated exponents away from multiples of six (for example, at indices 25, 50, 56, 75, 91, and 100).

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

## 5. Expanded validation protocol (`v2`)

### 5.1 Factorization audit through index 100

For each `1 ≤ n ≤ 100`, the Fibonacci integer `F_n` was generated by the recurrence, factorized with `sympy.factorint`, reconstructed by multiplying all prime powers, and mapped to its LPF-first exponent map and global species. The 70 new table rows above are the direct integer results. This is a **complete prime factorization census through `F_100`**, with at most 21 decimal digits per term.

### 5.2 Valuation audit through index 100,000

The 26 tested primes are

`2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101`.

For each prime and each index `1 ≤ n ≤ 100,000`, independently compute the residue `F_n mod p^B` by iterative modular Fibonacci recurrence (`B=32` at `p=2`; `B=20` at all other listed primes), extract its exact observed exponent `v_p(F_n)` from the residue (checking that the residue is nonzero), and compare against:

1. the full 2-adic law in §3.2;
2. `v_5(F_n)=v_5(n)` at prime 5;
3. the rank-of-apparition formula at every other prime, including 3.

For the odd-prime laws, the rank `z(p)` was calculated independently from Fibonacci residues modulo `p`, and the baseline `v_p(F_{z(p)})` was calculated by exact integer arithmetic. This avoids using the prediction to synthesize the observed residue.

**Result:** `26 × 100,000 = 2,600,000` individual valuation comparisons; **zero mismatches**, zero insufficient-modulus cases. Maximum observed 2-adic exponent in this range was `17`; the modular precision covered it. These are bounded computational checks, while the valuation formulas in §3 retain their mathematical universal status.

| Prime p | Rank z(p) | Initial exponent at rank | Max observed exponent, n≤100000 |
|---:|---:|---:|---:|
| 2 | special law | special law | 17 |
| 3 | 4 | 1 | 10 |
| 5 | special law | special law | 7 |
| 7 | 8 | 1 | 5 |
| 11 | 10 | 1 | 4 |
| 13 | 7 | 1 | 4 |
| 17 | 9 | 1 | 4 |
| 19 | 18 | 1 | 3 |
| 23 | 24 | 1 | 3 |
| 29 | 14 | 1 | 3 |
| 31 | 30 | 1 | 3 |
| 37 | 19 | 1 | 3 |
| 41 | 20 | 1 | 3 |
| 43 | 44 | 1 | 3 |
| 47 | 16 | 1 | 3 |
| 53 | 27 | 1 | 3 |
| 59 | 58 | 1 | 2 |
| 61 | 15 | 1 | 3 |
| 67 | 68 | 1 | 2 |
| 71 | 70 | 1 | 2 |
| 73 | 37 | 1 | 2 |
| 79 | 78 | 1 | 2 |
| 83 | 84 | 1 | 2 |
| 89 | 11 | 1 | 3 |
| 97 | 49 | 1 | 2 |
| 101 | 50 | 1 | 2 |

### 5.3 Source-order checks and applicability

The resulting ExactSignature is reconstructed from distinct source primes and their exact exponents. Its LPF and GPF representations are the ascending and descending traversal of one map. Global Species labels depend on the same map and remain invariant under that reversal. The high-index modular test verifies individual local source exponents for 26 primes; exact factorization of all `F_n` beyond `F_100` requires a separate factorization pass if complete Global Species labels are desired.


## 6. Arithmetic status and reproducibility

**Universal arithmetic identities:** Fibonacci recurrence, `F_a|F_b` for `a|b`, the prime-2/3/5 valuation laws, the rank-of-apparition valuation law, uniqueness of the normalized prime-exponent map, and the reversal relation between LPF and GPF signatures.

**Exact bounded enumeration:** The original `F_0`–`F_30` subcensus (29 distinct positive values) is retained. This revision extends exact integer factorization and species assignment through `F_100` (99 distinct positive values), with a separate valuation comparison at 100,000 indices for each of 26 prime sources (2,600,000 matches). One additive zero and the duplicate value `F_1=F_2=1` are counted under the conventions in §1.

**Species semantics:** The P/SQ/C local vocabulary, canonical source normalization, and same-/distinct-source relationship labels follow the research handoff and CatalanRefocus ordering specification. History multiplicity is a separate statistic and was not incorporated into Fibonacci value counts.

### Reproduction outline

1. Generate Fibonacci numbers by integer recurrence, stop after `F_100` for full factorization.
2. Factor each value `>1` into prime powers; retain ascending primes with full exponents.
3. Apply the normalized local-state exponent mapping from §1 and combine states using actual source identities.
4. Reverse the source list for GPF; confirm reconstruction from each representation.
5. Confirm cumulative counts in §2.3; separately check valuations for all `n≤100,000` at the 26 source primes listed in §5.2 using modular recurrence and prime-adic extraction.

## 7. Source registry

- Director-provided handoff: `5UP_LPF_GPF_ExactSignature_GlobalSpecies_Symmetry_HistorySurplus_2026-10-24_v1(1).md` (checkpoint 2026-10-24; normalized LPF/GPF signatures, Global Species, and counting conventions).
- [CatalanRefocus Step 02 — Canonical Exact Species, contributor combinatorics and ordering resolution (2026-10-19)](https://drive.google.com/file/d/1esscvaQxRsSRwRuZr-0EhaQ1WvXDNVz2/view) (source-local grammar, refined 14-term species orientation, ownership conventions).
- Arithmetic checks: direct Fibonacci recurrence and complete integer factorization through `F_100` (`sympy.factorint`); independent modular prime-adic valuation census for 26 primes and 100,000 indices each, with zero discrepancies.
- Classical Fibonacci divisibility and prime-adic valuation identities, stated explicitly in §3 for independent mathematical use.

**Ledger intent:** self-contained v2 additive research checkpoint; preserves v1 and does not modify earlier ledgers, scripts, or theorem kernels.


---

# Part II — v3 additions: Fibonacci Exact Species gap geometry and 5UP wave placement

## 8. Source and new contribution

The supplied conversation **`Origins of the Fibonacci Sequence.pdf`** (four pages; Gemini dialogue exported on 2026-10-24) contains: the Liber Abaci rabbit motivation; the Fibonacci recurrence; the characteristic equation `r²−r−1=0`; the Golden Ratio / conjugate and Binet formula; and, in its concluding section, **interior gap formulas organized by Exact Species** together with the decomposition of an arithmetic position into fixed-anchor 5UP wave coordinates. The gap formulas, wave coordinates, and comments on interleaving are the substantive new connections to the project. The arithmetic below corrects the PDF's visual extraction of the square-root symbol and explicitly distinguishes a selected species procession from the full physical integer line.

**Source status labels used here:**

- **SOURCE (v3):** formulas or conceptual connections present in the supplied conversation;
- **DERIVED (v3):** exact algebraic consequences worked out in this checkpoint;
- **BOUNDED (v1/v2):** finite Fibonacci factorization and modular tests as recorded in Part I.

## 9. ExactGapSignature for source-selected species processions

Let `S` be a specified population of positive integers carrying a selected Exact Species/signature or source-local pattern. Order its **distinct physical members** strictly increasingly:

\[
 x_0 < x_1 < x_2 < \cdots, \qquad x_i\in S.
\]

Define the **step** and the **open-interior gap**:

\[
 \Delta_i(S):=x_{i+1}-x_i,\qquad
 \boxed{G_i(S):=x_{i+1}-x_i-1=\Delta_i(S)-1.}
\]

Thus `G_i` is the exact count of *all integer positions strictly between two successive selected members*. It is not an assertion that all those positions are primes or composites. If two distinct selected members are consecutive integers, `G_i=0`.

### 9.1 Fixed-base, prime-source gap identity — SOURCE (v3)

For a **fixed** positive integer `B`, a fixed exponent `e≥1`, and increasing eligible prime sources `q_i` such that every product `B q_i^e` remains in the chosen source-indexed species family, put `x_i=B q_i^e`. Then

\[
\boxed{G_i=B\left(q_{i+1}^{e}-q_i^{e}\right)-1.}
\]

**Proof:** subtract `x_i` from `x_{i+1}` and subtract one. The constraint that `B` remains fixed is essential; when the other prime sources vary, one must instead compute the two complete products directly.

| Selected source pattern | Consecutive eligible members | Open-interior gap |
|---|---|---|
| **P-B**, with fixed singleton `p` | `p q_i`, `p q_{i+1}` | `p(q_{i+1}-q_i)−1` |
| **P/SQ**, with fixed square `p²` | `p² q_i`, `p² q_{i+1}` | `p²(q_{i+1}-q_i)−1` |
| **P/C**, with fixed cube `p³` | `p³ q_i`, `p³ q_{i+1}` | `p³(q_{i+1}-q_i)−1` |
| **SQ/SQ**, distinct source primes | `p² q_i²`, `p² q_{i+1}²` | `p²(q_{i+1}²-q_i²)−1` |
| **Pure SQ-A**, successive eligible primes | `p_i²`, `p_{i+1}²` | `p_{i+1}²-p_i²−1` |
| **Pure C-A**, successive eligible primes | `p_i³`, `p_{i+1}³` | `p_{i+1}³-p_i³−1` |
| **Pure SQ-B**, fixed even depth `2r≥4` | `p_i^{2r}`, `p_{i+1}^{2r}` | `p_{i+1}^{2r}-p_i^{2r}−1` |

**Source-order conditions.** Actual prime identities are retained, so `q_i≠p` in the mixed-source rows. Where `p` is designated as the **fixed GPF owner**, enforce `q_i<p` (equality yields a pure power and a different canonical species). A fixed **LPF owner** instead requires the varying source to exceed it. The formulas are exact in either valid orientation.

**Global versus refined labels.** The table identifies source-indexed constructions. A coarse global class such as `P/SQ` may contain several refined configurations. Consecutiveness is always relative to the **chosen ordered population**; the full global species can interleave with other source families.

### 9.2 Cross-species and within-species transitions — SOURCE (v3) + DERIVED clarification

Let `S_1,…,S_t` be disjoint canonically classified populations in a physical interval, and let `U=∪ S_j`. Sort `U` into a strictly increasing sequence `y_0<y_1<…`. Each transition has an **ordered species-label pair**

\[
(\sigma(y_i),\sigma(y_{i+1}))
\]

and gap `G_i=y_{i+1}-y_i-1`. The same-label case is a within-species transition; different labels are cross-species transitions. This preserves the actual interleaving, and makes a directed cross-family gap ledger well-defined. If `U` is restricted to Fibonacci values, the transitions are between Fibonacci values; if `U` is the full positive-integer species ledger, they are physical-neighbor transitions. These are different sampling universes and should have separate columns.

## 10. Fibonacci recurrence, Golden Ratio, and exact indexed gap equations

### 10.1 Standard recurrence and characteristic roots — SOURCE (v3)

Use `F_0=0`, `F_1=1` and `F_{n+2}=F_{n+1}+F_n`. The characteristic polynomial is

\[
r^2-r-1=0,
\quad \phi=\frac{1+\sqrt5}{2},\quad
\psi=\frac{1-\sqrt5}{2}=1-\phi.
\]

Thus the **exact Binet formula** is

\[
\boxed{F_n=\frac{\phi^n-\psi^n}{\sqrt5}}.
\]

The PDF's text extraction omits or misrenders the radical in a few locations; `√5` is the required denominator and appears in the correctly normalized equations here. For `n≥1`, `F_{n+1}/F_n → φ` as `n→∞`.

### 10.2 General between-Fibonacci open gap — DERIVED (v3)

For any distinct indices `0≤a<b` with distinct Fibonacci values, the integer-position gap is

\[
\boxed{
G_F(a,b):=F_b-F_a-1=
\frac{\phi^b-\psi^b-\phi^a+\psi^a}{\sqrt5}-1.
}
\]

This is an **exact** identity, not an approximation based on `φ^n/√5`. It applies to arbitrarily distant Fibonacci indices and to any source-selected subset as soon as the two endpoint indices are specified.

For **consecutive ordinary Fibonacci terms** with `n≥2`, the recurrence simplifies the gap further:

\[
\boxed{G_F(n,n+1)=F_{n+1}-F_n-1=F_{n-1}-1.}
\]

**Proof:** `F_{n+1}=F_n+F_{n-1}`. The equation provides a direct gap calculator even when the global Exact Species changes from `F_n` to `F_{n+1}`.

### 10.3 A cross-species Fibonacci example — DERIVED (v3)

At index 24, `F_24=46,368=2⁵·3²·7·23` has global species `P/SQ/C`. At index 25, `F_25=75,025=5²·3001` has global species `P/SQ`. They are consecutive Fibonacci values, and

\[
\boxed{G_F(24,25)=75{,}025-46{,}368-1=28{,}656=F_{23}-1.}
\]

The transition label is `(P/SQ/C → P/SQ)`. This is a cross-species transition **within the Fibonacci-indexed subledger**, with an open interval of 28,656 physical integer positions.

## 11. A universal source-2 Exact Species gap subsequence

### 11.1 Exact index selection — inherited v1/v2 law + DERIVED (v3)

By the universal valuation identity in §3.2,

\[
 v_2(F_{6k})=3+v_2(k).
\]

Therefore, precisely for indices `n=6k` with `k` **odd**, i.e.

\[
 \boxed{n_j=6+12j\quad (j=0,1,2,\ldots),}
\]

the source `p=2` has exponent **exactly 3**, so its local state is `C-A`. Other prime sources can vary, and therefore the **complete global Exact Species** may be `C-A`, `P/C`, or another class containing a cube-source contribution.

| `j` | Index `n_j` | `F_{n_j}` | Source-2 exponent/state | Full global species | Gap to next selected `F_{n_{j+1}}` |
|---:|---:|---:|---|---|---:|
| 0 | 6 | 8 | `2³`, local C-A | C-A | 2,575 |
| 1 | 18 | 2,584 | `2³`, local C-A | P/C | 829,455 |
| 2 | 30 | 832,040 | `2³`, local C-A | P/C | 267,082,255 |
| 3 | 42 | 267,914,296 | `2³`, local C-A | P/C | — |

Here consecutive means consecutive in the **source-2 `C-A` Fibonacci subsequence**, not consecutive ordinary Fibonacci indices.

### 11.2 New exact second-order recurrence — DERIVED (v3)

Define `a_j=F_{6+12j}`. Binet's formula gives roots `φ¹²` and `ψ¹²` for this indexed subsequence. Their sum is the Lucas number

\[
L_{12}=\phi^{12}+\psi^{12}=322,
\]

and their product is `(φψ)¹² = (−1)¹²=1`. Therefore:

\[
\boxed{a_{j+2}=322a_{j+1}-a_j\qquad(j\ge0).}
\]

Set `D_j=a_{j+1}-a_j` and `G_j=D_j-1`. Taking consecutive differences preserves the homogeneous recurrence for `D_j`; substituting `D_j=G_j+1` gives the **affine exact gap recurrence**

\[
\boxed{G_{j+2}=322G_{j+1}-G_j+320\qquad(j\ge0).}
\]

This is an **infinite identity for the specified Fibonacci source-local species subsequence**. Its first two open gaps are `G_0=2,575` and `G_1=829,455`; the recurrence yields

\[
G_2=322(829{,}455)-2{,}575+320=267{,}082{,}255,
\]

matching `F_42−F_30−1`. Because it is an exact integer recurrence, this formula produces further selected-source gap lengths without factoring every Fibonacci value.

## 12. Factorial/primorial wave-coordinate bridge — SOURCE (v3) + DERIVED examples

Choose a fixed positive factorial anchor `A=N!`, primorial `W=N#`, and integer `Γ=A/W`. Every nonnegative integer `x` has unique full-wave coordinates

\[
\boxed{x=jA+u,\qquad 0\le u<A,}
\]

and

\[
\boxed{u=cW+a,\qquad 0\le c<\Gamma,\quad0\le a<W.}
\]

These equations apply to **all** physical integer positions, including primes, composites and residue slots excluded by narrower filters. Given successive selected members `x_i=j_iA+u_i` and `x_{i+1}=j_{i+1}A+u_{i+1}`, the exact open gap is

\[
\boxed{G_i=(j_{i+1}-j_i)A+(u_{i+1}-u_i)-1.}
\]

**Proof:** substitute the two full-wave representations in `G_i=x_{i+1}-x_i-1`.

### 12.1 Worked wave translation at `A=5!=120`, `W=5#=30`, `Γ=4` — DERIVED (v3)

| Fibonacci term | Physical value `x` | Wave `j` | Slot `u` | Wheel `c` | Residue `a` | Global species |
|---|---:|---:|---:|---:|---:|---|
| `F_6` | 8 | 0 | 8 | 0 | 8 | C-A |
| `F_18` | 2,584 | 21 | 64 | 2 | 4 | P/C |
| `F_30` | 832,040 | 6,933 | 80 | 2 | 20 | P/C |
| `F_24` | 46,368 | 386 | 48 | 1 | 18 | P/SQ/C |
| `F_25` | 75,025 | 625 | 25 | 0 | 25 | P/SQ |

Two within-selected-source gaps:

\[
G(F_6,F_{18})=(21-0)120+(64-8)-1=2{,}575,
\]

\[
G(F_{18},F_{30})=(6{,}933-21)120+(80-64)-1=829{,}455.
\]

One cross-global-species Fibonacci transition:

\[
G(F_{24},F_{25})=(625-386)120+(25-48)-1=28{,}656.
\]

**Interpretation:** the source-index/classification calculus and the full-wave physical-coordinate calculus give exactly the same gap counts, including signed changes in wave slot `u`. The index recurrences can produce candidate endpoints, and the unique wave decomposition then identifies their factorial/primorial phase locations.

## 13. Integration with 5UP research and reproducibility

### 13.1 Recommended canonical row fields

For a Fibonacci Exact Species gap ledger, use **one row per canonical occurrence** (and a separate unique-integer key for the duplicate Fibonacci value 1):

| Field group | Example fields | Purpose |
|---|---|---|
| Index and value | `fib_index`, `fib_value` | Exact recurrence and occurrence identity |
| Arithmetic sources | `lpf_exact_signature`, `gpf_exact_signature`, `source_exponent_map` | Source-identical ascending/descending views |
| Species | `source_local_states`, `refined_species`, `global_species` | Same- vs distinct-prime contributors |
| Index laws | `rank_of_apparition`, `v_p(F_n)`, `index_val_law` | Exact index-phase control |
| Physical placement | `anchor_A`, `primorial_W`, `wave_j`, `slot_u`, `wheel_c`, `residue_a` | Factorial/primorial wave phase |
| Transition | `successor_index`, `successor_value`, `from_species`, `to_species`, `delta`, `open_gap` | Within-/cross-species directed gap |
| Selection and provenance | `population_filter`, `selection_universe`, `verification_method`, `checkpoint_version` | Avoid conflating adjacent Fibonacci terms, source-selected members, and physically adjacent global integers |

**Invariants / acceptance checks:**

1. `F_{n+2}=F_{n+1}+F_n`; factorization reconstructs `F_n` in the bounded full-factorization range.
2. LPF/GPF signatures reverse the same prime-exponent map; species is invariant under source ordering.
3. Every selected gap satisfies `open_gap=next_value−value−1` and `delta=open_gap+1`.
4. For fixed-source rows the declared `B`, `e`, and prime distinctness/owner eligibility remain constant as required.
5. `x=jA+u=jA+cW+a`; the direct and wave-derived open gaps agree exactly.
6. For the `n_j=6+12j` source-2 cube-state subsequence, `v₂(F_{n_j})=3` and the `322`-coefficient recurrences hold.
7. Alternate construction-history multiplicities remain metadata attached to a **single** integer; they do not replicate Fibonacci terms or gap positions.

### 13.2 Mathematical status

| Statement | Status |
|---|---|
| Normalized ExactSignature uniqueness, LPF/GPF reversal, local exponent-species mapping | Universal exact from prime factorization and source grammar |
| Fibonacci recurrence, Binet formula, `F_a|F_b` for `a|b`, prime-valuation formulas in Part I | Universal arithmetic identities |
| `G=x_{i+1}−x_i−1` and fixed-base/pure-power interior gap formulas | Universal exact within stated population/selection assumptions |
| `G_F(a,b)` Binet difference and `G_F(n,n+1)=F_{n-1}−1` | Universal exact indexed gap identities |
| `a_{j+2}=322a_{j+1}−a_j` and `G_{j+2}=322G_{j+1}−G_j+320` for `a_j=F_{6+12j}` | Universal exact source-local subsequence identities (derived in v3) |
| Wave-coordinate and wave-gap equations | Universal exact for fixed integral anchor `A>0` (factorial/primorial refinement when `W|A`) |
| Complete factorization and Full Species through `F_100` | Exactly enumerated and independently rechecked in v3; 99 distinct positive values |
| 2,600,000 prime-valuation checks through index 100,000 | Finite computational audit **reported in v2**; original per-comparison results remain under the v2 audit provenance |
| A numerical frequency or bound for transitions among *all* 5UP global species | Future physical interleaving census, with sample universe fixed explicitly |

### 13.3 Reproduction plan (bounded)

1. Generate `F_0…F_100` by integer recurrence; parse the preserved v2 source tables and verify every value and each product of listed primes. The v3 composition check performed this exact table reconstruction for indices `0…100` and reproduced v2's species counts.
2. Reproduce the inherited v2 valuation audit as a separate modular test if desired; it uses 26 primes and 100,000 indices for each prime and does not factor `F_100000`.
3. Select a source-state filter, e.g. indices `n≡6 (mod 12)`. Compute the selected values and direct open gaps; verify the `322` subsequence and affine-gap recurrences.
4. Choose a factorial anchor and primorial divisor, calculate `(j,u,c,a)` from Euclidean quotient and remainder, and confirm exact physical gaps in both coordinate forms.
5. For a global interleaving census, choose whether adjacency means *successive Fibonacci values*, *successive members of one source-filtered set*, or *adjacent entries in the full physical 5UP ledger*; maintain separate output statistics for each.

### 13.4 Sources and custody

- **v1 original:** `5UP_Fibonacci_ExactSpecies_IndexValuation_Patterns_2026-10-24_v1.md`, preserved in Appendix A.
- **v2 original:** `5UP_Fibonacci_ExactSpecies_IndexValuation_Patterns_2026-10-24_v2.md`, reproduced as Part I.
- **v3 conversation source:** Director-provided `Origins of the Fibonacci Sequence.pdf` (4 pages, 2026-10-24), especially the Binet derivation (pp. 1–3) and species gap/wave placement discussion (pp. 3–4).
- **Exact Species grammar:** `5UP_LPF_GPF_ExactSignature_GlobalSpecies_Symmetry_HistorySurplus_2026-10-24_v1(1).md` and CatalanRefocus Step 02 canonical source-ordering guide (as cited in Part I).
- **New v3 calculations:** direct recurrence/algebraic proofs for indexed gaps, Lucas `L_12=322` subsequence, and sample `5!`/`5#` wave coordinates.

**Data integrity:** this checkpoint is a new v3 file. It neither updates previous v1/v2 files nor modifies existing Drive ledgers or Lean kernels.


---

# Appendix A — original v1 checkpoint (verbatim archival snapshot)

The following is the original v1 Markdown source, retained for exact version-lineage review. It duplicates the initial subset of the v2 census in Part I and must not be added as a separate observed population.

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

