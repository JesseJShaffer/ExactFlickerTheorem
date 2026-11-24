# 5UP — Third Cohort Comparison: Power-of-2 Parity vs Two Singletons

**Finite exact PA–PA radius survey, 2026-11-22.** A standalone extension of `5UP_Power2_Exponent_Parity_Split_v1_2026-11-22`, retaining every original power-of-two anchor and identical prime-radius conventions. This is numerical research, not a Lean proof or a claim of universal gap inequalities.

## Cohorts, source-accurate species meaning

We use the requested *two singletons* to mean exactly two distinct exponent-one prime contributors in the **even target**:

\[E=2p,\quad p\ge5\text{ prime}.\]

Thus `Spec(E)` is the squarefree two-singleton P-B configuration; no square or cube factor occurs in E. Its midpoint is `M=p`. By construction all targets have the trivial **diagonal** Goldbach pair `p+p=E` (radius zero). The diagonal is retained in total PA–PA pairs but excluded from the meaningful strictly-positive-radius and first-strict-witness comparisons.

The two prior power cohorts refer to midpoint `M=2^k` (hence `E=2^(k+1)`):

- **k even**: M square, E08 mod12; six k in {10,12,14,16,18,20};
- **k odd**: M twice a square, E04 mod12; six k in {11,13,15,17,19,21};
- a cube midpoint is a different flag (3 | k), not synonymous with odd k;
- **two singletons**: `E=2p`, with p ≡1 or 5 (mod6) giving E02 or E10 respectively.

All four participating E-rails have one permitted high-prime radius residue class mod6: r≡3 (mod6) for pure 2-power even targets (E04/E08), and r≡0 (mod6) for two-singleton E02/E10 (with the optional r=0 diagonal). This is a *different rail phase*, which the comparison does not erase or interpret as a pure species effect.

## Population and exact method

For each k from 10 through 21, select the six nearest smaller and six nearest larger prime midpoints p with `p ≡ 1 (mod6)` and separately the six nearest smaller and six nearest larger with `p ≡5 (mod6)`. That produces 24 size-near `E=2p` targets per power anchor, **288 two-singleton targets**, 144 per E02/E10 rail. Together with the 12 power anchors there are **300 exact target evaluations**.

For each target E=2M, enumerate every lower odd prime x from 3 to M, and test primality of E−x against an independently constructed finite prime sieve through Emax. Every accepted point is genuinely PA/PA; there is **no Chen-2/pseudoprime admission**. Keep the complete count including lower boundary primes and r=0. The **main gap** is the successive ascending positive radii r of pairs whose lower prime x≥7, thereby excluding 3/5 boundary exceptions and the two-singleton diagonal on an identical footing.

Metrics: mean/median/max successive strict high-prime radius gap; mean gap normalized by `ln(E)^2`; exact high-prime chord occupancy; fraction of strict high-prime radii in inner quarter `(0,M/4]` and outer quarter `(3M/4,M)`; first *strict* Goldbach pair rank scanning from midpoint/Extremis through eligible lower primes; first positive high-prime radius.

Exact primality was verified against the previous run on all 12 power anchors (counts, gaps, search ranks). A second, independent trial-division implementation checked selected portions and endpoints. We do **not** assert a newly compiled Lean kernel theorem.

## Three-way results

| Metric | k even, M square (E08) | k odd, M twice-square (E04) | E=2p, two singletons (E02+E10) |
|---|---:|---:|---:|
| Target count | 6 | 6 | 288 |
| Median mean high-prime radial gap / ln(E)^2 | **0.6504** | **0.6267** | **0.6320** |
| Median high-chord prime occupancy | 7.90% | 6.99% | 7.20% |
| Mean strict high-prime radius share in inner quarter | 25.00% | 22.70% | 23.12% |
| Mean strict high-prime radius share in outer quarter | 27.30% | 29.54% | 28.76% |
| Midpoint faster on first **strict** PA/PA | 3/6 | 0/6 | 98/288 |
| Extremis faster on first **strict** PA/PA | 3/6 | 5/6 | 172/288 |
| Tied first-strict search rank | 0/6 | 1/6 | 18/288 |
| Diagonal target population | 0/6 | 0/6 | **288/288** |

### Two-singleton rail control (do not pool away)

| Rail | E=2p condition | n | Median normalized high-prime gap | Median high-chord occupancy | Faster midpoint/extremis/tie (strict) |
|---|---|---:|---:|---:|---|
| E02 | p ≡1 mod6 | 144 | 0.6370 | 7.19% | 52 / 82 / 10 |
| E10 | p ≡5 mod6 | 144 | 0.6219 | 7.26% | 46 / 90 / 8 |

**Do not interpret `M=p` as an Extremis-only class:** on the complete Goldbach set it always wins at radius `0`. The strict-only search is a separate problem about an *additional*, non-diagonal pair. The strict-only counts therefore answer a nontrivial radius-geometry question without throwing away the exact diagonal witness.

## Magnitude-matched comparison and scale sensitivity

The third group has 288 targets, whereas each power group has six. To avoid treating 24 related control targets around the same power as 24 independent scale regimes, `paired_by_exponent.csv` reports each power beside the median of its 24 local two-singleton controls, with separate E02/E10 medians. A second *macro* comparison takes the median of these 12 band medians:

| Size-band macro median | Normalized high-prime gap |
|---|---:|
| Two-singleton, E02 (12 size bands) | 0.6326 |
| Two-singleton, E10 (12 size bands) | 0.6168 |
| Two-singleton, pooled per-band median | **0.6213** |
| Original even-k powers (six sizes) | 0.6504 |
| Original odd-k powers (six sizes) | 0.6267 |

Power gap / local two-singleton median at each k:

| k | E-power family | Ratio power / nearby E=2p |
|---:|---|---:|
| 10 | E08 | 1.225 |
| 11 | E04 | 1.011 |
| 12 | E08 | 1.098 |
| 13 | E04 | 0.940 |
| 14 | E08 | 1.021 |
| 15 | E04 | 0.990 |
| 16 | E08 | 1.010 |
| 17 | E04 | 1.009 |
| 18 | E08 | 0.994 |
| 19 | E04 | 0.997 |
| 20 | E08 | 1.014 |
| 21 | E04 | 1.001 |

**Interpretation:** once sizes are matched, there is little consistent separation in *mean* high-prime radial spacing. The high differences at small powers, especially k=10 and 12, diminish at larger scales. The modest pooled median difference is not evidence for a new universal exponent-power law. Further checks at larger k and more varied 2-singleton primes would be necessary.

The **first strict pair orientation** is not the same statistic as the complete diagonal-including midpoint preference. The two-singleton group has a guaranteed diagonal but its *first additional* pair is found sooner from Extremis in 172/288 cases. The prior odd-k power group was Extremis-faster in 5/6. Neither constitutes an unconditional certificate or formal inevitability.

## Output files and provenance

- `comparison_all_targets.csv` — 300 targets, exact pair counts, high-prime strict gap metrics, quarter shares, source ranks, diagonals and complete species labels.
- `paired_by_exponent.csv` — 12 matched k-level comparisons with separate E02/E10 controls; preferred basis for scale-conscious comparisons.
- `group_summary.csv` — five groups (three main cohorts and two disaggregated third-cohort rails).
- `radius_lists_strict_high.csv` — **complete** ascending true PA–PA high-prime positive radii for every target; large but source-preserving.
- `manifest.json` — sampling design, baseline source identity, definitions, integrity hashes and group summaries.
- `5UP_Power2_ThreeGroup_Compare_v2.py` — independently runnable deterministic Python implementation using numpy, csv and the Python standard library.

Historical input: `5UP_Power2_Exponent_Parity_Split_v1_2026-11-22/power2_exponent_rows.csv`. The pure P-A/PA interpretation is taken from `OMC-PA-PA-Corrected.pdf`. All source files remain unchanged.
