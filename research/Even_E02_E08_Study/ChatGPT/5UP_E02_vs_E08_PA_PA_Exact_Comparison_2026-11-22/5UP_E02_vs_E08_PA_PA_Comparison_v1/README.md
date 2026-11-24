# 5UP — Exact PA–PA E02 versus E08 Radius Comparison (v1)
**Finite, reproducible source-grounded survey · 22 November 2026.** No Lean kernels changed; all hits are *prime + prime* (P-A/P-A), not Chen-2, prime-square, or merely coprime chords.

## Study design
We compare the seven odd-exponent power-of-two even targets **E = 2^11, 2^13, …, 2^23** (each E08), and at each target size construct four independent *size-matched, balanced* control cohorts:

- **E02 two singletons:** E=2p, p prime, p≡1 (mod 6), 20 nearest p below and 20 nearest p above M=2^k.
- **E10 two-singleton rail control:** E=2p, p prime, p≡5 (mod 6), same 20+20 selection.
- **E04 composite-rail control:** E=2M with M composite and M≡2 (mod 6), same 20+20 selection.
- **E08 nonpower within-rail control:** E=2M with M composite and M≡4 (mod 6), M≠2^k, same 20+20 selection.

Seven power anchors + 7×4×40 controls = **1,127 targets**. This includes a new out-of-previous-survey power **E=2^23=8,388,608**. A primary comparison is **E08 pure powers vs E02 two singletons**, with E10/E04/E08-nonpower separating rail effects and odd prime-support effects.

**Exact counted object:** For each E=2M and lower source p, the PA–PA bit is `Prime(p) AND Prime(E−p)`; unordered pairs use `p≤M`. For fair strict comparisons we exclude the diagonal `p=M`, and for the main high-rail radius/gap metric we further require `p≥7` (excluding the small-prime boundary cases 3 and 5). Record all valid radii `r=M−p` sorted ascending and compute all adjacent differences. Both E02 and E08 have **one** valid high-prime r mod 6 class, respectively r≡0 and r≡3. E02 has an automatic prime diagonal, which is tracked separately and *not* counted in positive-radius gaps or first-strict search ranks.

Mean gap is an exact telescoping quantity: `(largest r − smallest r)/(number of strict-high prime radii−1)`. We additionally report median, 95th percentile, maximum, Z0/Z3 quarter occupancy and first-witness ranks, so the conclusions are not based solely on this average.

## Group summary
Group medians below are computed as **median of seven size-band medians**, not a size-confounded pooled statistic. Each power cohort has only one target in each band.

| Group | n | Median normalized mean gap | Median high-chord P-A/P-A occupancy | Median max gap / ln²(E) | Mid first | Ext first | Ties |
|---|---:|---:|---:|---:|---:|---:|---:|
| E08: odd powers of 2 | 7 | 0.6620 | 6.86% | 4.064 | 4 | 3 | 0 |
| E02: 2p (two singleton factors) | 280 | 0.6302 | 6.86% | 3.801 | 108 | 151 | 21 |
| E10: 2p rail control | 280 | 0.6231 | 6.94% | 3.718 | 86 | 171 | 23 |
| E04: even-composite rail control | 280 | 0.5883 | 7.33% | 3.241 | 99 | 161 | 20 |
| E08: non-power rail control | 280 | 0.5898 | 7.35% | 3.522 | 125 | 127 | 28 |

**Do not use the group-median columns to infer a causal difference.** The definitive scale-controlled statistic is the seven *within-band* power/control ratios below. The E08 pure-power median raw gap appears larger than the E02 pooled macro median, but the size-matched ratios are almost exactly 1 after the two smallest bands.

## Seven matched E08 powers versus E02 two-singleton pairs
| E08 even target | Strict P-A/P-A pairs (p≥7) | First radius | Maximum gap | Mean gap / ln² E | E08 / E02 median gap | First strict rank (M / X) |
|---:|---:|---:|---:|---:|---:|---|
| 2,048 | 25 | 15 | 108 | 0.7096 | 1.176× | 4 / 7 |
| 8,192 | 76 | 3 | 330 | 0.6700 | 1.072× | 1 / 5 |
| 32,768 | 244 | 135 | 252 | 0.6178 | 0.994× | 13 / 7 |
| 131,072 | 749 | 15 | 426 | 0.6307 | 1.001× | 1 / 5 |
| 524,288 | 2,367 | 93 | 852 | 0.6385 | 0.994× | 10 / 7 |
| 2,097,152 | 7,471 | 315 | 1482 | 0.6623 | 1.014× | 19 / 7 |
| 8,388,608 | 24,928 | 105 | 1458 | 0.6620 | 0.999× | 7 / 11 |

**Primary finding:** band-median E08/E02 normalized gap ratio **1.0008×** over seven matched bands and **0.9995×** over k≥14 (E≥2^15). Two smallest bands give 1.176× and 1.072×. This supports no persistent large E08/E02 mean-gap separation in the observed higher bands; it does **not** prove a universal equivalence.

## Do odd prime factors explain the same-rail comparison?
E08 powers have midpoint M=2^k, with no odd prime divisors. The E08 nonpower controls typically have additional odd prime factors, giving more coincident mirrored residue phases. As a **descriptive normalization** only, calculate `S(M)=prod_{odd prime p|M}(p−1)/(p−2)` and compare `normalized_gap * S(M)` (do not regard this as a proved quantitative Goldbach law).

| Comparison to E08 power | Median raw gap ratio | Median odd-support-adjusted gap ratio | Adjusted ratio at k≥14 |
|---|---:|---:|---:|
| E02: 2p (two singleton factors) | 1.0008× | 1.0008× | 0.9995× |
| E10: 2p rail control | 1.0122× | 1.0122× | 1.0109× |
| E04: even-composite rail control | 1.0746× | 1.0165× | 1.0096× |
| E08: non-power rail control | 1.0735× | 1.0001× | 0.9960× |

The E08-power versus **E08 nonpower within-rail** raw ratio is roughly 1.0735 (all seven anchor bands). Once the controls’ odd support is accounted for, the median ratio is approximately 1.0001. Thus this within-rail difference is *consistent with* extra odd prime divisors of the controls rather than a stand-alone power-of-2 law. In contrast, E02 has `S(M)≈1` because M itself is prime, and is already nearly matched against E08 powers at larger scales.

## Search orientation and certificate geography
| Population | Midpoint earlier | Extremis earlier | Tie | Diagonal targets |
|---|---:|---:|---:|---:|
| E08: odd powers of 2 | 4/7 | 3/7 | 0 | 0 |
| E02: 2p (two singleton factors) | 108/280 | 151/280 | 21 | 280 |
| E10: 2p rail control | 86/280 | 171/280 | 23 | 280 |
| E04: even-composite rail control | 99/280 | 161/280 | 20 | 0 |
| E08: non-power rail control | 125/280 | 127/280 | 28 | 0 |

- **E02 has diagonal r=0 in all 280/280 controls.** The first-strict-rank statistic intentionally excludes that trivial winner. When the diagonal is admitted, E02 has an immediate midpoint witness by construction.
- **E08 pure powers:** midpoint first on 4/7, Extremis first on 3/7. Seven special-power targets are far too few to claim a population-level orientation law.
- **E02 two singletons:** Extremis first on 151/280 *strict* comparisons, Midpoint on 108/280, ties 21. This measures the first additional strict witness, not the presence/absence of Goldbach representations.
- **Same-rail E08 nonpowers:** 125 midpoint, 127 Extremis, 28 ties. A within-rail control remains essential before calling E08 odd powers “midpoint-favoring.”

### Exact source-defined certificate clips
The supplied `OMC-PA-PA-Corrected.pdf` selects **G1 Midpoint** on E02 (R7-only lower prime rail in the symmetric clip), and **G3 Interior** on E08 (two factorial-snapped PA rasters with `X=120 floor(E/1200)` and `2c<X`, c=E−10X). Those are *candidate certificate designs*; they are not definitions of the true pair population.

- Every surveyed target (1127/1127) has a genuine **strict p≥7** P-A/P-A hit in a symmetric clipped radius `r≤2A(E)`; this is a finite sample property, not a universal 4A theorem. Previous exhaustive testing identified misses elsewhere at E=10262 and E=14132.
- The **E02 R7-only G1 clip** contains at least one pair for **278/280** controls, versus **280/280** with the complete 4A high-prime PA/PA clip. Source-selected R7 is strictly smaller than the full P-A/P-A set and can fail when another valid rail succeeds.
- The **E08 power G3 interior clip** satisfies source applicability on **5/7** powers and contains true P-A/P-A hits on all five applicable powers. The first two powers, E=2048 and E=8192, fail the source applicability inequality; they were **not** counted as G3 failures.
- The corresponding E08 nonpower controls have G3 applicability 203/280, and all 203 applicable cases contain a PA/PA pair. Thus G3 viability in this sample is not exclusive to pure powers.

## Exactness and validation
- Prime bitmap computed with a finite Eratosthenes sieve through the maximum tested E; for every candidate lower prime p, the upper endpoint E−p must also have `prime=True`. No P-2, square or compositeness-admissible candidates can pass.
- First strict witness ranks count prime-source *trials*, not elapsed runtime or cost of constructing the exact bitmap.
- 150 overlapping target rows were compared against `5UP_Power2_ThreeGroup_Compare_v2/comparison_all_targets.csv` for exact pair cardinality, high-prime cardinality, first-search ranks, and normalized mean gaps: **all matched**.
- All seven power anchors received additional independent ordinary trial-division checks on hundreds of sampled upper endpoints.
- Files preserve every positive high-prime P-A/P-A radius in an exact compressed sequence CSV. The finite-run results do **not** discharge a universal minimum-radius or all-even proof obligation.

## Inputs and source references
- User-uploaded `OMC-PA-PA-Corrected.pdf` and `two-step-law-version1.pdf`: corrected 1&1 exact prime comparison, three certificate groups and factorial `A(E)` window proposal.
- `ExactFlickerTheorem/ExactSpecies/PrimeEvenSubfamilies.MD` and Lean modules `SixRail_EvenSpecies.lean`, `GoldbachEvenSpecies.lean`: six mod-12 families and prime-rail classifications. The prime-rail chord population is not equivalent to Goldbach prime population.
- Reproduced prior output: `5UP_Power2_ThreeGroup_Compare_v2/comparison_all_targets.csv`. The new seventh E08 power is independent of that historical 12-power sample.

**Recommendation for a follow-up mathematical question:** On E02 versus E08 compare the **exact signed first-incidence/FTDM rail and P-A/P-A side-by-side** after conditioning on the first nonzero radius and first-strict source rank. Average gap is close to neutral at high scales, so the sharper signal, if any, may be in the *joint placement of early/late witnesses, ordered strike phases, and rail-specific windows*, not in unconditional average density.

