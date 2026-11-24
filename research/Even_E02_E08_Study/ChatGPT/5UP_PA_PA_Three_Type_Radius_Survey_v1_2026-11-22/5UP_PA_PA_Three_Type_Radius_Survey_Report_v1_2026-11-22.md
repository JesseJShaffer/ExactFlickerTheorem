# 5UP — Exact PA–PA Three-Type Radius Survey (v1)

**Date:** 2026-11-22 · **Scope:** reproducible finite mathematical experiment, not a universal Lean closure theorem.

## Summary

The corrected OMC comparator operates on the exact prime bitmap on **both** arms. An accepted row is strictly P-A/P-A: `Prime(p) ∧ Prime(E-p)`. Composite-only coprime chords, P-2 semiprimes, SQ-A prime squares, and two-composite rows are **not** accepted.

Three *proposed certificate types* are retained exactly as assigned in the supplied OMC research:

| Certificate | Even classes | Proposed geometric region |
|---|---|---|
| G1 Midpoint | E02, E10 | symmetric factorial-scaled radius window around M=E/2; E02's source version selects the R7 rail |
| G2 Extremis | E06, E12/E00 | guarded first-nondivisor-prime shield and quarter-band child, including the two signed owner-3 branches |
| G3 Interior | E04, E08 | a pair of 5!-snapped, exact prime-only rasters and E-vs-(E-X) differential coefficient extraction |

**Two independent surveys were executed.** First, an **exhaustive first-PA/PA-witness search for all 499,953 even targets E=96,98,...,1,000,000** from both the midpoint and Extremis source orders. Second, an **independently stratified 4,578-target complete-radius census** across all six even classes and factorial regimes: all targets in the first 4! regime, 240 targets per class in each of the 5!, 6!, and 7! regimes, and the source's checkpoint targets. The detailed census counted **10,003,545 distinct unordered genuine P-A/P-A representations**, retaining every physical radius in its lossless compressed radius archive.

Both implementations separately construct exact prime maps (bytearray/standard Python and NumPy), and **all 4,578 shared targets agree** on first midpoint radius, first midpoint prime-source rank, and first Extremis prime-source rank.

## Exact survey objects

For E=2M, p≤M and q=E−p, the exact PA–PA indicator is

\[
I_E(p) = \mathbf 1_{\mathrm{Prime}(p)}\mathbf 1_{\mathrm{Prime}(E-p)},\qquad
\mathcal R_E^{PA/PA}=\{M-p:3\le p\le M, I_E(p)=1\}.
\]

Its minimum is the actual first midpoint radius, including zero if M is prime. The maximum is the radius of the first successful Extremis source. A first-source **rank** counts lower-prime candidates checked, **not** integer positions, sieve/bitmap preparation time, or physical GPU/CPU operations. A prime pair contributes once, even for a diagonal pair.

The exact radial occupancy zones are Z0: `4r≤M`; Z1: `M<4r≤2M`; Z2: `2M<4r≤3M`; Z3: `4r>3M`. The survey keeps the **complete** prime-pair radii and counts independently for these zones.

The inverse-factorial anchor is `A(E)=n(E)!`, where `n(E)=min{n≥4 : n! > floor(sqrt(E))}`. For the PDF's 4A(E) symmetric window, the midpoint radius half-width is `H=2A(E)`; for 6A(E), `H=3A(E)`.

## Exhaustive first-witness results (499,953 targets)

| Even family | Targets | Midpoint faster | Extremis faster | Ties | Mean midpoint prime rank | Mean Extremis prime rank |
|---|---:|---:|---:|---:|---:|---:|
| E02 | 83,326 | 51.75% | 37.74% | 10.51% | 6.027 | 7.439 |
| E04 | 83,326 | 37.14% | 55.17% | 7.69% | 7.739 | 6.173 |
| E06 | 83,325 | 58.11% | 31.17% | 10.72% | 3.974 | 5.026 |
| E08 | 83,325 | 44.49% | 48.03% | 7.48% | 7.523 | 7.455 |
| E10 | 83,325 | 47.64% | 41.37% | 10.99% | 5.985 | 6.154 |
| E12 | 83,326 | 58.62% | 30.89% | 10.50% | 3.917 | 5.008 |

**The central finding:** the certificate-type assignment is **not** a correct hard classification of the fastest *first-witness search order*. In particular, E06/E12 were called Extremis-certificate families in the original research, yet midpoint search finds a true PA–PA pair with fewer prime-source trials much more frequently over this complete finite population. This does **not** disprove the usefulness of the Extremis certificate or its admissible-supply argument: its *proof geography* and *first-source search efficiency* are different questions.

### Independent local-window check

| Proposed total symmetric window width | Half-width | Misses in E=96..1,000,000 |
|---|---:|---:|
| 4A(E) | 2A(E) | **2** |
| 6A(E) | 3A(E) | **0** |

The **exactly two** misses for the 4A window are **E=10,262 (E02; A=120; r_min=300)** and **E=14,132 (E08; A=120; r_min=243)**. All targets, including these two, have true PA–PA pairs outside that narrower window. This reproduces the source PDF's reported finite misses. The zero-miss 6A statement has been checked only in the bounded domain; moreover, the source's *unclipped window fit inside E* becomes automatic only once E is sufficiently large (it identifies E≥14,400 for 6A).

## Detailed survey (4,578 targets; 10,003,545 actual PA–PA pairs)

| Certificate group | Detailed targets | 4A midpoint clip contains PA–PA | Source-selected certificate clip contains PA–PA |
|---|---:|---:|---:|
| G1 Midpoint: E02+E10 | 1,527 | 99.93% | 99.41% |
| G2 Extremis: E06+E12 | 1,524 | 100% | 100% |
| G3 Interior: E04+E08 | 1,527 | 99.93% | 100% **among the 1,103 targets where the G3 condition 2c<X applies** |

The G3 source condition is not satisfied throughout the complete domain. In the detailed sample its `2c<X` condition is true for 3,305 of 4,578 targets (and 1,103 of the 1,527 Interior-group targets). Do **not** interpret the 100% applicable-case rate as an all-target theorem.

The pooled actual prime-pair radial-quarter shares by family are close: approximately **23.5–23.6% Z0**, **23.8–23.9% Z1**, **24.6% Z2**, and **27.9–28.1% Z3**. This is a slight outer-quarter surplus in all six sampled families, and it coexists with midpoint-first wins in some families. **The spatial distribution of all prime pairs is different from which endpoint order first finds one.** Per-family exact percentages and the original radius lists are supplied in the CSV files.

## Exact certificate-clip definitions

**G1 (Midpoint):** compare actual P-A on `p ∈ [max(3,M−2A),M]` against actual P-A at `E−p`. Keep both the full clip count and the source's preference-filtered count: on E02, select lower `p ≡ 7 (mod12)` (R7), and on E10 select lower `p ≡ 5 (mod6)`. The E02 restricted R7 count is **not** the entire PA–PA midpoint count.

**G2 (Extremis):** name the first odd prime not dividing E as `q_guard` (distinct from wave quotient `floor(E/A)`). The inner shield checks `q_guard ≤ p < min(M,q_guard²)`. The outer child checks `p ∈ [5, 120 floor((E−5)/480))` against exact mirrored P-A. Count the two intervals separately and count their union: **the inner and outer intervals can overlap, so the reported G2 2A and 2B counts must not be added**. Independently retain the upper mod-6 signed rail disjoint split (R1 vs R5).

**G3 (Interior):** `X=120 floor(E/1200)`, `c=E−10X`, source applicability requires `X>0, 2c<X`, lower primes `p∈[X,2X)`, and upper primes `E−p∈[8X,9X)`. Keep exact E coefficient as the true PA–PA count and independently record the auxiliary E−X coefficient, not as a pair for E but to validate the differential extraction. Retain χ4 plus and minus counts by the lower prime's mod-4 rail.

### Source example checks reproduced directly

| E | Certificate/source selection | Independent count |
|---:|---|---:|
| 2,410 | G1 midpoint E10 selected | 11 |
| 4,810 | G1 midpoint E10 selected | 5 |
| 2,402 | G1 midpoint E02 **R7 selected** | 2 |
| 4,802 | G1 midpoint E02 **R7 selected** | 1 |
| 30,030 | G2 inner shield / outer child | 23 / 476 |
| 60,060 | G2 inner shield / outer child | 20 / 837 |
| 24,004 | G3 interior | 38 (χ4+:19, χ4−:19) |
| 24,008 | G3 interior | 31 (χ4+:14, χ4−:17) |
| 60,100 | G3 interior | 106 (χ4+:54, χ4−:52) |
| 60,104 | G3 interior | 87 (χ4+:45, χ4−:42) |

**Three clarifications:**

1. **G1's R7-only E02 restriction loses real prime pairs by design.** At E=2,402, the full 240-radius midpoint clip contains **5** PA–PA pairs, including the prime diagonal at r=0, but the restricted R7 channel contains **2**, first selected radius 30. At E=4,802, full midpoint has 2 pairs with `r_min=120`, while R7-only has 1 with selected `r_min=150`. The original PDF's selected counts are correct; calling them the complete midpoint population would be incorrect.
2. **G3's E−X coefficient can be nonzero.** The PDF's four fixtures all have a zero E−X coefficient, but **3,104 of 3,305 source-applicable** detailed targets have a positive E−X auxiliary coefficient. Therefore the proposed differential extraction is necessary in general; one must not simply equate the entire two-raster convolution with the current-E count.
3. **G2's inner and outer counts overlap.** At E=30,030, the inner-shield 23 positions already lie within the 476 outer-child hits. The union is 476, not 499. The signed R1/R5 **rail** groups are disjoint; the *spatial windows* are not disjoint.

## Verification and evidence boundaries

- A deterministic prime sieve was independently compared with ordinary trial division on a seeded group of more than 1,400 integer positions.
- Every detailed sample target passed `PA–PA count <= exact coprime-to-6 chord count`, the allowed six-rail coupling check, and the disjoint four-radial-zone count partition.
- The directly computed old checkpoint values and the full-range 4A/6A width checks match the supplied source reports.
- Two separately written algorithms agree exactly on `r_min`, `rank_mid`, and `rank_ext` for all **4,578** shared targets.
- This is an **independent exact finite survey**, **not** a new compiled Lean proof, **not** a proof that the suggested wave transform has constant-time overhead, and **not** a universal first-radius bound.

## Reproducibility and data files

- `PA_PA_fullrange_firsthit.csv.gz`: every even E=96..1,000,000, first PA–PA radius and first ranks by both directions.
- `PA_PA_fullrange_family_summary.csv`: exhaustive first-hit results by mod-12 subfamily.
- `PA_PA_fullrange_anchor_summary.csv`: exhaustive results by subfamily × factorial regime.
- `PA_PA_target_survey.csv`: detailed complete-PA–PA counts, radius-zone statistics, six-rail partition, G1/G2/G3 counts, χ4 splits, and applicability flags.
- `PA_PA_full_radius_lists.csv.gz`: complete ascending radius lists for all 4,578 detailed targets, semicolon-separated and lossless.
- `PA_PA_three_type_summary.csv`, `PA_PA_family_summary.csv`: detailed group/family summary rates.
- `PA_PA_source_fixture_checks.csv`: 14 independently reproduced source checkpoint measurements.
- `PA_PA_survey_manifest.json`, `PA_PA_fullrange_firsthit_manifest.json`: source and methodological boundary manifest.
- `5UP_PA_PA_Three_Type_Survey_v1.py`, `5UP_PA_PA_FullRange_FirstHit_Audit_v1.py`: executable scripts; NumPy is needed only for the detailed-census script.

**Research question exposed by the survey:** Can we prove a *symbolic positive P-A/P-A margin* on a growing family-specific clip, independent of precomputed prime bits, and with exact clipping and MUR continuance? The survey tells us which proposed clips are efficient empirically and where they exclude valid real pairs. It does not substitute for the missing proof of that uniform margin.
