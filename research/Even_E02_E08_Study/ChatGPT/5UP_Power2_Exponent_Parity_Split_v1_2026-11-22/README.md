# 5UP — Power-of-two exponent parity & square/cube subfamily split

**Data provenance:** Restricted reaggregation of the exact finite P-A/P-A gap sanity study dated 2026-11-22. This does not regenerate or alter its original prime bitmap. **Domain:** 12 power midpoints `M=2^k`, `10≤k≤21`; E=2M. **Target measure:** gaps between consecutive Goldbach radii with both prime endpoints and smaller prime ≥7, not all modularly admissible chords. First radius and first-source rank use all prime pairs, including lower p=3,5.

## Correct algebraic split

- **Even k (six cases)**: M=2^{2j}=(2^j)^2 is a perfect square; E=2M≡8 (mod12), family E08.
- **Odd k (six cases)**: M=2^{2j+1}=2(2^j)^2 is twice a perfect square; E=2M=2^{2j+2} is a perfect square; family E04.
- **Actual cubes** are not synonymous with odd exponents: M=2^k is a cube exactly when 3∣k, irrespective of k parity. E.g. M=2^12 is square AND cube, M=2^15 cube only, M=2^11 neither.

In both cases, true prime pairs with endpoints ≥5 have **r≡3 (mod6)**. Their difference is the high-prime rail pairing and small-prime boundary availability: E04 permits a 5+(E−5) prime pair, whereas on E08 with E>8, E−5≡3 (mod12) is composite. This is an exact modular *eligibility* difference; primality of E−5 is never automatic. On E08, p=7 can be eligible; on E04 p=7 is mod-3 blocked for E>10.

## Primary results

| Measure | k even: square M (E08) | k odd: twice-square M (E04) |
|---|---:|---:|
| Number of sampled midpoints | 6 | 6 |
| Median mean radius gap / ln(E)^2 | 0.6504 | 0.6267 |
| Median gap / nearby same-family median | 1.0740 | 1.0549 |
| Odd-support adjusted gap/control | 1.0056 | 1.0028 |
| Small-factor matched gap/control | 1.0114 | 1.0136 |
| Median high-prime chord occupancy | 0.0790 | 0.0699 |
| Median near-mid gap/control | 1.1367 | 1.0622 |
| Median near-Extremis gap/control | 1.2676 | 0.9897 |
| Midpoint first / Extremis first / Tie | 3 / 3 / 0 | 0 / 5 / 1 |

**Interpretation:** Within these 12 exact anchors, the median normalized radius spacing is modestly smaller for odd k than even k. The notable difference is first-witness search rank: Extremis wins 5/6 odd-exponent cases and 3/6 even-exponent cases. But group sizes are six each; this does *not* establish a lasting inequality or a universal midpoint/Extremis rule. The normalized gap difference changes sign across the later even→odd neighboring exponent pairs, so there is no consistent exponent-by-exponent ordering.

The matched-control ratio largely vanishes after accounting for odd-prime support (around 1.00 in both families). The original controls matched M mod6 (equivalently E mod12) and near size, 40 controls per power. The finer correction compared prime divisibility at 5,7,11,13,17,19. Its adjustment uses the heuristic factor `S(M)=∏_{odd p|M}(p−1)/(p−2)`. It is a diagnostic, not an exact prime-pair density law.

## Individual powers (full exact primes)

| k | M | E family | Square? | Cube? | Prime pairs | Mean gap | Gap / ln(E)^2 | Midpoint rank | Extremis rank | Winner |
|---:|---:|---|---|---|---:|---:|---:|---:|---:|---|
| 10 | 1,024 | E08 | yes | no | 25 | 41.25 | 0.7096 | 4 | 7 | midpoint |
| 11 | 2,048 | E04 | no | no | 53 | 40.20 | 0.5810 | 3 | 1 | extremis |
| 12 | 4,096 | E08 | yes | yes | 76 | 54.40 | 0.6700 | 1 | 5 | midpoint |
| 13 | 8,192 | E04 | no | no | 151 | 54.52 | 0.5790 | 6 | 1 | extremis |
| 14 | 16,384 | E08 | yes | no | 244 | 66.79 | 0.6178 | 13 | 7 | extremis |
| 15 | 32,768 | E04 | no | yes | 435 | 75.29 | 0.6121 | 6 | 6 | tie |
| 16 | 65,536 | E08 | yes | no | 749 | 87.58 | 0.6307 | 1 | 5 | midpoint |
| 17 | 131,072 | E04 | no | no | 1,314 | 99.82 | 0.6412 | 10 | 2 | extremis |
| 18 | 262,144 | E08 | yes | yes | 2,367 | 110.75 | 0.6385 | 10 | 7 | extremis |
| 19 | 524,288 | E04 | no | no | 4,239 | 123.74 | 0.6439 | 12 | 1 | extremis |
| 20 | 1,048,576 | E08 | yes | no | 7,471 | 140.33 | 0.6623 | 19 | 7 | extremis |
| 21 | 2,097,152 | E04 | no | yes | 13,705 | 153.03 | 0.6581 | 7 | 1 | extremis |

## True-cube crosscheck (divisible-by-3 exponent)

Only four existing anchors are cubes: k=12,15,18,21. Their median normalized mean gap is 0.6483 versus 0.6360 for the eight noncubes. Because the cube group mixes two even and two odd exponents, and has only four members, these data do not establish an independent cube effect.

## Boundaries and reproducibility

1. Gap statistic excludes small-prime p=3,5 from consecutive-gap analysis so that both groups have the same r≡3 (mod6) high-prime lattice. Full P-A/P-A count and first witness include those legitimate small-prime cases.
2. The comparison `M=2^k` concerns the midpoint of `E=2M`. Ordinary consecutive prime gaps near M are separate metrics in the CSV; neither exponent parity class exhibits a proved prime-gap law.
3. Sample is sparse, and exponent parity determines the mod-12 family. Thus the effects cannot be separated without further within-family controls and larger exponent ranges.
4. Input: `5UP_PowerGap_Sanity_v1/anchors_comparison.csv`, `controls_factor_adjusted.csv`, `local_midpoint_extremis_gap_comparison.csv`. Original scripts and run details remain in `5UP_PowerGap_Sanity_v1_2026-11-22.zip`. Only reaggregation and parity/cube flags were computed here.
