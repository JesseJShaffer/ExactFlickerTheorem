# Twin-Flicker T3 — Support-Ladder / Local-Gain Envelope Reference Checkpoint

**Date:** 2026-10-05
**Physical ceiling:** 5,000,000
**Research object:** support P versus Lighthouse depth Gamma
**Normalized local gain:** `Z_q=(2S-qR_q)/sqrt(qS)`

## Acceptance gates

- Exact signed recurrence: **PASS for every configuration and every q-stage**.
- Direct phase/divisibility identity: **PASS**.
- Proper square-root completion equals direct PP primality: **PASS**.
- Research stress envelope `|Z_q| <= 12`: **PASS for every tested configuration**.
- Largest observed `|Z_q|`: **9.835699**.

## Support ladder

| P | W=P# | Gamma count | Gamma values | max |Z| | mean Z std | within-support corr min | within-support corr mean |
|---:|---:|---:|---|---:|---:|---:|---:|
| 5 | 30 | 6 | 4,8,16,32,64,128 | 8.5639 | 3.8501 | 0.999839 | 0.999922 |
| 7 | 210 | 5 | 24,48,96,192,384 | 9.0050 | 3.9131 | 0.999341 | 0.999743 |
| 11 | 2,310 | 6 | 1,2,4,8,16,32 | 8.9728 | 3.9082 | 0.999457 | 0.999810 |
| 13 | 30,030 | 5 | 1,2,4,8,16 | 9.7438 | 4.0346 | 0.979260 | 0.992398 |
| 17 | 510,510 | 4 | 1,2,4,8 | 9.8357 | 3.3372 | 0.303119 | 0.673751 |

## Key observations

### 1. Fixed-support Gamma invariance is very strong in the well-populated regime

For P=5, P=7, and P=11, the minimum pairwise correlation of the complete Z_q
trajectory across Gamma is above 0.9993. P=13 remains very high (minimum about
0.9793). The P=17 ladder loses this invariance as B approaches the 5M ceiling;
Gamma=8 begins at B=4,084,080 and therefore observes only the final ~0.9M of
the physical range. This is a useful finite-window truncation control.

### 2. The stress envelope stayed compact across all support changes

The maximum observed absolute normalized local gain was 9.835699,
below the research threshold 12. The largest event occurred in the P=17, Gamma=2
configuration at q=907.

### 3. q=509 is a repeated high-magnitude event

Across many P=7, P=11, and P=13 configurations, the largest negative normalized
local-gain event occurs at q=509. This repeated alignment should be inspected in
the PrefixMask / modular-phase representation rather than treated as random noise.

### 4. The discrepancy trough moves later as the starting Lighthouse becomes deeper

For shallow and moderate B, the main negative trough repeatedly occurs at q=1249.
As B grows, the trough shifts through q=1291, 1321, 1423, 1607, 1753, and 2089.
This gives a concrete phase/boundary variable for the next exact analysis.

## Representative smallest-B configuration at each support

| P | B | initial cells | Z std | max |Z| | trough q | final discrepancy | recovery from trough |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 120 | 499,988 | 3.8479 | 8.5276 | 1249 | -2494.43 | 0.441 |
| 7 | 5,040 | 356,783 | 3.8735 | 8.5773 | 1249 | -2521.11 | 0.440 |
| 11 | 2,310 | 292,073 | 3.8740 | 8.5496 | 1249 | -2482.17 | 0.445 |
| 13 | 30,030 | 245,768 | 3.9245 | 8.7405 | 1249 | -2686.74 | 0.421 |
| 17 | 510,510 | 195,892 | 4.1324 | 9.1102 | 1423 | -3502.25 | 0.296 |

## Recommended follow-up

The next analysis should focus on the repeated high-magnitude stages and the movement
of the negative trough as B changes. For each selected q, construct the exact
PrefixMask boundary decomposition of `R_q` and split the local gain into:

1. complete q-period contribution;
2. left prefix remainder;
3. right suffix remainder / truncated final period;
4. support-induced phase occupancy.

The immediate theorem-development target is an exact deterministic expression for
`G_q=2S-qR_q` in terms of those finite remainders, followed by a bound that scales
against `sqrt(qS)` or a stronger exact structural quantity.

The constant 12 remains a research stress threshold. The canonical artifacts are
the exact stage counts, recurrence numerators, and PrefixMask remainder terms.
