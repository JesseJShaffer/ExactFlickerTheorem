# Twin-Flicker T4R — 1B Randomized Reference Checkpoint

**Reference seeds:** 509, 20261006, 8675309, 314159265
**Range:** 5,000,001 to 1,000,000,000
**Window width:** 500,000
**Random windows:** 48
**Odd pair starts:** 11,999,952
**Prime stages tested:** 112,992

## Exact structural gates
- `all_windows_complete_to_direct_PP`: **True**
- `all_semiprime_owner_reconstructions`: **True**
- `all_unique_mod3_orientations`: **True**
- `all_rough_neighbor_types`: **True**
- `all_candidate_rail_reconstructions`: **True**

## Population-aware Z stress

| Minimum candidate rails | Stage rows | Maximum |Z| | q | S before | R | Actual candidate rails | Window |
|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 110,051 | 13.1938 | 20563 | 1,734 | 4 | 4 | 731,894,756–732,394,755 |
| 5 | 49,928 | 11.8929 | 17627 | 1,796 | 4 | 5 | 495,239,321–495,739,320 |
| 10 | 22,909 | 7.9320 | 5857 | 2,474 | 6 | 10 | 137,571,810–138,071,809 |
| 20 | 9,342 | 7.3077 | 3319 | 3,140 | 9 | 21 | 384,054,500–384,554,499 |
| 50 | 1,120 | 5.2331 | 1061 | 4,095 | 18 | 53 | 9,914,506–10,414,505 |
| 100 | 257 | 4.0286 | 449 | 5,570 | 39 | 112 | 9,914,506–10,414,505 |
| 200 | 7 | 2.4138 | 229 | 7,027 | 48 | 203 | 11,139,266–11,639,265 |

## Rail density versus complete-period product

For q-stages with at least 50 candidate semiprime rails:

- observations: **1,120**
- mean `(R/C)/D(q)`: **1.005713**
- median: **1.002072**
- standard deviation: **0.191107**
- range: **[0.393798, 1.602269]**

## Research implication

The exact semiprime-rail structure remains intact at random locations approaching 1B.
The earlier empirical |Z|=12 stress threshold is best treated as window/population
dependent: the largest excursions occur in sparse late-stage rail populations.

The next bound should therefore be expressed in terms of candidate rail count, survivor
population, or an exact finite-remainder quantity—not as a single absolute Z constant.
