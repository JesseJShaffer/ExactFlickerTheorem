# Codex Gap Placement Batch 12

November 25, 2026 · ExactFlickerTheorem

All five prospective envelopes rebuilt byte-for-byte before the independent audits. The audits recorded zero soundness violations. All primary results below have the finite carriers printed in their tables or the CSV.

## T1 · Twin per-kill and grouped-veto bounds

The deterministic producer builds the fourth-root head, counts guarded late rays within dyadic head blocks, and certifies an occupied block whenever its head mass exceeds its deletion capacity. The grouped version unions rays through the fixed cap ⌊physical upper endpoint^(2/5)⌋ and charges the remaining rays individually. The worst distance between certified anchor blocks bounds the largest merged gap. Balancing the two adjacent steps gives the cap 2⌊D/2⌋⌈D/2⌉ on an individual first deletion. The prospective budget multiplies that cap by the raw hit upper count. Exact first-kill maxima and observed spend enter after the seal. Ties at a conductor in the audit process the killed slots in increasing head-index order.

| Placement | X | α×100 | Exact cap / collapse | Raw cap / collapse | Grouped cap / collapse | Optimal grouped band ends |
|---|---|---|---|---|---|---|
| common_origin | 10000000 | 60 | 0.08499 | 0.23709 | 0.23709 | 112, 224, 448, 896, 1792, 3164 |
| disjoint | 10000000 | 60 | 0.08499 | 0.23709 | 0.23709 | 112, 224, 448, 896, 1792, 3164 |
| common_origin | 10000000 | 65 | 0.06753 | 0.15116 | 0.15116 | 112, 224, 448, 896, 1792, 3167 |
| disjoint | 10000000 | 65 | 0.05633 | 0.12422 | 0.12422 | 112, 224, 448, 896, 1792, 3185 |
| common_origin | 100000000 | 60 | 0.05938 | 0.19391 | 0.19391 | 200, 400, 800, 1600, 3200, 6400, 10003 |
| disjoint | 100000000 | 60 | 0.05938 | 0.19391 | 0.19391 | 200, 400, 800, 1600, 3200, 6400, 10003 |
| common_origin | 100000000 | 65 | 0.02621 | 0.11000 | 0.09638 | 200, 400, 800, 1600, 3200, 6400, 10007 |
| disjoint | 100000000 | 65 | 0.02256 | 0.14512 | 0.10818 | 200, 400, 800, 1600, 3200, 6400, 10031 |
| common_origin | 1000000000 | 60 | 0.02645 | 0.12150 | 0.06899 | 354, 708, 1416, 2832, 5664, 11328, 22656, 31626 |
| disjoint | 1000000000 | 60 | 0.02645 | 0.12150 | 0.06899 | 354, 708, 1416, 2832, 5664, 11328, 22656, 31626 |
| common_origin | 1000000000 | 65 | 0.01135 | 0.40037 | 0.11410 | 354, 708, 1416, 2832, 5664, 11328, 22656, 31633 |
| disjoint | 1000000000 | 65 | 0.01152 | 0.48200 | 0.13481 | 354, 708, 1416, 2832, 5664, 11328, 22656, 31665 |
| common_origin | 10000000000 | 60 | 0.01007 | 0.43546 | 0.07308 | 632, 1264, 2528, 5056, 10112, 20224, 40448, 80896, 100004 |
| disjoint | 10000000000 | 60 | 0.01007 | 0.43546 | 0.07308 | 632, 1264, 2528, 5056, 10112, 20224, 40448, 80896, 100004 |
| common_origin | 10000000000 | 65 | 0.00366 | 3.75386 | 0.16640 | 632, 1264, 2528, 5056, 10112, 20224, 40448, 80896, 100015 |
| disjoint | 10000000000 | 65 | 0.00323 | 4.30284 | 0.26266 | 632, 1264, 2528, 5056, 10112, 20224, 40448, 80896, 100057 |

The grouped dyadic optimum clears 16/16 pinned windows. The two-block bisection below expresses a cut as a multiple of the fourth-root head cutoff z. It reports the first fixed dyadic boundary that works at every scale and both placements. The strict scale-decrease condition stalls for both tested exponents, including the final-scale rebound at α=0.60.

| α×100 | Producer | First shared passing cut / z | Passing cuts with strict scale decay |
|---|---|---|---|
| 60 | raw | 16 | — |
| 60 | grouped | 2 | — |
| 65 | raw | — | — |
| 65 | grouped | 16 | — |

For the bilateral credit, each candidate has a unique least selected conductor on each arm. These pairs label disjoint CRT intersection classes. Inside a class, grouping the small vetoes takes their exact union and each remaining guarded veto incidence is charged once in the subtraction. Truncation is applied independently per class. The fallback is the maximum with the previously sealed 32-block Fréchet floor for the same window. Its source is an arithmetic marginal count, independently rechecked here.

| β×100 | B7 positive | B11 positive | B13 positive | B7 + fallback | B11 + fallback | B13 + fallback | Least fallback margin |
|---|---|---|---|---|---|---|---|
| 38 | 47 | 47 | 47 | 48 | 48 | 48 | 5 |
| 39 | 47 | 47 | 47 | 48 | 48 | 48 | 9 |
| 40 | 47 | 47 | 47 | 48 | 48 | 48 | 9 |
| 41 | 48 | 48 | 48 | 48 | 48 | 48 | 9 |
| 42 | 48 | 48 | 48 | 48 | 48 | 48 | 21 |
| 43 | 48 | 48 | 48 | 48 | 48 | 48 | 31 |
| 44 | 48 | 48 | 48 | 48 | 48 | 48 | 37 |
| 45 | 48 | 48 | 48 | 48 | 48 | 48 | 47 |

Grouped credit alone first clears every window at β=0.41 on the one-percentage-point grid. With the fallback, the first tested level already clears at β=0.38. The binding β=0.40 row is the disjoint α=0.64 window at X=10⁷. H1 is −92, the exact J_small is 79, and the grouped floor is −13 for each wheel. The Fréchet credit of 101 gives +9. This last gain uses the full marginal fallback.

## T2 · Legendre cofactor strata and shared first-kill caps

The mass grid uses M_min=ceil(residual mass/d), with d in {4,8,16,32,64,128} and deterministic prime peeling k in {0,1,2,4,8}. The light terminal fragment joins its predecessor. Bulk uses its exact one-stratum geometric weight. The least worst terminal weighted concentration across the grid is 25.999579 at d=8, k=2 on shell 9,992. This leaves 128/256 defined terminal bands below 2.5 at that setting. Each shell retains both its fixed-grid and best hybrid H1 floors. At S=3×10⁸ the best per-shell grid raises the Batch 11 minimum from 12,605,584 to 12,606,841.

The tracked shell 299,999,997 has clipped dense κ=17.63578. At d=64 and k=8, M_min=1,303 gives 63 strata and weighted κ=17.26677. Its worst within-stratum κ is 100.94798. Concentrated composite hits remain inside positive-mass strata.

| S | Dense bulk max | Dense weighted terminal max | Dense local max | Sparse bulk max | Sparse weighted terminal max | Sparse local max | Min fixed H1 floor | Min best-grid H1 floor |
|---|---|---|---|---|---|---|---|---|
| 10000 | 4.6404 | 25.9996 | 70.0000 | — | 1.1719 | 1.0625 | 818 | 818 |
| 100000 | 3.9756 | 21.2046 | 62.5833 | — | 1.0706 | 1.1174 | 6703 | 6826 |
| 1000000 | 3.2273 | 13.0980 | 37.6001 | 1.0657 | 1.0459 | 1.0708 | 56263 | 56561 |
| 10000000 | 6.2130 | 10.0605 | 30.1331 | 1.0458 | 1.0189 | 1.0252 | 504194 | 504909 |
| 100000000 | 2.3336 | 8.0391 | 24.6074 | 1.0426 | 1.0107 | 1.0123 | 4383413 | 4384216 |
| 300000000 | 3.5434 | 17.3315 | 35.8955 | 1.0404 | 1.0074 | 1.0094 | 12603372 | 12606841 |

The shared Burau receiver uses identical index sentinels on the single arm. The largest grouped prospective cap decreases across all five shell scales and is below one on 104/104 shells. The raw bound has an initial rebound from 10⁴ to 10⁵.

The exact comparison R(10S)^5·10⁴ < R(S)^5 passed on both of the two largest adjacent scale increments, giving a finite δ=4/5 decay check (True).

| S | Shells | Largest exact cap / collapse | Largest raw cap / collapse | Largest grouped cap / collapse |
|---|---|---|---|---|
| 10000 | 24 | 0.00911691 | 0.01436405 | 0.01436405 |
| 100000 | 24 | 0.00154063 | 0.02355451 | 0.01316665 |
| 1000000 | 24 | 0.00032552 | 0.00909388 | 0.00411258 |
| 10000000 | 24 | 0.00004149 | 0.00133557 | 0.00060205 |
| 100000000 | 8 | 0.00000539 | 0.00019613 | 0.00007753 |

## T3 · Growing full-wave frontier

The single-arm prefix uses all complete aligned tiles contained in [W,W²]. The full scan uses all complete aligned tiles contained in [W,10⁹]. CRT witnesses use one distinct proper prime per coprime offset and retain the entire integer construction.

| Schedule | W | Min through W² | Min through 10⁹ | Full-scan minimizing start | Empty | Tiles | CRT primes | CRT start digits |
|---|---|---|---|---|---|---|---|---|
| 6! | 720 | 43 | 13 | 356090400 | 0 | 1388887 | 192 | 604 |
| 7!/3! | 840 | 45 | 18 | 845585160 | 0 | 1190475 | 192 | 613 |
| 11# | 2310 | 127 | 81 | 721011060 | 0 | 432899 | 480 | 1739 |
| 7! | 5040 | 265 | 200 | 715589280 | 0 | 198411 | 1152 | 4601 |

At each factorial-square promotion, each admissible Mod-12 rail receives its first 2,000 aligned lower tiles in target/start order. The reflected-phase chart permits the conjugate phase. The both-aligned chart uses E≡0 mod W for even widths, which aligns both odd-address carriers. Odd log widths use E≡−1 mod W, which aligns the exact reflected half-open interval. The strict Extremis aperture uses half the factorial width and 24-unit trims. An incompatible rail and an aperture that admits zero complete tiles are recorded separately.

The table gives the lexicographically smallest tested growing width tuple with zero empty tiles and strictly increasing minima across the three promotions. The direct per-scale counts and all six OMC rails appear in the CSV. Each both-aligned result applies to its eligible rails.

| Chart | Smallest passing widths | Minimum witnesses by promotion |
|---|---|---|
| single | (87, 291, 450) | (1, 8, 9) |
| middle reflected | — | — |
| middle both | (693, 720, 1800) | (1, 2, 5) |
| extremis reflected | — | — |
| extremis both | — | — |

The smallest tested fixed logarithmic coefficient passing the single-arm growth test is c=1. In the reflected Middle chart c=8 clears the three promotion panels with minima 3, 2 and 1. Fixed width 5,040 clears them with minima 25, 12 and 5. Both series stall on strict growth. Strict Extremis admits none of the four ladder widths at 6!, so its full three-promotion frontier has an aperture wall.

| Scale | Schedule or log c | Width | Empty single-arm tiles / 2,000 | Min primes |
|---|---|---|---|---|
| 518400 | 6! | 720 | 0 | 36 |
| 518400 | 7!/3! | 840 | 0 | 43 |
| 518400 | 11# | 2310 | 0 | 127 |
| 518400 | 7! | 5040 | 0 | 280 |
| 518400 | 1/2 | 87 | 0 | 1 |
| 518400 | 1 | 174 | 0 | 4 |
| 518400 | 2 | 347 | 0 | 14 |
| 518400 | 4 | 693 | 0 | 34 |
| 518400 | 8 | 1386 | 0 | 74 |
| 25401600 | 6! | 720 | 0 | 26 |
| 25401600 | 7!/3! | 840 | 0 | 33 |
| 25401600 | 11# | 2310 | 0 | 107 |
| 25401600 | 7! | 5040 | 0 | 252 |
| 25401600 | 1/2 | 146 | 0 | 1 |
| 25401600 | 1 | 291 | 0 | 8 |
| 25401600 | 2 | 582 | 0 | 21 |
| 25401600 | 4 | 1163 | 0 | 48 |
| 25401600 | 8 | 2326 | 0 | 108 |
| 1625702400 | 6! | 720 | 0 | 19 |
| 1625702400 | 7!/3! | 840 | 0 | 24 |
| 1625702400 | 11# | 2310 | 0 | 84 |
| 1625702400 | 7! | 5040 | 0 | 194 |
| 1625702400 | 1/2 | 225 | 0 | 3 |
| 1625702400 | 1 | 450 | 0 | 9 |
| 1625702400 | 2 | 900 | 0 | 26 |
| 1625702400 | 4 | 1800 | 0 | 64 |
| 1625702400 | 8 | 3599 | 0 | 132 |

## T4 · Reflected grouped-veto bisection

Here r is the outer LPF owner and the reflected p bank runs from 5 through 31. Cofactor progression k is clipped to the physical carrier, rk≥r², and E−rk≥p². The first four carriers use the MUR v5 half-bank. The three factorial rows use the actual frozen upper clip. Resonant self-rows are separated. The threshold records the first positive grouped raw count whose residual veto subtraction reaches zero. A grouped raw count of zero has its own column.

| Carrier | M | r ceiling | Raw r_zero | B≤7 | B≤11 | B≤13 | B≤17 | First empty grouped raw |
|---|---|---|---|---|---|---|---|---|
| MUR_v5 | 2097153 | 796 | 373 | — | — | — | — | — |
| MUR_v5 | 2097154 | 796 | 349 | — | — | — | — | — |
| MUR_v5 | 111546646 | 5808 | 349 | 863 | 1559 | — | — | — |
| MUR_v5 | 111546648 | 5808 | 349 | 863 | 1597 | — | — | — |
| frozen_upper | 1814400 | 740 | 11 | — | — | — | — | 11 |
| frozen_upper | 19958400 | 2457 | 13 | — | — | — | — | 13 |
| frozen_upper | 239500800 | 8511 | 13 | — | — | — | — | 13 |

The table displays the p=5 row. The CSV gives every reflected source and first truncation, including structural empty rows. The exact MUR finite wall differs from the reciprocal-sum heuristic at r=29. Factorial targets make the small source divide the target, which forces its cofactor congruence to zero on later owner rows.

The full-slide transfer takes a minimum across unknown residues of each extra veto modulus, then keeps the strongest guaranteed exclusion within the grouped union. This can be applied to every lag in each frozen Mod-420 cell. All tested caps through 17 have the same total as the B≤7 caps. Since each successive cap is pointwise nonincreasing, the equality of totals establishes pointwise equality. The exact residual 1−safety remains positive at every anchor.

| N | Even lags | B≤7 safety | B≤11 | B≤13 | B≤17 | Residual to 1 | Lags >1 |
|---|---|---|---|---|---|---|---|
| 10 | 151201 | 0.01526710 | 0.01526710 | 0.01526710 | 0.01526710 | 0.98473290 | 0 |
| 11 | 1663201 | 0.00386494 | 0.00386494 | 0.00386494 | 0.00386494 | 0.99613506 | 0 |
| 12 | 19958401 | 0.00128898 | 0.00128898 | 0.00128898 | 0.00128898 | 0.99871102 | 0 |

## Custody and scope

| Stage | Prospective SHA-256 | Freeze s | Rebuild s | Independent audit s |
|---|---|---|---|---|
| t1 | 00296925e6be9e61de2c776a8fbe4a3a6d92d0c30b06b31a873bdcf1c273cb55 | 1.126 | 0.400 | 1.429 |
| t2a | f757c3a0b94f34d90220134a604efa600c5ec4dfe5fe22a8e86400eab5990713 | 8.335 | 8.024 | 41.679 |
| t2b | 56a98b17b148f41f4cfd051f9d336bc71080493213c9c48831ffbc1dbd6d2f34 | 17.000 | 17.266 | 25.359 |
| t3 | d27b744cc5cc73cb1114662481c544eb8d24638f92346de225c3250205de8938 | 7.592 | 4.476 | 3.234 |
| t4 | 3c1ca7cf03871ce51726c5bd29016ad7f2a113b4521303f4d6cbe708288c6d72 | 5.734 | 4.192 | 7.022 |

T4 used 11.09% of measured topic time. Charging all of T3 to Goldbach as well gives a conservative share of 21.10%. Native arithmetic data, independent segmented sieve results, and the custody digest remain separate.

The G2.46 handoff gives the all-admissible arithmetic statements and their finite comparison domains. [Arithmetic identities](ARITHMETIC_IDENTITIES_Batch12.md) · [Exact CSV](batch12_summary.csv) · [Audit manifest](batch12_audit.json)
