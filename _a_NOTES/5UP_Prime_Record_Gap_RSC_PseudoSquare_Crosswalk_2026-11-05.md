# Prime gap records × 5UP Exact Species transition crosswalk
**Date:** 2026-11-05  \n**Scope:** 50 strict record gaps, 21 repeats, and internal species classification of 6,533 odd composite integers.

## Definitions and unit of comparison
Each event is verified to join consecutive primes `a<b` and has prime gap `g=b-a`. The primary species population consists of **odd composite integers with `a<n<b`**, matching the odd prime-candidate rail. Even composite numbers are included when reporting global first-birth frontiers and all perfect squares.

Canonical `n=R S² C³`: `k=omega(R)`, `j=omega(S)`, `l=omega(C)`, `s=omega(gcd(S,C))`. The canonical source exponent normalizations are `e=1` → R; `e=2b>=2` → S with exponent b; `e=2b+3` → S exponent b and C exponent 1 (shared for b>=1). These are actual integer factorization classes, and source index P-k is the count of exponent-one contributors, not generic omega(n).

- **P-2**: squarefree semiprimes with exactly 2 distinct primes.
- **P-3+**: squarefree composites with at least 3 distinct primes.
- **SQ**: `j>0`, square-backbone source in canonical S; some C members also have j>0 due shared sources. `C`: `l>0`, cube-source presence in canonical C. These counts can overlap.
- **SQ/C shared:** `s>0`, a prime at odd exponent >=5 contributes both roles.
- **Transitions:** number of successive pairs in the ascending *odd interior composite* sequence whose indexed 4-tuple `(k,j,l,s)` changes. This is a measured local transition count, not a global species-first-birth count.
- **Prime square distance:** distance from the closed prime-gap interval `[a,b]` to nearest actual prime square `p²`; distance 0 means the square lies inside.
- **Pseudo-square (operational diagnostic):** square-absorber form `n=A B²` with A squarefree. `rho_B=omega(A)+1_{B>1}` is separately computed; a gap-interior `rho_B=1` integer on the odd rail is an odd perfect square. This is an exploratory pseudo-unitization diagnostic, not a claim about actual prime status.

## All 71 gap events with species transitions
`N` = new record; `R` = record repeated. The SQ and C columns count presence, and may overlap. `ΔRSC` counts changes between consecutive *odd composite* indexed types. `d(p²)` is the nearest prime-square distance. `dBirth` is distance to nearest global first-birth threshold among the minimum P-k, pure SQ-j, pure C-l, and all-shared SQ/C-s classes from the reference.

| Event | Type | Prime interval | Gap | P-2 | P-3+ | SQ | C | ΔRSC | ΔρB | d(p²) | dBirth |
|---:|:---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | N | 2–3 | 1 | 0 | 0 | 0 | 0 | 0 |0 | 1 | 0 |
| 2 | N | 3–5 | 2 | 0 | 0 | 0 | 0 | 0 |0 | 0 | 0 |
| 3 | R | 5–7 | 2 | 0 | 0 | 0 | 0 | 0 |0 | 1 | 0 |
| 4 | N | 7–11 | 4 | 0 | 0 | 1 | 0 | 0 |0 | 0 | 0 |
| 5 | R | 13–17 | 4 | 1 | 0 | 0 | 0 | 0 |0 | 4 | 5 |
| 6 | R | 19–23 | 4 | 1 | 0 | 0 | 0 | 0 |0 | 2 | 7 |
| 7 | N | 23–29 | 6 | 0 | 0 | 1 | 1 | 1 |1 | 0 | 1 |
| 8 | R | 31–37 | 6 | 2 | 0 | 0 | 0 | 0 |0 | 6 | 0 |
| 9 | R | 47–53 | 6 | 1 | 0 | 1 | 0 | 1 |1 | 0 | 11 |
| 10 | R | 53–59 | 6 | 2 | 0 | 0 | 0 | 0 |0 | 4 | 17 |
| 11 | R | 61–67 | 6 | 1 | 0 | 1 | 0 | 1 |0 | 12 | 25 |
| 12 | R | 73–79 | 6 | 1 | 0 | 1 | 0 | 1 |0 | 24 | 37 |
| 13 | R | 83–89 | 6 | 2 | 0 | 0 | 0 | 0 |0 | 32 | 47 |
| 14 | N | 89–97 | 8 | 3 | 0 | 0 | 0 | 0 |0 | 24 | 53 |
| 15 | N | 113–127 | 14 | 3 | 0 | 2 | 1 | 5 |2 | 0 | 77 |
| 16 | R | 293–307 | 14 | 5 | 0 | 0 | 1 | 2 |2 | 4 | 77 |
| 17 | R | 317–331 | 14 | 5 | 0 | 1 | 0 | 2 |0 | 28 | 101 |
| 18 | N | 523–541 | 18 | 4 | 0 | 4 | 0 | 5 |3 | 0 | 307 |
| 19 | N | 887–907 | 20 | 6 | 2 | 1 | 0 | 6 |4 | 46 | 0 |
| 20 | N | 1,129–1,151 | 22 | 8 | 1 | 1 | 0 | 3 |1 | 168 | 229 |
| 21 | N | 1,327–1,361 | 34 | 11 | 2 | 2 | 1 | 9 |4 | 8 | 427 |
| 22 | R | 8,467–8,501 | 34 | 10 | 2 | 4 | 0 | 10 |8 | 546 | 691 |
| 23 | N | 9,551–9,587 | 36 | 9 | 2 | 5 | 1 | 11 |5 | 142 | 1,775 |
| 24 | R | 12,853–12,889 | 36 | 7 | 6 | 3 | 2 | 11 |9 | 84 | 5,077 |
| 25 | R | 14,107–14,143 | 36 | 10 | 4 | 1 | 2 | 11 |8 | 1,338 | 6,331 |
| 26 | N | 15,683–15,727 | 44 | 13 | 3 | 4 | 1 | 13 |11 | 402 | 7,907 |
| 27 | N | 19,609–19,661 | 52 | 17 | 3 | 3 | 2 | 13 |10 | 288 | 7,339 |
| 28 | R | 25,471–25,523 | 52 | 12 | 8 | 5 | 0 | 16 |12 | 822 | 1,477 |
| 29 | N | 31,397–31,469 | 72 | 17 | 9 | 7 | 2 | 23 |16 | 572 | 1,367 |
| 30 | N | 155,921–156,007 | 86 | 23 | 10 | 7 | 2 | 28 |23 | 1,602 | 111,821 |
| 31 | R | 338,033–338,119 | 86 | 20 | 16 | 5 | 1 | 27 |21 | 5,104 | 172,391 |
| 32 | N | 360,653–360,749 | 96 | 22 | 15 | 8 | 2 | 34 |29 | 452 | 149,761 |
| 33 | N | 370,261–370,373 | 112 | 24 | 20 | 9 | 2 | 44 |34 | 1,812 | 140,137 |
| 34 | N | 492,113–492,227 | 114 | 27 | 18 | 8 | 3 | 42 |39 | 712 | 18,283 |
| 35 | N | 1,349,533–1,349,651 | 118 | 26 | 22 | 7 | 3 | 42 |37 | 2,918 | 839,023 |
| 36 | N | 1,357,201–1,357,333 | 132 | 29 | 22 | 11 | 3 | 49 |44 | 4,632 | 846,691 |
| 37 | R | 1,561,919–1,562,051 | 132 | 25 | 24 | 14 | 2 | 48 |42 | 1,918 | 1,051,409 |
| 38 | N | 2,010,733–2,010,881 | 148 | 30 | 30 | 10 | 4 | 62 |53 | 14,048 | 1,500,223 |
| 39 | N | 4,652,353–4,652,507 | 154 | 31 | 30 | 12 | 3 | 53 |41 | 16,944 | 683,593 |
| 40 | R | 11,113,933–11,114,087 | 154 | 34 | 28 | 12 | 2 | 59 |53 | 18,372 | 1,414,243 |
| 41 | R | 15,203,977–15,204,131 | 154 | 29 | 28 | 15 | 4 | 58 |53 | 60,518 | 5,504,287 |
| 42 | N | 17,051,707–17,051,887 | 180 | 31 | 40 | 16 | 2 | 63 |57 | 3,066 | 7,248,113 |
| 43 | N | 20,831,323–20,831,533 | 210 | 41 | 43 | 16 | 5 | 71 |61 | 25,956 | 3,468,467 |
| 44 | N | 47,326,693–47,326,913 | 220 | 40 | 49 | 17 | 4 | 85 |73 | 48,776 | 23,026,693 |
| 45 | N | 122,164,747–122,164,969 | 222 | 45 | 44 | 19 | 2 | 85 |75 | 92,280 | 97,864,747 |
| 46 | N | 189,695,659–189,695,893 | 234 | 43 | 50 | 18 | 7 | 94 |85 | 220,068 | 33,396,977 |
| 47 | N | 191,912,783–191,913,031 | 248 | 45 | 54 | 17 | 7 | 94 |79 | 158,850 | 31,179,839 |
| 48 | N | 387,096,133–387,096,383 | 250 | 40 | 57 | 23 | 5 | 90 |76 | 245,378 | 164,003,263 |
| 49 | R | 428,045,491–428,045,741 | 250 | 42 | 59 | 20 | 4 | 100 |90 | 154,508 | 204,952,621 |
| 50 | N | 436,273,009–436,273,291 | 282 | 54 | 58 | 24 | 5 | 104 |98 | 6,240 | 213,180,139 |
| 51 | N | 1,294,268,491–1,294,268,779 | 288 | 52 | 63 | 24 | 5 | 116 |109 | 75,750 | 392,467,591 |
| 52 | N | 1,453,168,141–1,453,168,433 | 292 | 45 | 72 | 21 | 8 | 112 |102 | 109,980 | 551,367,241 |
| 53 | N | 2,300,942,549–2,300,942,869 | 320 | 58 | 72 | 24 | 5 | 128 |109 | 82,092 | 1,399,141,649 |
| 54 | N | 3,842,610,773–3,842,611,109 | 336 | 53 | 83 | 27 | 5 | 127 |114 | 222,604 | 2,627,082,121 |
| 55 | R | 4,275,912,661–4,275,912,997 | 336 | 56 | 80 | 26 | 6 | 140 |124 | 331,452 | 2,193,780,233 |
| 56 | N | 4,302,407,359–4,302,407,713 | 354 | 59 | 82 | 28 | 9 | 150 |142 | 752,790 | 2,167,285,517 |
| 57 | N | 10,726,904,659–10,726,905,041 | 382 | 71 | 84 | 29 | 8 | 149 |134 | 461,288 | 1,599,485,959 |
| 58 | N | 20,678,048,297–20,678,048,681 | 384 | 54 | 103 | 29 | 7 | 152 |132 | 471,088 | 8,351,657,297 |
| 59 | N | 22,367,084,959–22,367,085,353 | 394 | 64 | 95 | 31 | 7 | 158 |145 | 1,407,368 | 10,040,693,959 |
| 60 | N | 25,056,082,087–25,056,082,543 | 456 | 74 | 108 | 37 | 9 | 185 |165 | 591,306 | 12,729,691,087 |
| 61 | N | 42,652,618,343–42,652,618,807 | 464 | 81 | 105 | 36 | 9 | 199 |186 | 782,922 | 30,326,227,343 |
| 62 | N | 127,976,334,671–127,976,335,139 | 468 | 63 | 123 | 39 | 8 | 191 |171 | 573,502 | 72,584,154,991 |
| 63 | N | 182,226,896,239–182,226,896,713 | 474 | 63 | 129 | 37 | 9 | 200 |180 | 7,321,608 | 18,333,593,417 |
| 64 | N | 241,160,624,143–241,160,624,629 | 486 | 63 | 132 | 41 | 9 | 194 |167 | 75,582 | 19,459,835,471 |
| 65 | N | 297,501,075,799–297,501,076,289 | 490 | 69 | 129 | 38 | 9 | 202 |184 | 444,680 | 36,880,615,699 |
| 66 | N | 303,371,455,241–303,371,455,741 | 500 | 66 | 137 | 38 | 9 | 190 |178 | 2,932,720 | 42,750,995,141 |
| 67 | N | 304,599,508,537–304,599,509,051 | 514 | 77 | 130 | 41 | 10 | 210 |190 | 4,035,230 | 43,979,048,437 |
| 68 | N | 416,608,695,821–416,608,696,337 | 516 | 76 | 133 | 41 | 9 | 211 |197 | 12,029,572 | 8,198,595,821 |
| 69 | N | 461,690,510,011–461,690,510,543 | 532 | 66 | 147 | 44 | 11 | 224 |197 | 12,072,626 | 53,280,410,011 |
| 70 | N | 614,487,453,523–614,487,454,057 | 534 | 70 | 144 | 42 | 12 | 209 |192 | 24,302,394 | 206,077,353,523 |
| 71 | N | 738,832,927,927–738,832,928,467 | 540 | 75 | 145 | 40 | 11 | 209 |186 | 1,568,118 | 330,422,827,927 |

## True first-birth intersections (including even integers)
| Prime interval | Gap | Canonical first-birth frontiers inside |
|---|---:|---|
| 3–5 | 2 | SQ-1 = 4 |
| 5–7 | 2 | P-2 = 6 |
| 7–11 | 4 | C-1 = 8 |
| 31–37 | 6 | SQ/C-shared-1 = 32, SQ-2 = 36 |
| 887–907 | 20 | SQ-3 = 900 |

## Equal-gap comparisons
Same gap length can occur with different owner/species populations. The measurements below are full enumerations of the odd interior composites (and not probabilistic models).
| Gap | Event | Type | Prime interval | P-2 | P-3+ | SQ | C | Odd owner count | RSC transitions |
|---:|---:|:---:|---|---:|---:|---:|---:|---:|---:|
| 14 | 15 | N | 113–127 | 3 | 0 | 2 | 1 | 4 | 5 |
| 14 | 16 | R | 293–307 | 5 | 0 | 0 | 1 | 4 | 2 |
| 14 | 17 | R | 317–331 | 5 | 0 | 1 | 0 | 5 | 2 |
| 34 | 21 | N | 1,327–1,361 | 11 | 2 | 2 | 1 | 9 | 9 |
| 34 | 22 | R | 8,467–8,501 | 10 | 2 | 4 | 0 | 9 | 10 |
| 36 | 23 | N | 9,551–9,587 | 9 | 2 | 5 | 1 | 9 | 11 |
| 36 | 24 | R | 12,853–12,889 | 7 | 6 | 3 | 2 | 9 | 11 |
| 36 | 25 | R | 14,107–14,143 | 10 | 4 | 1 | 2 | 11 | 11 |
| 52 | 27 | N | 19,609–19,661 | 17 | 3 | 3 | 2 | 12 | 13 |
| 52 | 28 | R | 25,471–25,523 | 12 | 8 | 5 | 0 | 12 | 16 |
| 86 | 30 | N | 155,921–156,007 | 23 | 10 | 7 | 2 | 20 | 28 |
| 86 | 31 | R | 338,033–338,119 | 20 | 16 | 5 | 1 | 19 | 27 |
| 132 | 36 | N | 1,357,201–1,357,333 | 29 | 22 | 11 | 3 | 26 | 49 |
| 132 | 37 | R | 1,561,919–1,562,051 | 25 | 24 | 14 | 2 | 26 | 48 |
| 154 | 39 | N | 4,652,353–4,652,507 | 31 | 30 | 12 | 3 | 32 | 53 |
| 154 | 40 | R | 11,113,933–11,114,087 | 34 | 28 | 12 | 2 | 32 | 59 |
| 154 | 41 | R | 15,203,977–15,204,131 | 29 | 28 | 15 | 4 | 32 | 58 |
| 250 | 48 | N | 387,096,133–387,096,383 | 40 | 57 | 23 | 5 | 38 | 90 |
| 250 | 49 | R | 428,045,491–428,045,741 | 42 | 59 | 20 | 4 | 43 | 100 |
| 336 | 54 | N | 3,842,610,773–3,842,611,109 | 53 | 83 | 27 | 5 | 55 | 127 |
| 336 | 55 | R | 4,275,912,661–4,275,912,997 | 56 | 80 | 26 | 6 | 54 | 140 |

## Interpretation and methodological limitations
The distance-to-prime-square metric increases with the physical prime scale because prime squares become more widely separated; normalized comparisons need same-scale controls. A gap spanning a first species birth certifies a geometric intersection, whereas matching record status is an additional empirical question. Local RSC-transition counts increase with the number of internal composite positions and should be normalized by `max(1,odd_composites-1)` before comparing different lengths. Odd-only counts intentionally exclude even global first-births such as 4, 8, 36 and 900; their crossing events remain in the first-birth table. The event catalog is a **selected record/repeat sample** rather than a random sample of all consecutive-prime gaps.

## Odd-carrier species first births (3-primary anchors)

The all-integer P/SQ/C frontiers include even numbers. The separate odd-carrier thresholds are `O_k = 3*5*...*p_(k+1)`, `O_k²`, and `O_k³`. They are the **minimum odd integer** with pure P-k, SQ-j, or C-l prime sources, respectively; they should be distinguished from the all-integer first births.

| Odd frontier | Value | Closest record/repeat gap | Distance to gap |
|---|---:|---|---:|
| odd-P-1 | 15 | 13–17 (gap 4) | 0 |
| odd-P-2 | 105 | 89–97 (gap 8) | 8 |
| odd-P-3 | 1,155 | 1,129–1,151 (gap 22) | 4 |
| odd-P-4 | 15,015 | 15,683–15,727 (gap 44) | 668 |
| odd-P-5 | 255,255 | 338,033–338,119 (gap 86) | 82,778 |
| odd-P-6 | 4,849,845 | 4,652,353–4,652,507 (gap 154) | 197,338 |
| odd-P-7 | 111,546,435 | 122,164,747–122,164,969 (gap 222) | 10,618,312 |

For the historical anchors: **1155 is 4 above the right endpoint of the 1129–1151 record gap (22)**. **15015 is 668 below the left endpoint of the 15683–15727 record gap (44)**. The 14983–15013 gap of length 30 immediately below 15015 was included in our earlier local window, but it is not a strict record or standing-record repeat. The prime pair bracketing 15015 is 15013–15017 (gap 4).

## Two square-absorber pseudo-species models

Let `n=A*B²` with `A` squarefree (`A` is the odd-exponent kernel and `B` is the square-root factor). Two exploratory pseudo ranks from the preceding 5UP discussions are:

- **Model A:** `Omega_Sq(n) = sum_p ceil(v_p(n)/2)`. Every distinct prime-power square block contributes separately.
- **Model B:** `rho_B(n) = omega(A) + 1_{B>1}`. An entire nontrivial square absorber `B²` is a single pseudo contributor, even when B has multiple actual prime sources.

These models create different pseudo-cell transitions while preserving the exact RSC classification, LPF/GPF signatures and ordinary primality. `Delta rhoB` in the main table counts changes of Model B rank between adjacent odd composites in the interval.

| Integer | Gap | Exact factorization | RSC class | Model A | Model B | Note |
|---:|---|---|---|---:|---:|---|
| 36 | 31–37 (repeat 6) | `2²·3² = 6²` | `P-0/SQ-2/C-0` | 2 | 1 | First all-integer pure SQ-2 birth, even rail |
| 900 | 887–907 (record 20) | `2²·3²·5² = 30²` | `P-0/SQ-3/C-0` | 3 | 1 | First pure SQ-3 birth, even rail |
| 1,357,225 | 1,357,201–1,357,333 (record 132) | `5²·233² = 1165²` | `P-0/SQ-2/C-0` | 2 | 1 | Odd pseudo-square unit inside gap |

The odd-only exact square-backed population and the full-integer square-first-birth population answer different questions; we retain both in this crosswalk.

## Reproducibility
The companion JSON includes 71 event summaries plus the **complete exact factorizations and RSC coordinates of every one of the 6,533 odd composites** between the prime endpoints. The CSV has one row per event. All 71 prime pairs were checked with exact `sympy.isprime(a)` and `sympy.nextprime(a)==b`, and each RSC integer reconstruction was asserted.
