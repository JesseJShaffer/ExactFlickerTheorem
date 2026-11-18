# Timing Burau × Prime Gap Records × Exact Species: 71-event overlay

**5UP research crosswalk | 2026-11-05.** Input: previously computed and locally verified 50 strict record prime gaps + 21 repeated-record events, exact factorization for 6,533 odd interior composites. All sums and stage trajectories below recomputed from the input JSON. The Lean module list is a source index; this overlay itself is numerical analysis, not a Lean compilation.

## Exact units and cross-layer identities

For consecutive odd primes `a<b`, define `Delta=b-a`, `G=Delta-1`, `K=Delta/2-1`. Internal odd coordinates are `x_j=a+2j` for `1<=j<=K`; all are composite. Owner fibers `A_q={j: LPF(x_j)=q}` form a disjoint partition with `sum_q |A_q|=K`. At midpoint `M=(a+b)/2` and radius `r=Delta/2`, the endpoint Goldbach pair is `(M-r,M+r)=(a,b)`. Interior coordinates pair by reflection `j<->K+1-j`; there are `floor(K/2)` composite-composite mirrored pairs, plus one central composite position if K is odd.

**Wheel-stage definition:** For W in `{2,6,30,210,2310}`, pin the two prime endpoints, then retain internal odd numbers only if `gcd(n,W)=1`. The table records the resulting positive step list, its max, and quadratic step energy. These are exact sieving/timing stages, not counts of physical Burau braid crossings. Each removed interior candidate coalesces adjacent steps: `Gmerged=G1+G2+1`, `DeltaMerged=Delta1+Delta2`, and `EnergyGain=2*Delta1*Delta2`.

**Source states:** `n=R*S^2*C^3` with `P-k=omega(R)`, `SQ-j=omega(S)`, `C-l=omega(C)`, and shared `omega(gcd(S,C))`. Model A pseudo-rank is `sum_p ceil(v_p(n)/2)`; Model B is `omega(A)+1_{B>1}` where `n=A*B^2`, A squarefree. Within odd composites, rank-one Model A means a prime square; rank-one Model B means an odd perfect square, including squares of composite roots.

## Exact modulo-210 twin record: two occurrences of gap 34

`1327 -> 1361` and `8467 -> 8501` have `Delta=34`, `K=16` and `shift=7140=34*210`. Corresponding positions share residues modulo 2,3,5,7. In each interval, the full 210-wheel candidate offsets are `0, 4, 6, 12, 16, 22, 30, 34`, with steps `4,2,6,4,6,8,4`. The 6 internal wheel survivors are all removed by higher LPF owners, yielding one prime step of 34.

| Stage W | Candidate nodes incl. pinned primes | Largest step | Quadratic energy |
|---:|---:|---:|---:|
| 2 | 18 | 2 | 68 |
| 6 | 12 | 4 | 116 |
| 30 | 10 | 6 | 148 |
| 210 | 8 | 8 | 188 |
| 2310 | 7 | 8 | 204 |
| Final prime-only | 2 | 34 | 1156 |

The coalescence energy gain from wheel 210 is `1156-188=968`. Burau reordering/crossing energy and coalescence energy are separate contributions in the Step57C stage formula. Their combination requires the actual braid word and strike-removal schedule.

For the common gap-34 wheel, owners 3,5,7 claim 10 of 16 interior odd positions in both intervals. The remaining six positions are higher-owner composites. Complete LPF labels agree at 11/16 positions, indexed RSC classes at 9/16, and pseudo Model B ranks at 14/16. The q^2 clocks differ: 1329=3*443 changes to 8469=3²*941, while 1337=7*191 changes to 8477=7²*173.

The corresponding mirrored targets are E=2688 (M=1344,r=17) and E=16968 (M=8484,r=17), with difference in E of 14280=68*210. Both forward and reflected timing phases modulo 3,5,7 match; depth-2 phases may differ because 7140 is not divisible by 9,25,49.

### All 16 relative odd slots in the equal-34 intervals

| Slot j | First n | LPF | RSC indexes (k,j,l,s) | Repeat n | LPF | RSC indexes (k,j,l,s) |
|---:|---:|---:|---|---:|---:|---|
| 1 | 1,329 | 3 | (2,0,0,0) | 8,469 | 3 | (1,1,0,0) |
| 2 | 1,331 | 11 | (0,0,1,0) | 8,471 | 43 | (2,0,0,0) |
| 3 | 1,333 | 31 | (2,0,0,0) | 8,473 | 37 | (2,0,0,0) |
| 4 | 1,335 | 3 | (3,0,0,0) | 8,475 | 3 | (2,1,0,0) |
| 5 | 1,337 | 7 | (2,0,0,0) | 8,477 | 7 | (1,1,0,0) |
| 6 | 1,339 | 13 | (2,0,0,0) | 8,479 | 61 | (2,0,0,0) |
| 7 | 1,341 | 3 | (1,1,0,0) | 8,481 | 3 | (3,0,0,0) |
| 8 | 1,343 | 17 | (2,0,0,0) | 8,483 | 17 | (2,0,0,0) |
| 9 | 1,345 | 5 | (2,0,0,0) | 8,485 | 5 | (2,0,0,0) |
| 10 | 1,347 | 3 | (2,0,0,0) | 8,487 | 3 | (2,1,0,0) |
| 11 | 1,349 | 19 | (2,0,0,0) | 8,489 | 13 | (2,0,0,0) |
| 12 | 1,351 | 7 | (2,0,0,0) | 8,491 | 7 | (2,0,0,0) |
| 13 | 1,353 | 3 | (3,0,0,0) | 8,493 | 3 | (3,0,0,0) |
| 14 | 1,355 | 5 | (2,0,0,0) | 8,495 | 5 | (2,0,0,0) |
| 15 | 1,357 | 23 | (2,0,0,0) | 8,497 | 29 | (2,0,0,0) |
| 16 | 1,359 | 3 | (1,1,0,0) | 8,499 | 3 | (2,0,0,0) |

## Repeated-record timing comparisons

Offsets are from the first occurrence of the same standing record. `mod210=0` means an exact translated 210-wheel phase lock. `Same small` counts slotwise agreement in LPF labels 3/5/7 versus other; `Same LPF/RSC/rhoB` count agreement at every aligned odd slot.

| Gap | First -> repeat starts | Shift | mod30 | mod210 | Same small | Same LPF | Same RSC | Same rhoB | SQ first/repeat |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 3 -> 5 | 2 | 2 | 2 | — | — | — | — | 0/0 |
| 4 | 7 -> 13 | 6 | 6 | 6 | 1/1 | 1/1 | 0/1 | 0/1 | 1/0 |
| 4 | 7 -> 19 | 12 | 12 | 12 | 1/1 | 1/1 | 0/1 | 0/1 | 1/0 |
| 6 | 23 -> 31 | 8 | 8 | 8 | 0/2 | 0/2 | 0/2 | 1/2 | 1/0 |
| 6 | 23 -> 47 | 24 | 24 | 24 | 1/2 | 1/2 | 1/2 | 2/2 | 1/1 |
| 6 | 23 -> 53 | 30 | 0 | 30 | 2/2 | 2/2 | 0/2 | 1/2 | 1/0 |
| 6 | 23 -> 61 | 38 | 8 | 38 | 0/2 | 0/2 | 0/2 | 1/2 | 1/1 |
| 6 | 23 -> 73 | 50 | 20 | 50 | 0/2 | 0/2 | 0/2 | 1/2 | 1/1 |
| 6 | 23 -> 83 | 60 | 0 | 60 | 2/2 | 2/2 | 0/2 | 1/2 | 1/0 |
| 14 | 113 -> 293 | 180 | 0 | 180 | 4/6 | 4/6 | 3/6 | 4/6 | 2/0 |
| 14 | 113 -> 317 | 204 | 24 | 204 | 2/6 | 2/6 | 3/6 | 5/6 | 2/1 |
| 34 | 1,327 -> 8,467 | 7,140 | 0 | 0 | 16/16 | 11/16 | 9/16 | 14/16 | 2/4 |
| 36 | 9,551 -> 12,853 | 3,302 | 2 | 152 | 1/17 | 0/17 | 4/17 | 6/17 | 5/3 |
| 36 | 9,551 -> 14,107 | 4,556 | 26 | 146 | 2/17 | 0/17 | 7/17 | 9/17 | 5/1 |
| 52 | 19,609 -> 25,471 | 5,862 | 12 | 192 | 15/25 | 9/25 | 12/25 | 19/25 | 3/5 |
| 86 | 155,921 -> 338,033 | 182,112 | 12 | 42 | 30/42 | 16/42 | 18/42 | 23/42 | 7/5 |
| 132 | 1,357,201 -> 1,561,919 | 204,718 | 28 | 178 | 9/65 | 0/65 | 16/65 | 22/65 | 11/14 |
| 154 | 4,652,353 -> 11,113,933 | 6,461,580 | 0 | 90 | 65/76 | 36/76 | 23/76 | 33/76 | 12/12 |
| 154 | 4,652,353 -> 15,203,977 | 10,551,624 | 24 | 174 | 48/76 | 27/76 | 21/76 | 32/76 | 12/15 |
| 250 | 387,096,133 -> 428,045,491 | 40,949,358 | 18 | 198 | 77/124 | 42/124 | 32/124 | 46/124 | 23/20 |
| 336 | 3,842,610,773 -> 4,275,912,661 | 433,301,888 | 8 | 68 | 21/167 | 1/167 | 30/167 | 43/167 | 27/26 |

## Selected large gap examples

| Gap and event | Odd interior K | W210 candidates | Coalescences after W210 | RSC transitions | pseudo-B transitions | SQ / C population | Mirrored internal pairs (+center) |
|---|---:|---:|---:|---:|---:|---|---|
| 1,327–1,361 (new) | 16 | 8 | 6 | 9 | 4 | 2 / 1 | 8 (+0) |
| 8,467–8,501 (repeat) | 16 | 8 | 6 | 10 | 8 | 4 / 0 | 8 (+0) |
| 9,551–9,587 (new) | 17 | 9 | 7 | 11 | 5 | 5 / 1 | 8 (+1) |
| 12,853–12,889 (repeat) | 17 | 9 | 7 | 11 | 9 | 3 / 2 | 8 (+1) |
| 14,107–14,143 (repeat) | 17 | 10 | 8 | 11 | 8 | 1 / 2 | 8 (+1) |
| 1,357,201–1,357,333 (new) | 65 | 31 | 29 | 49 | 44 | 11 / 3 | 32 (+1) |
| 1,561,919–1,562,051 (repeat) | 65 | 32 | 30 | 48 | 42 | 14 / 2 | 32 (+1) |
| 4,652,353–4,652,507 (new) | 76 | 36 | 34 | 53 | 41 | 12 / 3 | 38 (+0) |
| 11,113,933–11,114,087 (repeat) | 76 | 37 | 35 | 59 | 53 | 12 / 2 | 38 (+0) |
| 15,203,977–15,204,131 (repeat) | 76 | 36 | 34 | 58 | 53 | 15 / 4 | 38 (+0) |
| 387,096,133–387,096,383 (new) | 124 | 58 | 56 | 90 | 76 | 23 / 5 | 62 (+0) |
| 428,045,491–428,045,741 (repeat) | 124 | 57 | 55 | 100 | 90 | 20 / 4 | 62 (+0) |
| 3,842,610,773–3,842,611,109 (new) | 167 | 77 | 75 | 127 | 114 | 27 / 5 | 83 (+1) |
| 4,275,912,661–4,275,912,997 (repeat) | 167 | 77 | 75 | 140 | 124 | 26 / 6 | 83 (+1) |
| 738,832,927,927–738,832,928,467 (new) | 269 | 125 | 123 | 209 | 186 | 40 / 11 | 134 (+1) |

## All 71 chronological events: timing + species

| Event | Record | Type | Prime interval | Step Δ | Open G | Odd K | Wheel210 nodes | W210 max | RSC changes | SQ | C | PseudoB changes |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | new | 2–3 | 1 | 0 | 0 | 2 | 1 | 0 | 0 | 0 | 0 |
| 2 | 2 | new | 3–5 | 2 | 1 | 0 | 2 | 2 | 0 | 0 | 0 | 0 |
| 3 | 2 | repeat | 5–7 | 2 | 1 | 0 | 2 | 2 | 0 | 0 | 0 | 0 |
| 4 | 3 | new | 7–11 | 4 | 3 | 1 | 2 | 4 | 0 | 1 | 0 | 0 |
| 5 | 3 | repeat | 13–17 | 4 | 3 | 1 | 2 | 4 | 0 | 0 | 0 | 0 |
| 6 | 3 | repeat | 19–23 | 4 | 3 | 1 | 2 | 4 | 0 | 0 | 0 | 0 |
| 7 | 4 | new | 23–29 | 6 | 5 | 2 | 2 | 6 | 1 | 1 | 1 | 1 |
| 8 | 4 | repeat | 31–37 | 6 | 5 | 2 | 2 | 6 | 0 | 0 | 0 | 0 |
| 9 | 4 | repeat | 47–53 | 6 | 5 | 2 | 2 | 6 | 1 | 1 | 0 | 1 |
| 10 | 4 | repeat | 53–59 | 6 | 5 | 2 | 2 | 6 | 0 | 0 | 0 | 0 |
| 11 | 4 | repeat | 61–67 | 6 | 5 | 2 | 2 | 6 | 1 | 1 | 0 | 0 |
| 12 | 4 | repeat | 73–79 | 6 | 5 | 2 | 2 | 6 | 1 | 1 | 0 | 0 |
| 13 | 4 | repeat | 83–89 | 6 | 5 | 2 | 2 | 6 | 0 | 0 | 0 | 0 |
| 14 | 5 | new | 89–97 | 8 | 7 | 3 | 2 | 8 | 0 | 0 | 0 | 0 |
| 15 | 6 | new | 113–127 | 14 | 13 | 6 | 3 | 8 | 5 | 2 | 1 | 2 |
| 16 | 6 | repeat | 293–307 | 14 | 13 | 6 | 3 | 8 | 2 | 0 | 1 | 2 |
| 17 | 6 | repeat | 317–331 | 14 | 13 | 6 | 4 | 8 | 2 | 1 | 0 | 0 |
| 18 | 7 | new | 523–541 | 18 | 17 | 8 | 5 | 8 | 5 | 4 | 0 | 3 |
| 19 | 8 | new | 887–907 | 20 | 19 | 9 | 5 | 6 | 6 | 1 | 0 | 4 |
| 20 | 9 | new | 1,129–1,151 | 22 | 21 | 10 | 5 | 8 | 3 | 1 | 0 | 1 |
| 21 | 10 | new | 1,327–1,361 | 34 | 33 | 16 | 8 | 8 | 9 | 2 | 1 | 4 |
| 22 | 10 | repeat | 8,467–8,501 | 34 | 33 | 16 | 8 | 8 | 10 | 4 | 0 | 8 |
| 23 | 11 | new | 9,551–9,587 | 36 | 35 | 17 | 9 | 8 | 11 | 5 | 1 | 5 |
| 24 | 11 | repeat | 12,853–12,889 | 36 | 35 | 17 | 9 | 6 | 11 | 3 | 2 | 9 |
| 25 | 11 | repeat | 14,107–14,143 | 36 | 35 | 17 | 10 | 6 | 11 | 1 | 2 | 8 |
| 26 | 12 | new | 15,683–15,727 | 44 | 43 | 21 | 11 | 6 | 13 | 4 | 1 | 11 |
| 27 | 13 | new | 19,609–19,661 | 52 | 51 | 25 | 12 | 8 | 13 | 3 | 2 | 10 |
| 28 | 13 | repeat | 25,471–25,523 | 52 | 51 | 25 | 13 | 8 | 16 | 5 | 0 | 12 |
| 29 | 14 | new | 31,397–31,469 | 72 | 71 | 35 | 17 | 8 | 23 | 7 | 2 | 16 |
| 30 | 15 | new | 155,921–156,007 | 86 | 85 | 42 | 21 | 8 | 28 | 7 | 2 | 23 |
| 31 | 15 | repeat | 338,033–338,119 | 86 | 85 | 42 | 21 | 10 | 27 | 5 | 1 | 21 |
| 32 | 16 | new | 360,653–360,749 | 96 | 95 | 47 | 22 | 8 | 34 | 8 | 2 | 29 |
| 33 | 17 | new | 370,261–370,373 | 112 | 111 | 55 | 26 | 8 | 44 | 9 | 2 | 34 |
| 34 | 18 | new | 492,113–492,227 | 114 | 113 | 56 | 27 | 8 | 42 | 8 | 3 | 39 |
| 35 | 19 | new | 1,349,533–1,349,651 | 118 | 117 | 58 | 27 | 8 | 42 | 7 | 3 | 37 |
| 36 | 20 | new | 1,357,201–1,357,333 | 132 | 131 | 65 | 31 | 10 | 49 | 11 | 3 | 44 |
| 37 | 20 | repeat | 1,561,919–1,562,051 | 132 | 131 | 65 | 32 | 10 | 48 | 14 | 2 | 42 |
| 38 | 21 | new | 2,010,733–2,010,881 | 148 | 147 | 73 | 34 | 10 | 62 | 10 | 4 | 53 |
| 39 | 22 | new | 4,652,353–4,652,507 | 154 | 153 | 76 | 36 | 8 | 53 | 12 | 3 | 41 |
| 40 | 22 | repeat | 11,113,933–11,114,087 | 154 | 153 | 76 | 37 | 10 | 59 | 12 | 2 | 53 |
| 41 | 22 | repeat | 15,203,977–15,204,131 | 154 | 153 | 76 | 36 | 10 | 58 | 15 | 4 | 53 |
| 42 | 23 | new | 17,051,707–17,051,887 | 180 | 179 | 89 | 42 | 10 | 63 | 16 | 2 | 57 |
| 43 | 24 | new | 20,831,323–20,831,533 | 210 | 209 | 104 | 49 | 10 | 71 | 16 | 5 | 61 |
| 44 | 25 | new | 47,326,693–47,326,913 | 220 | 219 | 109 | 51 | 10 | 85 | 17 | 4 | 73 |
| 45 | 26 | new | 122,164,747–122,164,969 | 222 | 221 | 110 | 53 | 10 | 85 | 19 | 2 | 75 |
| 46 | 27 | new | 189,695,659–189,695,893 | 234 | 233 | 116 | 54 | 10 | 94 | 18 | 7 | 85 |
| 47 | 28 | new | 191,912,783–191,913,031 | 248 | 247 | 123 | 57 | 10 | 94 | 17 | 7 | 79 |
| 48 | 29 | new | 387,096,133–387,096,383 | 250 | 249 | 124 | 58 | 10 | 90 | 23 | 5 | 76 |
| 49 | 29 | repeat | 428,045,491–428,045,741 | 250 | 249 | 124 | 57 | 10 | 100 | 20 | 4 | 90 |
| 50 | 30 | new | 436,273,009–436,273,291 | 282 | 281 | 140 | 65 | 10 | 104 | 24 | 5 | 98 |
| 51 | 31 | new | 1,294,268,491–1,294,268,779 | 288 | 287 | 143 | 66 | 10 | 116 | 24 | 5 | 109 |
| 52 | 32 | new | 1,453,168,141–1,453,168,433 | 292 | 291 | 145 | 67 | 10 | 112 | 21 | 8 | 102 |
| 53 | 33 | new | 2,300,942,549–2,300,942,869 | 320 | 319 | 159 | 74 | 10 | 128 | 24 | 5 | 109 |
| 54 | 34 | new | 3,842,610,773–3,842,611,109 | 336 | 335 | 167 | 77 | 10 | 127 | 27 | 5 | 114 |
| 55 | 34 | repeat | 4,275,912,661–4,275,912,997 | 336 | 335 | 167 | 77 | 10 | 140 | 26 | 6 | 124 |
| 56 | 35 | new | 4,302,407,359–4,302,407,713 | 354 | 353 | 176 | 81 | 10 | 150 | 28 | 9 | 142 |
| 57 | 36 | new | 10,726,904,659–10,726,905,041 | 382 | 381 | 190 | 88 | 10 | 149 | 29 | 8 | 134 |
| 58 | 37 | new | 20,678,048,297–20,678,048,681 | 384 | 383 | 191 | 89 | 10 | 152 | 29 | 7 | 132 |
| 59 | 38 | new | 22,367,084,959–22,367,085,353 | 394 | 393 | 196 | 91 | 10 | 158 | 31 | 7 | 145 |
| 60 | 39 | new | 25,056,082,087–25,056,082,543 | 456 | 455 | 227 | 105 | 10 | 185 | 37 | 9 | 165 |
| 61 | 40 | new | 42,652,618,343–42,652,618,807 | 464 | 463 | 231 | 106 | 10 | 199 | 36 | 9 | 186 |
| 62 | 41 | new | 127,976,334,671–127,976,335,139 | 468 | 467 | 233 | 108 | 10 | 191 | 39 | 8 | 171 |
| 63 | 42 | new | 182,226,896,239–182,226,896,713 | 474 | 473 | 236 | 109 | 10 | 200 | 37 | 9 | 180 |
| 64 | 43 | new | 241,160,624,143–241,160,624,629 | 486 | 485 | 242 | 112 | 10 | 194 | 41 | 9 | 167 |
| 65 | 44 | new | 297,501,075,799–297,501,076,289 | 490 | 489 | 244 | 112 | 10 | 202 | 38 | 9 | 184 |
| 66 | 45 | new | 303,371,455,241–303,371,455,741 | 500 | 499 | 249 | 115 | 10 | 190 | 38 | 9 | 178 |
| 67 | 46 | new | 304,599,508,537–304,599,509,051 | 514 | 513 | 256 | 118 | 10 | 210 | 41 | 10 | 190 |
| 68 | 47 | new | 416,608,695,821–416,608,696,337 | 516 | 515 | 257 | 120 | 10 | 211 | 41 | 9 | 197 |
| 69 | 48 | new | 461,690,510,011–461,690,510,543 | 532 | 531 | 265 | 122 | 10 | 224 | 44 | 11 | 197 |
| 70 | 49 | new | 614,487,453,523–614,487,454,057 | 534 | 533 | 266 | 123 | 10 | 209 | 42 | 12 | 192 |
| 71 | 50 | new | 738,832,927,927–738,832,928,467 | 540 | 539 | 269 | 125 | 10 | 209 | 40 | 11 | 186 |

## PseudoSquare first-birth vs odd-carrier distinction

`4=2²`, `36=(2*3)²`, and `900=(2*3*5)²` occur inside early chosen prime-gap intervals as full-integer square-family births, but these three numbers are even except 4 also even; none is an odd interior obstruction. The 71 events contain **six odd perfect squares**, five of which are actual odd prime squares. The sixth is `1,357,225=1165²=5²*233²` inside the record gap `1,357,201–1,357,333` of size 132. Its RSC coordinates `(k,j,l,s)=(0,2,0,0)` and pseudo ranks are Model A=2, Model B=1.

## Source alignment and interpretation

The 5UP research review **5UP_NewKernel_Species_Catalan_Placement_Burau_TDM_Review_2026-11-05.md** provides the QR modular shear, finite pulse clocks, first-strike and 6q capacity, forward/reflected phase lock, signed Burau operator and span conservation, gap merge, coalescence-energy identity, and the RSC classification. Key native modules: `Step34_TDMBurauOperatorAndPairedPrefixWave_v1.lean`, `Step57B_TDMBurauTimingAndImmediateGapBirth_v1.lean`, and `Step57C_BurauBraidInterleavingAndEnergySchedule_v1.lean`. The mathematical identities in this overlay are arithmetic and exact. To assert a unique physical braid-word history, extract actual strand labels and crossing order from the kernel state; equal gap/phase signatures alone specify the endpoint structure and sieving trajectory, not a unique braid word.

**Comparative controls for research:** Compare each repeated gap against the first record, test low-level wave phase-lock `shift mod 210`, measure RSC and pseudo-rank change rates per interior slot, and compare to nonrecord gaps matched on length and arithmetic scale. Large raw transition counts naturally rise with K, so rates and matched controls are essential before inferring a special record-gap correlation.
