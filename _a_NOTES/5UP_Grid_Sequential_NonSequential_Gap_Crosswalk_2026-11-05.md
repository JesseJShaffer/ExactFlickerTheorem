# 5UP Full Modular Grid — Factorial Diagonal vs Non-Sequential Prime-Gap Rail Covers

**Analysis date:** 2026-11-05. Computed from the 71-event exact-species dataset. This is an exact finite computation and an arithmetic theorem proposal, not a Lean-kernel build. No existing project files modified.

## 1. Coordinate rule and two forms of zero

For grid x=X and modulus y=d>=2, `Q_d(X)=X//d` and `r_d(X)=X%d`. A factorial `F=n!` gives `(F+t)%t=0` for all `2<=t<=n`. Its first-owner sequence is also exact: `LPF(F+t)=LPF(t)`. This is the full-modulus diagonal, not merely a prime-only wheel.

For a consecutive odd prime pair `a<b`, put `x_j=a+2j` at `j=1..K`, where `K=(b-a)/2-1`. For an odd prime q, the zero row is `j ≡ -a*inverse(2,q) (mod q)`. Let `Z_q(j)` be its indicator; the composite coverage certificate is `OR_{q<=sqrt(b)} Z_q(j)=1` at all interior slots, with proper owner `LPF(x_j)` selecting one prime per slot. The first complete sieve cutoff is `max_j LPF(x_j)`.

A CRT selection of row phases yields a composite-covering interval; separately prime endpoints give an actual consecutive-prime gap. Square/cube digit depth distinguishes species on the same zero row: `q^2|X iff X%q=0 and (X//q)%q=0`.

## 2. Factorial example at 7!

| Offset t | X=5040+t | Full grid zero row d | Quotient | First owner LPF(X) |
|---:|---:|---:|---:|---:|
| 2 | 5,042 | 2 | 2521 | 2 |
| 3 | 5,043 | 3 | 1681 | 3 |
| 4 | 5,044 | 4 | 1261 | 2 |
| 5 | 5,045 | 5 | 1009 | 5 |
| 6 | 5,046 | 6 | 841 | 2 |
| 7 | 5,047 | 7 | 721 | 7 |

## 3. Non-sequential complete small-wheel cover: 113 → 127

Every one of 114..126 is divisible by 2,3,5,7, or 11. The two endpoints are prime. The odd-slot LPF word is `[5,3,7,11,3,5]`; the first complete prime cutoff is 11 and the 2310-wheel interior survivor count is zero.

| j | x=113+2j | First owner | Indexed (P,SQ,C,shared) |
|---:|---:|---:|---|
| 1 | 115 | 5 | (2, 0, 0, 0) |
| 2 | 117 | 3 | (1, 1, 0, 0) |
| 3 | 119 | 7 | (2, 0, 0, 0) |
| 4 | 121 | 11 | (0, 1, 0, 0) |
| 5 | 123 | 3 | (2, 0, 0, 0) |
| 6 | 125 | 5 | (0, 0, 1, 0) |

## 4. Modulo-210 phase lock: both gaps of 34

The translation is `8467-1327=7140=34*210`. Hence corresponding residues mod 3, 5 and 7 agree at every offset. Both stage-210 retained step words are `[4,2,6,4,6,8,4]` and sum to 34. After removing six remaining interior wheel survivors, seven steps coalesce into one step 34.

| q row | 1327..1361 zero slots j | 8467..8501 zero slots j |
|---:|---|---|
| 3 | [1, 4, 7, 10, 13, 16] | [1, 4, 7, 10, 13, 16] |
| 5 | [4, 9, 14] | [4, 9, 14] |
| 7 | [5, 12] | [5, 12] |
| 11 | [2, 13] | [7] |
| 13 | [6] | [11] |
| 17 | [8] | [8] |
| 19 | [11] | [13] |
| 23 | [15] | [10] |
| 29 | [] | [15] |
| 31 | [3] | [] |
| 37 | [] | [3] |
| 43 | [3] | [2] |
| 61 | [] | [6] |

The LPF words agree at 11/16 slots, RSC indexes at 9/16, and pseudo-square rank-B at 14/16. In the common q=3 row, 1329=3*443 while 8469=3^2*941; in q=7, 1337=7*191 while 8477=7^2*173. The depth-2 quotient-residue flag distinguishes them.

## 5. Same gap length from genuinely different low-phase configurations

The 36-gaps 9551..9587, 12853..12889 and 14107..14143 have different mod-210 phases and different owner/species depths. For q=3 the first interval strikes slots [2,5,8,11,14,17], whereas the latter two strike [1,4,7,10,13,16]. Their gap lengths are equal because the union of all prime-factor rows still covers all 17 odd interior slots.

## 6. Selected exact event diagnostics

| Gap | Prime interval | New/repeat | Odd slots | Distinct LPF owners | Complete cutoff q | After 210: survivors | After 2310 | SQ / C populations |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 14 | 113–127 | new | 6 | 4 | 11 | 1 | 0 | 2 / 1 |
| 14 | 293–307 | repeat | 6 | 4 | 13 | 1 | 1 | 0 / 1 |
| 14 | 317–331 | repeat | 6 | 5 | 17 | 2 | 1 | 1 / 0 |
| 20 | 887–907 | new | 9 | 6 | 29 | 3 | 3 | 1 / 0 |
| 22 | 1,129–1,151 | new | 10 | 6 | 31 | 3 | 2 | 1 / 0 |
| 34 | 1,327–1,361 | new | 16 | 9 | 31 | 6 | 5 | 2 / 1 |
| 34 | 8,467–8,501 | repeat | 16 | 9 | 61 | 6 | 6 | 4 / 0 |
| 36 | 9,551–9,587 | new | 17 | 9 | 73 | 7 | 5 | 5 / 1 |
| 36 | 12,853–12,889 | repeat | 17 | 9 | 79 | 7 | 6 | 3 / 2 |
| 36 | 14,107–14,143 | repeat | 17 | 11 | 103 | 8 | 7 | 1 / 2 |
| 44 | 15,683–15,727 | new | 21 | 11 | 113 | 9 | 7 | 4 / 1 |
| 52 | 19,609–19,661 | new | 25 | 12 | 73 | 10 | 8 | 3 / 2 |
| 52 | 25,471–25,523 | repeat | 25 | 12 | 97 | 11 | 11 | 5 / 0 |
| 132 | 1,357,201–1,357,333 | new | 65 | 26 | 727 | 29 | 27 | 11 / 3 |
| 132 | 1,561,919–1,562,051 | repeat | 65 | 26 | 1049 | 30 | 27 | 14 / 2 |

## 7. Phase recurrence over all 21 repeated-record events

| Matched wheel or prime phase | Repeated events sharing the original phase |
|---|---:|
| 6 | 13 / 21 |
| 5 | 6 / 21 |
| 7 | 2 / 21 |
| 30 | 5 / 21 |
| 210 | 1 / 21 |
| 2310 | 0 / 21 |

Exactly one first-to-repeat comparison matches modulo 210: the two gap-34 intervals. Five share modulo 30. Thirteen share modulo 6. All stages are exact arithmetic phase comparisons, not null-model significance tests.

## 8. Research interpretation and formalization targets

1. **Full-modulus diagonal theorem:** `t|n!`, and `LPF(n!+t)=LPF(t)` on `2<=t<=n`. Maintain distinct Full vs Prime Modular Signature conventions.
2. **Prime-zero rail lemma:** for odd q, `q | (a+2j)` iff `j ≡ -a*(2^-1) mod q`. Product/CRT creates a periodic joint mask.
3. **Complete owner-cover theorem:** for consecutive primes `a<b`, every odd interior slot has exactly one LPF owner and `sum_q owner_card(q)=K`. A finite cutoff q suffices iff it is at least the maximum actual LPF owner.
4. **Grid-depth/RSC bridge:** `q^2|X` iff the first two radix-q grid digits vanish, similarly q^3; index RSC exponents from this depth.
5. **Wheel-word translation lemma:** starts differing by a multiple of W yield the same mod-W residue and step masks at matching offsets.
6. **Burau timing/coalescence:** after a wheel stage, each removed survivor merges adjacent steps; preserve total span, update energy by `2ab`. Do not identify this coalescence energy with signed braid-crossing energy.
7. **Gap prediction distinction:** a CRT covering of a finite interval ensures composite interiors; prime endpoints are a separate arithmetic condition. A record gap requires comparison against all preceding consecutive-prime gaps.

## 9. Complete event table

| Event | Gap | Prime interval | Type | K | Max LPF | LPF source count | 210 survivor slots | SQ | C |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 2–3 | new | 0 | — | 0 | 0 | 0 | 0 |
| 2 | 2 | 3–5 | new | 0 | — | 0 | 0 | 0 | 0 |
| 3 | 2 | 5–7 | repeat | 0 | — | 0 | 0 | 0 | 0 |
| 4 | 4 | 7–11 | new | 1 | 3 | 1 | 0 | 1 | 0 |
| 5 | 4 | 13–17 | repeat | 1 | 3 | 1 | 0 | 0 | 0 |
| 6 | 4 | 19–23 | repeat | 1 | 3 | 1 | 0 | 0 | 0 |
| 7 | 6 | 23–29 | new | 2 | 5 | 2 | 0 | 1 | 1 |
| 8 | 6 | 31–37 | repeat | 2 | 5 | 2 | 0 | 0 | 0 |
| 9 | 6 | 47–53 | repeat | 2 | 7 | 2 | 0 | 1 | 0 |
| 10 | 6 | 53–59 | repeat | 2 | 5 | 2 | 0 | 0 | 0 |
| 11 | 6 | 61–67 | repeat | 2 | 5 | 2 | 0 | 1 | 0 |
| 12 | 6 | 73–79 | repeat | 2 | 7 | 2 | 0 | 1 | 0 |
| 13 | 6 | 83–89 | repeat | 2 | 5 | 2 | 0 | 0 | 0 |
| 14 | 8 | 89–97 | new | 3 | 7 | 3 | 0 | 0 | 0 |
| 15 | 14 | 113–127 | new | 6 | 11 | 4 | 1 | 2 | 1 |
| 16 | 14 | 293–307 | repeat | 6 | 13 | 4 | 1 | 0 | 1 |
| 17 | 14 | 317–331 | repeat | 6 | 17 | 5 | 2 | 1 | 0 |
| 18 | 18 | 523–541 | new | 8 | 23 | 6 | 3 | 4 | 0 |
| 19 | 20 | 887–907 | new | 9 | 29 | 6 | 3 | 1 | 0 |
| 20 | 22 | 1,129–1,151 | new | 10 | 31 | 6 | 3 | 1 | 0 |
| 21 | 34 | 1,327–1,361 | new | 16 | 31 | 9 | 6 | 2 | 1 |
| 22 | 34 | 8,467–8,501 | repeat | 16 | 61 | 9 | 6 | 4 | 0 |
| 23 | 36 | 9,551–9,587 | new | 17 | 73 | 9 | 7 | 5 | 1 |
| 24 | 36 | 12,853–12,889 | repeat | 17 | 79 | 9 | 7 | 3 | 2 |
| 25 | 36 | 14,107–14,143 | repeat | 17 | 103 | 11 | 8 | 1 | 2 |
| 26 | 44 | 15,683–15,727 | new | 21 | 113 | 11 | 9 | 4 | 1 |
| 27 | 52 | 19,609–19,661 | new | 25 | 73 | 12 | 10 | 3 | 2 |
| 28 | 52 | 25,471–25,523 | repeat | 25 | 97 | 12 | 11 | 5 | 0 |
| 29 | 72 | 31,397–31,469 | new | 35 | 163 | 16 | 15 | 7 | 2 |
| 30 | 86 | 155,921–156,007 | new | 42 | 389 | 20 | 19 | 7 | 2 |
| 31 | 86 | 338,033–338,119 | repeat | 42 | 557 | 19 | 19 | 5 | 1 |
| 32 | 96 | 360,653–360,749 | new | 47 | 373 | 21 | 20 | 8 | 2 |
| 33 | 112 | 370,261–370,373 | new | 55 | 547 | 24 | 24 | 9 | 2 |
| 34 | 114 | 492,113–492,227 | new | 56 | 677 | 22 | 25 | 8 | 3 |
| 35 | 118 | 1,349,533–1,349,651 | new | 58 | 1091 | 25 | 25 | 7 | 3 |
| 36 | 132 | 1,357,201–1,357,333 | new | 65 | 727 | 26 | 29 | 11 | 3 |
| 37 | 132 | 1,561,919–1,562,051 | repeat | 65 | 1049 | 26 | 30 | 14 | 2 |
| 38 | 148 | 2,010,733–2,010,881 | new | 73 | 1367 | 30 | 32 | 10 | 4 |
| 39 | 154 | 4,652,353–4,652,507 | new | 76 | 2029 | 32 | 34 | 12 | 3 |
| 40 | 154 | 11,113,933–11,114,087 | repeat | 76 | 2693 | 32 | 35 | 12 | 2 |
| 41 | 154 | 15,203,977–15,204,131 | repeat | 76 | 3061 | 32 | 34 | 15 | 4 |
| 42 | 180 | 17,051,707–17,051,887 | new | 89 | 3433 | 34 | 40 | 16 | 2 |
| 43 | 210 | 20,831,323–20,831,533 | new | 104 | 4079 | 38 | 47 | 16 | 5 |
| 44 | 220 | 47,326,693–47,326,913 | new | 109 | 6793 | 36 | 49 | 17 | 4 |
| 45 | 222 | 122,164,747–122,164,969 | new | 110 | 10139 | 40 | 51 | 19 | 2 |
| 46 | 234 | 189,695,659–189,695,893 | new | 116 | 7481 | 39 | 52 | 18 | 7 |
| 47 | 248 | 191,912,783–191,913,031 | new | 123 | 13711 | 41 | 55 | 17 | 7 |
| 48 | 250 | 387,096,133–387,096,383 | new | 124 | 19081 | 38 | 56 | 23 | 5 |
| 49 | 250 | 428,045,491–428,045,741 | repeat | 124 | 19387 | 43 | 55 | 20 | 4 |
| 50 | 282 | 436,273,009–436,273,291 | new | 140 | 17467 | 52 | 63 | 24 | 5 |
| 51 | 288 | 1,294,268,491–1,294,268,779 | new | 143 | 25889 | 50 | 64 | 24 | 5 |
| 52 | 292 | 1,453,168,141–1,453,168,433 | new | 145 | 24407 | 48 | 65 | 21 | 8 |
| 53 | 320 | 2,300,942,549–2,300,942,869 | new | 159 | 39191 | 52 | 72 | 24 | 5 |
| 54 | 336 | 3,842,610,773–3,842,611,109 | new | 167 | 60631 | 55 | 75 | 27 | 5 |
| 55 | 336 | 4,275,912,661–4,275,912,997 | repeat | 167 | 62003 | 54 | 75 | 26 | 6 |
| 56 | 354 | 4,302,407,359–4,302,407,713 | new | 176 | 33563 | 62 | 79 | 28 | 9 |
| 57 | 382 | 10,726,904,659–10,726,905,041 | new | 190 | 81973 | 66 | 86 | 29 | 8 |
| 58 | 384 | 20,678,048,297–20,678,048,681 | new | 191 | 124147 | 64 | 87 | 29 | 7 |
| 59 | 394 | 22,367,084,959–22,367,085,353 | new | 196 | 127763 | 64 | 89 | 31 | 7 |
| 60 | 456 | 25,056,082,087–25,056,082,543 | new | 227 | 123583 | 73 | 103 | 37 | 9 |
| 61 | 464 | 42,652,618,343–42,652,618,807 | new | 231 | 99257 | 72 | 104 | 36 | 9 |
| 62 | 468 | 127,976,334,671–127,976,335,139 | new | 233 | 207589 | 74 | 106 | 39 | 8 |
| 63 | 474 | 182,226,896,239–182,226,896,713 | new | 236 | 379283 | 72 | 107 | 37 | 9 |
| 64 | 486 | 241,160,624,143–241,160,624,629 | new | 242 | 289967 | 74 | 110 | 41 | 9 |
| 65 | 490 | 297,501,075,799–297,501,076,289 | new | 244 | 495433 | 70 | 110 | 38 | 9 |
| 66 | 500 | 303,371,455,241–303,371,455,741 | new | 249 | 526501 | 75 | 113 | 38 | 9 |
| 67 | 514 | 304,599,508,537–304,599,509,051 | new | 256 | 478523 | 82 | 116 | 41 | 10 |
| 68 | 516 | 416,608,695,821–416,608,696,337 | new | 257 | 641419 | 71 | 118 | 41 | 9 |
| 69 | 532 | 461,690,510,011–461,690,510,543 | new | 265 | 649183 | 77 | 120 | 44 | 11 |
| 70 | 534 | 614,487,453,523–614,487,454,057 | new | 266 | 699253 | 80 | 121 | 42 | 12 |
| 71 | 540 | 738,832,927,927–738,832,928,467 | new | 269 | 619987 | 81 | 123 | 40 | 11 |

**Sources:** local crosswalk JSON; project notes `ModuloPromptsv2.txt`, `FactorialLighthouse.txt` and `5UP_NewKernel_Species_Catalan_Placement_Burau_TDM_Review_2026-11-05.md`; OEIS A049300 and A048669 for primorial-wheel / Jacobsthal context.
