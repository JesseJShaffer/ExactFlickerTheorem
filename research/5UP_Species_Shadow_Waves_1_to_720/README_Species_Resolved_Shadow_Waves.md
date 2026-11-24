# 5UP | Exact Species-Resolved Prime-Shadow Waves, 1–720

**Basis.** Exact integer factorization of every `6k+1` and `6k+5` address from 1 to 720, cross-checked bit-for-bit against the earlier `5UP_Prime_Bitmap_1_to_720_24_Number_Rows.csv`. Interpretation is cross-referenced to `GapStuff-ShadowBand.pdf` (pp. 4–6) and `Goldbach_Unconditional_Theory_Tracker.md` (Appendix A.10). No Lean kernel edits or new theorem compilation were performed.

## Interpretation

* `P` = genuine prime, P-A. `S2` = prime square (`SQ-A`), `C3` = prime cube (`C-A`), `P4` = a higher pure prime power. `P2` = squarefree distinct-prime semiprime. `P3` = squarefree composite with three distinct contributors. `MX2` = two distinct prime contributors with at least one repeated exponent. `·` = the number one, neither prime nor composite.
* `P-k` codes in this file are **factor-count annotations**, not a claim that the kernel’s complete exact P-k/SQ-j/C-l or pseudoprime species classifiers have been imported. Full factorization and exponent counts are authoritative; do not conflate LPF ownership with species.
* Square-onset guarded strike count at `n` = number of distinct prime divisors `q` with `q² ≤ n`. Collision excess = max(strike_count − 1, 0). In this range this records the depth-1 square-onset channels of the Combined Shadow Band. It does not replace the full exponent-depth tensor.

## Verified summary

| Property | Exact count |
|---|---:|
| Primes ≤720 (including 2,3) | 128 |
| Prime-compatible 6-wheel addresses (includes 1) | 240 |
| Actual primes on the two 6-wheel rails | 126 |
| Composite 6-wheel addresses | 113 |
| Both rails prime (PP) | 29 |
| First prime, second composite (PC) | 31 |
| First composite, second prime (CP) | 36 |
| Both composite (CC) | 23 |
| Initial special wave 1–6 | 1 |

### Exact factorization categories for 113 blocked wheel positions

| Category | Count |
|---|---:|
| SQ-A(p²) | 7 |
| P-2_distinct | 88 |
| C-A(p³) | 2 |
| P-2_mixed_power | 10 |
| P-3_squarefree | 5 |
| PRIME_POWER(p^4) | 1 |

Prime-square frontiers: 25, 49, 121, 169, 289, 361, 529; cubes: 125, 343; pure fourth power: 625.

## Whole-wave owner turnover (proved by integer gcd identities)

For wave `k`: `L_k=6k+1`, `R_k=6k+5`. Within a wave, `gcd(L_k,R_k)=gcd(6k+1,4)=1`. On the same rails in successive waves, `gcd(L_k,L_{k+1})=gcd(L_k,6)=1`, and likewise `gcd(R_k,R_{k+1})=1`. Cross-wave backward rail `gcd(R_k,L_{k+1})=gcd(R_k,2)=1`. The only possible common prime between entire successive waves is `gcd(L_k,R_{k+1})=gcd(6k+1,10)`, i.e. 5; it may migrate from first to second rail.

For any prime `q≥5`, repeated strikes on a **single** rail `6k±1` occur with wave-index period `q`, since `q∣((6(k+h)±1)−(6k±1))` is equivalent to `q∣h`. This is a precise modular source clock; it does **not** say prime-pair survival is forced.

## Every complete-shadow wave (23)

| Wave | Interval | Left rail factorization / type | Right rail factorization / type | Guarded strike counts (L,R) |
|---:|---|---|---|---|
| 16 | 91–96 | 91 = 7*13 (P2) | 95 = 5*19 (P2) | (1, 1) |
| 20 | 115–120 | 115 = 5*23 (P2) | 119 = 7*17 (P2) | (1, 1) |
| 21 | 121–126 | 121 = 11^2 (S2) | 125 = 5^3 (C3) | (1, 1) |
| 35 | 205–210 | 205 = 5*41 (P2) | 209 = 11*19 (P2) | (1, 1) |
| 37 | 217–222 | 217 = 7*31 (P2) | 221 = 13*17 (P2) | (1, 1) |
| 50 | 295–300 | 295 = 5*59 (P2) | 299 = 13*23 (P2) | (1, 1) |
| 51 | 301–306 | 301 = 7*43 (P2) | 305 = 5*61 (P2) | (1, 1) |
| 54 | 319–324 | 319 = 11*29 (P2) | 323 = 17*19 (P2) | (1, 1) |
| 55 | 325–330 | 325 = 5^2*13 (MX2) | 329 = 7*47 (P2) | (2, 1) |
| 61 | 361–366 | 361 = 19^2 (S2) | 365 = 5*73 (P2) | (1, 1) |
| 66 | 391–396 | 391 = 17*23 (P2) | 395 = 5*79 (P2) | (1, 1) |
| 68 | 403–408 | 403 = 13*31 (P2) | 407 = 11*37 (P2) | (1, 1) |
| 76 | 451–456 | 451 = 11*41 (P2) | 455 = 5*7*13 (P3) | (1, 3) |
| 79 | 469–474 | 469 = 7*67 (P2) | 473 = 11*43 (P2) | (1, 1) |
| 81 | 481–486 | 481 = 13*37 (P2) | 485 = 5*97 (P2) | (1, 1) |
| 83 | 493–498 | 493 = 17*29 (P2) | 497 = 7*71 (P2) | (1, 1) |
| 86 | 511–516 | 511 = 7*73 (P2) | 515 = 5*103 (P2) | (1, 1) |
| 89 | 529–534 | 529 = 23^2 (S2) | 533 = 13*41 (P2) | (1, 1) |
| 90 | 535–540 | 535 = 5*107 (P2) | 539 = 7^2*11 (MX2) | (1, 2) |
| 105 | 625–630 | 625 = 5^4 (P4) | 629 = 17*37 (P2) | (1, 1) |
| 112 | 667–672 | 667 = 23*29 (P2) | 671 = 11*61 (P2) | (1, 1) |
| 115 | 685–690 | 685 = 5*137 (P2) | 689 = 13*53 (P2) | (1, 1) |
| 118 | 703–708 | 703 = 19*37 (P2) | 707 = 7*101 (P2) | (1, 1) |

### Consecutive all-shadow runs

Four double-wave runs occur: 115–126, 295–306, 319–330, and 529–540. All the other 15 complete-shadow waves are isolated. The longest observed run through 720 contains two consecutive complete-shadow waves.

After a CC wave, the next state is PP 9 times, PC 8 times, CP 2 times, and CC 4 times. This is a count for the finite sample only. In particular, `CC→CC` does occur, with a full replacement of all `q≥7` prime factors.

### Source multiplicity / collision depth

Of the 23 complete-shadow waves, 20 have a single square-onset guarded divisibility strike on each blocked rail, leaving **zero collision excess**. The three higher-depth cases are 325–330 `(2,1)`, 451–456 `(1,3)`, 535–540 `(1,2)`; in all cases first-owner LPF remains unique, and the raw depth and excess should remain explicit.

## Every 24-position row (four six-position waves)

Below, each `left/right` label gives the exact factorization type of the two prime-compatible addresses in that six-position wave. Factorization, LPF/GPF, Ω and full wave transitions are in the CSVs.

| Range | Bitmap (4×6) | Species pairs (4×L/R) | CC waves |
|---|---|---|---:|
| 1–24 | `011010 100010 100010 100010` | `·/P | P/P | P/P | P/P` | 0 |
| 25–48 | `000010 100000 100010 100010` | `S2/P | P/P2 | P/P | P/P` | 0 |
| 49–72 | `000010 000010 100000 100010` | `S2/P | P2/P | P/P2 | P/P` | 0 |
| 73–96 | `100000 100010 000010 000000` | `P/P2 | P/P | P2/P | P2/P2` | 1 |
| 97–120 | `100010 100010 100010 000000` | `P/P | P/P | P/P | P2/P2` | 1 |
| 121–144 | `000000 100010 000010 100000` | `S2/C3 | P/P | P2/P | P/P2` | 1 |
| 145–168 | `000010 100000 100000 100010` | `P2/P | P/P2 | P/P2 | P/P` | 0 |
| 169–192 | `000010 000010 100000 000010` | `S2/P | MX2/P | P/P2 | P2/P` | 0 |
| 193–216 | `100010 100000 000000 100000` | `P/P | P/P2 | P2/P2 | P/P2` | 1 |
| 217–240 | `000000 100010 100010 000010` | `P2/P2 | P/P | P/P | P2/P` | 1 |
| 241–264 | `100000 000010 000010 000010` | `P/MX2 | P2/P | P2/P | P2/P` | 0 |
| 265–288 | `000010 100000 100010 100000` | `P2/P | P/MX2 | P/P | P/P2` | 0 |
| 289–312 | `000010 000000 000000 100010` | `S2/P | P2/P2 | P2/P2 | P/P` | 2 |
| 313–336 | `100010 000000 000000 100000` | `P/P | P2/P2 | MX2/P2 | P/P2` | 2 |
| 337–360 | `100000 000010 100010 000010` | `P/P2 | C3/P | P/P | P2/P` | 0 |
| 361–384 | `000000 100000 100000 100010` | `S2/P2 | P/P2 | P/P2 | P/P` | 1 |
| 385–408 | `000010 000000 100010 000000` | `P3/P | P2/P2 | P/P | P2/P2` | 2 |
| 409–432 | `100000 000010 100000 000010` | `P/P2 | P2/P | P/MX2 | P2/P` | 0 |
| 433–456 | `100000 100010 000010 000000` | `P/P2 | P/P | P2/P | P2/P3` | 1 |
| 457–480 | `100010 100010 000000 000010` | `P/P | P/P | P2/P2 | MX2/P` | 1 |
| 481–504 | `000000 100010 000000 100010` | `P2/P2 | P/P | P2/P2 | P/P` | 2 |
| 505–528 | `000010 000000 000010 100000` | `P2/P | P2/P2 | P2/P | P/P2` | 1 |
| 529–552 | `000000 000000 100000 100000` | `S2/P2 | P2/MX2 | P/P2 | P/P2` | 2 |
| 553–576 | `000010 000010 000010 100000` | `P2/P | P2/P | P2/P | P/MX2` | 0 |
| 577–600 | `100000 000010 000010 000010` | `P/P2 | P2/P | P2/P | P3/P` | 0 |
| 601–624 | `100000 100000 100010 100000` | `P/MX2 | P/P2 | P/P | P/P2` | 0 |
| 625–648 | `000000 100000 000010 100010` | `P4/P2 | P/P2 | MX2/P | P/P` | 1 |
| 649–672 | `000010 000010 100000 000000` | `P2/P | P2/P | P/P3 | P2/P2` | 1 |
| 673–696 | `100010 000010 000000 100000` | `P/P | P2/P | P2/P2 | P/P2` | 1 |
| 697–720 | `000010 000000 100000 000010` | `P2/P | P2/P2 | P/P2 | P3/P` | 1 |

## Relation to J1 / what is not proved

`GapStuff-ShadowBand.pdf`, pages 5–6, distinguishes the raw strike multiplicity `M^±`, collision excess `O^±`, the binary saturated shadow `S^±`, and the four exact +2 transitions of the OMC upper arm: release, new block, twin persistence, and disjoint-source handoff. The 6-wheel calculation is a related, independently proved **source-turnover geometry**, not the already compiled universal positive-witness producer.

A zero six-wheel wave is a **local prime-gap event**, not a Goldbach void. Arbitrarily long prime-free 6-wheel wave blocks are consistent with this coprimality property: the Chinese Remainder Theorem lets one assign different prime divisors to finitely many future candidate addresses. Therefore owner nonpersistence alone cannot discharge `Renewal Lemma(H)`. The relevant next J1 producer must connect the moving **prime lower bank**, reflected upper shadow, exact entry/exit terms, and the 6-cardinality ledger to a nonzero witness for every required lag.

## Files

* `all_120_six_slot_waves_species_and_owners.csv`
* `all_240_rail_positions_exact_factors.csv`
* `all_complete_shadow_waves.csv`
* `all_119_consecutive_wave_transitions.csv`
* `all_30_twentyfour_slot_rows_species.csv`
* `computed_summary.json`

Generated via `5UP_species_shadow_analysis.py`; original bitmap verified cell-for-cell. `0` errors in structural gcd checks.
