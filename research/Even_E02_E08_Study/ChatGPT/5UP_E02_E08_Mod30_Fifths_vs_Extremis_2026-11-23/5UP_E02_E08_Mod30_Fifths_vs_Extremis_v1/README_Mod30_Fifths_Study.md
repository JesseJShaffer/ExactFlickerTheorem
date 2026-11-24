# 5UP E02/E08 — mod-30 fifths versus Extremis (exact P-A/P-A)

**Study date:** 2026-11-23

## Scope and exact conventions

- Full even families: `E mod 12 = 2` (E02) and `E mod 12 = 8` (E08). No restriction to powers of two, singleton species, or selected midpoint forms.
- All even targets from E=14 through E=10,000,000 in these two families, 1,666,665 targets. The targets split into five compatible residues E mod 30 = 2,8,14,20,26 per parent family.
- **Search metric**: rank of the first strict Goldbach pair p+(E-p), with p prime, 3 <= p < E/2, and E-p prime. Every candidate is an actual prime source, not a composite chord or Chen-2 survivor. Diagonal omitted uniformly.
- Searches from p = M (Midpoint), p ≈ M/5, 2M/5, 3M/5, 4M/5, and p=3 (Extremis), where M=E/2. For rational fifths, order source primes by exact integer distance |5p-jM|, breaking ties toward smaller p.
- Note: p=E/5 is the j=2 column. The radius at p≈jM/5 is r≈(5-j)M/5. These are *landmarks*, not a restriction to primes in one residue class.
- **Full-pair occupancy**: independently reuse the exhaustive high-prime PA–PA census through E=1,000,000 for all radial fifths, excluding small-prime boundary pairs and diagonals. This is a different, smaller range from the 10M first-hit survey.

## Mean eligible prime-source trials, E > 1,000,000 to 10,000,000

| Parent | E mod30 | N | Midpoint | p=M/5 | p=E/5 | p=3M/5 | p=4M/5 | Extremis |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| E02 | 2 | 150000 | 10.28 | 10.34 | 10.27 | 10.23 | 10.08 | 10.24 |
| E02 | 8 | 150000 | 10.40 | 10.32 | 10.25 | 10.14 | 10.12 | 12.22 |
| E02 | 14 | 150000 | 10.17 | 10.30 | 10.24 | 10.20 | 10.11 | 8.41 |
| E02 | 20 | 150000 | 7.62 | 7.84 | 7.80 | 7.68 | 7.58 | 7.12 |
| E02 | 26 | 150000 | 10.30 | 10.29 | 10.21 | 10.21 | 10.13 | 8.06 |
| E08 | 2 | 150000 | 9.78 | 10.33 | 10.27 | 10.17 | 10.15 | 10.26 |
| E08 | 8 | 150000 | 9.93 | 10.34 | 10.27 | 10.24 | 10.08 | 12.22 |
| E08 | 14 | 150000 | 9.94 | 10.29 | 10.24 | 10.21 | 10.09 | 8.40 |
| E08 | 20 | 150000 | 7.23 | 7.78 | 7.79 | 7.69 | 7.61 | 7.13 |
| E08 | 26 | 150000 | 9.78 | 10.32 | 10.22 | 10.16 | 10.15 | 8.09 |

In this high-scale range each cell has 150,000 even targets. Lower rank means fewer source-prime candidates visited before a true P-A/P-A coincidence. The table omits preparation and bitmap construction costs.

## The structural reason for the two strongest mod-30 effects

1. **E ≡ 8 (mod 30)**: for E >= 38, E-3 is a multiple of 5 greater than 5. The source p=3 always fails, while source p=5 also fails for every E ≡ 2 (mod 6), E >= 14, since E-5 is a multiple of 3 greater than 3. This causes a provable two-candidate false start for Extremis. Here p≈4M/5 beats the Extremis average by ~2.1 source-prime trials for both parent families; p≈E/5 is also substantially better.
2. **E ≡ 20 (mod 30)**: 5 divides E, so the two prime-5 reflected obstructions coalesce. The local mod-5 admissible residue count is 4/5 instead of 3/5. On exact first-hit data this lane has a lower mean rank from all origins, with Extremis the strongest average origin.
3. The difference between E02 and E08 within a fixed mod-30 lane is small for the four fractional searches and Extremis, but can be noticeable for Midpoint, because the midpoints differ in parity and prime rails.

## All PA–PA radial fifths (E=98–1,000,000; high-prime p≥7)

| Family | Radius r/M band | Pairs | Share of family pairs | Prime hits per 100 eligible chords |
|---|---|---:|---:|---:|
| E02 | 0–20% | 39,336,861 | 18.879% | 5.665% |
| E02 | 20–40% | 39,590,987 | 19.001% | 5.701% |
| E02 | 40–60% | 40,250,160 | 19.317% | 5.796% |
| E02 | 60–80% | 41,722,311 | 20.024% | 6.008% |
| E02 | 80–100% | 47,461,429 | 22.778% | 6.835% |
| E08 | 0–20% | 39,345,142 | 18.883% | 5.666% |
| E08 | 20–40% | 39,590,909 | 19.001% | 5.701% |
| E08 | 40–60% | 40,249,593 | 19.317% | 5.796% |
| E08 | 60–80% | 41,720,553 | 20.023% | 6.008% |
| E08 | 80–100% | 47,458,547 | 22.777% | 6.835% |

These PA–PA counts are exact finite sums for high-prime endpoints through one million, not merely the first hits. As radius increases toward Extremis, the number of pairs per eligible chord also rises, consistent with the higher availability of smaller prime endpoints. This does not imply that every target must have a pair in the outer fifth.

## Separate interpretation of "preference"

- **Population preference**: which radial fifth contains more actual PA–PA pairs (last table). Outer fifth ~22.78% versus inner fifth ~18.88% for both E02 and E08.
- **Search preference**: which landmark finds a *first* PA–PA pair after fewer eligible prime candidates. This is mod-30-dependent, particularly E mod30=8 versus 20.
- **Cost**: none of the source ranks includes preparation of the full exact prime raster or transform; do not call this an end-to-end speed result.
- **Kernel status**: no theorem is claimed and no Lean files were modified. Residue-based necessary conditions do not imply a universal nonempty witness window.

## Validation

- Exact C++ sieve of every prime through 10M; only 1&1 prime comparisons accepted.
- All 1,666,665 old Midpoint/Extremis source-prime first-hit records matched their prior independently generated 10M dataset.
- 243 independently sampled targets, 972 fractional search ranks, and 2,916 endpoint primality checks independently reverified by Python/trial division.
- The exhaustive PA–PA 1M census 20 radial bins was folded into exactly five bands; pair and candidate counts were checked for partition equality.

## Files

- `ten_lanes_1M_to_10M_compact.csv`: easy-to-read comparison.
- `5UP_Mod30_PA_PA_Fifths_search_summary.csv`: all 10 groups over the full range and across four size bands, with hits, ranks, and per-lane win comparisons.
- `5UP_Mod30_PA_PA_Fifths_occupancy_to_1M.csv`: complete PA–PA pair counts, chord denominators, fractions by family and residue.
- `all_1666665_PA_PA_first_witnesses.csv.gz`: every even target, first strict PA–PA pair and candidate rank from all six search origins.
- `*.cpp`, `*.py`: producer and independent verification sources.
