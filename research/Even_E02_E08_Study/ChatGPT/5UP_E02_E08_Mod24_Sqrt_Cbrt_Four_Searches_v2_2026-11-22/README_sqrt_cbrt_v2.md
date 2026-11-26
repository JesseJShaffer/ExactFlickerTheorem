# E02/E08 mod-24 Goldbach radius survey — Midpoint, √E, ∛E, Extremis

22 November 2026 | exhaustive range E = 12–240 | exact PA–PA

## Matching conventions

- Four classes: `E mod 24 = 2, 14, 8, 20` (19 E02 and 19 E08 targets).
- Every unordered Goldbach pair is retained, including diagonals, in `all_191_pairs_with_sqrt_cbrt_distances.csv`.
- The **four search rankings** all use only strict pairs `3 ≤ p < M` with prime `p` and prime `E−p`; the E02 prime diagonal (`p=M`) is deliberately excluded from those rankings, but reported separately.
- For a landmark `L`, test prime lower endpoints `p` in increasing `|p−L|`, ties broken toward the smaller `p`. The first successful p gives the nearest PA–PA pair at that landmark.
- `L=M` (midpoint), `L=√E` (square-root pivot), `L=∛E` (cube-root pivot), `L=3` (Extremis). Radius landmark always `r=M−L`.
- Candidate rank is the number of **prime lower-source candidates inspected** including the successful candidate, not CPU time, primality tests, or a universal proof.
- The cube-root pivot is very close to the Extremis boundary in this small range, so their rankings overlap.

## Summary (mean candidate rank; lower is better)

| E mod 24 | Targets | Midpoint | √E | ∛E | Extremis |
|---:|---:|---:|---:|---:|---:|
| 02 | 9 | 3.4444 | 2.5556 | 2.6667 | 2.5556 |
| 14 | 10 | 3.2 | 2.5 | 1.9 | 1.6 |
| 08 | 9 | 1.7778 | 2.6667 | 3 | 2.3333 |
| 20 | 10 | 2.3 | 2 | 2.2 | 2 |

## Rank-one successes

| E mod 24 | Midpoint | √E | ∛E | Extremis |
|---:|---:|---:|---:|---:|
| 02 | 1 | 4 | 3 | 5 |
| 14 | 1 | 3 | 3 | 7 |
| 08 | 5 | 4 | 2 | 6 |
| 20 | 4 | 4 | 3 | 6 |

## Exact validation

- 38 separate target rows; 191 unordered Goldbach pairs preserved.
- All prime pairs cross-checked against independent trial-division primality and exhaustive enumeration of p ≤ E/2.
- All 38 original Midpoint and Extremis ranks agree with the previously generated mod-24 source survey.
- Both source files `goldbach_pairs_12_to_240_mod12_eq_2.csv` and `_eq_8.csv` were independently reconciled in the original mod-24 preparation.
- This finite test does not establish globally preferred radii or proof coverage.

## Files

- `all_191_pairs_with_sqrt_cbrt_distances.csv`: one row for every actual prime pair and both new radius-pivot distances.
- `all_38_targets_four_search_modes.csv`: complete radius lists, square-root and cube-root first pairs and ranks, alongside Midpoint and Extremis.
- `side_by_side_4_groups_4_searches_all_radii.csv`: four grouped columns side by side.
- `four_group_midpoint_sqrt_cbrt_extremis_summary.csv`: four-group aggregates.
- `four_search_candidate_trial_ledger.csv`: complete ordered candidate attempts for all four methods, with hit flags.
- `extend_roots_v2.py`: rerunnable validation and output generator.
- `5UP_E02_E08_Mod24_Four_Searches_v2_2026-11-22.xlsx`: formatted workbook with all tables and provenance.
