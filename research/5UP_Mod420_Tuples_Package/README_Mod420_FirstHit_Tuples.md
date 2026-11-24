# Exact P-A/P-A first-hit distance tuples by mod-420 lane

**Study scope:** full kernel E02 (`E mod 12 = 2`) and E08 (`E mod 12 = 8`) families; every target from 14 to 10,000,000 in those families. Primary table restricts to `1,000,000 < E <= 10,000,000`, with a separate full-range table.

**Definition.** For `E=2M`, `q in {5,7}`, `1<=j<q`, and strict unordered prime pair `p+(E-p)=E` with `3<=p<M`, choose the pair whose lower prime `p` is nearest the fraction `j*M/q`, with the original source search tie rule. Physical distance is `D=abs(q*p-j*M)/q`. All outputs use exact integer numerator `abs(q*p-j*M)` and render decimal distances to 6 places. We are measuring first successful P-A/P-A pair *relative to a fractional origin*, not first composite strike.

For each `(E02/E08, E mod 420, q, j)`, the tuple is `(min D, max D, arithmetic mean D, median D)`. A mean or median summarizes a population; the max and min witness positions are preserved separately. The data also retain the candidate-trial rank extrema and mean/median, in separate columns.

## Coverage

- 70 distinct mod-420 lanes (35 E02 and 35 E08).
- Ten fractional starting points (four fifths and six sevenths).
- 700 independent lane/fraction cells in the primary `E>1M` range; a second 700 cells cover the complete source range.
- Every result is derived from **previously computed true prime-pair first hits**, not approximate modular survivor counts.

## Largest maximum distance across all 70 lanes (E > 1M)

| Fraction | Family | E mod 420 | Max distance | Witness E | Winning lower prime p | Complement E-p |
|---|---|---:|---:|---:|---:|---:|
| 1/5 | E02 | 206 | 985.600 | 7,666,046 | 765,619 | 6,900,427 |
| 2/5 | E08 | 128 | 965.400 | 9,821,408 | 1,965,247 | 7,856,161 |
| 3/5 | E08 | 92 | 975.400 | 7,475,252 | 2,243,551 | 5,231,701 |
| 4/5 | E08 | 104 | 1,138.600 | 9,295,964 | 3,717,247 | 5,578,717 |
| 1/7 | E02 | 254 | 978.857 | 9,477,554 | 677,947 | 8,799,607 |
| 2/7 | E02 | 38 | 1,051.571 | 9,189,218 | 1,313,797 | 7,875,421 |
| 3/7 | E08 | 92 | 1,013.286 | 6,248,012 | 1,339,873 | 4,908,139 |
| 4/7 | E02 | 398 | 994.714 | 7,563,338 | 2,159,959 | 5,403,379 |
| 5/7 | E08 | 404 | 942.714 | 4,589,324 | 1,639,987 | 2,949,337 |
| 6/7 | E08 | 296 | 959.857 | 9,032,816 | 3,870,247 | 5,162,569 |

Largest of these extrema: **1,138.600 positions**, at fraction 4/5, `E08`, `E mod 420 = 104`. The witness target is `E=9295964` and prime pair `3717247+5578717`.

## How to read the output files

- `mod420_fractional_firsthit_min_max_mean_median.csv`: **long form**; one row per (range, E-family, mod-420 lane, fraction). Contains N, distance min/max/mean/median, rank min/max/mean/median, and min/max witnesses. This is the canonical record.
- `mod420_side_by_side_70_lane_tuples.csv`: **wide form**; 70 rows per range, all ten fractional tuples alongside their worst-case E, for quick comparison.
- `mod420_fractional_firsthit_browser.html`: interactive offline browser; select family, full/high range, fifths/sevenths and sort by lane or worst case. Click a lane for witness details.
- `source_validation.json`: source hashes and verification status.

## Checks and limitations

- Both imported first-hit files have exactly 1,666,665 matching E02/E08 target records; fraction distances were recomputed as exact integer residuals and agreed with every recorded scaled source offset.
- All **700 primary-range maximum witnesses** and **700 primary-range minimum witnesses** were independently checked against a new sieve up to 10,000,000 and a fresh nearest-prime-pair search: **0 mismatches**.
- The full-range table contains smaller even targets; do not pool it with the primary high-range table when comparing minima.
- These are **sample-domain extrema**, not universal bounds on first Goldbach radii. We make no extrapolation beyond 10 million.
- A fraction-specific distance is not a general bound on maximal Goldbach gaps or MUR coverage. The first-hit definition is strict lower prime `p < M`; prime diagonals are excluded.
- `E mod 420` already pins the E02/E08 family, but the family label is repeated for navigation.

## Source provenance

- Fifths: `/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv`. SHA-256 `2071621f2a6c6aaf2ac7be4e28e094e20684fa2973291ff1b07e7fe5aad5a72b`.
- Sevenths: `/mnt/data/5UP_E02_E08_Mod42_Sevenths_2026-11-23/pa_pa_10M_mod42_sevenths_all_targets.csv.gz`. SHA-256 `5ba96bb0ad4063578bb3f1ca8e19e499acdf2f983a982bc480ea43edca082929`.

All original source data are reused read-only. No Lean module was edited.
