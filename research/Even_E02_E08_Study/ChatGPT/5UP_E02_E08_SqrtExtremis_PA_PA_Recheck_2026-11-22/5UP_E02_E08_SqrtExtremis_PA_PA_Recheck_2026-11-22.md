# Exact PA–PA recheck: square-root/Extremis radius in E02 and E08

**Date:** 2026-11-22 (America/Phoenix)  
**Population:** complete six-rail E02/E08 even targets, 98 ≤ E ≤ 1,000,000  
**Universe:** strict unordered Goldbach pairs with both prime endpoints, prime lower endpoint at least 7 for primary comparisons; p = 3 preserved as an explicit boundary channel  
**No** Chen-2 proxies, no prime-square survivors, no probabilistic replacement of endpoint primality  
**Scope:** finite exact measurement and sensitivity analysis; no Lean compilation or universal bound

## 1. Correct square-root landmark

For E=2M, write Goldbach endpoints p=M-r and q=M+r (3 ≤ p < M). The requested square-root radius is

r_sqrt = M - sqrt(E), while the structural Extremis radius is r_ext = M - 3.

The distance between landmarks is sqrt(E)-3. The square-root landmark is inside the outer radial quarter r/M>3/4 whenever E>64. Consequently, broad Z3 or outer 5% histograms cannot resolve its local behavior from the true Extremis boundary. The square-root landmark is a **real-valued** radius; a true PA–PA hit has integer radius and is found by checking actual prime lower endpoints p near sqrt(E).

When E=1,000,000 (illustration outside the selected families), M=500,000, r_sqrt=499,000 and r_ext=499,997. The landmarks are only 997 radius units apart even though both are far from r=0.

## 2. Exact family domain and rail eligibility

E02: E ≡ 2 (mod 12), 83326 even targets. E08: E ≡ 8 (mod 12), 83325 even targets.

For both families, E ≡ 2 (mod 6), and on the high-prime lower side the only possible prime residue is p ≡ 1 (mod 6); lower primes p ≡ 5 (mod 6) give an upper complement divisible by 3 (>3). This allows us to compare identical eligible lower-source rails even though the radii differ: r ≡ 0 (mod 6) in E02 and r ≡ 3 (mod 6) in E08. The small prime p=3 is counted separately; the diagonal r=0 is excluded from every strict result.

## 3. Nearest true Goldbach pair to the two landmarks

| Measure | E02 | E08 |
|---|---:|---:|
| Targets | 83326 | 83325 |
| Median distance to the nearest PA–PA pair at p ≈ sqrt(E), in p/r units | 17.92665 | 17.98765 |
| Median distance of first PA–PA pair from structural Extremis p=3 | 10.0 | 10.0 |
| Exact p=3 Extremis Goldbach boundary success (%) | 23.579675 | 23.528353 |
| Nearest PA–PA to sqrt(E) lies on outer side p<sqrt(E) (%) | 49.822384 | 49.872187 |
| Nearest PA–PA closer to sqrt(E) than first boundary pair is to p=3 (%) | 38.74901 | 38.529853 |

The last line compares distance-to-landmark, not which target has more Goldbach pairs. It is not a universality test or an oracle for the best certificate.

## 4. Equal-width local windows: where is the prime-pair mass?

Let S=floor(sqrt(E)) and W=floor(S/4). For each E ≥ 10,000 (so the two windows do not overlap), choose:

- Extremis-side window **[7, 7+W)** in lower p;
- Square-root-centered window **[S-floor(W/2), S-floor(W/2)+W)** in lower p.

Both have identical *physical integer widths*, but not identical numbers of eligible prime-source addresses. Restrict both windows to actual lower prime p ≡1 (mod 6), and match if E-p is also prime.

| Measurement for E ≥ 10,000 | E02 | E08 |
|---|---:|---:|
| Targets | 82500 | 82500 |
| Extremis window: true PA–PA hits | 340,737 | 340,371 |
| Square-root window: true PA–PA hits | 231,510 | 231,364 |
| Extremis hit rate / eligible **prime-source** candidate (%) | 22.917659 | 22.893042 |
| Square-root hit rate / eligible **prime-source** candidate (%) | 22.911914 | 22.897556 |
| Extremis hit rate / physical integer width (%) | 2.463085 | 2.460452 |
| Square-root hit rate / physical integer width (%) | 1.673516 | 1.67247 |
| Targets with ≥1 PA–PA in Extremis window (%) | 98.530909 | 98.52 |
| Targets with ≥1 PA–PA in square-root window (%) | 94.501818 | 94.522424 |

**Interpretation:** the Extremis boundary region produces more hits per *integer distance* because it has more eligible small prime sources in the same width. But **per eligible prime-source candidate** the two regions behave almost identically (about 22.9% for both). There is no detectable strong square-root landmark-specific PA–PA enrichment in this particular statistic. E02 vs E08 differences are extremely small.

## 5. Equal eligible prime-source counts: stronger apples-to-apples check

To eliminate lower-prime density as a confounder, compare the first K eligible prime sources p≥7 (Extremis) with K eligible prime sources p nearest sqrt(E), taking K=5 or 10. In the E≥100,000 domain the selected prime sets are disjoint for K≤20.

| Family, E≥100,000 | K | Extremis PA–PA hits / source (%) | sqrt(E) PA–PA hits / source (%) | At least one hit, Extremis (%) | At least one hit, sqrt(E) (%) |
|---|---:|---:|---:|---:|---:|
| E02 | 5 | 22.9739 | 22.9752 | 75.145 | 74.136 |
| E02 | 10 | 22.9736 | 22.9812 | 94.179 | 93.457 |
| E08 | 5 | 22.9560 | 22.9677 | 74.972 | 73.933 |
| E08 | 10 | 22.9557 | 22.9628 | 94.044 | 93.396 |

The overall hit rates agree extremely closely even when the prime-source counts are held equal. The “at least one” percentages differ slightly because multiple PA–PA hits can cluster differently; these measurements alone do not prove a structural advantage of either certificate.

## 6. Adjacent equal-width sqrt boundary shells

A second natural geometry measure compares the contiguous windows [7,S) (“Extremis side of the square-root pivot”) against [S,2S-7) (“midpoint side of the pivot”), each integer width S-7. The complete range contains:

| Family | Hits p in [7,S) | Hits p in [S,2S-7) | Hit rate per eligible p, outer (%) | Hit rate per eligible p, inner (%) |
|---|---:|---:|---:|---:|
| E02 | 1,075,919 | 879,852 | 22.92343 | 22.912639 |
| E08 | 1,075,598 | 879,516 | 22.916596 | 22.904301 |

The large raw count difference comes primarily from **more small primes per physical interval** in the outer shell, not an increase in the conditional success rate of a prime source near the pivot.

## 7. Limits and reproducibility

These figures use exact prime bitmaps and each p with E-p prime. The original full-range census already counted the entire high-prime PA–PA population; this refinement performs local targeted prime comparisons rather than regenerating every radius. All **166,651 rows** cross-check their first Extremis prime source and p=3 boundary status against the existing full census. A separate Python implementation checked **206 actual target values** by an independently constructed sieve, and additionally checked **1,000 random primality facts** with direct trial division. The K-source analysis was independently recomputed in the same verification subset.

This is a **finite exact survey**, not a proof that sqrt(E) or Extremis is always favored, not a new Lean proof, and not an argument about ordinary consecutive-prime gaps. The distinction between count per physical distance and count per eligible prime source is mandatory to avoid interpreting underlying prime-source density as a reflection advantage.

### Files and commands

- `sqrt_extremis_refinement.cpp`: direct exact prime comparisons and physical landmark metrics.
- `sqrt_extremis_equal_candidates.cpp`: exactly K eligible prime sources from each landmark.
- `sqrt_extremis_all.csv`: every E02/E08 target with both landmark distances, quarter-sqrt windows and adjacent sqrt shells.
- `sqrt_extremis_equal_candidates.csv`: per-target K=3,5,10,20 matched prime-source controls.
- `sqrt_extremis_summary.csv`: family, magnitude-band and odd-core-species groups.
- `per_target_fullfamilies.csv`: original complete PA–PA radius census and the 20-zone histogram.
- `verify_sqrt_extremis.py`: independent bounded consistency checks.

```bash
g++ -O3 -std=c++17 sqrt_extremis_refinement.cpp -o sqrt_extremis_refinement
./sqrt_extremis_refinement 1000000 sqrt_extremis_all.csv
g++ -O3 -std=c++17 sqrt_extremis_equal_candidates.cpp -o sqrt_extremis_equal_candidates
./sqrt_extremis_equal_candidates 1000000 sqrt_extremis_equal_candidates.csv
python verify_sqrt_extremis.py
python summarize_sqrt_ext.py
```
