# 5UP exact P-A / P-A mod-42 sevenths and Cayley residual coordinates

**Research date:** 2026-11-23. **Status:** exact algebraic coordinate laws + exhaustive *finite* first-hit survey; not a universal prime-placement theorem and no new Lean compilation. **Scope:** all E02 (`E % 12 = 2`) and E08 (`E % 12 = 8`) targets from E=14 through E=10,000,000 inclusive; 1,666,665 targets. Detailed summary below is for 1,000,000 < E <= 10,000,000 (1,500,000 targets). Every hit is a strict unordered P-A + P-A pair with lower prime 3 <= p < M=E/2.

## 1. Exact modular/radial relationship

For a seventh-fraction lower-prime address `j*M/7` (j=1..6), define the signed residual `D_7,j(E,p)=7p-jM`, where E=2M and p is the smaller prime of a Goldbach pair. The physical radius r=M-p satisfies:

    7r - (7-j)M = -D_7,j,
    r/M = (7-j)/7 - D_7,j/(7M),
    theta(E,p) = atan(r/M) = atan((7-j)/7 - D_7,j/(7M)).

This is an *identity*, not a prime-density prediction. At the exact fractional ray D=0, theta=atan((7-j)/7). For fixed lower prime p, replacing E by E+12 gives M'=M+6, r'=r+6 and

    D'_7,j = D_7,j - 6j,
    (r+6)/(M+6) - r/M = 6p/[M(M+6)].

For E02/E08 high-prime Goldbach pairs (p,q>=7), necessarily p=q=1 (mod 6). Consequently D_7,j = 7-jM (mod 42), a seven-step phase cycle as E changes by +12. To pin **D modulo 42**, E mod 42 alone is insufficient: E mod 42 fixes M mod 21, while the **pair** `(E mod 42, E02/E08)` fixes E mod 84 and hence M mod 42. This is exactly the information the kernel's four-rail mod-12 family adds. The `mod42_mod84_residual_phase_map.csv` lists every phase.

**Important limitation:** D mod 42 is the same for *all* high-prime P-A/P-A lower endpoints for a fixed E and j. It identifies the admissible-phase coset, not a special prime. To recover the finer actual modular Y coordinate `p mod 42`, retain `D mod 294`: since D+jM=7p, the quotient `(D+jM)/7 mod 42` recovers `p mod 42`. More generally, for any factorial anchor A divisible by 42, the full residue D mod (7A), with E and j, determines `p mod A` and therefore ties into the complete Wave/Prefix QR signature. The ordinary OMC mirror remainder obeys `r_U=(E-r_L) mod A`.

## 2. Exactly available prime Y-rail cells mod 42

For E congruent 2 modulo 6, every high-prime lower endpoint is 1 modulo 6; those not divisible by 7 occupy `p mod 42` in `{1,13,19,25,31,37}`. The reflected upper endpoint must also avoid divisibility by 7, so when E mod 7 != 0 exactly one of these six classes is excluded. When 7 divides E, none is excluded (6 versus 5 allowed classes). Boundary endpoint 7 itself and the special p=3 source require separate properness treatment. The exact membership of each class appears in `mod42_mod84_residual_phase_map.csv`.

Specific phase mechanisms:
- `E % 42 = 38`: `E-3` is divisible by 7, so the Extremis p=3 source is obstructed except for the (inapplicable here) case E-3=7.
- `E % 42 = 14`: `7 | E` merges the two mod-7 forbidden phases, increasing high-prime allowed residues 5 to 6; p=7 itself is obstructed when E>14. Survey exhibits stronger mean midpoint performance.
- Earlier mod-30 `E % 30 = 8` similarly forces `5 | (E-3)`. At both conditions, `E % 210 = 38`, 5 and 7 hit *the same* p=3 complement; the lost candidate is charged once. The complete E02/E08 + mod30 + mod42 cell is modulo LCM(12,30,42)=420.

For any odd prime l>=5 with gcd(l,6)=1, the analogous modulus 6l gives l successive residual phases, coalescence at l|E, and potential small-source obstruction at E=s (mod l). The angular coordinate above has the natural j/l analogue.

## 3. Exact first-hit results (E>1,000,000; pooled E02/E08)

Mean eligible *prime-source candidate* ranks, not total runtime. Lower is better. The full six seventh fractions and two endpoint starts were tested on identical prime rasters.

| E % 42 | E % 7 | Targets | Midpoint | Extremis | 1/7 | 2/7 | 3/7 | 4/7 | 5/7 | 6/7 | Best fixed origin |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 2 | 2 | 214286 | 9.762 | 8.674 | 10.103 | 10.051 | 9.980 | 9.975 | 9.867 | 9.801 | Extremis |
| 8 | 1 | 214286 | 9.824 | 8.309 | 10.031 | 10.068 | 10.002 | 9.899 | 9.885 | 9.787 | Extremis |
| 14 | 0 | 214285 | 8.076 | 9.491 | 8.556 | 8.417 | 8.349 | 8.282 | 8.247 | 8.189 | Midpoint |
| 20 | 6 | 214285 | 9.775 | 9.228 | 10.057 | 10.054 | 9.966 | 9.916 | 9.873 | 9.766 | Extremis |
| 26 | 5 | 214286 | 9.839 | 9.476 | 10.027 | 10.037 | 10.015 | 9.972 | 9.883 | 9.835 | Extremis |
| 32 | 4 | 214286 | 9.739 | 8.194 | 10.024 | 10.025 | 10.015 | 9.932 | 9.873 | 9.794 | Extremis |
| 38 | 3 | 214286 | 9.780 | 11.137 | 10.037 | 10.103 | 9.999 | 9.939 | 9.897 | 9.823 | Midpoint |

All six septile starts are distinct from the Extremis first hit in the `E > 1,000,000` survey (sources are widely separated). Mean search rank varies by E mod42, but **no single seventh fraction is universally fastest**. In the more finely split E02 lane E mod42=38, the 6/7 landmark has rank 9.823 vs midpoint 10.032 and Extremis 11.133; in E08 for the same mod42 lane, midpoint 9.528 beats 6/7 at 9.823. The kernel even-family label therefore remains relevant.

The two standout mod42 lanes show the same qualitative direction on every recorded size band (14..10k, 10k..100k, 100k..1M, 1M..10M), although finite averages do not establish a universal inequality.

## 4. Mod-30 control reveals overlap, not additive penalties

Within the five mod30 lanes, the average extra Extremis rank for E mod42=38 relative to *other* mod42 lanes of the same E02 family is:

| E % 30 | Difference in mean eligible prime-source rank |
|---:|---:|
| 2 | +4.396 |
| 8 | -0.052 |
| 14 | +3.137 |
| 20 | +2.113 |
| 26 | +1.612 |

The near-zero difference at mod30=8 is structurally explained: 5 already rules out p=3 because 5 divides E-3. A simultaneous 7-strike cannot eliminate the same source again. This is a direct example of all-strike resonance/overlap accounting. These are observational conditional mean differences; other residue correlations remain present.

## 5. Residual offset: algebraic restriction versus arithmetic success

The full raw file contains `s1_abs7p_minus_jM` ... `s6_abs7p_minus_jM` for the *first successful* PA-PA pair from each fractional search. On `E>1M`, the small modular lattice displacement is only a few lower-prime address units, whereas observed first PA-PA hits often lie tens of lower-prime address units away. For example, for E02, E mod42=38, j=6, the mean absolute scaled displacement |7p-6M| is 488.60, while the mean shortest *admissible lattice* displacement is 20.14 (difference 468.46). This illustrates precisely why an exact residual congruence is not yet a bound forcing a prime pair close to the ideal angle.

Suggested next test: condition on the *full actual* residual lift `(7p-jM) mod 294` and the `p mod 42` rail, then compare near-angle **PA-PA success** against exact admissible-source counts with the same 5/7 phase and physical clipping. Avoid using a successful pair's residual as a feature to predict that pair (label leakage).

## 6. Source data and verification

- Raw data: `pa_pa_10M_mod42_sevenths_all_targets.csv.gz`: 1,666,665 rows, fields E, M, family, mod42, mod30, first Midpoint/Extremis PA-PA source and rank, and six septile source, rank, radius and exact |7p-jM|.
- `family_mod42_septiles_1M_10M.csv`: 14 family-by-mod42 cells with every mode and exact residual diagnostics.
- `seven_mod42_pooled_lane_summary.csv`: seven pooled cells.
- `mod30_x_mod42_control_summary.csv`: 70 crossed cells preserving E02/E08.
- `mod42_mod84_residual_phase_map.csv`: all 14 residue/angle phases and allowed mod42 PA rails.
- `mod42_size_band_summary.csv`: repeated size-band comparisons.
- `stream_analyze.cpp` and `size_band_scan.cpp`: memory-bounded exact aggregation and checks.
- `independent_verify.py`: separate Python reconstruction of 139 targets * 8 search modes = 1,112 exact first-witness comparisons, all passed.
- **Full cross-run verification:** all 1,666,665 Midpoint and Extremis source/rank records matched exactly against the prior mod30 survey.

**Mathematical claim ledger:** the identities for D, radius, angular ray, modular phase, and resonance are exact. The measured search-rank differences, observed radius concentrations, and conjectured predictive power of the angular coordinates are finite results or hypotheses. No new Lean theorem was compiled and nothing was modified in the original Google Drive kernel.
