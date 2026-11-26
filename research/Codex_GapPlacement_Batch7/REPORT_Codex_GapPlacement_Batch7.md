# Codex Gap Placement Batch 7

The exact CRT contraction resolved the published \(13!\) legacy-center comparison. The wide-bank tail/main ratio is between \(0.02113210\) and \(0.02113211\), compared with \(5.45805934\)–\(5.45805935\) on the narrow bank. The \(8!\) stress run found positive reserves across all 60,000 targets in both clips and all three rail modes. The Legendre cofactor model explained the dense-pair surplus to within 0.024 percentage points of the shell prime total at the two largest scales, with a small upward bias.

| Topic | Prospective SHA-256 | Prospective s | Rebuild s | Audit s | Peak RSS KiB |
|---|---|---:|---:|---:|---:|
| T1 | ee1d2a249957933b116c9916568e9c6eff6915d4331eccfc634fda4fc2345b20 | 65.123 | 42.556 | 36.359 | 1,907,560 |
| T2 | d4ea68beb94f68651f6adc7114523acc786a05c02e30e3282037b70a3fd683f2 | 36.927 | 37.499 | 4.925 | 1,511,096 |
| T3 | 4c18c7b066f2af431b031f3123f2a89c38ada3f4c732112d291ee0a0805a5d8d | 98.979 | 68.699 | 47.044 | 1,113,484 |

All receipts rebuilt byte-for-byte before independent classical segmented Eratosthenes verification. All three audits recorded zero soundness violations. Combined timed compute was 438.111 seconds. The [arithmetic record](ARITHMETIC_IDENTITIES_Batch7.md) separates statements for all admissible parameters from finite verifications. The [unified CSV](batch7_summary.csv) gives exact directed endpoints, rail rows, and derived cross-scale comparisons.

## T1 · Cubic discrepancy energy and the phase bound

Both one-sided certificates gave positive floors on every full-half target. The square guard improved the floor on all 42. The measured one-sided energy stayed below its required failure energy on all rails. The worst-case phase-histogram bound exceeded that threshold on all 42, even though each individual bound followed from the exact \(C_p\).

The table gives downward-rounded minima of the certified witness fraction over the six rails. Band lists give the first **cumulative** threshold crossing in order \(E00,E02,E04,E06,E08,E10\). Band \(k\) denotes \(2^kz<p\le 2^{k+1}z\).

| Scale | v23 unguarded-reference floor | Square-guarded-reference floor | Batch 6 normalized Abel floor | Unclipped crossover bands | Guarded crossover bands |
|---:|---:|---:|---:|---|---|
| \(10^6\) | 0.54679 | 0.55647 | 0.51938 | 2,2,2,2,1,2 | 2,2,2,2,2,2 |
| \(10!\) | 0.55390 | 0.56624 | 0.51643 | 3,2,2,2,2,2 | 3,2,2,2,2,2 |
| \(10^7\) | 0.55990 | 0.57022 | 0.51763 | 2,2,2,2,2,2 | 2,2,2,2,2,2 |
| \(11!\) | 0.55956 | 0.57199 | 0.51499 | 3,2,2,3,2,2 | 3,2,2,3,2,2 |
| \(5\cdot10^7\) | 0.56245 | 0.57455 | 0.51459 | 3,2,2,3,2,2 | 3,2,2,3,2,2 |
| \(10^8\) | 0.56760 | 0.57962 | 0.51820 | 3,2,2,3,2,2 | 3,2,2,3,2,2 |
| \(5\cdot10^8\) | 0.56583 | 0.57703 | 0.51424 | 3,3,2,3,3,2 | 3,3,3,3,3,3 |

At the largest scale the unclipped \(V_+\) ranges from about 0.00217 to 0.00257, and the guarded energy from 0.00290 to 0.00335. The corresponding worst-case histogram bounds range from 4.01 to 8.72 and 5.38 to 11.68. The unclipped failure threshold is about 0.88939, and the guarded threshold is about 0.9710. Between \(10^8\) and \(5\cdot10^8\), the rail-specific endpoint exponents are enclosed in \([-0.530,-0.229]\) for \(\sum D_p/n^2\), \([-0.040,0.260]\) for \(V_{\rm hist}\), and \([-0.198,-0.082]\) for \(V_+\). The CSV gives neighboring-rung exponents for each common dyadic band as well. These finite exponents quantify how the conductor multiplier consumes the decay in unweighted dispersion.

For the fixed-bank experiment, the first screened bank on each rail and its exact square cuts were held fixed over that rail. The physical OMC rows separately track each target's evolving screen. The exact sum over distinct phases yields a \(1/J\) reduction, while the requested \(\min(1,p/J)\) relaxation equals one on these cells. The measured guarded phase energy stays far below the distinct-phase ceiling, even as that ceiling grows.

| Frame | Stride-420 cells | Measured phase energy range | Distinct-phase ceiling range |
|---:|---:|---:|---:|
| \(11!\) | 210 | 0.06290–0.15646 | 17.817–41.885 |
| \(12!\) | 210 | 0.07519–0.16727 | 71.009–152.697 |
| \(13!\) | 210 | 0.04131–0.08711 | 138.037–284.780 |

The stride-4620 cells have one or two lags. Their measured energies also stayed small, while their distinct-phase ceilings reached 3,417.36 at \(13!\). The finite cancellation is strong in the observed phase sequences. A bound based solely on consuming every possible phase remains much larger than the measured energy. [T1 audit](b7_t1_audit.json) · [T1 CSV](b7_t1_summary.csv)

## T2 · Legacy contraction, signed renewal, and near-horizon controls

The four historical target cells retain their exact \(E_t\). The full donor arm uses the translated A.7 geometry inherited from Batch 6, and the narrow bank uses the archived physical cut. The wide first external primes are 11 at stride 420 and 13 at stride 4620. All wide early conductors end at 813 or 1,913, so the requested \(q>4096\) collision tails are empty there. Exact weighted integer convolution evaluates the nonlinear CRT collision products for all donor differences. It also incorporates the nonempty high-conductor sets of the narrow comparisons. The ratios below display outward decimal intervals, and the receipts retain their exact rational endpoints.

| \(E_0\) | Stride | \(J\) | Legacy narrow \(|\mathrm{tail}|/\mathrm{main}\) | Legacy wide | Prospective \(W\)-center wide |
|---:|---:|---:|---:|---:|---:|
| 538,876,946 | 420 | 40 | [1.55668537, 1.55668538] | [0.03775674, 0.03775675] | [0.02494200, 0.02494201] |
| 7,005,398,408 | 420 | 141 | [2.71616424, 2.71616425] | [0.03416414, 0.03416415] | [0.02375275, 0.02375276] |
| 7,005,398,408 | 4,620 | 13 | [3.57270769, 3.57270770] | [0.38013859, 0.38013860] | [0.01979408, 0.01979409] |
| 7,005,400,928 | 4,620 | 13 | [5.45805934, 5.45805935] | [0.02113210, 0.02113211] | [0.02206039, 0.02206040] |

On the published phase, the narrow-to-wide legacy contraction is about \(258.28\times\). The signed wide legacy tail is negative on both 13-point cells. The ratio of absolute tail to main emphasizes the improvement, while the signed tail is available for a sharp energy receiver. All prospective \(W\) and \(U\) center comparisons are in the CSV.

The signed coset compilation verified 39,520 ordered lanes across 14,820 target incidences on the archived \(7!\)–\(9!\) extremis frames and the strict \(11!\)–\(14!\) frames. The archived \(8!\) and \(9!\) cells include both \(m=105\) and \(m=1155\). The strict frames have \(\Delta=5040\). Exact min, median, and max values by species appear in the CSV. On the strict frames the median cancellation \(X/LR\) rises from about 0.63 at \(11!\) to 0.724 at \(14!\). The worst recorded strict-frame residual debit rises from about 0.777 to 0.834 over the same rungs. The measured bilateral overlap improves while the upper residual debit ratio moves closer to one. The signed \(+12\) and \(+420\) ledgers verified release, block, entry, and exit, with the exact per-lane prefix minima and zero external LPF persistence at the respective thresholds.

| \(8!\) near-horizon clip | Physical operation | Full minimum | No-R1 minimum | Preferred minimum |
|---|---|---:|---:|---:|
| \(\Delta=120\) | Original | 21 | 7 | 7 |
| \(\Delta=120\) | One physical bisection | 21 | 7 | 7 |
| \(\Delta=120\) | \(9!\) promotion | 212 | 92 | 92 |
| \(\Delta=840\) | Original | 11 | 3 | 3 |
| \(\Delta=840\) | One physical bisection | 18 | 4 | 4 |
| \(\Delta=840\) | \(9!\) promotion | 201 | 89 | 89 |

The full range was \(1,625,582,402\) through \(1,625,702,400\), inclusive and even. All six physical variants had zero flagged targets, so the independent trial-division branch had an empty input. The independent sieve verified all 360,000 variant incidences. The lower and upper endpoints on these clips lie above the small prime headers. [T2 audit](b7_t2_audit.json) · [T2 CSV](b7_t2_summary.csv)

## T3 · Cofactor-prime calibration of Legendre dense edges

All 312,099,462 raw dense odd-carrier hits belonged to \(z<k<(z+1)^2\), with 49,056,243 rough hits. Every tested hit satisfied the cofactor-primality equivalence. The other three regimes have exact zero counts in these blocks. The block-ledger density uses the fixed \(S^2\) anchor and exact integer \(u_{\rm cof}\) boundaries. It stores both pair-support and hit-conditioned mean densities.

The signed intervals below are percentages of the shell prime total. The weighted quotient-phase term encloses zero at all but the smallest scale. The multiplicative-model residual and actual-hit residual are negative on every block. Model bias falls from about 1.1 percentage points at the smallest block to about 0.01 percentage points at the largest.

| \(S\) | Raw hits | Rough hits | \(P-P_{\rm cof,ref}\), % | \(P-P_{\rm cof,mult}\), % | \(P_{\rm cof,ref}-P_{\rm cof,mult}\), % |
|---:|---:|---:|---:|---:|---:|
| \(10^4\) | 20,306 | 6,591 | [−1.34022, −1.28870] | [−1.13492, −1.08385] | [0.15378, 0.25636] |
| \(10^5\) | 178,845 | 46,927 | [−0.35722, −0.32288] | [−0.35460, −0.32028] | [−0.03171, 0.03694] |
| \(10^6\) | 1,678,648 | 363,619 | [−0.14717, −0.12095] | [−0.13712, −0.11091] | [−0.01616, 0.03626] |
| \(10^7\) | 15,808,418 | 2,912,788 | [−0.04579, −0.02563] | [−0.04622, −0.02606] | [−0.02059, 0.01972] |
| \(10^8\) | 148,756,739 | 23,805,088 | [−0.02304, −0.00640] | [−0.02255, −0.00591] | [−0.01614, 0.01713] |
| \(3\cdot10^8\) | 145,656,506 | 21,921,230 | [−0.01960, −0.00435] | [−0.02042, −0.00517] | [−0.01607, 0.01443] |

At \(3\cdot10^8\), the wheel-only multiplicative model corresponds to about 84.2698% of the shell prime total in the H1 expression. The exact dense-pair floor is 88.47543%. The asymptotic cofactor model predicts 88.4805%–88.4959% and the lower-density model 87.1294%–87.1425%. The model recovers the correction to the dense term. The remaining difference to \(\pi(J)\) belongs to the omitted sparse-edge term in the exact H1 accounting. The lower-density formula fell below the exact dense pair count on all 128 tested shells. The asymptotic expression exceeded the total shell prime count on two shells in the \(10^4\) block. These are finite calibration values. A certified prime-density substitution needs a separate lower bound for the local cofactor-prime count.

All 128 shells retained a unit square-root anchor ratio and empty odd proper-power lists. The six exact prime-count M4 floors are \(1045,8492,71983,618859,5424182,15362548\). The maximum quadratic sawtooth pincer tightness was less than 6.27%. [T3 audit](b7_t3_audit.json) · [T3 CSV](b7_t3_summary.csv)

## Next Lean Target

Prioritize the H1 **guarded cofactor-primality equivalence and weighted four-term identity** for G2.40. The equivalence needs \(p,q>z\) and the strict cofactor interval \(z<k<(z+1)^2\). The signed decomposition works for arbitrary rational weights, so Lean can establish it independently of the logarithmic density calibration. The follow-on analytic target is a one-sided bound on the physical cofactor-prime discrepancy. For Goldbach, the v23 weighted Cauchy–Schwarz receiver and the distinct-phase multiplicity bound are ready as discrete lemmas. The signed coset ledger and the prefix-minimum composition are compatible with the H3 and FactorialCosetOMCRatchet owners. [G2.39](../../Goldbach/Research/PairedContinuation/OddCarrierConditioningAndBatch6Transfers.lean) · [H1](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean) · [FactorialCosetOMCRatchet](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean)

## Reproduction

Run in the Batch 7 directory. The C++17 kernels compile locally. The CRT contraction links against GMP.

~~~sh
PY=/home/nothideokuze/VirtualFiles/venv/bin/python
for topic in b7_t1.py b7_t2.py b7_t3.py; do
    "$PY" -B "$topic" --prospective-only &&
    "$PY" -B "$topic" --audit || exit
done
"$PY" -B b7_summary.py
~~~
