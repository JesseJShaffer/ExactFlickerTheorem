# GapPlacement Batch 16 · Generalization and calibration

26 November 2026 · ExactFlickerTheorem

**The strongest new all-scale result is an explicit integration-depth bound for the complete PrimeEX tower.** For each negative fundamental quadratic character in scope, its class number and conductor determine a finite depth that guarantees positivity on the entire interval \(0<v\le1\). The 27 tight Batch 15 discriminants admit a sharper result. For every one of them the third-order tower is positive throughout that interval, and the second-order tower has a certified negative witness somewhere in it. At the single point \(v=8\pi/\sqrt D\), second order already suffices. These conclusions concern the PrimeEX tower. The Siegel gate in the kernel also requires signs of the ordinary tower.

**For Goldbach, the new result is an exact transition criterion with a physical offset.** It accounts for old winners lost, new winners released, and donor addresses entering or leaving at promotion. At the \(13!\to14!\) promotion, one specified donor change goes from 588 winners to 163 at the first new even. Of those 163, **38 are retained old winners**. Their survival can be established from shifted square-onset phases before counting any release or new donor. An unconditional proof for all evens would require a positive lower bound on that balance for every required new lag.

The [arithmetic identities](ARITHMETIC_IDENTITIES_Batch16.md) give the symbolic laws (Tier A) and their sufficient or exact boundaries (Tier B). The measurements below are Tier C. The [results CSV](batch16_summary.csv) indexes the calibration records. The [audit](batch16_audit.json) binds the raw outputs to both fresh-process replays and records the timing.

## T1 · Which cofactor statistic changes with scale?

Count the prime and composite cofactors that actually receive a guarded dense \(pqj\) placement. The hyperbola bound \(q\le pj\) and dense cap \(pq\le B_{\rm dense}\) apply before taking either count. For each color, the first moment, second moment and largest allowed multiplicity give lower and upper bounds on the number of occupied slots. Taking their quotient gives a pincer for \(C_+/g\) when \(g>0\). This separates multiplicity from empty physical slots for any shell and strip width.

The calibration used 25 terminal strips, of widths 210, 2310, 4620, 30,030 and 60,060 at five shell scales. The table gives the widest strip. Here \(g\) is the active prime-cofactor count, and the floor bounds PA *placement mass* in that strip.

| \(S\) | \(C_+\) | \(g\) | \(Q/C_+\) | Active \(\kappa_+\) | Geometric \(\kappa_g\) | Centered PA floor |
|---:|---:|---:|---:|---:|---:|---:|
| \(10^7\) | 492 | 76 | 165/164 | 27388/27225 | 4270357/81675 | 63 |
| \(10^8\) | 62 | 12 | 1 | 1 | 13055/31 | 12 |
| \(10^9\) | 21 | 5 | 1 | 1 | 26504/21 | 5 |
| \(10^{10}\) | 5 | 1 | 1 | 1 | 26947/5 | 1 |
| \(10^{11}\) | 2 | 0 | 1 | 1 | 27221/2 | 0 |

At \(10^{11}\), \(C_+/g\) is undefined. All occupied composite weights equal one and the active variance is zero, yet the strip contains no prime cofactor. This is a counterexample to inferring local prime mass from flat active weights. The geometric increase here is accounted for exactly by \(C_g/C_+\). Each shell record includes the residual, moment enclosures, distinct-contributor orders, and the independent direct \(q\)-interval check. The finite scales do not determine an asymptotic exponent for the active quantities. [Physical cofactor results](t1.json)

For whole-shell grouped caps, the transition law compares costs on the same source bands after computing each phase-aligned tile gap. The historical \(10^8\to10^9\) worst-of-best effective exponent was 0.76828 under the Batch 14 anchor menu. Rebuilding the two binding shells with the five Batch 16 anchors changes the first winner.

| Whole-shell \(S\) | Charge at 210 | At 2310 | At 4620 | At 30,030 | At 60,060 |
|---:|---:|---:|---:|---:|---:|
| 10,000,000 | 98,179,292 | 98,179,292 | 98,179,292 | 98,179,292 | 98,179,292 |
| 99,999,996 | 1,104,517,182 | **1,067,974,912** | 1,077,741,686 | 1,084,884,032 | 1,084,884,032 |
| 999,999,996 | **14,543,058,838** | 14,974,952,242 | 15,205,989,274 | 14,974,952,242 | 14,931,379,262 |

At the smaller binding shell the historical 4620 beats 210 by 26,775,496. At the larger shell 210 beats 4620 by 662,930,436. The bands ending at 32,380,928 and 64,761,856 alone account for 571,140,706 of the latter gain. Their gap bounds are 27 at anchor 210 and 30 at anchor 4620. The audit independently enumerates every contiguous source-band partition for all 15 whole-shell scores. The new five-anchor whole-shell census ends at \(S=999,999,996\); the higher-scale results are full-physical-shell *terminal cofactor strips*. [Grouped-cap producer](t1gen.py)

## T2 · When refinement and cutoff changes buy survival

**Quotient refinement.** Within a coarse cell, let \(P\) be the sum of positive child surpluses and \(N\) the magnitude of negative child surpluses. Refinement recovers exactly \(\min(P,N)\). This identifies the mixed-sign cells that can repair a zero floor. The archived disjoint \(X=10^7,\alpha=.64\) window has base \(-92\), width-2310 credit 92 and width-210 credit 127. The finer chart gives a positive floor of 35, against 147 actual PA–PA. All 48 historical windows were checked against regenerated physical arm deaths. The 28 new windows cover both placements and widths at seven decade scales from \(10^6\) to \(10^{12}\). [Twin calibration](t2.json)

**Adaptive \(\gamma\).** The exact stability set is a union of intervals with endpoints at physical source crossings \(\log p/\log Y\), where \(Y\) is the window endpoint used by the producer. The report uses adjacent-decade nonincrease of normalized two-level charge as the stability test. On the tested 0.01 mesh in \([.44,.48]\), the following cases differ from a stable suffix starting at .44. Both physical placements agree on these entries; at \(\alpha=.60\) their origins coincide by the historical construction.

| Transition ending at \(X\) | \(\alpha\) | First stable suffix on the mesh |
|---:|---:|---|
| \(10^7\) | .60 | No qualifying exponent |
| \(10^{10}\) | .65 | .45 |
| \(10^{11}\) | .60 | .48 |

For the \(10^6\to10^7\) common-origin \(\alpha=.60\) transition, the algorithm also visited **every** conductor crossover in the continuous interval. None gives stability. On the disjoint \(\alpha=.65\) transition at the same scales, the *entire* interval gives stability. Thus even the existence of a threshold depends on the window. The other decade results are mesh calibrations of the general cutoff algorithm. [Continuous enumeration](critical16.py)

**Composite Gate 4.** Expanding each inert indicator as \((\chi^2-\chi)/2\) before applying CRT gives local character sums whose product retains the cross-prime sign. On every clipped fiber the computation kept lower and upper inert LPFs, active split LPFs, both-composite credit, and the physical PA–PA count. The experiment covers 24 carriers, three \(q\) values at eight conductors, for 360 subperiod fibers. All twelve historical global floors succeeded. One of the twelve additional global floors succeeded. The table gives those additional cases. Each tuple lists \(q=11,13,17\) in order.

| \(D\) | Factorization | Certified signed floor | Actual PA–PA |
|---:|---|---|---|
| 100,007 | \(97\cdot1031\) | −9, −7, 3 | 12, 15, 29 |
| 200,011 | \(7\cdot28573\) | −10, −8, −13 | 10, 15, 27 |
| 1,080,703 | \(13\cdot59\cdot1409\) | −9, −8, −12 | 11, 13, 23 |
| 1,442,491 | \(23\cdot59\cdot1063\) | −2, −5, −3 | 11, 17, 26 |

For \(D=200011,q=11\) there are zero active split-owner debits and the global test still has floor −10. That distinguishes short-clip character scarcity from a split-owner obstruction. The cyclic origin bitmap, the CRT mean and the lag-210 correlation agree at every conductor. At \(D=163\) the full CRT second moment additionally matches every enumerated fiber. Both arms are squarefree on these carriers, so each row retains its Model-B weight. [Gate and moment implementation](t2gen.py)

## T3 · Uniform tower clearance and interval-certified Weil margins

**An explicit depth for arbitrary \(D\).** Let \(x_D=2\pi/\sqrt D,\ L_1=L(1,\chi_{-D})\), and \(c=\zeta(2)\sqrt\pi/2\). Any nonnegative integer satisfying
\[
2^k>\frac{9c}{eL_1\sqrt{x_D}}
\]
guarantees that \(M_D^{PX,(k+1)}(v)>0\) for all \(0<v\le1\). The proof bounds the complete Euler coefficients by \(\tau(n)\) and each normalized log integration contracts the chosen majorant by \(1/2\). The identities document a family of such bounds with an adjustable exponent \(\delta>1/2\). The formula gives a sufficient depth using the actual \(L_1\); it makes no claim about a common minimal depth for all discriminants. [Derivation](ARITHMETIC_IDENTITIES_Batch16.md)

**Certified minimal depths.** The computation counts \(k\) as the additional integrations above the order-one PrimeEX transform. It bounds the *continuum* of \(v\), including its open endpoint at zero. The table lists sufficient analytic \(k\), and minimal \(k\) after the interval test.

| \(D\) | Analytic sufficient \(k\), all \(v\) | Minimal \(k\) at \(8\pi/\sqrt D\) | Minimal \(k\) on \(0<v\le1\) |
|---:|---:|---:|---:|
| 163 | 5 | 1 | 1 |
| 10,343 | 4 | 0 | 1 |
| 77,683 | 8 | 1 | 2 |
| All 27 tight Batch 15 cases, including 85,507 and 462,883 | 8 | 1 | 2 |

For \(D=462883,k=2\), \(L_1-\sup T_k\) is enclosed in **[0.001282781, 0.010191008]**. At \(k=1\) it lies in **[−0.042713728, −0.034864415]**. Every one of the 27 original floating-point \(M_{PX}\) values at the fixed \(v\) lies in the new order-one interval enclosure. Each tight case has its own negative witness cell and global positive bound in the raw file. [Tower and Weil results](t3.json)

**How the continuum is certified.** On a dyadic mesh in \(\log x\), directed MPFR encloses erfc at exact dyadic input endpoints. Positive monotone left and right sums bound each subsequent kernel on entire cells. The coefficient sum uses integer bounds with checked accumulator size. A geometric erfc majorant covers all omitted \(n\), and an analytic bound covers all \(x\ge e^3\). The per-order threshold comparison uses outward-rounded interval arithmetic. A negative witness uses a cell wholly inside the admissible domain. These bounds also handle discriminants where the specified comparison point \(8\pi/\sqrt D\) lies outside \(v\le1\). [Tower interval algorithm](tower16.py)

**Collar.** At \(D=163,\sigma=3/4\), the actual order-one positive-half-line Mellin integral is in [3.390211891, 3.426859663]. Simply dividing the ordinary integral by \(\zeta(2\sigma)\) gives [2.481599859, 2.496502737]. The missing collar, in the sign convention “uncorrected minus actual,” is in [−0.945259804, −0.893709155]. Six orders give strictly negative collar enclosures. A second evaluation sums the shifted ordinary integrals through Möbius index 4096 and encloses the infinite remainder. All six enclosures overlap the direct interval differences. On a genuinely transported and integrable full-line extension the negative half restores the displacement collar. The existing GRH45 transport is stated on the positive half-line. [Collar source](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean)

**Weil phase diagram.** All 48 distinct frames received certified enclosures. Twelve satisfy \(\lambda_{\min}(M_H)-C_H>0\) and 36 have strictly negative test margin. Each frame has two additional filtered-prefix eigenvalue brackets, for \(k=2,3\). The recombined log-derivative coefficients agree identically with the original prefix. Representative margins at dimension 4 and \(\alpha=1/2\) are

| Center | Spacing | Cutoff \(H\) | Certified \(\lambda_{\min}-C_H\) |
|---:|---:|---:|---|
| 1,000 | 2 | 420 | [2.428533831, 2.428533833] |
| 100 | 2 | 420 | [0.987721756, 0.987721758] |
| 0 | 2 | 420 | [−0.104099465, −0.104099463] |
| 1,000 | 1/2 | 420 | [−0.212756209, −0.212756206] |
| 1,000 | 1/2 | 27,720 | [0.005824025, 0.005824028] |
| 0 | 2 | 27,720 | [−0.000000031, −0.000000029] |

The last two rows show why both interval error and the location in parameter space matter. A negative test margin leaves the infinite form undecided unless the stronger negative-direction test also succeeds. The three GRH34 guards and their separate hypotheses are in the identities document. [Spectral guard theorem](../../RiemannHypothesis/Research/AllDimWeilToeplitzSpectralAndSquarorialEngine.lean)

The archimedean part uses 36-digit mpmath intervals, four-point Gauss–Legendre on 256 panels, an eighth-derivative remainder and an explicit Gaussian tail outside \([-8,8]\). The digamma recurrence is shifted by eight. Expanding the differentiated Binet integral through degree eight leaves an absolute remainder bounded by \(1/[132(8+1/4)^{10}]\), since \(|w+it||w-it|\ge(\Re w)^2\). The finite matrix is compared to an exact rational symmetric matrix using the maximum absolute row error. Exact rational positive-pivot tests bracket its lowest eigenvalue before adding the row error and subtracting the analytic conductor tail. No floating eigensolver supplies a sign. [Interval Weil code](weil16.py) · [NIST Binet formula](https://dlmf.nist.gov/5.9.E10) · [NIST Gaussian quadrature error](https://dlmf.nist.gov/3.5#v)

## T4 · What survives an offset shift or a promotion?

**Aperture.** For the \(E=479001610\) fixture, four upper origins give first even widths 842, 840, 838 and 822 at origins 119750399, 119750401, 119750403 and 119750419, respectively. Each reaches the same upper prime 119751239. This is the offset law \(2(1+j_*-s)\) until the shift passes that winner. The six Batch 15 binding targets were independently recounted on their original 30,030-wide physical aperture. The smallest count was again 48. This batch reused the Batch 15 full-slide receipt and recomputed the six binding cases. [Physical Goldbach data](t4.json)

**Newly exposed lags.** Tests covered 264 midpoint and extremis checkpoint charts, 66 direct release/block comparisons, 30 independent factorial/rail charts, and eight transitions with explicitly changing donors. At \(H=14!=87,178,291,200\), the outgoing witness count is 588 on the old donor window. Moving its odd origin from 10,081 to 10,237, with both widths 30,030, gives

| New target | Released | Blocked | Entering winners | Leaving winners | New count |
|---|---:|---:|---:|---:|---:|
| \(H+2\) | 125 | 545 | 0 | 5 | \(588+125-545-5=163\) |
| \(H+5040\) | 398 | 477 | 3 | 5 | \(588+398-477+3-5=507\) |

Propagating only the outgoing winners and deleting each shifted obstruction at its first LPF gave positive reserves in all eight different-donor transitions. At the four successive promotions from \(10!\) through \(14!\), the reserves at \(H+2\) were **57, 44, 37, 38**. At \(H+5040\) they were **186, 139, 118, 106**. The smallest count across the 264 checkpoint charts is 54. Each \(N=10,\dots,14\) was separately checked on all six adjacent even rails with fixed upper origin \(N!-30031\). The smallest lower endpoint on the first target there is 3. Results at \(14!\) are for the specified apertures and seam targets. They do not constitute a full \(14!\) slide.

**Square classes and pure pairs.** On E02/E08 the bilateral immunity fraction on the full admissible primorial period is exactly \(1-2S/T+J/T\), with local factors indexed by \(p\) and \(E\bmod p\). At \(M=38,798,760\), targets 50 and 56 have immune fractions \(135/136\) and \(1675/1683\). Seven targets were checked across seven ladder rungs, including direct full-residue counts up to \(M=120120\), and twelve clipped examples were verified by physical enumeration. At \(E=210\), on lower PA donors with cubic-rough uppers, \(F=24\), two upper endpoints are squares, three are distinct semiprimes, and \(W=19\). The rank \(-1\) plus untwisted sum is 44. Halving it and removing the three distinct semiprimes recovers the 19 pure pairs. The six chiral fixtures retain both signs, their source/depth tensors and exact rational ratio pincers. [Apertures, ladder and weighted code](t4gen.py)

## Custody and reproducibility

The [prospective specification](prospective_batch16_spec.json) predates the calculations. Its SHA-256 is 83cf3da96afcdf374b6339ac0e08c8ef49155bd231e2c8a52414215a98c74a66. Four fresh first runs and four fresh replays produced byte-identical payloads. Goldbach consumed **6.41% of accepted batch CPU and 13.86% of active wall time**, below the exclusive 25% budget. The active-wall denominator is the union of measured process intervals, excluding idle time. The audit records zero failed soundness checks on the accepted runs, as well as the checksums, source versions, units, tested domains and counterexamples. All Batch 16 writes are local to this directory. [Audit](batch16_audit.json) · [CSV](batch16_summary.csv)

Replay existing outputs from this directory with the commands below. To rebuild both receipts, run each track with argument `first` immediately before its replay. Use the project virtual environment with assertions enabled.

~~~bash
set -e
for track in t1 t2 t3 t4
do
  ~/VirtualFiles/venv/bin/python -B b16_batch.py "$track" replay
done
~/VirtualFiles/venv/bin/python -B publish16.py
~~~
