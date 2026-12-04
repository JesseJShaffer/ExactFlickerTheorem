# Run 16 joint RMHB, node-targeted Weil and Euler phase tests

**Tier (C) decision.** The node-targeted weighted spans clear every signed-Weil gate in the mission. A finite phase classifier using the value of each L-function at the starting cutoff resolves every tested prime cutoff. The fitted joint RMHB basis fails on both held-out windows, including at M = 16. Each positive result below has the quantifiers of the recorded experiment.

## Run 15B → Run 16

| Question | Run 15B | Run 16 | Decision |
| --- | --- | --- | --- |
| Joint spillover at M = 32 | 0.12052958465442513 on the original tile | 0.03278858773874043 on training, 0.7118391215422135 and 0.28613194029921957 on holdouts | Training passes. Transfer fails. |
| Quartet detection | Four-packet weighted lift missed both character channels | All nine channel–dimension cells detect every injected displacement, including 0.005 | Finite Gate B passes. |
| χ₊₁₂ node matrix discrepancy | 3.1054947151689044e-15 at 262144 | 8.479682920973662e-41 at 524288 with retuned damping and span | Finite precision gate passes. |
| Scalar mixed addresses on the original grid | 157 of 190 | 4 with the fourth-order forecast, 0 with the adaptive rule | Finite adaptive classifier passes. |
| Last observed nonprincipal re-entry | 17573 at σ = 0.52 for χ₋₃, t = 1000 | Reproduced. At σ = 0.51 this moves to 35951 | The prime horizon is 262144. |

## A. Transfer the joint meridian fit

**R16-POS-A1 · Tier (C).** The original M = 32 peak replays at 0.12052958465442531 on modes [[1, 1], [7, 5]]. The Run 16 fit that includes all physical prime and power rows passes the max-entry, conditioning and dual-recovery gates on the training tile at all five dimensions.

The tile endpoints refer to physical addresses n = pᵏ. A held-out power can have a source prime already seen in training. Each test tile is disjoint from training. The two test tiles overlap each other. Fit the CDF and every Stieltjes recurrence coefficient through 5000, then keep them fixed. For a receiving tile (l,h], evaluate this same CDF at 5000(n−l)/(h−l). The shorter holdout is a translation. The wider one also rescales its coordinate. The weight at the physical address is (log p)/√n times exp(−2n/h). Using the training CDF at the raw held-out address would set every meridian angle to π and give a rank bound of M/4.

The joint basis first orthonormalizes the coupled low columns by QR, removes their fitted projection from the high meridian columns, then orthonormalizes those residuals. The experiment fits both a prime-only measure and an all-row measure. The prime-power obstruction column is the physical power mask times the fitted low basis. It is retained in the reported maximum and Frobenius norm. A tile-specific left inverse evaluates reconstruction. The fitted features are frozen. Each mode label identifies its original leading harmonic under triangular QR. The Gram condition number uses prime rows, following the Run 15B convention.

**R16-GUARD-A1 · Tier (C).** Both trained variants fail on every translated tile. At M = 32 the largest failure on the shorter tile is [4, 3] to [4, 4], even though its Gram condition number meets the ceiling. The frozen fit therefore misses transfer at modest dimension. At M = 256 the narrow holdout also violates the conditioning ceiling. Both effects occur on these physical windows.

| Fit | M | Physical interval | κ/(576 M²) | Dual error | Combined max | Combined Frobenius | Peak block and mode | Pass |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| prime | 16 | 0–5000 | 6.78168402777779e-06 | 9.993502376812944e-16 | 0.029061378700081537 | 0.1686403918071125 | power [[2, 1], [2, 1]] | True |
| prime | 16 | 5000–10000 | 0.0001375722779508637 | 8.885193445868509e-16 | 0.6402257515712549 | 1.8259145643184498 | meridian [[4, 3], [4, 4]] | False |
| prime | 16 | 5000–65536 | 2.480031265217877e-05 | 7.771583432439199e-16 | 0.26929918026991334 | 0.8220122466791616 | meridian [[1, 3], [1, 4]] | False |
| all | 16 | 0–5000 | 7.53737092417255e-06 | 8.882501073214194e-16 | 0.0295932004523746 | 0.14918994808529337 | power [[2, 1], [2, 1]] | True |
| all | 16 | 5000–10000 | 0.0001382799666755639 | 8.881802212976722e-16 | 0.6496995948254823 | 1.835982706472533 | meridian [[4, 3], [4, 4]] | False |
| all | 16 | 5000–65536 | 2.484060484327962e-05 | 4.443211756136054e-16 | 0.2778275868981987 | 0.8229156403752458 | meridian [[1, 3], [1, 4]] | False |
| prime | 32 | 0–5000 | 1.6954210069444467e-06 | 1.332267882379049e-15 | 0.035307293664870655 | 0.4423143784808178 | power [[7, 1], [7, 1]] | True |
| prime | 32 | 5000–10000 | 9.871270668686206e-05 | 1.6687760896817494e-15 | 0.7056291331131508 | 4.405772574951055 | meridian [[4, 3], [4, 4]] | False |
| prime | 32 | 5000–65536 | 8.618043985196747e-06 | 8.881792948567822e-16 | 0.27885080645444843 | 1.6563708793995207 | meridian [[1, 3], [1, 4]] | False |
| all | 32 | 0–5000 | 2.2126163829556e-06 | 8.892964521800245e-16 | 0.03278858773874043 | 0.3083841918509671 | power [[7, 1], [7, 1]] | True |
| all | 32 | 5000–10000 | 9.993251270651532e-05 | 1.3900710594303682e-15 | 0.7118391215422135 | 4.337228257054109 | meridian [[4, 3], [4, 4]] | False |
| all | 32 | 5000–65536 | 8.650405605423782e-06 | 9.997977131697632e-16 | 0.28613194029921957 | 1.5596769009815517 | meridian [[1, 3], [1, 4]] | False |
| prime | 64 | 0–5000 | 4.238552517361119e-07 | 1.3324909495986756e-15 | 0.04382996197136106 | 1.1237679507623004 | meridian [[10, 1], [13, 7]] | True |
| prime | 64 | 5000–10000 | 0.00023036798912404337 | 1.675609984804436e-15 | 1.5334304524202733 | 18.22782426758267 | meridian [[3, 1], [16, 4]] | False |
| prime | 64 | 5000–65536 | 8.822978418078497e-06 | 1.3324760710993012e-15 | 0.6442852590914371 | 7.209911815326225 | meridian [[8, 1], [16, 7]] | False |
| all | 64 | 0–5000 | 6.880752688413094e-07 | 1.2212837686847716e-15 | 0.03278858773874043 | 0.5378033992975376 | power [[7, 1], [7, 1]] | True |
| all | 64 | 5000–10000 | 0.00023121049219462363 | 1.7842373622676336e-15 | 1.6179877780022605 | 17.704126874177813 | meridian [[3, 1], [16, 4]] | False |
| all | 64 | 5000–65536 | 8.70687681519376e-06 | 9.992706058191465e-16 | 0.5578093351135115 | 6.479666986795337 | meridian [[9, 1], [15, 7]] | False |
| prime | 128 | 0–5000 | 1.0596381293402797e-07 | 1.7767832196861638e-15 | 2.828393459068318 | 38.62432873670663 | meridian [[31, 1], [32, 6]] | False |
| prime | 128 | 5000–10000 | 0.07326216370499378 | 7.625677082190465e-15 | 124.56080224246443 | 1494.0115180079056 | meridian [[13, 1], [32, 6]] | False |
| prime | 128 | 5000–65536 | 0.00014533298133182122 | 1.3322679118944738e-15 | 34.31989573868762 | 409.1126180437655 | meridian [[24, 3], [32, 5]] | False |
| all | 128 | 0–5000 | 2.338377509256839e-07 | 1.554373210720464e-15 | 0.03645637593933903 | 0.9911939284064972 | power [[30, 3], [30, 3]] | True |
| all | 128 | 5000–10000 | 0.07030945517070726 | 8.44244131646071e-15 | 48.38208747187358 | 706.920581087428 | meridian [[5, 1], [31, 5]] | False |
| all | 128 | 5000–65536 | 0.00014100423776152975 | 1.22270162046546e-15 | 17.476316693500973 | 245.78320453615135 | meridian [[24, 3], [32, 4]] | False |
| prime | 256 | 0–5000 | 2.649095323351258e-08 | 2.0723689790852905e-15 | 91080.10190790644 | 409912.2076522555 | meridian [[64, 3], [64, 7]] | False |
| prime | 256 | 5000–10000 | 263.16322150229774 | 1.190847966976486e-12 | 98484824.9901054 | 859789066.4421562 | meridian [[5, 1], [64, 7]] | False |
| prime | 256 | 5000–65536 | 0.005613185337879482 | 1.765114145792098e-14 | 1371180.1063244436 | 14043400.877859639 | meridian [[28, 3], [64, 7]] | False |
| all | 256 | 0–5000 | 1.719312274145948e-05 | 1.5544923120833816e-15 | 0.0841732769366089 | 2.5782584571633818 | power [[49, 3], [49, 3]] | True |
| all | 256 | 5000–10000 | 116.84543829661116 | 1.2583153153120733e-12 | 29894286.744947076 | 251433164.01114392 | meridian [[5, 1], [64, 7]] | False |
| all | 256 | 5000–65536 | 0.0033681095505579393 | 8.481698655858241e-15 | 395695.0546725172 | 4516602.027301786 | meridian [[26, 3], [64, 7]] | False |

## B. Weighted signed-Weil spans

**R16-POS-B1 · Tier (C).** Each of the 55 archived positive ordinates per channel was refined again with a complex root finder and tested against the corresponding function. The line deviation at working precision was zero. The residual maxima were m4 2.4273220316963946e-69, p12 2.2821359459990558e-69, zeta 3.5639073755160874e-69. Character root ordering comes from the inherited seed list. The zero side uses both signs of every ordinate. The arithmetic side uses the independent archimedean quadrature, signed pole and prime/power sums.

Let $g=\gamma_1$ and $h=\pi/(\gamma_2-\gamma_1)$. Put packets at both $\pm g$ with spatial shifts $\pm h$, and add mirrored packets on a frequency grid with spacing $\gamma_2-\gamma_1$. The four-packet Stieltjes transform is applied within each consecutive group using training quantile primes 61, 353, 991 and 2543. This produces nested spans of dimensions 8, 16 and 32. Within the packet pair at $g$, subtraction produces a Gaussian times $\sin(h(t-g))$. This vanishes at the first two positive ordinates, while at $g+i\delta$ the sine is $i\sinh(h\delta)$. This accounts for the targeted sign sensitivity. The full signed matrices still have to be tested.

The channel-specific damping and shifts were selected in an exploratory zero-side sweep. The existing first gap is part of the test design. A finite success against synthetic quartets at that gap measures local sensitivity. Every injection adds the quartet to the on-line matrix. The experiment supplies no observation of an actual off-line zero.

| Channel | M | α | On-line minimum | δ=.005 | δ=.01 | δ=.05 | δ=.10 | δ=.25 | Sign-change bracket |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| m4 | 8 | 2.0 | 6.499194541446607e-06 | -9.15953514583703e-05 | -0.0003859707107945186 | -0.009816716007087337 | -0.03942206783837301 | -0.25238874223176183 | 0.001289399101009369–0.0012894193990325928 |
| m4 | 16 | 2.0 | 6.497963435508112e-06 | -9.159658515703804e-05 | -0.00038597193551959466 | -0.009816716965201302 | -0.03942206819763052 | -0.2523887440956246 | 0.001289276911487579–0.0012892972095108028 |
| m4 | 32 | 2.0 | 6.497963027275777e-06 | -9.159658556596805e-05 | -0.0003859719359250682 | -0.009816716965506699 | -0.03942206819773233 | -0.25238874409586387 | 0.001289276613464355–0.0012892969114875789 |
| p12 | 8 | 1.5 | 0.00012982098936918779 | -0.00011141930309392822 | -0.0008379667313583902 | -0.024140658732491747 | -0.09757161807504051 | -0.6370676296272373 | 0.00367062969373703–0.0036706499917602536 |
| p12 | 16 | 1.5 | 0.00012849200089396127 | -0.00011275538750046721 | -0.0008392984337614235 | -0.02414170649033817 | -0.0975720577884703 | -0.6370680591276416 | 0.003651757373085022–0.0036517776711082455 |
| p12 | 32 | 1.5 | 0.00012847182877544775 | -0.00011277563766004028 | -0.000839318528344853 | -0.024141720258134994 | -0.09757206161670477 | -0.637068059452851 | 0.0036514703767204287–0.0036514906747436527 |
| zeta | 8 | 3.0 | 4.2802285802393196e-09 | -3.0111608955979087e-05 | -0.00012046146267162523 | -0.0030133528673414274 | -0.01207486327329932 | -0.0764122081151344 | 5.970312522888183e-05–5.972342325210571e-05 |
| zeta | 16 | 3.0 | 4.280228284330271e-09 | -3.011160895627421e-05 | -0.00012046146267191488 | -0.00301335286734157 | -0.012074863273299333 | -0.07641220811514385 | 5.970312522888183e-05–5.972342325210571e-05 |
| zeta | 32 | 3.0 | 4.280228284330237e-09 | -3.011160895627421e-05 | -0.00012046146267191488 | -0.00301335286734157 | -0.012074863273299333 | -0.07641220811514385 | 5.970312522888183e-05–5.972342325210571e-05 |

The endpoints bracket the transition found by bisection from the first sampled sign change. Both endpoint eigenvalue signs were re-evaluated at high precision. The bracket is an empirical detection threshold for this span and injection.

**R16-POS-B2 · Tier (C).** For the retuned χ₊₁₂ kernel the independent matrix sides already agree within the requested tolerance at the smallest tested cutoff. The comparison with Run 15B changes the basis and damping as well as the cutoff. The table isolates the effect of moving the cutoff within the new basis.

| Channel | M | W−Z max at 65536 | At 262144 | At 524288 |
| --- | --- | --- | --- | --- |
| m4 | 8 | 4.275110728961559e-42 | 2.5208016817547947e-54 | 1.7010665702122034e-60 |
| m4 | 16 | 4.275110728961559e-42 | 2.5208016817547947e-54 | 1.7010665702122034e-60 |
| m4 | 32 | 4.275110728961559e-42 | 2.5208016817547947e-54 | 1.7010665702122034e-60 |
| p12 | 8 | 2.4304458633649864e-27 | 2.5623949339800202e-36 | 8.479682920973662e-41 |
| p12 | 16 | 2.4304458633649864e-27 | 2.5623949339800202e-36 | 8.479682920973662e-41 |
| p12 | 32 | 2.4304458633649864e-27 | 2.5623949339800202e-36 | 8.479682920973662e-41 |
| zeta | 8 | 3.2859567177767724e-53 | 3.2859567177767548e-53 | 3.2859567177767548e-53 |
| zeta | 16 | 3.2859567177767724e-53 | 3.2859567177767548e-53 | 3.2859567177767548e-53 |
| zeta | 32 | 3.2859567177767724e-53 | 3.2859567177767548e-53 | 3.2859567177767548e-53 |

## C. Physical prime phases and deep-strip exits

**R16-POS-C1 · Tier (C).** The 70-digit scan keeps four rail sums at each prime step. For B ≥ 3 the remaining sources lie on rails 1, 5, 7 and 11. The receipt gives each complex rail sum and their sum at transitions and reference cutoffs. The principal character is the principal character modulo 12. Its factors at 2 and 3 are accounted for by the initial L-value. The signed finite Möbius filter is

$$F_{B,H}=\prod_{B<p\le H}(1-\chi(p)p^{-s}),\qquad L_{>H}=L_{>B}F_{B,H}.$$

We report both orientations of the finite radius because the mission gives no formula for $m(B,H)$. In the project coordinate $u(z)=1-1/z$, the relative Möbius radius $|u(L_{>B}/L_{>H})|=|1-F_{B,H}|$ is stored as `finite_filter_radius`. The reverse normalization $|F_{B,H}^{-1}-1|$ is `finite_inverse_radius`. The radius used for physical disk entry and exit is $|L_{>B}-1|$, stored as `canonical_radius`.

An entry cutoff means the first integer B that stays inside to H = 262144. A censored entry means the product is still outside at H. The harmonic phase is retained at each prime, and the Euler filter is constant between consecutive primes.

| σ | t | Character | First inside | Re-exits | Last outside integer | Entry through H |
| --- | --- | --- | --- | --- | --- | --- |
| 0.55 | 10 | principal | 3 | 6 | 262144 | censored |
| 0.55 | 10 | m3 | 5 | 0 | 4 | 5 |
| 0.55 | 10 | m4 | 3 | 0 | none | 3 |
| 0.55 | 10 | p12 | 5 | 0 | 4 | 5 |
| 0.55 | 100 | principal | 3 | 0 | none | 3 |
| 0.55 | 100 | m3 | 7 | 0 | 6 | 7 |
| 0.55 | 100 | m4 | 3 | 1 | 16 | 17 |
| 0.55 | 100 | p12 | 3 | 0 | none | 3 |
| 0.55 | 1000 | principal | 3 | 2 | 16 | 17 |
| 0.55 | 1000 | m3 | 3 | 3 | 918 | 919 |
| 0.55 | 1000 | m4 | 17 | 0 | 16 | 17 |
| 0.55 | 1000 | p12 | 3 | 6 | 78 | 79 |
| 0.52 | 10 | principal | 3 | 7 | 262144 | censored |
| 0.52 | 10 | m3 | 5 | 0 | 4 | 5 |
| 0.52 | 10 | m4 | 3 | 1 | 10 | 11 |
| 0.52 | 10 | p12 | 5 | 0 | 4 | 5 |
| 0.52 | 100 | principal | 3 | 0 | none | 3 |
| 0.52 | 100 | m3 | 7 | 1 | 82 | 83 |
| 0.52 | 100 | m4 | 3 | 5 | 906 | 907 |
| 0.52 | 100 | p12 | 5 | 10 | 810 | 811 |
| 0.52 | 1000 | principal | 3 | 3 | 448 | 449 |
| 0.52 | 1000 | m3 | 3 | 37 | 17572 | 17573 |
| 0.52 | 1000 | m4 | 19 | 1 | 28 | 29 |
| 0.52 | 1000 | p12 | 3 | 1 | 88 | 89 |
| 0.51 | 10 | principal | 3 | 7 | 262144 | censored |
| 0.51 | 10 | m3 | 5 | 0 | 4 | 5 |
| 0.51 | 10 | m4 | 3 | 1 | 10 | 11 |
| 0.51 | 10 | p12 | 5 | 0 | 4 | 5 |
| 0.51 | 100 | principal | 3 | 0 | none | 3 |
| 0.51 | 100 | m3 | 7 | 1 | 82 | 83 |
| 0.51 | 100 | m4 | 3 | 5 | 1788 | 1789 |
| 0.51 | 100 | p12 | 5 | 6 | 1018 | 1019 |
| 0.51 | 1000 | principal | 23 | 2 | 700 | 701 |
| 0.51 | 1000 | m3 | 3 | 69 | 35950 | 35951 |
| 0.51 | 1000 | m4 | 19 | 1 | 28 | 29 |
| 0.51 | 1000 | p12 | 3 | 1 | 96 | 97 |

**R16-GUARD-C1 · Tier (C).** At σ = 0.51, t = 1000, χ₋₃ re-exits 69 times and last re-enters at 35951. At σ = 0.51, t = 10 the principal channel last exits at 187547 and remains outside at H. The table treats that censoring separately from the largest completed nonprincipal entry. Beyond H both paths are unobserved.

At the late boundaries an independent 68-digit calculation compares the direct Euler product and four rail sums to the primary fixed-point scan. It also evaluates the absolutely convergent k ≥ 2 tail by Möbius inversion through order 19 separately at B and H, and compares their difference against the direct finite logarithmic sum. At the terminal point itself the finite difference is identically zero. The preceding exit provides the nondegenerate comparison.

| Character | σ | t | B | Canonical radius | Higher-power difference residual | Analytic remainder at B |
| --- | --- | --- | --- | --- | --- | --- |
| m3 | 0.52 | 1000 | 17569 | 1.0023262062758279317292238365570369610927948206743984900355722 | 1.852050268211855e-47 | 6.728574675798802e-43 |
| m3 | 0.52 | 1000 | 17573 | 0.99130894051447872661818456549219587618615542253626809254645094 | 1.9067039955005178e-47 | 6.71418670120228e-43 |
| principal | 0.51 | 10 | 187547 | 1.00003529720236079127812954554544414866572216868811768508950442 | 1.0239392590078002e-56 | 1.672854396853931e-51 |
| principal | 0.51 | 10 | 262144 | 16.41405981857497354886037478409440128491933512913531391962692 | 0.0 | 7.680054069904358e-53 |
| m3 | 0.51 | 1000 | 35311 | 1.00046823630790966039048163577569043371749515845185086521806453 | 8.522849585494413e-50 | 7.879458994242945e-45 |
| m3 | 0.51 | 1000 | 35951 | 0.99843830676626739977587166884204852105470283849473629292608888 | 5.970604587791503e-50 | 6.678954937374475e-45 |

## Phase classifier

**R16-GUARD-C2 · Tier (C).** A phase-aware first-order sum by itself still confuses inside and outside states. The table compares rules on exactly the same B addresses and parameter rows as the scalar baseline. An address remains mixed if any bucket of predictions contains both actual labels. Counts of false-inside and false-outside expose systematic inversions that a mixed-bucket count alone would overlook.

| Grid | Classifier | Scalar mixed | Remaining mixed | Reduction | False inside | False outside |
| --- | --- | --- | --- | --- | --- | --- |
| Run 15B | finite_D_only | 157 | 157 | 0 | 283 | 198 |
| Run 15B | forward_order_1 | 157 | 135 | 22 | 157 | 81 |
| Run 15B | forward_order_2 | 157 | 56 | 101 | 37 | 44 |
| Run 15B | forward_order_4 | 157 | 4 | 153 | 3 | 1 |
| Run 16 | finite_D_only | 270 | 245 | 25 | 507 | 646 |
| Run 16 | forward_order_1 | 270 | 175 | 95 | 118 | 172 |
| Run 16 | forward_order_2 | 270 | 108 | 162 | 29 | 131 |
| Run 16 | forward_order_4 | 270 | 5 | 265 | 4 | 1 |

For the label-free finite-block comparator use $|\exp(D_{B,H})-1|<1$. The anchored forward rules start with one analytic value $L_{>3}(s,\chi)$ per row. With $z_p=\chi(p)p^{-s}$ and $3<p\le B$, they use $V_r=L_{>3}\exp(-\sum_p\sum_{k=1}^r z_p^k/k)$. The computation sums the four physical prime rails separately. Target-cutoff labels are used only to score predictions.

**R16-POS-C2 · Tier (B) bound.** Set $T_r=\sum_p |z_p|^{r+1}/((r+1)(1-|z_p|))$. Absolute convergence at each prime bounds the log remainder by $T_r$ and gives $|L_{>B}-V_r|\le |V_r|\operatorname{expm1}(T_r)$. An interval lying strictly on either side of radius 1 decides the finite cutoff, conditional on the starting value and evaluation bounds. This criterion can return undecided for small margins. The numerical implementation uses a further absolute cushion of 1e-9. Its floating-point operations have no directed-rounding certificate.

**R16-POS-C3 · Tier (C).** The adaptive method tries increasing truncation orders only until the interval clears the boundary. Its score includes every prime cutoff from B = 3 to H on every row, including cutoffs outside the diagnostic address lists. It resolves every tested case on both grids. The analytic starting value and the exact carrier are inputs, so this experiment supplies no all-target zero-free theorem.

| Grid | Rows | Matched B | Scalar mixed | Adaptive mixed | All prime cutoff cells | Unclassified | Wrong | Orders used and counts |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Run 15B | 75 | 190 | 157 | 0 | 1724925 | 0 | 0 | {'1': 569379, '12': 3, '2': 1148656, '4': 6565, '8': 322} |
| Run 16 | 36 | 317 | 270 | 0 | 827964 | 0 | 0 | {'1': 1109, '12': 13, '2': 807161, '4': 18599, '8': 1082} |

## Lean scope and arithmetic provenance

**Tier (A).** The existing Lean spine proves the RMHB split for a left inverse, the lemniscate characterization of prime addresses, the Newtonian disk law for u(ks), and the absolute higher-power bound at each fixed σ > 1/2. For k ≥ 2 the coordinate has squared interior margin (2σ−1)/|ks|². The summed complex higher-power amplitude uses a separate absolute-tail estimate, also stored for each row. The simple-node witness theorem gives a local sign result under its test-function hypotheses. These are source references to existing declarations. This Python lab supplies no new Lean build. [RMHB split](../../RiemannHypothesis/Research/ERHThreeChannelDecoupledAlignmentBridge.lean) · [Newtonian coordinates and Euler-ball implication](../../RiemannHypothesis/Research/DualCrescentFlickerBeltramiAndEulerBallBridge.lean) · [Prime outer-lobe criterion](../../RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean) · [Node witness and absolute tail](../../RiemannHypothesis/Research/NodeTargetedWeilWitnessAndNewtonianTailBridge.lean)

**Tier (C).** The carrier uses the 6! anchor, its radical 30, the next prime 7, the live #013 quotient grid, and #016/#020 division differences. Prime powers retain their source, depth and norm-sector azimuth. The same rows verify the exact lemniscate factor-pair denominator identity. The receipt records the power-degree histogram for each rail. Binary64 is used for the joint RMHB design and diagnostic classifiers. The signed-Weil calculation uses multiprecision arithmetic on both sides. The principal research boundary is transfer to untested physical tiles and unbounded test families.
