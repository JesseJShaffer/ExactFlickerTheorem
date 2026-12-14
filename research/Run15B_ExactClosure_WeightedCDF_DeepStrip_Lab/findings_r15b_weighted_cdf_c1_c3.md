# Run 15B weighted CDF and deep-strip tests

Tier (C) finite numerical research. The weighted meridian breaks the Run 14B combined spillover floor at every requested dimension. The stricter all-dimension promotion gate fails at one dimension. The receipt separates passing numerical checks from scientific hypotheses that failed.

## A. Full four-rail RMHB and conditioning

**R15-POS-A1.** The archived Plog matrices reproduce on their original four dimensions. The weighted prime-only Gram meets the conditioning ceiling at all five dimensions. Each basis uses the same algebraic azimuths and prime-power addresses. The peak combined entry is the maximum of the two block maxima.

| M | Basis | Smallest Gram eigenvalue | Largest | Condition number | Condition / (576 M²) | Meridian | Powers | Combined |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 16 | weighted | 53.64841776899827 | 90.90333453488137 | 1.6944271297300315 | 1.1491069401923499e-05 | 0.054651053396689006 | 0.028538616971979378 | 0.054651053396689006 |
| 16 | Plog_step | 7.303101462084433 | 150.96818276514574 | 20.67179040972228 | 0.00014018955084718344 | 0.6823915566058039 | 0.0230324694843573 | 0.6823915566058039 |
| 16 | Flog | 2.46378788812979 | 97.44348188525872 | 39.550272308232685 | 0.00026821745000700335 | 1.8015325196914576 | 0.03372064782271739 | 1.8015325196914576 |
| 32 | weighted | 39.208255624967826 | 127.12932930970217 | 3.242412274744153 | 5.497253883775759e-06 | 0.12052958465442513 | 0.03202591153842052 | 0.12052958465442513 |
| 32 | Plog_step | 6.425110784528686 | 174.42649139890773 | 27.1476239474216 | 4.6026651929086645e-05 | 0.6794677432446626 | 0.02316974324058009 | 0.6794677432446626 |
| 32 | Flog | 2.12079170719311 | 101.5017981859269 | 47.86033340363519 | 8.1143414651888e-05 | 1.7393187145013786 | 0.05582314846822413 | 1.7393187145013786 |
| 64 | weighted | 42.03529738250534 | 248.2927900609875 | 5.906768966129032 | 2.50361504708567e-06 | 0.09138481976731264 | 0.023246750642775735 | 0.09138481976731264 |
| 64 | Plog_step | 12.645758106972464 | 356.69910516368645 | 28.20701630905102 | 1.1955691998397411e-05 | 0.7001373237319608 | 0.016514798579802717 | 0.7001373237319608 |
| 64 | Flog | 0.6245047239161754 | 207.30281463562866 | 331.94755251115447 | 0.00014069771343280135 | 4.797225330694237 | 0.05539121211735205 | 4.797225330694237 |
| 128 | weighted | 82.07908663502161 | 484.6766285850581 | 5.9049953947496245 | 6.257158273855448e-07 | 0.05651285592864612 | 0.01519275315726288 | 0.05651285592864612 |
| 128 | Plog_step | 24.720782850990016 | 738.1701647372959 | 29.86030698084198 | 3.164111983070583e-06 | 0.7107913998112829 | 0.010423506810152037 | 0.7107913998112829 |
| 128 | Flog | 11.579053134487182 | 400.728440283035 | 34.608049175411495 | 3.667200848834938e-06 | 1.0054865690410237 | 0.02057219605406312 | 1.0054865690410237 |
| 256 | weighted | 175.03258367423152 | 982.8013953511961 | 5.6149625099539975 | 1.4874570925908613e-07 | 0.03710323383586287 | 0.00981160822126415 | 0.03710323383586287 |
| 256 | Plog_step | 50.2430016853483 | 1473.4610336300057 | 29.326691961155092 | 7.768920252364236e-07 | 0.7185469914607555 | 0.006565748870831523 | 0.7185469914607555 |
| 256 | Flog | 14.61011892057932 | 776.2655160242032 | 53.13204637443312 | 1.40751855570563e-06 | 2.146253374871491 | 0.0165802563997694 | 2.146253374871491 |

**R15-GUARD-A1.** The first failing dimension is 32. Its peak entry 0.12052958465442513 couples tracked (azimuth, degree) [1, 1] to out-of-band [7, 5]. Its pure prime-weighted meridian orthogonality error is 1.1102230246251565e-15. This locates the failure in the coupled matrix after including the azimuth and physical power rows. The data do not isolate which prime rail causes it.

| M | Basis | Dual reconstruction residual | RMHB split residual |
| --- | --- | --- | --- |
| 16 | weighted | 2.22044874845223e-16 | 3.906210556403954e-16 |
| 16 | Plog_step | 5.551127676750795e-16 | 1.0303790171124488e-15 |
| 16 | Flog | 7.650054767823396e-16 | 1.3426356273935429e-15 |
| 32 | weighted | 2.220467683370306e-16 | 3.602883265548576e-16 |
| 32 | Plog_step | 5.551117421889255e-16 | 1.5876577437262774e-15 |
| 32 | Flog | 7.854307221121846e-16 | 2.89736836484336e-15 |
| 64 | weighted | 4.440895050845246e-16 | 3.878959614448864e-16 |
| 64 | Plog_step | 8.881784199958964e-16 | 1.9991722838696e-15 |
| 64 | Flog | 1.1209763174114737e-14 | 1.542371118540254e-14 |
| 128 | weighted | 2.2207015678333683e-16 | 4.785447810286877e-16 |
| 128 | Plog_step | 1.367503114014987e-15 | 1.569697585974433e-15 |
| 128 | Flog | 6.661366639170362e-16 | 1.1313802142906543e-15 |
| 256 | weighted | 5.551115123777538e-16 | 5.784307906644257e-16 |
| 256 | Plog_step | 1.733273756162826e-15 | 8.879141060919505e-16 |
| 256 | Flog | 2.7530361935462948e-15 | 1.7210695089006626e-15 |

For the four unramified rails, use the unique reduced norm representative in the Run 14B sector. Their azimuths come from the Gaussian, Eisenstein and real-quadratic coordinates. The ramified sources 2 and 3 remain in the explicit formula and Euler products. At each horizon form the right-continuous prime-weighted CDF, then use a Stieltjes recurrence with respect to normalized prime weights and positive off-diagonal coefficients. A power row inherits the CDF at its physical address and rotates the source azimuth by its exponent. Plog and Flog retain the Run 14B definitions. The Gram eigenvalues are for prime rows. The dual and both alias blocks use all prime and power rows. The complex conjugate transpose and the left inverse are distinct operations here.

The moment computation uses $\exp(i(k'-k)\phi)$ and retains every degree pair. The direct node-space test of the RMHB split uses independent synthesis on that same address set. In a future Run 16 comparison, measure the off-diagonal azimuth moments on a disjoint translated tile before projecting high modes against the low basis. Projection on the fitted tile alone can force a zero by construction.

## B. Independent signed Guinand–Weil and zero sides

**R15-POS-B1.** Each channel uses 55 positive ordinates and their reflected partners. The zeta ordinates use indexed roots. The character ordinates use ordered Run 14B seeds, live root refinement and direct residual checks. The experiment verifies the seeded character roots without supplying an independent completeness count between consecutive seeds.

| Channel | Maximum real-part deviation | Maximum function residual | First positive height |
| --- | --- | --- | --- |
| m4 | 0.0 | 8.49309398578934e-65 | 6.020948904697596654902511521612085868864033963006196158347 |
| p12 | 0.0 | 1.8379913570642702e-64 | 3.804627633050865097144317540038347857737248155951022942613 |
| zeta | 0.0 | 3.0195817746785505e-59 | 14.13472514173469379045725198356247027078425711569924317569 |

The discrete meridian specifies values at primes. A Weil test also needs an entire spectral function. For the weighted test, evaluate the first four Stieltjes polynomials at the first prime crossing each odd eighth-quantile, then divide that evaluation matrix by two and apply it to four Gaussian packets with spatial shifts ±0.22, frequencies ±8 and Gaussian parameter 3.5. The four source primes are [61, 353, 991, 2543]. This explicitly chosen lift tests one finite analytic span. An invertible change of coordinates within that span preserves inertia. The node control uses the Run 14B shifts ±1.10 and frequencies at the first ordinate and its negative, with Gaussian parameter taken from the first spectral gap.

| Channel | Basis | Max W−Z entry | Online minimum | δ=0.01 | δ=0.05 | δ=0.10 | δ=0.25 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| m4 | weighted | 9.181187820345214e-56 | 0.6124725786750299 | 0.8042700890290633 | 0.8041957083832111 | 0.8039615390436705 | 0.802247898197671 |
| m4 | node | 5.142086745732756e-31 | 0.00403229915927922 | 0.00295725404690715 | -0.022895478277669586 | -0.10432354108909198 | -0.7020447207535161 |
| p12 | weighted | 6.190174325417027e-38 | 0.7031581270719637 | 0.9746223119829542 | 0.9745349042416784 | 0.9742606112503903 | 0.9722917063213958 |
| p12 | node | 3.1054947151689044e-15 | 7.149865598828951e-06 | -0.0015650792435656451 | -0.039416095365075406 | -0.15916238047764508 | -1.0618120815147096 |
| zeta | weighted | 6.190174325417027e-38 | 8.040312708037412e-11 | -1.1997724251992817e-07 | -3.006204687661964e-06 | -1.2086042883818129e-05 | -7.834346053369483e-05 |
| zeta | node | 5.750886929651443e-47 | 0.0022964512291171538 | 0.0016374229804445395 | -0.014203579626831761 | -0.06397715038474854 | -0.4240427468775019 |

**R15-GUARD-B1.** On the weighted lift both character channels miss all four injected quartets. On the node control, zeta and χ₋₄ miss the smallest displacement. All on-line matrices are positive at this dimension. The perturbation adds the four analytic cross evaluations at the prescribed off-line quartet to the signed matrix, retaining the original line nodes. Negative entries in the table are synthetic directional discrepancies.

**R15-GUARD-B2.** On the χ₊₁₂ node control, the independently assembled sides differ by 3.1054947151689044e-15 at prime cutoff 262144, above the requested tolerance. The other node controls and all weighted tests meet it. The experiment records finite prime, quadrature and zero-sum truncations. No rigorous infinite-tail quadrature error estimate was used for the matrix signs.

## C. Last exits on the physical cutoff interval

**R15-POS-C1.** Starting at B = 3, the probe visits every prime-step change through the common horizon. The continued L-function is evaluated first, then multiplied by the finite Euler filter. A second product implementation independently checks the entire sequence of transition addresses. Every tested row is inside at the horizon. The receipt gives the first entry, every exit and re-entry, the last outside integer and the first cutoff that stays inside through the horizon.

| σ | Rows | Worst character | t | First entry | Last outside integer | First sustained entry through horizon | Re-exits on this row |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0.6 | 25 | p12 | 1000 | 3 | 18 | 19 | 1 |
| 0.55 | 25 | m3 | 1000 | 3 | 918 | 919 | 3 |
| 0.52 | 25 | m3 | 1000 | 3 | 17572 | 17573 | 37 |

**R15-GUARD-C1.** On χ₋₃ at σ = 0.52, t = 1000, the distance from 1 is 1.002326206275828 at B = 17569 and 0.9913089405144787 at B = 17573. At the exit the measured upper bound for the absolute higher-power log contribution is 0.00019962432157953982. The scanned horizon is 262144. This is a late exit at a specified cutoff. Infinite convergence is a separate assertion.

For $H$ equal to the terminal address and $z_p=\chi(p)p^{-s}$, the exact finite linear block is $D_{B,H}=\sum_{B<p\le H}z_p$. Unwrap the finite-filter logarithm $l_B$ continuously along prime steps from the principal logarithm of $L(s,\chi)$. Then $H_B=l_B-l_H-D_{B,H}+H_H$ is the absolutely convergent $k\ge2$ sum, and $l_H-H_H+D_{B,H}$ gives the analytically continued linear component on that branch. The receipt also gives $D_{B,H}$ directly. Interpreting the continued component as a convergent infinite prime sum would require another theorem.

At the terminal cut, use $H_H=-\sum_{m\ge2}\mu(m)\log L_{>H}(ms,\chi^m)/m$. Every term is in the half-plane of absolute convergence. Expanding by prime powers gives coefficient $1/k$ for $k\ge2$ by divisor Möbius inversion. The real majorant $\log[\zeta(2\sigma)(1-2^{-2\sigma})(1-3^{-2\sigma})]<\pi$ fixes the principal logarithm here. After order 19 the omitted modulus is at most

$$\frac{H^{1-20\sigma}}{20(20\sigma-1)(1-H^{-\sigma})(1-H^{-20\sigma})}.$$

This follows by summing a geometric tail in $m$ and bounding $\sum_{n>H}n^{-20\sigma}$ by an integral. The receipt records the analytic truncation bound and a separate numerical allowance. The latter is an empirical precision allowance. The computation uses 55-digit working precision and fixed-point products with 55 decimal places.

**R15-GUARD-C2.** The Lean Newtonian disk takes the argument u(ks). Its squared interior margin is (2σ−1)/|ks|² for every k ≥ 2. Feeding the summed higher-power amplitude itself to that predicate changes the claim. At χ = m4, σ = 0.6, t = 10, B = 769, the observed complex center [-0.0008360114653259219, -0.000952450421129228] lies outside the k = 2 disk even after allowing the reported error. The coordinate premise and the absolute tail bound both survive this test.

**R15-GUARD-C3.** The scalar Plog and weighted-CDF compressions depend only on B at fixed horizon. Of 190 distinct transition and reference addresses, 157 have both an inside and an outside row at identical coordinates. A phase-aware predictor would have to retain χ, σ and t. The receipt gives paired examples.

## Promotion decision

Retain the weighted meridian as a finite conditioning improvement. Keep the strict joint-spillover gate, the full signed-matrix sensitivity gate and infinite deep-strip stabilization open. The Run 15 v2.1 build is separate. The coupled-mode counterexample and the late-exit row are inputs to Run 16 planning.

The lemniscate spine supplies an exact arithmetic interpretation of each prime address used here. At a factor pair with product N the difference in squared denominators is (d²−1)(u²−1). Its strict positivity detects a proper factor pair. Thus the two prime addresses of the last χ₋₃ transition both have empty outer divisor lobes. The sign change comes from the weighted character phase measured between those addresses. Extending the last-entry result to infinity would require an estimate for all subsequent prime phases. [Prime outer-lobe equivalence](../../RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean) · [Newtonian higher-power bound](../../RiemannHypothesis/Research/NodeTargetedWeilWitnessAndNewtonianTailBridge.lean)
