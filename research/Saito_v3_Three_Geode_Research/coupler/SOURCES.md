# Sources for the three-Geode matching test

The staged Run 24 release identifies the order-one and centered order-two identities, factorial-anchor log decomposition, cubic generating-function parameter, and hypotheses of the quadratic contraction receiver. The reported contraction figures of 0.9546–0.9763 come from a separate four-conductor finite receipt. The following distinctions determine what can be compared with the six-conductor experiment.

## Falling products and register alignment

The native 17-M2 declaration *kFlexp* at line 45 of *KFlexpCrossoversAndKlein4Mod12Bridge.lean* is the natural number *korial (X − k) (k + 1)*. Its imported definition *korial* in *ZeroOracleShadowWeaveAndKorialCalculusBridge.lean*, line 393, is the rising product $\prod_{j=0}^{L-1}(a+j)$. Over natural numbers the subtraction truncates. The actual rational crossover hypotheses and shifts are
$$
  \frac{\operatorname{kFlexp}(X,1)}{X^2}=1-\frac1X\quad(X\ge1),\qquad
  \frac{\operatorname{kFlexp}(d+1,2)}{d^3}=1-\frac1{d^2}\quad(d\ge1).
$$
These are *kFlexp_one_div_sq_eq_u085* and *kFlexp_two_div_cube_eq_recip_sq*, lines 190 and 195. The second formula centers at $d$ with numerator $(d-1)d(d+1)$. Multiplying the local factors over the selected primes yields the finite Euler products. The significance of the numerical normalization depends on that product or its explicitly justified infinite limit. The 17-M2 identities alone specify no spectral comparison.

## Signed FLog and the separate factorial band label

The native signed theorem *signed_flog_bangZero_factorial_band_decomp*, line 250 of *NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean*, takes $x\ne0$ and $N!\le |x|<(N+1)!$. At $A=N!$ it gives
$$
 \log|x|=\log A+\log(|x|/A).
$$
In the within-band coordinates $|x|=A t+r$, the second term is $\log(t+r/A)$. Its companion *flog_withinWave_log_decomp* occurs at line 187 of *PadeRationalLogFlogKorialAndFussCatalanOrderBridge.lean*. The Run 36 producer *build_outward_flog_table*, line 607, retains the last factorial mark $A$ and computes the full log as $\log A+2\operatorname{atanh}((n-A)/(n+A))$. Consequently the full offset for positive $a,b$ is $\log(b/a)$. One can match offsets exactly by the reduced rational $b/a$ or by $(b-a)/(b+a)$ and store factorial band indices separately. At signed addresses the absolute-value formula identifies opposite signs, so that sign would need its own carrier field.

## The cubic radius and the quadratic receiver

Run 17-M3 defines $F_n=\binom{3n}{n}/(2n+1)$ and proves *fussCatalanCoeff_succ_ratio_identity*, line 49. The successive ratio tends to $27/4$, so the normalized generating series $S(u)=\sum_n F_nu^n$ and its nonconstant part $S(u)-1$ have radius $4/27$. In the native solver $x=t+c x^3$, its series is $x=tS(c t^2)$. The hypothesis of *summable_norm_fussCatalanTerm*, line 101, and of *fussCatalanSolver_root_eq*, line 326, is $27|c|t^2<4$. For $t=1$ the normalized parameter is $u=c$. The Padé bridge also proves *fussCatalanSolver_unit_lt_three_halves* on $0\le u<4/27$. A physical observable must be identified with $u$ in the equation for the corresponding series before this radius can test it. The critical circle itself requires a separate boundary argument, and crossing a radius of convergence need not preclude algebraic solutions.

The staged discrete *primeEx_geode_collapse_to_fuss_catalan_and_mur_integral*, line 189 of the pillar-17 bridge, proves rational cancellation under $1-s\alpha^2\ne0$ and explicit integer coefficient identities. The native quadratic *whitened_contraction_quadForm_iff*, line 284 of *TypedFPSKSchurContractionAndNewtonianTailBridge.lean*, assumes $x^T D_+x>0$. It equates $0<x^T(D_++R_+)x<2x^TD_+x$ with $|x^TR_+x|<x^TD_+x$. Line 307 gives the invariant two-sided criterion under invertible congruence. The Run 35 W1 ledger and receipt concern 312 finite matrix cells with their own sealed metric and supports. A map carrying the six-conductor test's address weights and quadratic forms to those cells was unavailable.

## What the original contraction floor measured

*character_sets.py*, function *harmonic_band*, lines 156–184, takes $D^2<p\le2D^2$ and sorts actual primes into four channels by their quadratic sign and their reversal-even mod-12 class $\{1,11\}$ or $\{5,7\}$. If $S_i,I_i$ are the split and inert reciprocal prime masses in class $i$, its target gap is
$$
 \min_i \frac{2\min(S_i,I_i)}{S_i+I_i}
  =1-\max_i\frac{|S_i-I_i|}{S_i+I_i}.
$$
Sixteen strata with endpoints $a<b$ enclose each class contribution by its count divided by $b$ and by $a+1$. The original receipt floors the lower gap bound to billionths. Our independent replay sieves each stratum using its proper square onset, counts each quadratic class by its arithmetic progressions, and combines the counts into exact rational bounds. It reproduces every historical entry and fills the two additional conductors with the same observable. These are lower bounds on a relative **gap**. They neither give a norm floor nor a uniform statement on the entire $D^2<p\le D^8$ range.

| $D$ | Certified lower gap | Comparison |
|---:|---:|---|
| 163 | 0.954602823 | Original and independent replay |
| 427 | 0.963376672 | New baseline row at the original resolution |
| 907 | 0.971614204 | Original and independent replay |
| 1483 | 0.975392606 | New baseline row at the original resolution |
| 2683 | 0.976074915 | Original and independent replay |
| 5923 | 0.976313163 | Original and independent replay |

The six-conductor exact rational mass intervals and the 16-by-4 count tables per conductor are in *dyadic_margin.json*. Run the following command from the coupler directory.

~~~sh
python3 -B dyadic_margin.py
~~~

## Release and custody

The inspected staged kernel is [ExactFlickerTheorem](https://drive.google.com/drive/folders/17LNwIUz1uzQhABVF3D0wGEo5vCorjN7-). Lines 71–74 of *Tracking/Closures.MD* identify 17-M2 in release v2.3.0, report 444 lines, 28 public theorems, and an 83,672-byte compiled object. The release records pinned Lean 4.36 builds and an axiom audit of 1,750 unique declarations with an empty bad-axiom list, an empty sorryAx list, and exit status 0. The downloaded byte hashes of the 17-M2 and 17-M3 sources match the hashes in this ledger. The later Run 36 manifest includes the full hash of the staged ledger, the pillar-17 Geode source, the typed quadratic receiver, and the FLog numerical producer. These are source checks and release-reported compilation outcomes. This research package did not invoke Lean or leanchecker.

All 13 kernel-side files were downloaded as raw bytes and matched their provider SHA-256. The table gives the exact file names, their original Drive links and the full digests. The machine-readable *source_custody.json* also has the Drive IDs, relative paths, byte lengths and the historical ledgers in which full hashes were found.

| Staged source | SHA-256 |
|---|---|
| [Closures.MD](https://docs.google.com/document/d/1le6gLPzYulKRN6oa4gfPNbE8CUWZbUrI/edit?usp=drivesdk&ouid=117156588016014647230&rtpof=true&sd=true) | `31cc2bb9907bd312ff209969f53d6789dad1900b54ba298b2fde5dc598ffa339` |
| [KFlexpCrossoversAndKlein4Mod12Bridge.lean](https://drive.google.com/file/d/1Q2wm5cYpQzJomQLk86RzO5RCEcp6z2Iu/view?usp=drivesdk) | `2a4d44b6fb8645d396c4e0fbd02fbb26564fb8930c5b2fa0f3cf9e8c0b941450` |
| [MANIFEST_R35.md](https://docs.google.com/document/d/1ubf2_wCy5Xi796sutAEWl7QSCxPn1ybU/edit?usp=drivesdk&ouid=117156588016014647230&rtpof=true&sd=true) | `3cab0a2e15d70af0255bc0d76cad6812f8190a6bf9054ba45ecb8b0904f3a9b9` |
| [MANIFEST_R36.md](https://docs.google.com/document/d/1xrbDK3jWNT-BwrddF2qaYmUsB2Cb0ImV/edit?usp=drivesdk&ouid=117156588016014647230&rtpof=true&sd=true) | `5909eecf82a1c79026e85d2bd31a3b1b170c6378a4f4edc04c2b246542d73170` |
| [NativeERHSiegelSplitPrimeAndSignedFLogGridBridge.lean](https://drive.google.com/file/d/14G3UTJb1swSMW5n_BKPocwY8oW9ntku6/view?usp=drivesdk) | `a70fb25d9b26683e10a4ce7a68779d3adb5563271b31cac1697f926045a015a4` |
| [PadeRationalLogFlogKorialAndFussCatalanOrderBridge.lean](https://drive.google.com/file/d/172GwvwEded7wc5aEa9ginRLTojg2sph7/view?usp=drivesdk) | `3ba806fa19a12f2438088153db6c8ad2d1dc8766dca4bfaff3cc933b1e1b1082` |
| [RESEARCH_LOG_35.md](https://docs.google.com/document/d/11juvFuKQBco8t5SJcAmnt0jKlGaYYKOj/edit?usp=drivesdk&ouid=117156588016014647230&rtpof=true&sd=true) | `a2b977441459b9c034aef560191e2340888cfc0406302cacddc4654f4b389547` |
| [RSCCubicGeodeCollapseAndPillar17BundleBridge.lean](https://drive.google.com/file/d/1MEI118iC5Z0CnKg1pyiQPeoLK7naiL-8/view?usp=drivesdk) | `4feff5a8b75d3b517665b7395b5eb76303aee6dc29eb3d74c4a1b87ada0457ce` |
| [RealFussCatalanCubicSummationSolverBridge.lean](https://drive.google.com/file/d/11dVlRfnox43m3vpieYgqlzQP7WyZfkfQ/view?usp=drivesdk) | `a4e5830a6b6f15289e827ee708c08a2e585cfaef317faca10ac58a662d2ecc38` |
| [TypedFPSKSchurContractionAndNewtonianTailBridge.lean](https://drive.google.com/file/d/11uquttuaHJvJN-hcQ0yqnLBZO1Oy2tpq/view?usp=drivesdk) | `a32b619f29d9398c1a2ef4c162f02f622b73946eb18588804d67b9c1edf736f5` |
| [ZeroOracleShadowWeaveAndKorialCalculusBridge.lean](https://drive.google.com/file/d/1GZjVNlZcmg2MBGT-iu2D73jAJRpILsQ6/view?usp=drivesdk) | `4c7db61ce7a181f8ddf9702879997fdbfa4991dc0b848d3776d8a50c87837e4e` |
| [probe_r36_w1_rh_lemniscate_quad_entropy_geode.py](https://drive.google.com/file/d/1nNxvN424RnUYMPPjMq923Awo-M-DEQ3U/view?usp=drivesdk) | `40ebb81ec00b68ecacf211bc7303ca96e224276bba654f3e6589023e647ae368` |
| [receipt_r35_w1_rh_typed_fpsk_schur_1s_cancellation.json](https://drive.google.com/file/d/1iHOb7Qz4X1yr-AzeIVCr0JbH6Qb8W-O4/view?usp=drivesdk) | `b8d8060164bcc4441fc76c92578adbff35c2023700773c6976a6fd9861453614` |

The original Saito Set Cardinality Refactor ZIP has SHA-256 `f9a096e5909e93c151c647519d3de767749afbd00499fa2e3d0eb3ac78b76703`. Its producer, receipt and source report are independently identified below.

| File inside the baseline | SHA-256 |
|---|---|
| character/character_sets.py | `f2387bf33adc2c6ab06d803d523f8f2e336f738901c5e647536ddb1e27ac593c` |
| character/character_receipt.json | `87725caab043bd9f2b737942ff94282d195e716ab0752f6912f618c55258601a` |
| Saito_Set_Cardinality_Audit.md | `031aa2cdc35b9f0538f1d90b5078d4c1ce29daf7ee9b3a08bb1fa6e3c8b7536c` |
