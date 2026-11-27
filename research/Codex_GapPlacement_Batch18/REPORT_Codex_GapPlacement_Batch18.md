# Codex GapPlacement Batch 18
November 26, 2026

**The ordinary Epstein endpoint test passes for every negative fundamental discriminant \(-D\) with \(D\le10^7\).** The census covers 3,039,632 characters. It checks \(M_{o,0}(1)>0\) and \(M_{o,2}(1)>0\). A conductor-independent inequality then propagates the second result to every higher even order in this range. Together these supply the finite inputs to the existing GRH48a reduction for the real interval \([1/2,1)\). This is a computational certificate with a mathematical propagation argument. Its conversion into a Lean theorem remains separate work. Watkins previously established the zero-free conclusion for odd real characters through \(3\cdot10^8\). The contribution here is the endpoint certificate in the EFT normalization and its precise range of propagation. [GRH48a, final theorem](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean) · [Watkins, *Real zeros of real odd Dirichlet L-functions*](https://magma.maths.usyd.edu.au/~watkins/papers/realodd.pdf) · [Derivations and scope](ARITHMETIC_IDENTITIES_Batch18.md)

**All 39 previously undecided compact Weil forms have positive smallest eigenvalue**, including all nine at the final horizon. The enlarged experiment certifies all 2,560 full forms through dimension 32. For Goldbach, old-stock prediction certifies three shifts on every tested aperture through \(17!\). The \(+2\) shift actually loses every old winner in 34 apertures. [Weil and endpoint certificates](t3.json) · [Goldbach transitions](t4.json)

The current tree also contains owners for Batch 17’s general Tonelli/Abel gate, pole filter, discrete DP and retention identities, and subperiod refinements. Batch 18 uses those identities as inputs. The field census, point-to-ray argument, and larger physical and spectral certificates are the work reported here. [GRH49a](../../RiemannHypothesis/Research/PrimeExMonotoneCollarContinuationAndAbelGate.lean) · [GRH49b](../../RiemannHypothesis/Research/HyperbolicPoleFilterCompactWeilEngine.lean) · [G2.55](../../Goldbach/Research/PairedContinuation/Batch17LegendreMomentPincerAndGoldbachCRTLadder.lean) · [R17](../../TwinPrimes/Research/Batch17TwinParentRefinementAndSubperiodGate4.lean)

## Native-EFT and classical strength on the same inputs

The depth index \(k=0\) denotes the unintegrated kernel. A smaller sufficient \(k\) improves the depth guarantee. A larger lower bound improves a spectral or counting guarantee. A change of generator or character defines a different test and is recorded as such.

| Question | Classical or coarse reference | Native-EFT comparison and adopted result |
|---|---|---|
| Continuum depth on the 70 champions | Optimized \(\tau\) ordinary requires \(k\le8\), and the \(\tau\) PrimeEX reference requires \(k\le8\). | At fixed \(\delta=2\), GRH47a replaces \(9\) by \(1+9/P\), lowering the worst tested PX depth from 10 to 8. The Euler factors through 251 certify both ordinary and PX by 6. The latter improves on the optimized classical PX reference for 69 of 70. |
| Ordinary and PX at the physical boundary | An inert square contributes \(r(p^2)=1\) to the ordinary column. | The #023/#024 square absorber eliminates that mass from PX. The PX slope costs \(\zeta(2)\). For the same Euler-prefix majorant the normalized PX/ordinary ratio is \(\zeta(2)/\zeta(2s)>1\). Ordinary requires strictly fewer levels on 20 champions. Use ordinary for GRH48a. |
| Mellin collar | Optimizing the classical \(\tau\) mass bound gives a sufficient PX threshold of at most 8. | The Euler prefix gives at most 7 and improves the threshold on 64 cases. Directly summing the positive PX mass gives at most 5. The Tonelli mass recursion carries each pass to all later levels. |
| Independent Abel certificate | Ordinary period mean plus a centered primitive bound proves positivity on the entire closed interval for 70/70. | Compare the same \(L(\sigma,\chi)/\sigma\) after 2-factor removal, local squarefree filtering and local Model-B \(r=-1\) splitting. The ordinary method attains the best interval-wide floor on all 70. The full \(k=2,3\) mask comparison covers 32,768 coefficients per character. Recombination recovers the ordinary column exactly. |
| Compact Weil | Gershgorin certifies 1,376 full forms and a sampled Bochner bound with a rigorous interpolation loss certifies 1,040. The prefix-minus-tail test certifies 2,345. | Compact pole killing, exact signed prime powers and certified eigenvalue enclosures settle all 2,560. GRH8 and the \(k\)-free correction recombine on the same atoms. #085 Cayley/Hilbert-90 parameterizes the unit-circle symbol. A discrete circle sample requires an interpolation remainder. |
| Horizon and scaling | A fixed cutoff leaves a matrix-valued arithmetic tail. A change of generator width changes the full form. | \(6!=720,\ (2\cdot3\cdot5)^2=900\) and the later lcm horizons enter as physical prime-power cutoffs. The support test gives \(C_H=0\) once \(\log H\ge(M-1)|\Delta t|+2h+w\). Across the two tested scales the narrower generator gives the larger certified floor in 1,120 of 1,280 matched comparisons. |
| Legendre and twins | One fixed anchor, a strip-density fit, or a whole-period character average can lose the local phase. | Use actual common-partition cost differences, the #150-style integer support pincer and synchronized proper-subperiod second moments. The shared-59 two-conductor union gives \(+357\) at \(q=47\). |
| Goldbach | Sum all tail source offers or inherit a fixed-shift retention fraction. | Use square-onset LPF ownership and quotient/residue buckets on physical old donors. Retain both \(\chi_4\) signs, the signed Model-B projection, the four-corner #150 RationalPincer and \(W_1=H-B+R+J\). |

The first non-inert prime \(P\) is the valid cutoff for a wholly inert desert. At \(D=85{,}507\) it is the ramified prime 37, while the first splitting prime is 61. Using 61 as the desert cutoff would drop a real term. The JSON preserves both values and both ordinary and PX envelopes. [Endpoint columns](boundary18.py) · [Optimized depths, actual mass and full masks](t3_strength.json)

## T3. Real-axis endpoints, collar and Abel

The initial ranking enumerates reduced forms for every fundamental \(-D\) in range and compares \(h^2/(w_D^2 D)\) exactly to rank \(L(1,\chi)\). The minimum lies at \(D=991{,}027\), with \(0.198814327\le L_1\le0.198814328\). The longest wholly inert prefix ends immediately before 61. We selected 70 individual cases, 65 beyond the Batch 17 ceiling, including high-conductor cases and historical controls. Direct endpoint calculations pass for all 70. Their sufficient GRH48a \(K\)'s have counts \(1,1,2,66\) at \(K=1,2,3,4\). These thresholds use the published GRH48a inequalities. Sharper individual tests may require fewer endpoint checks. [Ranking](screen18.py) · [Complete selected records](t3.json)

The exhaustive test uses 1,456 conductor blocks. Because \(r_D(n)\ge0\), freezing the kernel at the largest conductor in the block bounds every debit from above. The integer divisor-column sieve retains the individual character. At order 2 it certified every conductor in the first pass. At order 0 it sent 6,511 conductors to individual refinement, which certified all 6,511. The smallest lower endpoint *among those refinements* was \(0.000166359\) at \(D=1{,}365{,}123\). The block certificates do not rank all 3,039,632 margins. The audit separately compares native divisor columns with direct Kronecker sums at 306 conductors and recomputes six point enclosures by a second implementation. [Block and point calculation](census18.py) · [Cross-checks](batch18_audit.json)

The scale-independent step is monotonicity of \(F_{m+2}(x)/F_m(x)\), where \(F_0(x)=\operatorname{erfc}(\sqrt{x})\) and \(F_{k+1}\) is the positive logarithmic suffix integral of \(F_k\). It gives a unique crossing at \(F_{m+2}=4F_m\). For \(m=2\), \(4F_2-F_4\) at \(x=2\pi/\sqrt{10^7}\) is in \([14.8310046009,14.9844548834]\). Positivity above that \(x\) also passes a separate 5,662-cell check joined to an analytic tail. Consequently \(M_{o,k+2}(1)/2^{k+2}\ge M_{o,k}(1)/2^k\) for \(k\ge2\) throughout the census. The crossing in the continuous conductor parameter lies between 170,970,935 and 175,025,395. At parameter 300,000,000 this sufficient scalar inequality reverses. Individual character sums or propagation from a higher starting order can still give stronger results. [Point-to-ray certificate](t3_propagation.json) · [Monotonicity proof](ARITHMETIC_IDENTITIES_Batch18.md)

| Example \(D\) | Ordinary classical / native depth | PX classical / native depth | PX collar classical / native prefix | Fixed-exponent GRH47a PX depth / collar |
|---:|---:|---:|---:|---:|
| 163 | 2 / 2 | 3 / 2 | 2 / 2 | 2 / 2 |
| 462,883 | 6 / 5 | 7 / 5 | 7 / 6 | 7 / 7 |
| 991,027 | 7 / 5 | 7 / 6 | 7 / 6 | 7 / 7 |
| 9,744,403 | 7 / 6 | 8 / 6 | 8 / 7 | 8 / 8 |

The optimized comparisons use directed bounds over the continuous exponent domain. GRH47a uses its stated exponent. The separate split-desert family in the raw data varies the exponent on the recorded grid. The table above uses the frozen single-exponent GRH47a bound. Direct mass integration first certifies \(1,1,2,14,52\) of the 70 conductors at \(k=1,2,3,4,5\), respectively. [Continuous optimizations and per-character mass intervals](t3_strength.json)

For the independent Abel test, 47 cases used \(T=D\), 22 used \(T=4D\), and \(D=2{,}888{,}923\) needed \(T=16D\) with 384 interpolation cells. That last case gives \(L(\sigma,\chi)/\sigma\ge0.005579523\) over \([1/2,1]\). The smallest certified lower bound across the 70 selected characters was \(0.000348161\) at \(D=827{,}227\). A locally powered twist can have zero normalizer at \(1/2\); its undefined cell contributes no bound. The full squarefree Dirichlet transform has a denominator with a pole there. A strict improvement from that full mask would require a separate correlated tail estimate. [Abel period and interpolation bounds](abel18.py) · [Per-cell records](t3.json)

## T3. Compact Weil forms

Of the original 39 cases, 22 now pass the prefix-minus-tail bound on the original span. Of the remaining 17, 15 have a rigorously negative truncated eigenvalue and two have a positive truncated eigenvalue smaller than the recorded tail-norm bound. Signed continuation resolves all 17. The smallest full lower bound for the 39 is \(0.001053459706\). Eighteen of the 39 have a zero arithmetic tail, including all nine at \(H=12{,}252{,}240\). Replacing a failed span by a narrower generator would answer a different question. [Same-span repairs and directional intervals](t3.json)

The extension uses Fejér, Hann, Sonine and a \(C^2\) cubic cardinal B-spline, with \(w=h\in\{1/4,1/16\}\), \(\Delta t=1/4\), all eight requested horizons, and eight L-functions. These are zeta and the characters of discriminants \(-4,+12,-163,-462883,-9440803,-9471067,-9712987\). The matrix entries retain conductor and parity, the compact archimedean integral, and signed copies of every contributing prime power. Float eigensolvers propose shifts and test vectors. Integer leading minors and rational Rayleigh quotients certify the eigenvalue bounds. [Entry formula and integration](weil_function18.py) · [Spectral certificates](weil18.py) · [Explicit formula normalization](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf)

| Dimension | Full positive / tested | Positive prefix-minus-tail |
|---:|---:|---:|
| 2 | 512 / 512 | 512 |
| 4 | 512 / 512 | 512 |
| 8 | 512 / 512 | 512 |
| 16 | 512 / 512 | 477 |
| 32 | 512 / 512 | 332 |

In 2,240 frames the arithmetic tail vanishes exactly. The smallest certified full eigenvalue floor is \(79501/10^{12}\), for the dimension-32 zeta Hann span with \(w=h=1/4\). The finite family supplies test spaces for the Weil bridge. Positive definiteness on a dense admissible family with the needed passage to the limit remains open. The Jensen outer hemisphere and its finite row prefix are separate questions. [Full frame ledger](t3.json) · [GRH48b bridge](../../RiemannHypothesis/Research/CompactSupportZeroTailWeilPositivityBridge.lean)

## T1. Whole-shell switching and terminal support

Freeze the reference anchor's optimal partition. The other anchor's exact change in optimized cost is the sum of the per-stage gap-cost changes on that partition minus the saving from reoptimizing its cuts. The \(2310\)-versus-\(210\) switch in the historical charts already occurs in those physical gap costs; reoptimization saves zero for that comparison. At \(S=99{,}999{,}996\), 2310 wins by 36,542,270; at exactly \(10^8\), 2310 and 4620 tie for first, 38,932,476 ahead of 210. At the historical near-\(10^9\) shell \(999{,}999{,}996\), 210 beats 2310 by 431,893,404. When \(60060\mid S\) the five offsets coincide, giving an exact all-scale tie. Six measured charts and four high-scale phase checks support the analysis. A partition of every integer \(S\) by minimizing anchor would require additional information on its physical stage gaps. [Cost changes by stage](t1.json)

| \(S\) | \(W_*\) for 5 prime cofactors | For 16 | For 32 |
|---:|---:|---:|---:|
| \(10^7\) | 12,665 | 20,175 | 36,549 |
| \(10^8\) | 26,237 | 68,267 | 103,065 |
| \(10^9\) | 50,315 | 147,633 | 240,843 |
| \(10^{10}\) | 256,067 | 544,533 | 809,493 |
| \(10^{11}\) | 641,963 | 1,120,325 | 1,490,493 |
| \(2\cdot10^{11}\) | 695,383 | 1,682,167 | 2,509,985 |

At all 24 onsets, including \(m=8\), the exact moment pincer certifies \(m\) and a strip one unit shorter has \(m-1\) physical prime cofactors. A cube-root fit calibrated at \(10^7\) already fails at \(10^8,m=8\). The rounded \(m\sqrt S\) estimate covers the measured strips. A rigorous parametric envelope uses a bound on prefix discrepancy or gaps between cofactor placements. These are prime cofactors of composites in the shell. Legendre requires a prime in the shell itself. [Terminal certificates and failed estimates](t1.json)

## T2. Selective refinement and proper-subperiod twins

On \(X=10^6,\ldots,10^{10}\), each of the three tested nested refinements at \(\alpha=5/8,13/20,27/40\) already has positive coarse surplus. The minimum required fraction is zero on all 45 comparisons. The exact general answer sorts the parent credits \(\min(P_j,N_j)\) and takes the shortest prefix that makes the initial surplus positive. The stored credit histograms reproduce the whole optimal curve. No additional run at \(\alpha=0.60\) entered this batch. [Parent credits](t2.json)

| \(q\) | Best single proper-subperiod surplus | Shared-59 two-conductor surplus |
|---:|---:|---:|
| 31 | +31 | +72 |
| 37 | +70 | +154 |
| 41 | +81 | +220 |
| 43 | +100 | +245 |
| 47 | +143 | +357 |

The joint result uses the physical union of the \(D=1{,}080{,}703\) and \(1{,}442{,}491\) masks on the same 59 phases. Three-channel portfolios with a longer period can lose the margin; the 2,093-phase portfolio gives \(-813\) at \(q=47\). For a period \(h\) and integer origin loss \(L_q\), a strictly positive variance-certified surplus follows exactly when \(\mathbb E X-L_q>\sqrt{(h-1)\operatorname{Var}X}\), for the stated integer Cauchy–Schwarz test. An all-\(q\) conclusion needs estimates on these physical moments. [Subperiod and portfolio data](t2.json) · [Scaling condition](ARITHMETIC_IDENTITIES_Batch18.md)

## T4. Predictive Goldbach retention on the moving carrier

Before reading the destination, charge the clipped small-LPF strikes on old common winners. Bound the remaining offers using the new upper quotient, the cofactor sieve through 13, and occupancy on old 240-wide donor blocks modulo 30. The three cutoffs are the cube root, half the square root, and \(\lfloor19\lfloor\sqrt{U}\rfloor/20\rfloor\) of the upper endpoint \(U\). The last cutoff is a substantial exact head computation. It still leaves a predictive tail and uses no destination primality labels. Six rails, two growing widths and eight factorial rungs give 96 apertures per shift. [Prospective LPF kernel](b18_caps.cpp) · [Transition ledger](t4.json)

| Shift | Strict predictions at the three cutoffs, out of 96 | Largest actual \(B/H\) | Largest fine predictive cap divided by \(H\) | Smallest certified retained stock, fine cutoff |
|---|---:|---:|---:|---:|
| \(2\) | 0 / 62 / 62 | 1 | 1 | 0 |
| \(4!=24\) | 2 / 91 / 94 | 1 | 1 | 0 |
| \(7!=5040\) | 0 / 92 / 96 | 23/24 | 23/24 | 2 |
| \(11\#=2310\) | 0 / 94 / 96 | 29/30 | 29/30 | 1 |
| \(11!=39{,}916{,}800\) | 0 / 95 / 96 | 14/15 | 14/15 | 2 |

At \(E=17!\) on the wider carrier, \(H=556\). For shifts \(2,24,5040,2310,11!\) the observed blocks are \(530,506,500,487,490\). Across the full sample, \(+2\) exhausts the old stock 34 times, and \(+24\) does so twice. At those transitions every new winner must be a release or entrant. All 480 balances reconcile exactly. The finite retention for the larger shifts leaves the uniform floor on future rungs open. [Rows, per-owner debits, six-cardinality reads and chiral bounds](t4.json)

The full two-arm factorization was independently reconstructed for all 576 old and destination windows, comprising 3,791,340 physical row occurrences. All six OMC counts match the primary reads. The supplement retains ordered prime sources, exponents, quotient/phase coordinates by decoding the physical address, both chiral signs, and each ordered species tensor. It verifies 21,965,405 threshold pulses and 18,198,513 compatible F37 phase shifts. Shared physical segments are stored once with a lossless encoding. [Physical factor columns and tensor counts](t4_fibres.json) · [Decoder and phase checks](fibres18.py)

## Verification and custody

The four primary payloads and all three supplements were recomputed in fresh interpreters and matched byte for byte. The publication audit passed 620 checks, including an independently implemented Kronecker cross-check, with zero recorded violations. The common prime-source helper now handles limits below five directly; the historical initialization at those limits could return a spurious source 1, preventing factorization of a small character modulus from terminating. This repair is local to Batch 18. The supplied Lean build results are upstream inputs. All batch files are under this directory. [Prospective specification](prospective_batch18_spec.json) · [Audit, hashes and timed receipts](batch18_audit.json) · [4,688-row summary CSV](batch18_summary.csv)

| Track | CPU seconds | Share of CPU | Active wall seconds | Share of active wall | Share of attributed implementation lines |
|---|---:|---:|---:|---:|---:|
| T3 | 599.5 | 90.43% | 554.3 | 92.16% | 70.60% |
| T1 | 33.2 | 5.01% | 18.1 | 3.00% | 7.75% |
| T2 | 7.1 | 1.06% | 6.4 | 1.07% | 6.60% |
| T4 | 23.2 | 3.49% | 22.7 | 3.77% | 15.05% |

CPU and active wall refer to accepted computations including replays. The wall denominator is the union of measured intervals, with overlapping flagship supplements counted once. Implementation lines are a reproducible engineering proxy. Interactive development time was unmetered. The generalized identities, sufficient estimates, counterexamples and finite receipts are grouped by tier in the accompanying derivation. [Three-tier arithmetic identities](ARITHMETIC_IDENTITIES_Batch18.md)

To reproduce the computations from this directory, use the project's Python environment and the local C++ compiler. First and replay must run in separate interpreters.

~~~bash
source ~/VirtualFiles/venv/bin/activate
for track in t3 t1 t2 t4
do
    python -B b18_batch.py "$track" first
    python -B b18_batch.py "$track" replay
done
python -B strength18.py first
python -B strength18.py replay
python -B propagation18.py first
python -B propagation18.py replay
python -B fibres18.py first
python -B fibres18.py replay
python -B publish18.py
~~~

