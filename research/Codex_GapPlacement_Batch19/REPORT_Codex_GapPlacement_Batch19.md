# Codex GapPlacement Batch 19

The two-endpoint EFT census now reaches **\(D=50{,}000{,}000\)**. All **15,198,174** negative fundamental discriminants in that range pass the ordinary order-zero and order-two tests. The order-four ladder also permits a three-endpoint certificate beyond \(300\) million. One such character, \(-300{,}000{,}007\), passed explicitly. The larger ladder ceiling is a domain of applicability: a prescribed character still needs its individual boundary inputs. Watkins established the zero-free result for all odd real characters through \(300\) million. [Census extension](t3_census.json) · [Individual three-point certificate](t3_stress.json) · [Watkins’s theorem](https://magma.maths.usyd.edu.au/~watkins/papers/realodd.pdf)

For **Goldbach**, the old stock was exhausted on 36 archived apertures. **Releases alone supply at least 15 prime pairs in every one.** A new predictive test can certify a positive release count before reading the destination upper primes. For **Legendre**, measuring the H1 overlap on physical shell integers makes the moment pincer exact on all four requested shells, up to **434,295,806 actual primes** at \(S=10^{10}\). For **twins**, the synchronized shared-59 surplus grows from \(+72\) at \(q=31\) to \(+1,077\) at \(q=71\). These statements concern the recorded physical carriers. [Goldbach ledgers](t4.json) · [Legendre shells](t1.json) · [Twin portfolios](t2.json)

## T3-A. Crossing ladder and small-\(L_1\) boundary

| Starting order \(m\) | Outward interval for \(x_m\), rounded | Outward integer interval for \(D_{\max}(m)\) |
|---:|---:|---:|
| 2 | \([4.7585,4.7960]\cdot10^{-4}\) | [171,640,096, 174,343,036] |
| 4 | \([8.9049,9.0099]\cdot10^{-6}\) | [486,318,274,749, 497,850,980,287] |
| 6 | \([1.6469,1.6730]\cdot10^{-7}\) | [1,410,591,313,715,664, 1,455,368,288,601,636] |
| 8 | \([3.0283,3.0942]\cdot10^{-9}\) | [4,123,583,054,866,682,587, 4,304,630,091,746,923,570] |

The symbol \(\sim\) in the proposed asymptotic needed a correction. The gamma-moment representation gives
\[
 x_m\sim e^{-\gamma}\exp[-2\sqrt{(m+1)(m+2)}].
\]
The ratio to the proposed expression approaches approximately \(0.56146\); the ceiling grows exponentially in \(m\). The order-four ceiling is at least 1,621 times \(300\) million. At \(D=300{,}000{,}007\) the class number is \(7,817\); the integer enclosures give \(M_{o,0}(1)>551\), \(M_{o,2}(1)>18{,}054\), and \(M_{o,4}(1)>165{,}796\). This single character exercises the full three-point implication. Additional crossings at 16, 32 and 64 serve as asymptotic checks. [Ladder proof and quantifiers](ARITHMETIC_IDENTITIES_Batch19.md) · [Certified brackets](t3_ladder.json)

**RH-GUARD-29 distinguishes two quantifiers.** For fixed \(D,L_1>0\), a geometric bound forces every sufficiently late endpoint to be positive. Across changing inputs, an all-split coefficient model allows an endpoint failure at any prescribed order if \(L_1\) can be chosen independently small. Actual characters tie the coefficient distribution and \(L_1\) together. The stress model cannot establish the existence of a Siegel zero. The square contribution gives a more precise constraint: even the all-inert ordinary channel has debit of order \(D^{-1/4}(\log D)^{k+1}\) at fixed \(k\).

At the same parameter \(D=10{,}000{,}000{,}019\), these are first passing ordinary orders. Each first pass is separated from every preceding failure by interval bounds.

| Euler coefficients | \(L=1/\log D\) | \(L=D^{-1/4}\) |
|---|---:|---:|
| All split | 10 | 13 |
| Inert below 37, ramified at 37, split above | 8 | 12 |
| All inert | 0 | 12 |
| Actual quadratic coefficients, externally imposed \(L\) | 9 | 12 |

The all-inert case illustrates why the first pass and the onset of permanent positivity differ. For \(L=1/\log D\), order 0 passes and order 7 still fails. The stress ledger includes all 32 order intervals, both ordinary and PX, direct \(J_k\) masses, period-independent continuum bounds, and the last definite failure. At \(D=85{,}507\) the first non-inert source is ramified 37; the first splitting prime is 61. [Stress ledger](t3_stress.json) · [Batch 18 character records](../Codex_GapPlacement_Batch18/t3.json)

### Certificate export and extended census

The two size limits in the brief are both covered. The portable export contains **all 3,043** fundamental discriminants through 10,000, including **1,524** through 5,000, plus the Batch 18 champions. There are **3,112 distinct records** after overlap. Every mathematical payload field uses integer data or a rational represented by integers. A standalone verifier rebuilds the common ray test, Gaussian rectangles, class numbers, character coefficients, both finite debit sums, their infinite tails, and the sufficient odd depth \(2K+1\) for each record. It runs with the Python standard library alone. [Integer certificate](t3_lean_cert.json) · [Portable verifier](verify_cert19.py)

The GRH50a source appeared in the checkout during this batch. Its third conjunct in **scalarKernelF_pointToRay_step_and_allEvenOrder_siegel_weld** takes the scalar crossing, the strict order-zero endpoint and the nonnegative order-two endpoint. The JSON names this receiver, the character hypotheses and the GRH48a fallback. The snapshot inspected also contained unfinished proof placeholders later in the module. The batch verified the integer data independently; it did not compile or import the JSON into Lean. Run **python3 -B verify_cert19.py t3_lean_cert.json** for the standalone check. [GRH50a receiver](../../RiemannHypothesis/Research/ScalarKernelPointToRayPropagationAndJKRecurrence.lean) · [GRH48a reduction](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean)

The extension adds **12,158,542** fundamental discriminants to Batch 18. On 207 conductor blocks the first pass certified every \(M_{o,2}(1)\) and sent 57,060 order-zero cases to point refinement. All of them passed. The smallest refined lower bound was \(0.000004831\) at \(D=16{,}934{,}487\). It is a lower bound among the refined cases; the block certificates do not locate a global minimum over all fields. The order-two crossing covers the full \(50\)-million range. [Extension records](t3_census.json) · [Source and refinements](census19.py)

## T3-B. Does Gram whitening stabilize the Weil floor?

**Whitening gives a positive generalized eigenvalue on all 390 tested sections. Every one of the 325 matched dimension doublings gives a strictly smaller generalized minimum, with disjoint certified bounds.** The primary grid contains 360 sections at \(\Delta t=1/4\). A further 30 sections vary the spacing to \(1/8\) on the \(w=h=1/4\) Hann family. All five specified L-functions, four shapes, three widths and six dimensions appear on the primary grid. The \(C^2\) generator is a cubic B-spline; its autocorrelation is the degree-seven spline \(B_7\). [Full and truncated pencils](t3_weil.json) · [All measured doubling exponents](t3_spectral_laws.json)

For zeta at \(w=h=\Delta t=1/4\), the table gives outward enclosures of \(\mu_{\min}\).

| Generator | \(M=16\) | \(M=32\) | \(M=64\) |
|---|---:|---:|---:|
| Fejér tent | [0.0073937, 0.0073938] | [0.0020062, 0.0020064] | [0.00053153, 0.00053158] |
| Hann | [0.0014607, 0.0014608] | [0.00006124, 0.00006152] | [0.000000697, 0.000005590] |
| Cubic spline | [0.062099, 0.062101] | [0.00033165, 0.00033168] | [0.000000690, 0.000001398] |
| Sonine | [0.0052461, 0.0052462] | [0.00030989, 0.00030991] | [0.000011018, 0.000011035] |

There is a theoretical reason to expect decay. If the L-function satisfies RH, the pole-killed explicit formula makes its sampled Weil measure a finite sum or series of positive point masses at the zero phases. The full Gram symbol has a strictly positive minimum for each of these 13 generator geometries. An \(M\)-dimensional trigonometric polynomial space can annihilate \(J<M\) chosen atoms. The trace of the remaining mass gives \(\mu_M\le M\,\mathrm{tail}(J)/[(M-J)g_*]\). Consequently **under RH for that L-function, \(\mu_M\to0\)** even after whitening. Generator regularity gives conditional one-sided bounds with powers \(M^{-3},M^{-5},M^{-7}\) for \(C^0,C^1,C^2\), respectively, with logarithmic factors. An unconditional asymptotic equivalent or matching lower decay rate remains open. [Proof and hypotheses](ARITHMETIC_IDENTITIES_Batch19.md) · [Zero-count input](https://arxiv.org/abs/2005.02989)

| Horizon \(H\) | Exact zero arithmetic tail, of 390 | Positive whitened prefix-minus-norm certificate |
|---:|---:|---:|
| 720 | 265 | 277 |
| 900 | 265 | 277 |
| 27,720 | 330 | 330 |
| 360,360 | 330 | 331 |
| 12,252,240 | 370 | 370 |

The full signed continuation certifies 390/390 at each horizon. The finite-column symbol ratio has a finite enclosed infimum on 365 sections. On the other 25, a sign-changing truncated Gram symbol makes the unrestricted ratio unbounded below. The Gram **matrix** is positive definite in all 25. The full infinite Gram symbol of the generator, which includes every nonzero Gram lag, stays positive. For example the smallest certified full Gram-symbol floor over the 13 geometries is \(0.000007331382\). These are different mathematical objects. [Symbols, signed tails and Gram eigenvalue bounds](t3_weil.json) · [Full Gram symbols](t3_spectral_laws.json)

## T4. What supplies the next Goldbach pair after exhaustion?

| Shift and scope | Exhaustions | Smallest actual \(R\) | Smallest predictive \(R\) floor, cube / half-root / fine | Exhaustions with \(J=0\) |
|---|---:|---:|---:|---:|
| \(+2\), through \(17!\) | 34 | 15 | 3 / 12 / 14 | 17 |
| \(+24\), through \(17!\) | 2 | 15 | 6 / 12 / 13 | 1 |
| \(+2\), through \(18!\) inclusive | 38 | 15 | 3 / 12 / 14 | 19 |

The release bank contains lower primes on the common carrier whose old upper arm was composite and coprime to \(d\). For \(+2\) the coprimality follows from odd parity. At \(+24\) it is an explicit filter. The per-source estimate can give a zero floor at the cube cutoff. The table uses the stronger bound. In each physical tile and donor residue, count the distinct addresses offered by all tail sources and cap them by the available head-clear stock. This certifies a release at the cube cutoff in **all 40 exhausted windows through \(18!\)** using old-window data and predicted quotient placements. A general release theorem still needs a positive reserve on every admissible bitmap. [Release banks, owners, signed weights and 540 balances](t4.json) · [Physical union computation](b19_caps.cpp)

The largest fine old-stock cap divided by \(H\), over both widths and all six rails at each rung, is:

| Rung | \(7!\) shift | \(11\#\) shift | \(11!\) shift |
|---:|---:|---:|---:|
| \(10!\) | 22/25 | 37/46 | 22/27 |
| \(11!\) | 31/35 | 5/6 | 13/15 |
| \(12!\) | 23/26 | 77/94 | 43/49 |
| \(13!\) | 87/103 | 10/11 | 28/33 |
| \(14!\) | 15/16 | 181/215 | 10/11 |
| \(15!\) | 25/27 | 8/9 | 8/9 |
| \(16!\) | 15/16 | 55/59 | 14/15 |
| \(17!\) | 23/24 | 29/30 | 109/122 |
| \(18!\) | 37/41 | 41/43 | 41/43 |

Across 108 apertures per shift, the per-source bound in the preceding table gives a strict old-stock reserve **0/0/0** times at the cube cutoff for \(7!,11\#,11!\) respectively, **104/106/107** times at half the square root, and **108/108/108** times at the fine cutoff. Deduplicating physical offers and capping them by bucket occupancy raises these counts to **90/92/97**, **108/107/108** and **108/108/108**. The fine-cutoff minimum predicted retained stocks are **2, 1, 2**. The CSV records both versions for every aperture. At \(18!\), reduced F37 transport uses an exact quotient/remainder decomposition to avoid overflow. [Physical computation](gold19.py) · [Head and tail ratios](batch19_summary.csv)

## T2. Shared-phase variance and the optimal tested pair

| \(q\) | Rough addresses \(N\) | Shared-59 surplus | Best surplus among 21 eligible pairs |
|---:|---:|---:|---:|
| 31 | 962 | 72 | 134 |
| 37 | 1,535 | 154 | 224 |
| 41 | 1,981 | 220 | 289 |
| 43 | 2,184 | 245 | 290 |
| 47 | 2,721 | 357 | 382 |
| 53 | 3,754 | 523 | 548 |
| 59 | 4,996 | 716 | 748 |
| 61 | 5,334 | 721 | 809 |
| 67 | 6,826 | 887 | 1,002 |
| 71 | 7,892 | 1,077 | 1,204 |

The optimal tested pair at 71 is \(3{,}373{,}987\) and \(5{,}029{,}627\), with common prime 73. On the original shared-59 pair at 71, the two single-channel floors are \(+546,+463\). Relaxing the two phase choices independently gives \(-1,181\); imposing the physical shared phase gives \(+1,077\). The squared variance ratio \((\mathbb EX-L)^2/[(h-1)\mathrm{Var}X]\) rises from about 2.58 to 19.22, with a decrease from 15.58 at 61 to 15.05 at 67. With \(c=1\), the per-input allowable \(\eta\) on the shared-59 series ranges from about 0.5810 to 0.6009. The neighboring log-secant estimates range from about 0.063 to 1.089. Ten windows do not identify an exact all-\(q\) exponent. [Every pair, exact discrete moments and optimality domain](t2.json)

## T1. Actual primes from H1 support on whole square shells

| Shell index \(S\) | Head-clear odd addresses \(T\) | Distinct guarded middle/high intersection | Moment-certified actual primes | First prime offset from \(S^2\) |
|---:|---:|---:|---:|---:|
| \(10^7\) | 1,392,287 | 91,352 | 620,979 | 31 |
| \(10^8\) | 12,176,894 | 794,311 | 5,429,044 | 61 |
| \(10^9\) | 108,335,043 | 7,088,108 | 48,254,877 | 3 |
| \(10^{10}\) | 975,041,182 | 63,819,654 | 434,295,806 | 39 |

Each full physical shell was sieved through its square-root cutoff. The middle/high intersection has multiplicity at most two on the guarded carrier. The support pincer therefore recovers its exact cardinality from the first two moments, and subtracting the union of composite addresses recovers the prime count. Direct LPF survival agrees in each case. The \(10^{10}\) shell uses a 128-bit physical origin; its first prime is \(100000000000000000039\). The audit also stores recursive integer primality witnesses for these four first primes. [Full-shell moments and witnesses](t1.json) · [Primality certificates](batch19_audit.json)

The Burau calculation uses whole-shell stage charges at dyadic head cutoffs, with the cube cutoff inserted as a stage boundary. It records all five anchors at widths of 256 odd slots for the first three shells and 8,192 for the largest shell. From the exact positions of the stage survivors, the singleton-rank dynamic program gives costs of **81,285,826**, **821,703,478**, **9,664,674,216** and **107,125,309,328** in shell order. At \(S=10^{10}\) the best of the five grouped-tile bounds is 802,662,969,300,864. A proof for every shell still requires a positive reserve in the placed support inequality. [DP stages and cuts](t1.json)

## Matched classical and native EFT benchmarks

| Carrier or transform | Reference on the same input | Strongest applicable result in this batch |
|---|---|---|
| Ordinary and absorbed endpoints | Divisor envelope at \(\delta=1\); all-split stress coefficients compared with inert and placed coefficients at common \(D,L\). | Use the exact coefficient debit on individual rows. At \(D=10{,}000{,}000{,}019,\ L=1/\log D\), the generic ordinary depth is 13, while the actual-coefficient stress passes first at 9. At the ramified desert ordinary passes at 8 and PX at 9. The \(J_k\) mass remains a separate receiver. |
| Compact Weil | Raw eigenvalue, finite trigonometric symbol, and prefix-minus-absolute-tail on identical translates. | Use verified generalized-pencil shifts and full signed continuation. Retain GRH8 depths and the \(k\)-free correction. The Cayley parametrization covers the whole symbol; the exact Gram norm determines whether whitening improves numerical conditioning. |
| Goldbach ratchet | Coprimality after \(+2\), raw quotient offers, and exact old-stock depletion. | The eligible release bank, square-onset first ownership and reduced F37 determine a predictive lower bound on a different stock. The two chiral arm signs, square extinction ladder and crossing rows survive the calculation. |
| Twins | One-channel floors and independent two-channel phase relaxation. | A single shared CRT phase and physical bitwise union give the best certified portfolio on the recorded conductor library. |
| Legendre | Direct LPF count and one unrestricted Burau block on each whole shell. | H1 mixed-fiber support moments give the entire prime count on all four inputs. Fully observed singleton-rank DP bounds the grouped anchor costs from below; the anchor charts preserve the input needed when only tile information is available. |

On the Goldbach carrier the physical PA–PA raster can be rebuilt row by row. Both ends of the common interval and the two crossing intervals retain their addresses. The retained ordered factor columns give the LPF and GPF partitions of both blocks and releases, with each losing number counted once in either partition. The factor and depth data for \(18!\) are in **segments18**. Earlier rungs use the hash-checked Batch 18 columns. The tensor key encodes donor residues modulo 12 and 30, lower/old-upper/new-upper species, then their three \(\chi_4\) signs in that order. An absent arm uses code 15. On the Weil side, the \(720=6!\) and \(900=30^2\) horizons implement the factorial and squarorial anchor comparison on the same pencil. Their listed continuation counts happen to agree on this grid. [Factor columns and transition tensors](t4.json) · [Earlier factor columns](../Codex_GapPlacement_Batch18/t4_fibres.json) · [PA–PA raster and ratchet](../../Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean) · [Anchor definitions](../../RiemannHypothesis/Research/NativeOmegaV4WeilAndAnchorBridge.lean)

## Reproduction and formal status

All created files, compiled helpers, and receipts are local to Batch 19. The automated audit passed **3,866 checks with zero soundness violations** and produced **7,847 summary rows**. The previous batches supply read-only arithmetic routines and hash-checked inputs. The ten canonical payloads include both engineering stages of the Weil computation. Each was generated and independently recomputed in a fresh interpreter; the audit verifies both hashes against the stored canonical bytes, rechecks the portable integer certificate and validates the claims at their physical scope. RH, GRH, all-shell Legendre, all-\(q\) twins and all-target Goldbach remain open. [Three-tier derivations](ARITHMETIC_IDENTITIES_Batch19.md) · [Automated audit](batch19_audit.json) · [Summary CSV](batch19_summary.csv)

From this directory, after activating the project Python environment, run each command below in its own interpreter. The second loop iteration compares canonical bytes. The two Weil stages and the spectral laws have explicit data dependencies.

~~~bash
source ~/VirtualFiles/venv/bin/activate
for mode in first replay
do
    python -B ladder19.py "$mode"
    python -B cert19.py "$mode"
    python -B census19.py "$mode"
    python -B stress19.py "$mode"
    python -B weil19.py "$mode" t3_weil_columns
    python -B weil19.py "$mode" t3_weil
    python -B spectral_laws19.py "$mode"
    python -B gold19.py "$mode"
    python -B twins19.py "$mode"
    python -B shell19.py "$mode"
done
python -B audit19.py
~~~

