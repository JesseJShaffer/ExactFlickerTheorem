# Full cofactor waves and factorial block bounds

The physical shell is \(I_N=(L,U]=(N^2,N^2+2N]\). The late source contribution of a balanced divisor bank is
\[
 S_W(N)=\sum_{j\ge2}a_j H_N(j),\qquad
 H_N(j)=\sum_{\substack{\max(N^{9/8},L/j)<q\le U/j\\q\ {\rm prime}}}\log q ,
\]
where \(w(j)=\sum_{d\mid W}b_d\lfloor j/d\rfloor\), \(a_j=w(j)-w(j-1)\), \(b_1=1\), and \(\sum b_d/d=0\). On a fixed bank the first correction is at its first nonzero \(a_j\) above 1. On the truncated Dirichlet-inverse bank the vanishing through \(K\) holds by its convolution recurrence. In all five numerical tests \(K=\lfloor N^{1/200}\rfloor=1\). [Existing prefix recurrence and estimates](CrestVariation.md)

## Complete waves and clipped ends

Use \(j=tW+r\), \(1\le r\le W\). On a complete wave, \(a_{tW+r}=a_r\) and \(\sum a_r=0\). For the deterministic drift \(g(r)=2N/(tW+r)\) the exact Abel identity is
\[
 \sum_{r=1}^W a_r g(r)
 =\sum_{r=1}^W(w(r)-w(0))(g(r)-g(r+1)).
\]
If \(V=\max w-\min w\), its absolute value is at most \(V(g(1)-g(W+1))\le2NV/(t^2W)\) for \(t\ge1\). This controls only the smooth drift. Every discrete mass \(H_N(j)\) comes from the source and quotient that actually hit the shell. The first and last partial waves use their actual endpoints and the clipped model length \((U/j-\max(\lfloor N^{9/8}\rfloor,L/j))_+\). The verifier stores the measured fluctuation of each segment, its complete-wave flag, and its directed rational mass. [Complete-wave Abel theorems](PhaseTwoGeometry.lean) · [Per-wave receipt](receipt_phase_two_shells.json)

For each wave tile use its signed drift plus the upper end of the positive part of its exact discrete residual. Compare the result with the sum of positive upper ends after pairing adjacent, oppositely signed cofactor clips. All quantities in the table are divided by \(N\) and rounded upward.

| \(N\) | Complete waves at \(W=30\) | Actual \(S_{30}/N\) | Wave upper | Adjacent-pair upper |
|---:|---:|---:|---:|---:|
| 1,000 | 13 | −0.258561 | 0.005441 | 0.420432 |
| 4,000 | 46 | −0.005585 | 0.210492 | 0.569784 |
| 14,400 | 144 | −0.201390 | 0.065244 | 0.505166 |
| 48,925 | 421 | −0.127381 | 0.069766 | 0.580550 |
| 100,000 | 789 | −0.148531 | 0.076044 | 0.577611 |

At \(N=100{,}000\) the period-2310 bank has nine full waves, signed mass at most \(0.063200\), wave upper \(0.076693\) and adjacent-pair upper \(0.900853\). In that case its smooth mass is at most \(0.055955\). The signs of the exact fluctuation and of the total depend on the bank and the shell. The 30030 and 510510 clips have zero full periods in all five shells. Their finite results come from clipped tiles. An all-shell upper bound on the signed discrete fluctuation is still needed. [Other banks and clipped segments](receipt_phase_two_shells.json)

## Second tail by first ownership

On a late row with \(x=j q,\ q>N\), the exact head-clear case forces \(j=1\) or \(j\) prime. Indeed \(j\le N\), while two factors of \(j\) above \(\lfloor\sqrt N\rfloor\) force \(j>N\). The prime arm \(j=1\) belongs to the receiver. The late cofactor sum with \(j\ge2\) therefore splits into head-clear semiprimes and rows whose first owner is in the screened prefix. For a fixed bank with all generators inside the head, each head-clear \(j\) has jump \(+1\). All negative jumps occur on the second tail, which also contains positive jumps. The split is a disjoint physical sum on the same quotient and residue coordinates. [Lean late factor criterion](PhaseTwoSpecies.lean)

| \(N\) | Head-clear \(P\)-2 weight divided by \(N\) | Head-hit weight divided by \(N\) |
|---:|---:|---:|
| 1,000 | \([1.041922,1.041923]\) | \([-1.300485,-1.300484]\) |
| 4,000 | \([1.047621,1.047622]\) | \([-1.053208,-1.053207]\) |
| 14,400 | \([1.088824,1.088825]\) | \([-1.290216,-1.290215]\) |
| 48,925 | \([1.117679,1.117680]\) | \([-1.245061,-1.245060]\) |
| 100,000 | \([1.098491,1.098492]\) | \([-1.247023,-1.247022]\) |

These period-30 measurements show why the rows already cleared by the head must still be represented in the signed crest sum. Their negative contribution pays for much of the positive semiprime weight on the measured shells. Each head-hit row can be indexed by its unique first owner \(s\) and \(j=s u\). If \(s\nmid W\), the jump satisfies \(a_{s u}=a_u\) because each divisor of \(W\) sees the same pulse on both cofactor addresses. This gives a quotient-shear form for summing the second tail. The inequality \(S_{\rm head\text{-}hit}\le0\) does not follow termwise. For example \(7\cdot347\) lies on \(I_{49}\), where \(j=7\) hits the head, \(q=347>49^{9/8}\), and \(a_7=+1\). A bound must use more than the signs of individual rows.

The period-30 jumps make the prefix overlap explicit. The three basis depth-one pulses count how many of \(2,3,5\) divide \(j\). The jump is \(+1\) when that count is zero, zero when it is one, and \(-1\) when it is at least two. Equivalently its negative part is \(\mathbf1_{6\mid j}+\mathbf1_{10\mid j}+\mathbf1_{15\mid j}-2\mathbf1_{30\mid j}\). The triple overlap leaves one negative label at that address. Hence every positive mark in the head-hit part is owned by a prime \(5<s\le z\), and every negative mark there is owned by 2 or 3. These are disjoint first-owner reads of the full signed placement. [Exact crest jump](CofactorPhase.lean)

The Gaussian split/inert channels supply a second projection of the same placements. The signed sums \(S_+,S_-\) on \(q\equiv1,3\bmod4\) satisfy \(S_W=S_++S_-\) and \(S_{\chi_4}=S_+-S_-\). At \(N=4{,}000\) the split channel is positive in \([0.031594,0.031595]\) after division by \(N\), and the inert channel is in \([-0.037181,-0.037180]\). At \(100{,}000\) both channels are negative. The ordinary sum and the character difference supply independent scalar conditions. The fourth-root moment isolates triprime rows whose sources all lie at most \(N\), so that moment enters the species charge. [Channel and head-owner projections](receipt_phase_two_shells.json) · [Canonical mod-four read](../../Topologies/ModularSignatures.lean) · [Species moment](PhaseTwoSpecies.md)

## Rational Lemniscate and four-quadrant placement

An observed late pair has \(j q=x\in I_N\) and \(j\le N<q\). For positive \(R_{\rm sq}\), \(\texttt{inv3D}\) on \((j,q,0)\) gives
\[
 X=\frac{R_{\rm sq}j^3}{j^4+x^2},\qquad
 Y=\frac{R_{\rm sq}xj}{j^4+x^2},\qquad
 (X^2+Y^2)^2=\frac{R_{\rm sq}^2}{x}XY .
\]
The order \(X<Y\) preserves the midpoint split without a square-root call on rational coordinates. The trivial pair \((1,x)\) supplies the reference radius. A proper factor pair lies strictly farther out because
\[
 1+(j q)^2-(j^2+q^2)=(j^2-1)(q^2-1).
\]
The rational outer-lobe void is therefore equivalent to primality. In the composite case the least factor supplies a proper pair. The FourQuadrantSignedGrid seam preserves each physical signed address on reconstruction, and flipping both factors preserves their product. The replay checked 202,490 late quotient pairs, including the trivial pair at each shell prime, and 2,901,996 quadrant combinations. [Lean placement and void equivalence](PhaseTwoGeometry.lean) · [Canonical Lemniscate radius criterion](../../RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean) · [Canonical 24-M5 seam](../../Goldbach/Research/PairedContinuation/FourQuadrantToroidalGridAndEightOctantFactorBridge.lean)

## Fraction-free crests at period 510510

For a squarefree period \(W\) put \(x_d=b_d/d\) and \(z_f=\sum_{f\mid d}x_d\). The divisor Gram energy from the preceding study diagonalizes as
\[
 \mathcal E=\frac1{12}\sum_{\substack{f\mid W\\f>1}}J_2(f)z_f^2,\qquad
 J_2(f)=\prod_{p\mid f}(p^2-1),\qquad z_1=0.
\]
Indeed the shared-divisor square minus one equals \(\sum_{f>1,\ f\mid d,e}J_2(f)\). Inverting the finite divisor transform gives \(x_d=\sum_{d\mid f}\mu(f/d)z_f\). Fix \(x_d=\mu(d)/d\) for \(d<j_0\). Stationarity in the remaining directions yields a Schur system indexed by the fixed divisors. Scale by \(J_2(W)\) and by \(W\) on the right to make all entries integral. Bareiss elimination and integer back substitution then yield exact coefficient numerators with a common denominator. The best certificate uses a 12-by-12 system and 128 divisors, with a peak intermediate width of 381 bits. The scalar wave raster independently verifies the variance and first correction.

| Period | Requested first correction | Actual first correction | Certified ratio for the net shell margin |
|---:|---:|---:|---:|
| 30,030 | 17 | 17 | 1.073 |
| 510,510 | 13 | 13 | 1.079 |
| 510,510 | 17 | 17 | 1.067 |
| 510,510 | 18 or 19 | 19 | 1.064 |

The joint prefix envelope uses the 840-slot explicit range and extrema beyond it. For the strongest bank the eventual lower and upper multipliers relative to \(A_{30}\) can be taken as \(1.050028\) and \(1.121033\), with rounding bounds recorded at higher precision in the certificate. The liminf lower bound on the net margin at \(c=1.064\) is at least \(0.003455\) in the normalization of the block theorem. At \(1.05\) the same lower certificate is negative. To bound the reach of further iterations, \([1.051,1.120]\) is inside the initial interval and every one-step common refinement preserves it. The 840-slot rational evaluation on that interval gives the common outward enclosure \([1.050563,1.120459]\). At \(c=1.05\) even the net margin numerator with the inner endpoints is \(-353063/20000000\). Monotonicity of the prefix update therefore rules out certifying \(1.05\) by additional iterations with these banks and this envelope. Other objectives, banks, and prefix certificates are outside that barrier. [Block normalization](BlockEstimate.md) · [Exact solver and invariant](check_bareiss_crests.py) · [Rational certificate](receipt_bareiss_crests.json)

The **prime count alone** has a shorter fixed-ratio bound. For \(\lambda=c^2\), the lower coefficient in units of \(A_{30}\) is \(\ell\lambda-u\), where \(\ell=1.050028\) and \(u=1.121033\) suffice. At \(c=1.034\) it is positive. Thus every sufficiently large shell-index block \([X,\lfloor1.034X\rfloor)\) contains a shell with a prime. This uses the same elementary factorial prefix bounds and the plain prime count. Both ratios are asymptotic paper conclusions with exact rational certificates for their constants. [Block aggregation](BlockEstimate.md) · [Prime-only lower margin](receipt_bareiss_crests.json)

## Normalized deficit on actual frames

Measure \(D(N;A)=(2N-M_N\log U)_+/A\) with the exact integer net margin \(M_N\). In a Perfect Frame with successive primes \(p,q\), the open shells with indices \(p\le N<q\) have the same available prime-source alphabet through \(N\). Boundaries and first strikes still move with \(N\). The worst deficit normalized by \(p\) rises from at most \(0.195330\) on \([11,13)\) to at least \(0.894892\) on \([23,29)\). This is a counterexample to monotone decrease under that normalization. If \(A\) is the largest factorial rung at most the index, the promotion windows also show upward transitions across rungs. At the promotions \(5!=120\) and \(6!=720\), the deficit rises from at most \(0.161627\) to at least \(0.482797\). The replay covers all shells in eight named Perfect Frames and five-shell clips around promotions \(4!\) through \(8!\). [Perfect Frame source law](../../Goldbach/Research/PairedContinuation/ThreePairWitnessCoverAndReachableQuotientBridge.lean) · [Exact tested windows](receipt_phase_two_shells.json)

## Direct single-shell prime receiver

The exact factorial ratio already gives a prime-only condition on a prescribed shell. Let \(F_W(x)=\sum_d b_d\log(\lfloor x/d\rfloor!)\) and \(A_W=-\sum_d(b_d/d)\log d\). Then
\[
 F_W(U)-F_W(L) =
 \vartheta(U)-\vartheta(L) + E_W(N) + C_W(N).
\]
Here \(E_W\) is the first-power cofactor sum over \(j\ge2\), and \(C_W\) is the exact powered sum. The latter contains each Newtonian prime rung that changes phase. One first-power source with \(q\le Y\) contributes a difference of two crest heights, bounded by the height span \(V\). For fixed \(W\), use \(Y=\lfloor N/h\rfloor\) with the factorial \(h\) from the earlier proof. The small part is \(O(V\vartheta(Y))=o(N)\). The square-phase injection gives \(|C_W|\le2V\lfloor\sqrt[3]U\rfloor\log U=o(N)\). For \(Y<q\le N^{9/8}\) the endpoint reciprocal bound removes the whole medium signed sum. Integer factorial comparisons give \(F_W(U)-F_W(L)=2A_W N+O_W(\log U)\). Consequently,
\[
 \vartheta(U)-\vartheta(L)=2A_WN-S_W(N)+o(N).
\]
This identity gives the receiver for plain Legendre positivity, with the \(2F_N+Q_N\) demand reserved for the stronger species margin. A uniform upper certificate \(S_W(N)\le(2A_W-\delta)N\) for some \(\delta>0\), plus the finite prefix, would discharge this receiver. The signed finite replay bounds \(S_W(N)\) on its named shells. For fixed \(W\), Li's first reciprocal exponent also permits replacing \(9/8\) by any fixed \(\beta\) with \(9/8\le\beta<8/7\), since \(1/3+7\beta/12<1\) and the other three terms still save a power. [Exact factorial projection](FactorialPhase.md) · [Physical reciprocal split](PointwiseTail.md) · [Primary endpoint estimate](https://arxiv.org/pdf/2308.16301)

### Growing primorial with explicit positive drift

An alternative growing prefix has a positive drift by construction. Take the largest primorial \(W\) with \(W^{500}\le N\) and write \(K\) for its largest prime. Use \(b_d=\mu(d)-\phi(W)\mathbf1_{d=W}\) on \(d\mid W\). The squarefree subset sum gives
\[
 \sum_{d\mid W}\frac{b_d}{d}=0,\qquad
 a_j=\mathbf1_{\gcd(j,W)=1}-\phi(W)\mathbf1_{W\mid j}.
\]
The height over a wave is the canonical coprime prefix count on its within-wave residue. For \(W\ge6\) the jumps vanish at every \(2\le j\le K\). The last slot of a full wave carries the reset \(-\phi(W)\). The remaining signed weight on that wave is the sum on its coprime slots less \(\phi(W)\) times the last-slot weight. These are exact physical positions.

The drift is explicit,
\[
 A_W=\frac{\phi(W)}{W}
       \left(\log W+\sum_{p\mid W}\frac{\log p}{p-1}\right).
\]
For \(k\) prime factors, \(p_i\ge i+1\) gives \(\phi(W)/W\ge1/(k+1)\) and \(W\ge(k+1)!\). Thus \(A_W\ge\log((k+1)!)/(k+1)>0\), and this minimum grows as the prefix grows. To see that the error terms still vanish, \(V\le W\), \(\sum|b_d|\le2W\), and \(W\le N^{1/500}\). The factorial and powered errors are \(o(N)\). Use the per-source height bound up to \(N^{1/10}\). For the remainder through \(N^{9/8}\), the four endpoint exponents are at most \(95/96,15/16,11/12,59/60\), before \(N^\epsilon\) and coefficient mass, so the support cost \(N^{1/500}\) preserves \(o(N)\). This yields the same direct prime receiver with \(W=W(N)\) and \(K<j\) in the late sum. Positivity of the drift is now unconditional for this bank. Controlling the exact late signed weight, including the large last-slot resets, remains the comparison needed on every shell. [Canonical prefix count](../../FlickerWaveform/FactorialPrimorial_Anchor_Lighthouse.lean) · [Fixed-bank power and endpoint bounds](FactorialPhase.md) · [Primary endpoint estimate](https://arxiv.org/pdf/2308.16301)
