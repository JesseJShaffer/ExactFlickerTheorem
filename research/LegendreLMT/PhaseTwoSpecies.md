# First strikes, root remainders and the shell species debit

Work on the physical carrier \(I_N=(L,U]=(N^2,N^2+2N]\). Keep the factorial wave address, divisor, quotient and remainder on every hit. Let \(z=\lfloor\sqrt N\rfloor\). A square-onset hit at source \(p\) on address \(x\) requires \(p^2\le x\) and a depth-one Flicker pulse. The Lean receiver \(\texttt{properStrikeCofactor}\) returns the quotient from the native Timing-Burau Wave-Shear witness. Its specification is \(\texttt{some}(q)\) exactly when \(p\le q\) and \(x=pq\). For \(x\ge2\), some proper strike has a return value exactly when \(x\) is composite. [Lean receiver and specification](PhaseTwoSpecies.lean) · [FTDM quotient and phase](../../FTDM_Orthogonal_WaveModulator/SignedFullFTDMAndPseudoWaveformBridge.lean)

## The ordered pair read

On a head-clear row whose first owner \(p>z\) has depth one, peel \(x=pc\). The remaining cofactor clears through \(p\) and has at most two prime factors with multiplicity. Apply the same receiver on \(c\). A return at its least eligible source \(s\) produces \(c=sq\). The remainder \(c-\lfloor\sqrt c\rfloor^2\) is positive exactly when \(s<q\) in this two-factor case. A zero remainder produces \(c=s^2\). An empty proper-strike profile at \(c\ge2\) makes \(c\) prime. The other repeated case, with first owner depth at least two, is read directly from the original pulse depth. Incompleteness of the square root of \(x\) alone holds for every address of \(I_N\). [First-owner and root theorems](DoubleLargeCofactor.lean) · [Pulse formulation](PhaseTwoSpecies.lean)

On \(I_{48925}\), owner 463 gives first cofactor \(5{,}169{,}883\), then owner 521 returns 9,923. The cofactor's root remainder is 3,354. On the same shell, owner 1,223 gives \(1{,}957{,}201\), then owner 1,399 returns 1,399 and the root remainder is zero. Both second returns certify composite cofactors. The remainder determines which species charge applies. [Exact two-step examples](receipt_phase_two_shells.json)

For the distinct case \(p<s<q\), the two least sources select a single physical pair chart. Set \(d=ps\). Since \(d>N\), the interval
\[
\left(\max(s,\lfloor L/d\rfloor),\ \min(N,\lfloor U/d\rfloor)\right]
\]
contains at most one odd terminal candidate. Every true \(F_N\) row occurs once on these charts. The endpoint cap \(q\le N\) holds because \(ps\ge N+1\) and \(U<(N+1)^2\). At the candidate, the cofactor is \(M^2-r^2\) for \(M=(q+s)/2,\ r=(q-s)/2\). The same address is given by the kernel's additive \(\texttt{threeFactorBand}(p,s-p,q-p)\) with its two parity cases. [Pair placement in Lean](PhaseTwoSpecies.lean) · [Finite replay](receipt_phase_two_shells.json)

For a positive divisor \(e\) of the terminal candidate, the exact raw clip count is
\[
 \left\lfloor\frac{U}{ed}\right\rfloor-\left\lfloor\frac{L}{ed}\right\rfloor
 =\frac{2N}{ed}+\frac{L\bmod(ed)-U\bmod(ed)}{ed}.
\]
The remainder stays signed across first-owner slices. In the ordered odd clip, endpoints \(l,h\) are the displayed integer bounds and the count for odd \(e\) is
\(\lfloor(\lfloor h/e\rfloor+1)/2\rfloor-\lfloor(\lfloor l/e\rfloor+1)/2\rfloor\).
The square majorant is expanded on these clipped counts. Both envelopes use the same weights with support through 11. The exact \(Q_N\) from the species ledger is used for the normalized comparison.

| \(N\) | Least-two charts | Odd candidates | \(F_N\) | \((2F_N+Q_N)\log U/N\), upper | Clipped pair bound plus exact \(Q_N\), upper |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 181 | 35 | 12 | 0.345438 | 0.508930 |
| 4,000 | 1,153 | 214 | 73 | 0.613779 | 0.994698 |
| 14,400 | 5,755 | 762 | 193 | 0.525299 | 1.009497 |
| 48,925 | 27,548 | 2,784 | 634 | 0.569865 | 1.258265 |
| 100,000 | 65,727 | 5,612 | 1,204 | 0.568279 | 1.315568 |

The signed aggregate raw floor error at \(N=14{,}400\) lies in \([-1.035141,-1.035140]\), with separate absolute first-slice bounds summing to at most \(178.978378\). At \(100{,}000\) the aggregate is positive, in \([63.759312,63.759313]\), against \(999.124252\) separately. At \(48{,}925\) the second read has one complete-root hit, in addition to 634 incomplete hits. All 2,116 distinct triprime addresses across the five shells reproduce the physical species ledger. The fixed support and five shell checks establish finite bounds on those carriers. [Clip and root receipts](receipt_phase_two_shells.json)

## A pointwise pair estimate on a restricted sector

For a working range of the pair argument, take \(z<p<s\le N^{11/20}\), with \(p,s\) prime. Use the whole quotient interval for the last coordinate as an upper envelope of its ordered clip. At endpoint \(Z=L\) or \(U\), write \(x=Z/e\), where \(e\) is the union modulus of the terminal squared-divisor expansion. In dyadic intervals \(p\asymp P,\ s\asymp S\), expand the centered fractional part of \(x/(ps)\) at Fourier height \(H_{\max}\asymp N^{1/8}\). It suffices to treat the full square of prime pairs and remove its diagonal before halving, since the floor count and its smooth main term are symmetric in the two sources. The diagonal costs \(O(N^{11/20})\) in floor error per modulus.

For a Fourier block \(h\asymp H\), Liu, Wu and Yang's Proposition 3.1, equation (3.3), with \((\kappa,\lambda)=(1/2,1/2)\) and \(X=xH/(PS)\), gives the following bound after the coefficient of order \(1/H\):
\[
 x^\epsilon
 \left(x^{1/6}P^{2/3}S^{1/2}
 +PS^{1/2}
 +H^{-1/2}P^{1/2}S
 +x^{-1/2}(PS)^{3/2}H^{-1/2}\right).
\]
Here \(H\le S\), and the exact prime flags on \(p\) and \(s\) are bounded coefficients. The Vaaler remainder from their Lemma 2.3 has the same nonzero-frequency bound and zero-frequency contribution \(O(PS/H_{\max})\). The first and zero-frequency terms each cost at most \(N^{39/40}\) before \(N^\epsilon\). The other terms are smaller, even for \(e\le N^{1/45}\). The signed upper and lower endpoint sums therefore save a power across these pair slices. [Liu, Wu and Yang, Lemma 2.3 and Proposition 3.1](https://arxiv.org/pdf/2105.10844)

Take terminal support \(R=\lfloor N^{1/90}\rfloor\). The sum of absolute union-modulus costs is bounded by \(R^2\) because \(|\lambda_d|\le1\). This leaves a power saving after the \(O(\log^2 N)\) dyadic boxes and a sufficiently small fixed \(\epsilon\). The main term per pair is \(2N/(ps\,G(R))\). Using \(G(R)\sim\log R\) and the factorial reciprocal-prime estimate gives
\[
 \limsup_{N\to\infty}\frac{2 F_N^{\,s\le N^{11/20}}\log U}{N}
 \le 360\log^2(11/10).
\]
Indeed the ordered distinct source mass tends to at most \(\tfrac12\log^2(11/10)\), since the squared reciprocal diagonal tends to zero. This is a paper bound for the specified sector. At balanced \(P,S\asymp N^{2/3}\) the first term instead costs \(N^{10/9}\) before the support expansion. A narrow cube corner can be bounded by a separate singleton argument, but the above pair estimate does not pay for the full complement of its sector. The global \(8.70\) bound on the original debit remains the strongest established here. [Reciprocal prime mass](BlockEstimate.md) · [Prior species estimate](PointwiseTail.md)

For the smooth comparison only, use \(s,t,2-s-t\) as log coordinates on the ordered factor simplex. The kernel-style primitive \((\log t-\log(2-s-t))/(2-s)\) differentiates to \(1/[t(2-s-t)]\). Its endpoints \(s\) and \((2-s)/2\) give \(\log((2-2s)/s)/(2-s)\). With unit log-prime density on all three coordinates, the normalized \(2F_N\) model is
\[
 4\int_1^2\frac{\log u}{1+u}\,du
\]
by \(u=2/s-2\). The receipts enclose this smooth model by directed rectangles. The exact residual on a physical clip is retained through the rational Abel formula. For exact-minus-model prefix sums \(B_k=\sum_{i<k}(a_i-m_i)\), it is \(B_n g_n-\sum_{k<n}B_{k+1}(g_{k+1}-g_k)\). Bounds for that prefix error are required to transport any smooth coefficient to the physical prime count. [Derivative](PhaseTwoSmooth.lean) · [Discrete Abel residual](PhaseTwoGeometry.lean) · [Model enclosure](receipt_phase_two_shells.json)

## Cube cutoff trade-off

The exact cutoff is \(b=\lfloor\sqrt[3]U\rfloor\), so \(U<(b+1)^3\). Using \(\lfloor N^{2/3}\rfloor\) admits \(343=7^3\) on \(I_{18}=(324,360]\). By the all-\(k\) residual theorem, the raised head leaves only \(\Omega=1\) and \(\Omega=2\). Native Omega assigns these \(i\) and \(-1\); Lean proves that the survivor cardinality equals the prime count plus the full semiprime debit \(S_b\). Its semiprimes have
\[
 b<p\le N<q,\qquad L<pq\le U .
\]
The proposed \(q>N^{9/8}\) rail is a strict part of the band. There \(p\le U/q<N^{7/8}(1+2/N)\) and \(q\le U/(b+1)\). The complementary medium rail \(N<q\le N^{9/8}\) belongs in the ordinary composite count. The signed crest sum can discard a medium contribution only after bounding it as a signed sum. [Exact rotor and debit](PhaseTwoSpecies.lean)

The Buchstab transfer from \(z\) to \(b\) removes each row with \(z<\operatorname{LPF}(x)\le b\) once. Write \(S_z\) for the old semiprimes and \(C\) for the old cubes. The removed count is \(S_z-S_b+C+R_N+F_N\). Removing their old source incidences subtracts \(S_z-S_b+C+2R_N+3F_N\) from the old debit. The old net margin is \(P_N-R_N-2F_N-Q_N\); the raised-head difference is \(P_N\). This accounts for the recovered \(R_N+2F_N+Q_N\) without losing a prime. The raised head still needs a strict cardinality surplus over \(S_b\).

| \(N\) | Removed addresses | Medium \(P\)-2 | Late \(P\)-2 | Retained primes |
|---:|---:|---:|---:|---:|
| 1,000 | 66 | 27 | 64 | 152 |
| 4,000 | 249 | 115 | 208 | 465 |
| 14,400 | 773 | 363 | 664 | 1,513 |
| 48,925 | 2,509 | 1,117 | 1,964 | 4,515 |
| 100,000 | 4,692 | 2,159 | 3,754 | 8,668 |

The same quotient envelope gives a paper comparison for \(S_b\). Choose terminal support \(R=\lfloor N^{1/25}\rfloor\). For each union modulus \(e\le R^2\), apply Li's equations (13), (16) and (17) with \(x=Z/e\) to the prime first source on clipped dyadic ranges between \(b\) and \(N\). These ranges are inside \(D<x^{2/3}\). The largest of the four exponents before \(N^\epsilon\) is \(11/12\), from \(x^{1/6}D^{7/12}\). Adding the support price \(2/25\) leaves \(299/300<1\). The main term is \(2N\sum_{b<p\le N}1/p\,/G(R)\), so
\[
 \limsup_{N\to\infty}\frac{S_b\log U}{N}\le100\log(3/2).
\]
The measured full raised debit on these shells is below \(1.366\) in those units. The upper coefficient \(100\log(3/2)\) is far larger. The exact cutoff simplifies the species but the resulting bilinear bound is too expensive for a comparison with the current drift. Keeping the original head has the sharper established pointwise debit estimate. A direct factorial projection also offers a prime-only receiver, described in the companion note. [Li, equations (13), (16) and (17)](https://arxiv.org/pdf/2308.16301) · [Exact counts and normalized charges](receipt_phase_two_shells.json) · [Factorial projection](PhaseTwoWaves.md)

## Higher moments after the head clear

On the open shell the exact fourth-root cutoff is \(\lfloor U^{1/4}\rfloor=\lfloor\sqrt N\rfloor\). The successive squares bound \(z^4\le U<(N+1)^2\le(z+1)^4\). Clearing every source through \(z\) gives \(\Omega\le3\). After additionally removing every row with a Newtonian hit at depth at least two, the survivors are squarefree primes, semiprimes and triprimes. To retain the rows for accounting, use the distinct source count \(\omega\) together with \(\Omega\) and the full depth profile.

| Exponent profile | \(\tau\) | \((\tau-2)(\tau-4)\) | \((2^\omega-2)(2^\omega-4)\) |
|---|---:|---:|---:|
| \(p\) | 2 | 0 | 0 |
| \(pq\) | 4 | 0 | 0 |
| \(p^2\) | 3 | −1 | 0 |
| \(p^3\) | 4 | 0 | 0 |
| \(p^2q\) | 6 | 8 | 0 |
| \(pqr\) | 8 | 24 | 24 |

The \(p^2\) case is excluded by the open shell. Here different letters denote distinct primes. The original head-clear carrier has ordinary moment \(24F_N+8R_N\), and its **unitary-divisor moment is exactly \(24F_N\)**. A unitary divisor assigns the entire depth of each source to one of the two factors. Thus its count is \(2^\omega\). The square of that count assigns each source to one of the four membership possibilities of an ordered pair of unitary divisors. The signed polynomial removes the one- and two-source cases rowwise. Under \(\Omega\le3\), \(\omega=3\) forces all depths to be one. Lean checks the support bound and the moment-cardinality identity for every finite head-clear subset of the shell. The moment measures \(F_N\) exactly and still needs an upper estimate if used in the net margin. [Lean moment identity](PhaseTwoSpecies.lean) · [PrimeEX distinct support](../../Topologies/Domains/ExactExponentDomains_PrimeEx.lean) · [Moment replay](receipt_phase_two_shells.json)

For a monic polynomial with all \(k\) roots positive integers \(\ge2\), the constant term \((-1)^kn\) is equivalent to writing \(n\) as the product of those roots. Such a split exists precisely when \(\Omega(n)\ge k\), since prime factors can be grouped and each nonunit group consumes at least one prime with multiplicity. To select \(F_N\) in the cubic family, require the three distinct prime roots \(p<s<q\), or use the unitary moment with the fourth-root cap. Repeated roots are legitimate degree-three factorizations.

For odd \(n\), roots of \(u^2\equiv1\pmod n\) have two choices on each distinct prime-power rail. This counts \(2^\omega\) choices on the common physical modulus. A prime power carries the same two choices as a prime. A root beyond \(\pm1\) of this quadratic certifies compositeness. A higher-degree root has a different criterion, since \(2^3\equiv1\pmod7\) with \(7\) prime.

For the Gaussian norm, \(r_2(n)/4=\prod_{p\equiv1\ (4)}(v_p(n)+1)\) when all inert-prime depths are even, and zero otherwise. The product counts assignments of split depth between a Gaussian prime and its conjugate, with four unit rotations for the resulting factor. For odd squarefree norms with all sources split, there are \(2^{\omega-1}\) inequivalent unordered nonnegative pairs once conjugation is included. At \(N=1{,}000\) the replay finds four such pairs for \(1{,}001{,}753=41\cdot53\cdot461\), and zero for \(1{,}000{,}073=37\cdot151\cdot179\). Both are valid triprime witnesses. The Gaussian read sees 234 of the 2,116 squarefree triprimes across the five shells. The integer MUR and unitary moments retain the inert cases as well. [Gaussian split and inert source conventions](../../RiemannHypothesis/Research/ImaginaryPrimePulseGeneratorBridge.lean) · [Norm examples](receipt_phase_two_shells.json)
