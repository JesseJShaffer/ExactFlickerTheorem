# Batch 19 arithmetic identities and proof boundaries

The ordinary tower is indexed by \(k=0,1,\ldots\), with \(x=2\pi/\sqrt D\). All conductors in the real-axis census are absolute values of negative fundamental discriminants. The symbols \(L\), \(F_k\), \(G\), and \(W\) below denote a real-axis value, a suffix kernel, an overlap Gram matrix, and a Weil form, respectively.

## Tier A — universal identities

### Ordinary tower, scalar ladder and its asymptotic

Set \(F_0(x)=\operatorname{erfc}(\sqrt x)\) and \(F_{k+1}(x)=\int_0^\infty F_k(xe^u)\,du\). For \(V=\log U\), \(U\sim\mathrm{Gamma}(1/2,1)\), \(A=-\log x\), Fubini gives
\[
 F_k(x)=\frac1{k!}\mathbb E[(A+V)_+^k]\quad(k\ge1),\qquad F_0(x)=\Pr(V\ge-A).
\]
The ordinary coefficient \(r=1*\chi\) is nonnegative. At a split, inert or ramified prime its value at \(p^e\) is respectively \(e+1, [2\mid e],1\). The corresponding #023/#024 square-absorbed coefficient is \(2,0,[e=1]\) for \(e\ge1\). The first non-inert prime \(P\) includes ramification. Thus below \(P\), ordinary \(r\) survives on squares and PX survives at 1. With the actual class number \(h\) and unit number \(w\),
\[
 M_{o,k}(1)=2^{k+1}h-\frac{wD^{1/4}}{\sqrt2}\sum_{n\ge1}\frac{r(n)}{\sqrt n}F_k(nx).
\]
The ratio \(F_{m+2}/F_m\) is strictly decreasing in \(x\) for \(m\ge1\). Indeed the inverse hazard of \(f(y)=F_0(e^y)\) is \(\int_0^\infty \exp(t/2-e^y(e^t-1))dt\), strictly decreasing in \(y\). In the probability law with density proportional to \(t^{m-1}f(y+t)\), increasing \(y\) tilts by a decreasing likelihood ratio. This strictly reduces the expectation of \(t^2/[m(m+1)]\), which is the stated ratio. Its endpoint limits are infinity and zero, by the gamma formula at \(x\downarrow0\) and the translated tail bound \(F_0(xe^t)/F_0(x)\le e^{-xt}\) at \(x\to\infty\). Hence \(F_{m+2}=4F_m\) has one root \(x_m\). When \(x_D\ge x_m\), positivity of the suffix integral transports \(F_{k+2}\le4F_k\) on the whole ray for all \(k\ge m\). Termwise positive summation gives \(M_{o,k+2}/2^{k+2}\ge M_{o,k}/2^k\). [GRH48a](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean) · [Prior point-to-ray argument](../Codex_GapPlacement_Batch18/ARITHMETIC_IDENTITIES_Batch18.md)

**The crossing has an Euler-constant shift.** Put \(b_m=2\sqrt{(m+1)(m+2)}\). For a fixed real \(s\), evaluate the crossing equation at \(A=b_m+s\). Tilt the law of \(V\) by \((1+V/A)_+^m\). Its first two moments converge to those of \(\log U\) under the tilt \(U^{1/2}\), namely the logarithm of a unit exponential variable. For dominated convergence, the tilting weight is at most 1 on the negative half-line; on the positive half-line it is bounded by \(e^V\) for all sufficiently large \(m\). Both envelopes are integrable against \(1+V^2\). The tilted mean therefore tends to \(\Gamma'(1)=-\gamma\). In this law the sign of \(F_{m+2}-4F_m\) is the sign of
\[
 A^2-b_m^2+2A\,\mathbb E_m V+\mathbb E_m V^2.
\]
After division by \(2A\) this tends to \(s-\gamma\). Testing \(s=\gamma\pm\varepsilon\) and using uniqueness yields
\[
 -\log x_m=b_m+\gamma+o(1),\qquad x_m\sim e^{-\gamma}e^{-b_m},\qquad
 D_{\max}(m)\sim4\pi^2 e^{2\gamma} e^{2b_m}.
\]
In particular \(D_{\max}(m+2)/D_{\max}(m)\to e^8\). This is exponential growth in order. The ratio to the proposed approximation for \(x_m\) tends to \(e^{-\gamma}\). [Crossing enclosures](t3_ladder.json)

### Small-\(L_1\) boundary and collar

For a specified nonnegative coefficient sequence \(a\) set
\[
 L^*_{a,k}(D)=c_a\sqrt{x}\sum_{n\ge1}\frac{a(n)}{\sqrt n}\frac{F_k(nx)}{2^k},
 \quad c_o=\sqrt\pi/2,\quad c_{\rm PX}=\zeta(2)c_o.
\]
The sign of the normalized endpoint is the sign of \(L-L^*_{a,k}\). For \(a=r\), the normalization is \(M_{o,k}/(2^{k+1}h)=1-L^*_{r,k}/L\). Stress runs express the additive margin \(L-L^*\). For each fixed \(D,L>0\) and the tested Euler media, the divisor majorant at \(\delta=1\) gives \(L^*_{a,k}\le c_a\zeta(3/2)^2/(e\sqrt{x}\,2^k)\). Thus sufficiently high orders pass at every fixed input. The actual minimum and any later dip depend on the placed coefficients. Applying \(\int_0^\infty e^{t/2}\,\cdot\,dt\) to the suffix kernels gives
\[
 J_0(y)=2\{e^{-y}/\sqrt{\pi y}-F_0(y)\},\qquad J_{k+1}=2(J_k-F_{k+1}).
\]
The mass column for label \(a\) records bounds on \(c_a\sqrt x\sum_n a(n)J_k(nx)/(2^k\sqrt n)\), in billionths. In this normalization each recurrence step subtracts twice the normalized \(F_{k+1}\) term. The discrete kernel uses the same \(n\), cutoff, power depths, and \(L\) in its ordinary and absorbed comparisons. [Stress columns](t3_stress.json) · [Lean Tonelli and Abel gates](../../RiemannHypothesis/Research/PrimeExMonotoneCollarContinuationAndAbelGate.lean)

### Whitened Toeplitz forms and conditional decay

For the compact real generator \(\phi\), set \(f=\phi(\cdot-h)-2\cosh(h/2)\phi+\phi(\cdot+h)\). Its exponential moments at \(\pm1/2\) vanish. Write \(g_j=\langle f,f(\cdot-j\Delta t)\rangle\); \(W_j\) is the signed explicit-formula entry on the same translation. For \(P_v(z)=\sum_{i=0}^{M-1}v_i z^i\), the Toeplitz quotients are obtained by integrating \(|P_v|^2\) against the corresponding trigonometric polynomials. Thus \(\mu_M=\sup\{t: W_M-tG_M\succeq0\}\) for positive definite \(G_M\). Both \(\mu_M\) and the raw minimum are nonincreasing for nested coordinate spans. For finite columns \(a_j\), the cosine polynomial is \(a_0+2\sum_{j=1}^{M-1}a_j T_j(u)\), \(u=\cos\theta\). When the Gram polynomial is positive the exact infimum of \(A/B\) is attained at an endpoint or a real root of \(A'B-AB'\) in \([-1,1]\). For a sign-changing denominator, a nonzero numerator at a simple or sign-changing zero gives infimum \(-\infty\) when both sides are admitted. The #085 Cayley coordinate \(z=(1+it)/(1-it)\), together with \(z=-1\), covers the same circle. [Gram and Weil columns](t3_weil_columns.json) · [Compact filter owner](../../RiemannHypothesis/Research/HyperbolicPoleFilterCompactWeilEngine.lean)

**An atomic measure gives a quantitative obstruction to a uniform whitened floor.** Suppose the full sampled Gram symbol is at least \(g_*>0\) and the full Weil form is represented by a finite positive atomic measure \(\nu=\sum_\rho w_\rho\delta_{\theta_\rho}\). Kill any \(J<M\) atoms by imposing \(P_v(e^{i\theta_\rho})=0\). The subspace has dimension at least \(M-J\). The trace of the remaining positive matrix on that subspace is at most its full trace \(M\sum_{\rm tail}w_\rho\). Since \(v^*G_Mv\ge g_*\|v\|^2\),
\[
 0\le\mu_M\le \frac{M}{(M-J)g_*}\sum_{\rm tail}w_\rho.
\]
Increasing \(J\) to infinity with \(J\le M/2\) proves \(\mu_M\to0\). This linear-algebra implication is unconditional under the displayed representation hypothesis.

For a particular L-function satisfying RH, the pole-killed explicit formula supplies exactly this representation, with phases \(\gamma\Delta t\bmod 2\pi\) and weights \(|\widehat f(\gamma)|^2\) at the zero ordinates, counted with multiplicity in the explicit-formula normalization. For the generators here, \(|\widehat f(t)|\ll_f(1+|t|)^{-s}\) with \(s=2\) for the tent and Sonine, \(s=3\) for Hann and \(s=4\) for the cubic spline. This follows by piecewise integration by parts up to the first derivative with jumps; the fixed translate filter has bounded Fourier multiplier. The zero-count upper bound \(N_Q(T)\ll T\log(Q(T+2))\) and partial summation give tail mass \(O_f(T^{1-2s}\log(Q(T+2)))\). For fixed \(Q,\Delta t,f\), take \(T\) a sufficiently small multiple of \(M/\log(Q(M+2))\), so at most \(M/2\) atoms are removed. Hence, **conditional on RH for that L-function**,
\[
 \mu_M\ll_{Q,f,\Delta t} M^{1-2s}\log^{2s}(Q(M+2)).
\]
This is a one-sided decay envelope. Locations and weights of the zero ordinates govern sharper rates. All 13 sampled Gram symbols have certified \(g_*>0\) independently of RH. [Gram floors and measured doubling exponents](t3_spectral_laws.json) · [Explicit formula](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf) · [Zero-count estimate](https://arxiv.org/abs/2005.02989)

### Goldbach releases, mirrored physical placement and the two predictive reserves

Fix the clipped odd lower carrier; old and new upper coordinates are \(u=E-a\), \(u'=E+d-a\). A prime row has both primality indicators equal to 1. The midpoint/radius representation preserves the neutral difference of squares \(a(E-a)=(E/2)^2-(a-E/2)^2\). Quotient and residue coordinates on anchor \(A\) include the upper-arm borrow. For a pulse \(p^e\mid u\), \(g=(A,p^e)\), the reduced phase increment for a compatible \(+6\) transport satisfies \((A/g)\Delta\equiv6/g\bmod(p^e/g)\). At \(18!\), computing \((b+kT)/m\) in signed 64-bit arithmetic can overflow. The exact update \(k\lfloor T/m\rfloor+(b+k(T\bmod m))/m\) avoids that intermediate product. Both arm signs and ordered species are retained at each physical copy.

With \(H=W_0-K\), \(W_1=H-B+R+J\) on the overlapping ratchet. For any \(d\), \(\gcd(u,u')=\gcd(u,d)\); for \(d=2\) it equals 1 on odd addresses. This removes inherited prime divisors. It gives no primality guarantee on an individual new arm. A potential release bank consists of common lower primes with old composite upper arm and \(\gcd(u,d)=1\). If new upper endpoints exceed the prime divisors of \(d\), this bank contains every release. Its **exact** release count is its size minus its distinct new upper LPF strikes. Predictively, for either the old-stock bank or the release bank \(\mathcal B\), remove small source hits through \(y\) once, then bound each remaining LPF by its clipped permitted quotients, bucketed by old donor tile and residue. Thus
\[
  \#\operatorname{survivors}(\mathcal B)\ge
   \max\{0,|\mathcal B|-b_{\le y}(\mathcal B)-\sum_{p>y}U_p(\mathcal B)\}.
\]
A sharper bound retains the physical copy of each offer. In bucket \(b\), let \(h_b\) count the stock left after the head and let \(v_b\) count distinct addresses offered by at least one tail source. A true tail loss belongs to both sets, so
\[
 B_{\mathrm{tail}}\le U_*=\sum_b\min(h_b,v_b)\le \sum_{p>y}U_p.
\]
Only the head-clear *count* in each bucket enters the final comparison. The bucket in this batch is a 240-unit physical tile together with the odd donor residue modulo 30. If a tail LPF \(p>y\ge13\) owns \(p q\), its cofactor \(q\ge p\) has no smaller prime divisor than \(p\). Thus excluding cofactors with a divisor among \(3,5,7,11,13\) preserves the LPF hit. For the recorded shifts, an old upper prime exceeds every prime divisor of the shift. The release bank is coprime to the shift by construction. Both banks therefore permit omission of sources dividing the shift. On other windows with prime self-hits at a shift divisor, check that row separately. [Exact quotient and tile computation](b19_caps.cpp)

For the release bank this gives a prospective lower bound on \(R\). The same input rule can be evaluated before deciding whether the old bank is exhausted. The tensor distinguishes retained, blocked, released, neither, old crossing and new crossing cells. The cardinal vector is \((n,l,u,l-w,n-l-u+w,w)\); the chiral mass retains \(\chi_4(a)\chi_4(E+d-a)/[a(E+d-a)]^2\). The exact square exclusions on the three paired mod-12 families use the prior \(M_N=4W_N\) ladder including \(T-2S+J_s\) on its full symmetric unit carrier. [Transition balances, tensors and two cap tests](t4.json) · [Bilateral square-ladder implementation](../Codex_GapPlacement_Batch16/t4gen.py)

### Shared-phase twins and the whole square shell

For a proper shared prime \(p\) of two conductors, choose the stride \(m=\operatorname{lcm}(D_1/p,D_2/p)\) with \(D_i/(D_i,m)=p\). For joint phase \(j\bmod p\), align both channels at the same physical residue \(mj\bmod p\) and freeze their complementary residues. A common permutation of the \(p\) phases preserves moments and the zero origin. Take the *union* on physical addresses before counting. Write \(s=\sum X_j,t=\sum X_j^2,V=pt-s^2\), and \(L\) for composite losses at origin. Then the minimum is at least
\[
 f=\max(0,\lceil(s-\sqrt{(p-1)V})/p\rceil).
\]
The strictly positive surplus test is exactly \(s>pL\) and \((s-pL)^2>(p-1)V\). This retains disjoint physical losses; the component signs cannot be multiplied as independent samples. The \(q^2\le a,\ a+2<q^3\) guard eliminates higher species on a \((-1,-1)\)-live pair by square onset and the character of a square. [R17](../../TwinPrimes/Research/Batch17TwinParentRefinementAndSubperiodGate4.lean)

On an open physical square shell let \(z\) be the fourth-root head cutoff and \(c=\lfloor U^{1/3}\rfloor\), \(U=(S+1)^2-1\). After the head, \(A(n),B(n)\) count distinct divisors in the middle \((z,c]\) and high \((c,S]\) prime bands. A prime self-header survives. On these shells \(S^2\ge(c-1)c^2\) and \(U<(z+1)^4\). A rough number has at most three prime factors counted with multiplicity. If two distinct middle sources occur, their product exceeds \(\sqrt U\), the remaining factor is below \(\sqrt n\), and it must exceed \(c\) since otherwise \(n\le(c-1)c^2\). If two distinct high sources occur, their product is at most \(S^2<n\); the third factor must be middle because \(n<(c+1)^3\). Consequently on the guarded shell
\[
 1_{\rm prime}=(1-A)(1-B),\qquad \pi_{\rm shell}=T-\sum A-\sum B+\sum AB.
\]
For the support formulation use \(T-|\operatorname{supp}A|-|\operatorname{supp}B|+|\operatorname{supp}AB|\). For a nonnegative integer fiber of mass \(Q\), second moment \(L\), maximum \(b>0\), its support has the #150-style rational pincer
\[
 s_-=\max(\lceil Q^2/L\rceil,\lceil Q/b\rceil,Q-\lfloor(L-Q)/2\rfloor),\quad
 s_+=Q-\lceil(L-Q)/b\rceil .
\]
Zero mass has zero support. If \(b\le2\) the collision count is exact, giving \(s_-=s_+\). The lower prime count \(T-s_+(A)-s_+(B)+s_-(AB)\) concerns the actual integers \(n\) in the shell. The whole-shell Burau program independently computes \(V_A(j)=\min_{i<j}\{V_A(i)+\min(T,\sum_{i<t\le j}r_t)\,2\lfloor D_{A,j}/2\rfloor\lceil D_{A,j}/2\rceil\}\) from physical LPF stage charges and head-ranked clipped tiles. Distinct prime contributors obey the product of the smallest eligible distinct primes; a depth \(e\) requires \(p^e\le n\). None of these statements identifies a prime cofactor of a composite with a shell prime. [G2.55](../../Goldbach/Research/PairedContinuation/Batch17LegendreMomentPincerAndGoldbachCRTLadder.lean) · [Whole-shell sieve](b19_shell.cpp)

## Tier B — sufficient bounds and failure boundaries

- **RH-GUARD-29.** At fixed \(D,L>0\), infinitely late endpoint failures are ruled out by the \(2^{-k}\) bound. Uniformity over moving \(D\) is different. In an all-split positive Euler medium, for each fixed \(k\) the terms \(x^{-1}\le n\le2x^{-1}\) already give \(L^*_{k}\gg_k1\) for small \(x\), since \(F_k(2)>0\). Thus either stipulated \(L(D)\to0\) permits a model failure at any prescribed order by choosing \(D\) sufficiently large. In an all-inert medium the ordinary coefficients are precisely the squares. For fixed \(k\), monotone sum-integral comparison of \(F_k(xj^2)/j\) gives leading term \((\log(1/x))^{k+1}/[2(k+1)!]\) in the debit before multiplication by \(c_o\sqrt{x}/2^k\). This follows by \(t=\log(1/(xj^2))\) and the gamma moment formula; the first summand is one log order smaller. Actual ordinary characters have at least this square debit. For a hypothetical \(L=D^{-\epsilon}\), the square contribution alone dominates when \(\epsilon\ge1/4\); for \(\epsilon<1/4\) it does not force a dip. A model with prescribed small \(L\) and prescribed local split symbols needs a separate realization theorem to describe actual characters. In particular Siegel's ineffective lower bound with exponent \(\epsilon/2\) precludes \(L=D^{-\epsilon}\) on an infinite sequence of actual primitive characters for fixed \(\epsilon>0\). [Stress experiment](t3_stress.json) · [Siegel bound](https://terrytao.wordpress.com/2009/09/24/the-prime-number-theorem-in-arithmetic-progressions-and-dueling-conspiracies/)
- **RH-GUARD-25.** For pole-filtered translates the tail vanishes if \(\log H\ge(M-1)|\Delta t|+2h+w\). Otherwise the transfer \(\mu_{\rm full}\ge\mu_{\rm head}-C_H/\lambda_{\min}(G)\) can be weak. Use the full signed continuation whenever it improves the bound. GRH8 splits prime powers by depth; at an atom of depth \(e\) the \(k\)-free coefficient \(1-k[k\mid e]\) plus its correction equals one. The mirrored Model-B readout is a signed projection and still needs its complementary column. Ordinary scalar eigenvalues depend on basis normalization; whitening preserves the inner product of the original generator. A positive all-dimension Gram floor coexists with a vanishing conditional Weil floor.
- **Goldbach.** The per-source estimate gives an all-rung old-stock certificate if \(H>0\) and \(b_{\le y}+\sum U_p<H\) on each physical aperture. For a uniform relative margin one needs \(\inf_N(1-b_{\le y}/H-\sum U_p/H)>0\) on the chosen track. The per-rung bound can hold even when its relative margin tends to zero. If \(H=B\), apply the release-bank inequality or exhibit an entrant. For the per-source estimate the cube cutoff can give zero release credit. The distinct-offer bound gives a strictly positive cube-cutoff floor on every recorded exhaustion. In general, if the head leaves at least \(\epsilon H\) and \(U_*\le(1-\delta)(H-b_{\le y})\), with \(\epsilon,\delta>0\) fixed across the rungs, the relative retained margin is at least \(\delta\epsilon\). The same implication applies with release-bank size in place of \(H\). Divisibility by the factorial, primorial or k-orial extinguishes only its own sources. Each comparison preserves its clipping and the opposite-arm offsets.
- **Twin scaling.** For \(N=N_q\), proposed exponent \(\eta\) and constant \(c>0\), the finite minimum sufficient \(c\) is \(\max_q V_q/(p_q^2N_q^{2-2\eta})\). At fixed \(c=1\) the greatest allowed exponent at one input is \(1-\log(V/p^2)/(2\log N)\) if \(V>0\). For unbounded \(q\) one needs compatible constants and a bound on the actual loss: for example \(\mathbb EX-L\ge\epsilon N,\ \operatorname{Var}X\le cN^{2-2\eta},\ p-1\le HN^{2\eta},\ cH<\epsilon^2\). A single fitted exponent does not follow from ten \(q\)'s. Optimality here ranges over all eligible pairs in the recorded 73-conductor library.
- **LEG-GUARD-05 / G6.** Exact pincer support can equal the prime count after the H1 marginal and overlap moments are measured. A general positive lower bound still requires the strict inequality on those three placed supports for every remaining shell. The anchor DP computes its own costs conditional on its physical stage data. Its minimizing anchor alone supplies no uniform positive reserve.

## Tier C — finite certificates and replay

- **Ladder.** The crossing routine uses directed MPFR tail probabilities on a grid for \(V\). It bounds both positive-part moments using their bin endpoints, includes the left residual and charges a right tail below \(2^{-170}A^k\). For \(A\ge k,\ V>5\), \((1+V/A)^k\le e^V\); the remaining gamma integral is bounded by \(\int_{\exp 5}^\infty e^{-7u/8}du\). This yields two certified signs bounding each root. [Crossings](t3_ladder.json)
- **Portable boundary data.** At \(z=i/H\), with \(H=16384\) or its recorded refinement, the verifier rebuilds \(\operatorname{erfc}(z)\) by rational Gaussian rectangles. A Machin alternating-series bracket encloses \(\pi\). Rational Taylor polynomials of degrees 3 and 4 enclose the Gaussian step multipliers. The suffix integral has rectangle weights bounded by \(2/(i+1)\) and \(2/i\); the tails at \(z=8\) fit in one fixed-point unit. Since \(Nx\ge40\), \(r(n)/\sqrt n\le2\), the omitted ordinary debit is at most \(2(1+1/x)2^{-56}\). Per-row sums, tails, algebraic multipliers, degree, margin and coverage are integers. A second implementation checks class numbers through reduced forms and recomputes each ordinary coefficient via its local factorization. The export covers 3,043 discriminants through 10,000 and 70 selected champions, 3,112 distinct rows in total. [Certificate](t3_lean_cert.json) · [Standalone verifier](verify_cert19.py)
- **Extended census.** Conductor-block envelopes use nonnegative coefficients, then exact Kronecker divisor columns and the local conductor for the points requiring refinement. The 12,158,542 additional conductors produce 57,060 order-zero refinements and no order-two refinements. Their smallest refined lower bound is \(0.000004831\). Full-range coverage includes the hash-checked Batch 18 census. [Block and point records](t3_census.json)
- **Weil.** Measure all horizon heads and the signed full form on the same generators. Integer fraction-free Durbin tests certify interval pencil shifts. For a binding direction, a positive diagonal weighting \(b_i\) bounds the adverse entry perturbation by the diagonal \(\sum_j\rho_{ij}b_j/b_i\), using \(2|u_i u_j|\le u_i^2b_j/b_i+u_j^2b_i/b_j\). Exact integer pivots certify the shifted matrix. Symbol infima use directed cosine nodes, with binary rounding allowance and the second-derivative interpolation remainder over each entire arc. A ratio-pole report verifies a sign change and a nonzero numerator there. [Spectra and all five horizon comparisons](t3_weil.json)
- **Goldbach.** The 34 original \(+2\) and two \(+24\) exhaustions have positive release floors. The additional \(18!\) rung includes all six even rails and both apertures. Signed Catalan masses retain both signs; integer lower and upper sums are in units of \(10^{-60}\). On each shift the cap is calculated from the appropriate old donor bitmap and compared afterward with actual new LPF owners. [Physical ledgers](t4.json)
- **Twins and Legendre.** Twin phases use only true proper shared-factor periods and a bit per physical address. All four Legendre shells were scanned through their actual square-root cutoff with integer square origins including \(10^{20}\), five anchor positions, support moments and explicit prime witnesses. Output receipts and the final audit distinguish empirical coverage from the above general implications. [Twin portfolios](t2.json) · [Whole shells](t1.json) · [Audit](batch19_audit.json)

