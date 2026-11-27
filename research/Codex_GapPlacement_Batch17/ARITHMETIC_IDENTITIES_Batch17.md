# Batch 17 arithmetic identities and scope

A refers to a symbolic identity on the stated domain. B gives a parameter-dependent sufficient condition or an exact boundary. C gives a replayable instance. Each finite interval in the analytic payload records outward-rounded integer endpoints in units of \(10^{-9}\), unless the field explicitly specifies a different scale. These derivations accompany Python certificates. The consuming Lean declarations were inspected in source.

## T3 · Ordinary Epstein gate, half-line collar and the real interval

**A.** Write \(x_D=2\pi/\sqrt D,\ x=x_De^t,\ \alpha=\sigma-1/2,\ \beta=1-\sigma\). For a negative fundamental discriminant \(-D<-4\), \(h=h(-D)\), \(L_1=\pi h/\sqrt D\). With other unit counts \(w_D\), use \(2\pi h/(w_D\sqrt D)\). Let \(r=1*\chi\) and \(r_{\rm PX}(n)=\sum_{b^2\mid n}\mu(b)r(n/b^2)\). On split, inert and ramified prime powers the ordinary values are respectively \(e+1,\ [2\mid e],\ 1\). Applying the square Möbius convolution gives, for \(e\ge1\), respectively \(2,\ 0,\ [e=1]\). Multiplicativity therefore gives \(0\le r_{\rm PX}\le r\le\tau\).

For each channel \(j\), set \(c_o=\sqrt\pi/2,\ c_p=\zeta(2)c_o,\ \ell_o=2h,\ \ell_p=2h/\zeta(2)\). Let \(E_0(y)=\operatorname{erfc}(y)\) and \(E_{k+1}(\sqrt x)=\int_0^\infty E_k(\sqrt{x e^u})\,du\). The tower of index \(k\) (order \(k+1\) in the prompt) has the representation
\[
 B_{j,k}(t)=\frac{c_j\sqrt{x}}{L_1\,2^k}\sum_{n\ge1}\frac{r_j(n)}{\sqrt n}E_k(\sqrt{nx}),\qquad
 M_{j,k}(e^{-t})=\ell_j2^k e^{-t/2}(1-B_{j,k}(t)).
\]
Let \(I_j=\int_0^\infty e^{\alpha t}M_{j,k}(e^{-t})dt\) and \(A_j=\beta I_j/(\ell_j2^k)\). Then \(A_j=1-\beta\int_0^\infty e^{-\beta t}B_{j,k}(t)dt\). Moving a shifted half-line integral back to its origin leaves the interval \(0<t<2\log b\). The resulting collar is \(C=I_o/\zeta(2\sigma)-I_p\). For \(A_p\ne0\),
\[
 \frac C{I_p}=\frac{\zeta(2)}{\zeta(2\sigma)}\frac{A_o}{A_p}-1,\qquad
 \frac{|C|}{I_p}=\operatorname{sgn}(A_p)\left|\frac C{I_p}\right|.
\]
A negative denominator gives a negative value in the second formula. A denominator enclosure containing zero carries a null ratio in the payload. See the [tower and half-line theorem](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean).

**B. Optimized depth and collar decay.** For every \(\delta>1/2\) define
\[
 U_{j,k}(\delta)=\frac{c_j}{L_1}(\delta/e)^\delta
 \zeta(\delta+1/2)^2 x_D^{1/2-\delta}(2\delta)^{-k}.
\]
Since \(\operatorname{erfc}(\sqrt y)\le e^{-y}\le(\delta/e)^\delta y^{-\delta}\), each suffix integration divides this power bound by \(\delta\). Summing \(\tau(n)n^{-(\delta+1/2)}\) gives \(B_{j,k}(t)\le U_{j,k}(\delta)e^{-(\delta-1/2)t}\). Thus \(\inf_\delta U_{j,k}<1\) suffices for strict positivity of this order on \(0<v\le1\). The least \(k\ge0\) satisfying that inequality defines a sufficient depth for any eligible \(D\). Equivalently take the least integer \(k\) for which some \(\delta\) satisfies \(k\log(2\delta)>\log U_{j,0}(\delta)\). The optimized ordinary depth is at most the PrimeEX one. The log majorant is strictly convex in \(\delta\), by \(1/\delta+k/\delta^2>0\) and log-convexity of the positive Dirichlet series for zeta. It diverges at both ends. Two certified outer evaluations above an interior value bracket its global minimizer. Interval ternary subdivision followed by evaluation of the entire remaining bracket certifies both sufficient orders and failure of this *majorant* at preceding orders.

For fixed \(1/2<\sigma<1\), set \(b=\zeta(2)/\zeta(2\sigma)\) and \(\epsilon_j=U_{j,k}\beta/(\beta+\delta-1/2)\). When \(\epsilon_p<1\),
\[
 \left|C/I_p-(b-1)\right|\le b(\epsilon_o+\epsilon_p)/(1-\epsilon_p).
\]
The limiting absolute ratio is \(1-b>0\). The error decays geometrically in \(k\) at any fixed \(\delta>1/2\). At fixed order as \(\sigma\uparrow1\) the ratio tends to zero. As \(\sigma\downarrow1/2\), the signed ratio tends to \(-1\) whenever the limiting \(I_p\) is nonzero.

There is also a whole-open-strip sign certificate. Under probabilities \(n^{-2}/\zeta(2)\), let \(\mu_*\le\mathbb E\log n\). Jensen gives \(b\le e^{-2\beta\mu_*}\). Concavity gives \(1-b\ge2\beta(1-e^{-\mu_*})\). Thus if \(\int B_{p,k}(t)dt<2(1-e^{-\mu_*})\), then \(A_p>b\), \(A_o\le1\), and \(C/I_p<0\) for every interior \(\sigma\). The code uses the first 1,024 terms for \(\mu_*\) and integrates the debit until \(t=8\). Beyond this point its exponential kernel envelope decays at least as \(e^{-(t-8)/2}\) since \(x_De^8\ge1\) on the tested conductors. For other \(D\) choose the split where \(x_De^t\ge1\), or integrate the power bound above.

The sign certificate propagates to **every later order**. Pull the factor \(\sqrt{x}\) through one suffix integral to obtain
\[
 B_{j,k+1}(t)=\tfrac12\int_0^\infty e^{-u/2} B_{j,k}(t+u)du,\qquad
 \int_0^\infty B_{j,k+1}(t)dt=\int_0^\infty (1-e^{-s/2})B_{j,k}(s)ds.
\]
Tonelli applies because the debit is nonnegative. Its total mass decreases and its supremum cannot increase. Consequently a single certified mass below the Jensen threshold at order \(k_0\) proves \(C_k/I_{p,k}<0\) for **all** \(k\ge k_0\) and **all** \(1/2<\sigma<1\) at that conductor. For an arbitrary eligible conductor a finite order always exists because \(U_{p,k}(\delta)/(\delta-1/2)\) bounds the total mass and tends to zero. The numerical result supplies a common start \(k_0=4\) for the 30 specified conductors. This continuation uses the tower recurrence and positivity; there is no extrapolation from the last computed order.

A single term supplies the opposite scope test. For \(v_0=x_D/y^2<1\), if \(L_1<c_j y E_k(y)/2^k\), the order is strictly negative at \(v_0\). This retains RH-GUARD-27 at arbitrary order. The actual ordinary real-zero gate needs \(M_{o,0}(1)>0\), all \(M_{o,2j}(1)\ge0\) through \(j=K\), and \(M_{o,2K+1}\ge0\) throughout \(0<v\le1\). A sufficiently deep tower bound supplies only the last condition. For primitive odd real quadratic \(\chi\) of negative fundamental discriminant the root number is \(+1\). Under the three gate conditions the theorem gives \(L(\sigma,\chi)>0\) on \([1/2,1)\). [Ordinary gate](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean#L559)

**A/B. Reflection and an independent route.** The actual Epstein involution is \(g(t)-g(-t)=C_D(e^{-t/2}-e^{t/2})\). The two-sided theorem assumes a continuous ordinary profile with bilateral \(K e^{-|t|/2}\) decay and its shifted Möbius transport on the whole line. Extend the positive-half ordinary profile \(f\) by \(F(t)=f(|t|)\), then *define* \(G(t)=\sum_b\mu(b)F(t+2\log b)/b\). This constructs a pair satisfying the transport and matching the original positive-half profiles. Weighted integration exchanges the sum since \(\sum b^{-2\sigma}<\infty\). It does not identify this constructed negative half with the analytic completion. Reflecting both observed halves separately fails the transform equality on the recorded \(D=163\) controls. The positive Dirichlet coefficients of \((\zeta(s)/\zeta(2s))L(s,\chi)\) act in the absolute-convergence half-plane. On the real strip the zeta factor itself is negative, by the alternating eta series. Positivity transmission by Perron across the pole would require an additional boundary argument. [Epstein involution](../../RiemannHypothesis/Research/EpsteinThetaInvolutionAndMellinBridge.lean#L343) · [Two-sided theorem](../../RiemannHypothesis/Research/CompletePrimeExIteratedCollarAndAdaptiveDepthEngine.lean#L315)

For a separate real-axis certificate, use \(A(t)=\sum_{n\le t}\chi(n)\) and \(L(s,\chi)/s=\int_1^\infty A(t)t^{-s-1}dt\). For an odd discriminant here \(A\) has period mean \(h\), checked by the integer character sum. Beyond a whole-period endpoint \(T\) the mean contributes \(hT^{-s}/s\). If \(B\) bounds the primitive of \(A-h\) on one period, integration by parts bounds the tail error by \(BT^{-s-1}\). On each finite bin integrate its mean exactly and charge the maximum absolute centered primitive times the decrease of \(t^{-s-1}\). To extend between \(s\)-nodes of spacing \(d\), linear interpolation has error at most \(d^2\int |A(t)|(\log t)^2t^{-3/2}dt/8\). This gives a general sufficient test without using a tower or the collar.

**C.** The complete conductor-by-order records contain point and continuum enclosures, the exact class-number numerator, all minimized upper-bound brackets, the gate pass list and the single-term thresholds. At \(D=462883,\ k=0\), \(A_p(5/8)<0<A_p(3/4)\). The lower bound for \(A_o\) stays positive on every intervening cell. Thus at least one denominator vanishes with nonzero numerator and the ratio is unbounded nearby. [Tower certificates](t3.json) · [Independent real-interval calculation](abel17.py)

## T3 · Compact Weil forms

**A.** In log coordinates choose an even generator \(\phi\) supported on \([-w/2,w/2]\). Use a tent (Fejér Fourier weight), a Hann window, or the Sonine-type algebraic window \((1-4x^2)_+\) at unit width. Form \(f(x)=\phi(x-h)-2\cosh(h/2)\phi(x)+\phi(x+h)\). Both \(\int f(x)e^{\pm x/2}dx\) vanish exactly. For any set of translates \(x_i\), the real symmetric test entries are \(g_{ij}(u)=[R(u-d)+R(u+d)]/2\) with \(d=x_i-x_j,\ R=f*\tilde f\). The support ends by \(|d|+2h+w\). In the runs \(h=w=1/b,\ b=1,4\). Filtering the generator after rescaling preserves the exact pole cancellation.

For real primitive character \(\chi\) of conductor \(Q\), or \(Q=1\) for zeta, put \(a=(1/2+\mathrm{parity})/2\). In the angular Fourier convention the full form is
\[
 g(0)[\log(Q/\pi)+\psi(a)]+2\int_0^\infty
  \frac{e^{-2au}(g(0)-g(u))}{1-e^{-2u}}du
 -2\sum_{n=p^e}\frac{\log p}{\sqrt n}\chi(p)^e g(\log n).
\]
This follows from the explicit formula by inserting the integral for \(\psi(a+it/2)-\psi(a)\). Smooth compact approximation gives the same form for these piecewise smooth generators: their autocorrelations have bounded second derivative, their pole filters are exact and their squared transforms decay at least as \(O((1+|t|)^{-4})\). The ramified terms are zero. At every exponent \(e\), \(\chi(p)^{2j}=\chi_0(p)\) for \(j\ge1\), and the split \((1-k[k\mid e])+k[k\mid e]=1\) restores the exact entry **before** an eigenvalue is taken. Positivity of a filtered matrix alone has a different meaning. [Primary explicit-formula reference, §3](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf) · [Implementation](compact17.py)

**B.** For every \(H\) let \(T_{ij}\) enclose the omitted prime-power contribution. Take \(C_H=\max_i\sum_j\sup|T_{ij}|\); \(C_H=0\) when \(\log H\) exceeds all supports. If \(\lambda_{\min}(M_H)> C_H\) the full form is positive on that span. If \(\lambda_{\min}(M_H)<-C_H\) the full form has a negative direction. For two translates \(\lambda_{\min}=M_{11}-|M_{12}|\). Both tests use the **same** full tail. The width, translation spacing \(\Delta t\), matrix size, conductor and lcm cutoff may all vary. Adding test functions changes the matrix and can change its smallest eigenvalue.

**C.** Unit-width unfiltered autocorrelations, for \(u\ge0\) up to 1, use \(1/3-2u^2+2u^3\) through \(1/2\) then \(2(1-u)^3/3\) for the tent, \((1-u)(2+\cos(2\pi u))/8+3\sin(2\pi u)/(16\pi)\) for Hann, and \(8(1-5u^2+5u^3-u^5)/15\) for Sonine. They follow by direct convolution over the support intersection. Cauchy–Schwarz gives \(|g''|\le\|f'\|_2^2\), \(|g'|\le\|f\|_2\|f'\|_2\). These bound both the origin cell in the gamma integral and the linear-interpolation remainder for \(2u e^{-u/2}g(u)\). The first-cell error uses \(1-e^{-2u}\ge2ue^{-2u}\); the infinite gamma tail uses its explicit exponential integral and geometric denominator. Every \(\log(p^e)\) microcell is checked by two directed MPFR evaluations. Signed interval contributions are summed after exact phase and exponent selection. Each stored matrix lists its even-only, odd-only and \(k\)-free diagnostics. The compact tests concern finite-dimensional subspaces.

## T1 · Shell placements, moments and anchor choice

**A.** The open shell \(S^2<n<(S+1)^2\) has \(2S\) physical integers. This experiment addresses its terminal dense cofactor sheet. Set \(l=S^2+1,\ u=(S+1)^2-1,\ c=\lfloor u^{1/3}\rfloor\) and take the chart's head cutoff \(z\) and dense product ceiling \(B\). On odd \(k\), multiplicity is the exact number of prime pairs \(z<p\le c<q\) with \(l\le kpq\le u,\ pq\le B,\ q\le pk\). Thus each admissible \(p\) offers precisely the prime \(q\)'s in
\[
 [\max(c+1,\lceil l/(kp)\rceil),\ \min(\lfloor u/(kp)\rfloor,\lfloor B/p\rfloor,pk)].
\]
On a strip ending at the last occupied \(e\), \(g(W)\) counts distinct active prime cofactors. With \(k_m\) the \(m\)-th largest such address on the sheet, \(W_*(S,m)=1+e-k_m\), or \(+\infty\) if it does not exist. The boundary \(g(W)\ge m\iff W\ge W_*\) accounts for clipping exactly.

For positive multiplicities on a support of size \(s\), put \(Q=\sum v,\ L=\sum v^2,\ M=\max v,\ D=L-Q\). Then
\[
 s_-=\max(\lceil Q^2/L\rceil,\lceil Q/M\rceil,Q-\lfloor D/2\rfloor)
 \le s\le Q-\lceil D/M\rceil=s_+.
\]
Use zero at empty support. Cauchy–Schwarz and \(2(v-1)\le v(v-1)\le M(v-1)\) prove these bounds. Apply them separately to composite, prime and total supports. In particular \(g\ge s_-^{\rm total}-s_+^{\rm composite}\), and \(C_+/g\) is bracketed by dividing the composite endpoints by the opposite positive prime endpoints. The active composite \(\kappa_+=C_+L/Q^2\) has value 1 for equal multiplicities, independently of whether any prime cofactor survives.

For \(a=C_++g>0\), total mass \(N\) and total square mass \(V\), centering the prime-indicator vector and the multiplicity vector gives the prime mass lower bound \(\max(0,\lceil(gN-\sqrt{gC_+(aV-N^2)})/a\rceil)\). This lower bound concerns cofactor incidence mass. An active prime cofactor in this sheet participates in a composite product \(kpq\).

**B.** For any sequence of shells a sufficient growth rule is to round \(W\) up to a k-orial or primorial multiple until \(s_-^{\rm total}-s_+^{\rm composite}\) exceeds the previous \(g\). The order-statistic formula specifies when this search can succeed. A universal power law for the required widths would additionally bound \(e-k_m\) for every shell.

For whole-shell anchor \(A\), let physical stage \(j\) carry raw count \(r_j\), gap cap \(D_{A,j}\) and head size \(m\). With \(G(d)=2\lfloor d/2\rfloor\lceil d/2\rceil\),
\[
 V_A(0)=0,\qquad V_A(j)=\min_{i<j}\{V_A(i)+\min(m,\textstyle\sum_{i<t\le j}r_t)G(D_{A,j})\}.
\]
Decompose at the last cut to prove the recurrence. The best anchor minimizes \(V_A(J)\). A switches ahead of B when the optimized difference changes sign; equality retains both. For fixed optimizing partitions the boundary is equality of two explicitly weighted sums. Pointwise stage dominance is sufficient for anchor dominance.

**C.** All five fixed-width controls, cube-root and square-root rounded ladders, the first admissible widths, the immediately preceding failures and all five whole-shell anchor costs appear in [T1](t1.json). The whole-shell dynamic program reuses the hash-checked physical stages from Batch 16. An all-shell survivor would require a further covering or first-incidence argument.

## T2 · Adaptive cut, physical repair and Gate 4

**A/B.** For any physical window at origin \(o\), width \(\lfloor X^\alpha\rfloor\), end \(Y\), head cutoff \(z\), the two-level cost changes only at active prime thresholds \(p\). Evaluate the cap recurrence on every cell, including the two endpoint choices. Select the least minimizing cutoff \(q_*\) and set \(\gamma_{\rm adapt}=\log(q_*)/\log Y\). Its rank divided by the number of crossovers gives a second scale-free coordinate. Two windows with minima \(v_1,v_2\) admit a nonincreasing optimal trace precisely when \(v_2\le v_1\). The lower endpoint \(z\) represents an empty first group. An interior-only optimum is also recorded.

On a nested refinement, within each parent aggregate positive and negative signed child surpluses as \(P_j,N_j\). Then \(\sum x_i^+-(\sum x_i)^+=\min(P_j,N_j)\). Refining any chosen parent subset adds exactly the sum of its credits. If the coarse base is \(b\le0\), at least \(1-b\) integral credits are necessary and sufficient. Sorting parent credits in descending order gives the minimum number of parents needed when refinement costs one per parent.

For a q-rough clip \(q^2\le n,\ n+2<q^3\) and primitive odd quadratic conductor \(D\) as tested, put \(I_D(t)=[\chi(t)=\chi(t+2)=-1]\), \(X_D(u)=\sum_{n\in C} I_D(n+u)\). In a subperiod class \(u\equiv r\bmod m,\ m\mid D\), let \(h=D/m,\ s=\sum X_D,\ v=\sum X_D^2\). The floor
\[
 \min X_D\ \ge\ \max(0,\lceil(s-\sqrt{(h-1)(hv-s^2)})/h\rceil)
\]
follows by subtracting the mean and projecting a coordinate onto the zero-sum space. The second moment is the sum over physical address pairs of simultaneous character-mask hits in that class. Subtract LPF-classified physical losses at the specified origin and add simultaneous arm losses back once. On a live physical row a negative character excludes a square; a composite rough arm below \(q^3\) has exactly two prime factors, both distinct. Another diagnostic carries the owner debit at each address before shifting the character filter. Its resulting bitmap counts physical PA–PA rows admitted by each phase. Its minimum is a constructive bound on *that already screened physical clip*.

For the three-conductor portfolio, condition on the shared residue mod 59 between two conductors. The remaining phase choices are independent by generalized CRT. Conditional means and variances of the **sum** add, and its conditional minimum is the sum of the three minima. Minimize over compatible residues for the exact period minimum. In general condition on the shared factors or explicitly impose all pairwise congruences. A union floor is at least the largest single floor, the sum floor divided by three rounded up, and the sum of the best class-specific floors over disjoint physical lanes. At the origin subtract the cardinality of the union's actual losing rows, counting each physical row once.

**C.** The entire prime-crossover spectra, signed parent gains, proper subperiod and singleton tests, synchronized sum moments, complete-period minima and physical union counts appear in [T2](t2.json). A singleton subperiod reproduces the specified origin exactly. The \(\alpha=0.60\) failure persists even for independently optimized cutoffs.

## T4 · Physical Goldbach ratchet, square immunity and signed species

**A.** Write the old donor \(a=At+r\) and \(E=Ah+b\). The outgoing quotient and phase are \(h-t-[r>b]\) and \((b-r)\bmod A\). A pulse \(p^j\mid E-a\) solves \(At\equiv E-r\bmod p^j\). With \(g=(A,p^j)\), require \(g\mid E-r\), divide through by \(g\), then invert in modulus \(p^j/g\). The \(+6\) F37 tick changes the reduced phase by \((6/g)(A/g)^{-1}\) when \(g\mid6\); otherwise recheck compatibility. On either arm \(p^j\le n\) is the inclusive reciprocal onset. An obstruction label also requires \(p^2\le n\). First ownership means the least active prime at that address, including the quotient \(n/p\) and square absorber at \(n=p^2\). Ordered distinct contributors have product at least their first eligible k-orial prime product. The first unrestricted four-contributor integer is 210. On the odd sheet the four-prime onset is \(3\cdot5\cdot7\cdot11\).

Fix the common physical donors on a promotion \(N!\to(N+1)!\). Let \(K,J\) count departing old and entering new winners, \(R,B\) the common releases and blocks. Then \(W_1=W_0-K+J+R-B\). Each blocked old winner has exactly one new upper LPF \(p\) and contributes to \(b_p\). It satisfies \(a\equiv E+d\bmod p,\ a\le E+d-p^2\). A source dividing \(d\) could block only if its old upper prime equals that source. If the old upper arm is larger than every relevant \(p\), \(b_p=0\) for \(p\mid d\), including every \(p\le k\) at \(d=k!\). The exact retained stock is \(H-\sum b_p\), \(H=W_0-K\).

**B.** For \(H>0\), \(\rho=\sum b_p/H<1\) suffices to retain a winner. A predictive upper bound charges each eligible row at most its congruence-copy count in the common interval cut at \(E+d-p^2\). Excluding earlier owners or restricting to old winners tightens it. Sum any valid caps \(U_p\); \(\sum U_p<H\) suffices. With \(H=0\) the ratio is undefined and the identity still counts releases and entrants. Increasing shift divisibility removes source rows while changing the phases of other rows. Width \(A\lceil c(\log (N+1)!)^2/A\rceil\) changes physical eligibility at both ends. The count identity applies for any anchor, offset or width.

For rails \(E\equiv2\bmod6\), use \(M=4\prod_{p\le N}p\). Over one period let \(T,S,J_s\) count bilateral units in the \(1,1\bmod3\) lane, a square-residue lower arm and simultaneous square residues. At \(M=24\) they are \((4,1,[E=2\bmod8])\). For \(p\ge5,\ e=E\bmod p\), the local multipliers are \(p-1-[e\ne0],\ (p-1)/2-[\chi_p(e)=1]\) and respectively \((p-1)[\chi_p(-1)=1]/2\) if \(e=0\), \((p-2-2\chi_p(e)-\chi_p(-1))/4\) otherwise. Multiplication follows from CRT. The third count follows by expanding both quadratic-character indicators and using \(\sum_a\chi_p(a(e-a))=-\chi_p(-1)\) for \(e\ne0\). The square-immune count is \(T-2S+J_s\). On a clipped carrier use separate lower and upper square counts \(T-S_L-S_U+J_s\). On \(E00/E06\) radii avoiding 3 clear both arms; for \(E04/E10\) the nonexceptional prime pair uses the \(2,2\bmod3\) lane, where an odd unit square cannot occur on either arm. Check endpoints equal to 3 separately. The signed twin square map gives \(r^2+2\bmod30\in\{3,21\}\) on the eight unit lanes.

For a prime donor and a cube-rough opposite arm below the next cube, let \(F\) be the candidate count, \(s\) its square debits and \(b\) its distinct semiprime debits. Then \(W=F-s-b,\ U=s+b,\ T_{-1}=F-2s\), so \(W/F=(F+T_{-1})/(2F)-b/F\) for \(F>0\). The mirrored two-weight projection eliminates powered rows on this carrier. For the chiral weights keep the two signs \(\chi_4(a)\chi_4(E-a)\) and multiply by \([a(E-a)]^{-2}\). Summation by parts gives \(\sum_i s_i u_i=\sum_i(\sum_{j\le i}s_j)(u_i-u_{i+1})\) with final \(u_{n+1}=0\). Bound the ratio by the four endpoint quotients whenever the denominator has one strict sign. Each signed species must be debited in the same measure.

**C.** [T4](t4.json) contains integer owner counts, clipping corrections, six rails, widths, square ladders, six-cardinality OMC readouts and six small complete physical tensors. The latter retain both arm factorizations, quotient, phase, chiral signs and pure PA flags. Large factorial apertures store directed signed sums in units of \(10^{-55}\). An old-stock block is a debit against a distinct old winner. Incoming releases can still produce pairs at a target where every such winner was lost. [Physical phase source](../../Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean) · [Catalan and Model-B source](../../Goldbach/Research/PairedContinuation/GoldbachOMCCatalanSmoothFlickerPincerBridge.lean)

