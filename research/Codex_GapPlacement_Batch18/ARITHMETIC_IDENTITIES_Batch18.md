# Batch 18 arithmetic identities

The tower index \(k\) starts at zero. A conductor is denoted \(D\), its primitive character by \(\chi\), and the real exponent by \(\sigma\). Lower bounds here concern physical carriers, named transforms or particular test spans. Each statement below specifies which one.

## Tier A — universal identities and exact laws

### T3. Ordinary sign propagation from a scalar kernel

Write \(x_D=2\pi/\sqrt D,\ L_1=L(1,\chi)=2\pi h/(w_D\sqrt D)\), and \(F_k(x)=\operatorname{iterErfcR}_k(\sqrt{x})\) for \(x>0\). Then
\[
 F_0(x)=\operatorname{erfc}(\sqrt x),\qquad
 F_{k+1}(x)=\int_0^\infty F_k(xe^t)\,dt,\qquad
 F_k(x)=\frac{1}{(k-1)!}\int_0^\infty t^{k-1}F_0(xe^t)\,dt\quad(k\ge1).
\]
Tonelli gives the last identity by induction. Put \(r=1*\chi\). Its values at split, inert and ramified prime powers \(p^e\), \(e\ge1\), are \(e+1,[2\mid e],1\), respectively. In the kernel's ordinary normalization,
\[
 M_{o,k}(1)=2^{k+1}h-\frac{w_D D^{1/4}}{\sqrt2}\sum_{n\ge1}\frac{r(n)}{\sqrt n}F_k(nx_D).
\]
This is also the exact scaling law for the size of the boundary value. The second term depends on the full character. Its source phases generally carry information beyond \(D,L_1\) and the desert length. [GRH48a exact series and reduction](../../RiemannHypothesis/Research/OrdinaryTowerContinuumDepthAndFinitePointSiegelReduction.lean)

**For each \(m\ge1\), the ratio \(F_{m+2}(x)/F_m(x)\) decreases strictly with \(x\).** To see this, put \(y=\log x,\ f(y)=F_0(e^y)\). Up to a positive constant \(f\) is the tail of the density \(\rho(y)=e^{y/2-e^y}\). Its inverse hazard \(f(y)/(-f'(y))=\int_0^\infty e^{t/2-e^y(e^t-1)}dt\) decreases strictly. Hence \(f(y_2+t)/f(y_1+t)\) decreases in \(t\) whenever \(y_2>y_1\). Under density proportional to \(t^{m-1}f(y+t)\), the desired ratio is the expectation of \(t^2/[m(m+1)]\). Tilting this distribution by the decreasing likelihood ratio strictly decreases that expectation. This follows also by integrating the product of the opposing differences on two independent copies.

As \(y\to-\infty\), scaling \(t=|y|u\) gives \(F_m(e^y)\sim |y|^m/m!\). For dominated convergence on \(u>1,\ |y|\ge1\), use \(F_0(e^{|y|(u-1)})\le e^{-e^{u-1}}\). As \(x\to\infty\), \(F_{m+2}(x)/F_m(x)\le x^{-2}\). Indeed \(F_0(xe^t)/F_0(x)\le e^{-x(e^t-1)}\le e^{-xt}\) by shifting the incomplete-gamma tail, and the same upper bound on the translate ratio passes to \(F_m\) by positive integration. Thus there is a unique \(x_m>0\) with \(F_{m+2}(x_m)=4F_m(x_m)\).

If \(x_D\ge x_m\), it follows for every \(x\ge x_D\) that \(F_{m+2}(x)\le4F_m(x)\). Applying the positive suffix operator repeatedly propagates the inequality to every subsequent index. Weight it by \(r(n)/\sqrt n\), sum, and include the leading terms. For all \(k\ge m\),
\[
     M_{o,k+2}(1)/2^{k+2}\ \ge\ M_{o,k}(1)/2^k.
\]
The same argument holds for any nonnegative coefficient channel. In particular, \(x_D\ge x_2\), \(M_{o,0}(1)>0\) and \(M_{o,2}(1)>0\) imply **all even-order boundary conditions**. GRH48a supplies a finite odd order with positive continuum for each eligible \(\chi\). The classical quadratic character facts needed here are primitivity, oddness, reality, root number \(+1\), and the positive class-number value of \(L_1\). This implication holds throughout its parameter domain.

### T3. Native coefficients, continuum depth and collar

Under the square absorber, \(r_{\rm PX}(n)=\sum_{b^2\mid n}\mu(b)r(n/b^2)\). Its prime-power values are \(2,0,[e=1]\) at split, inert and ramified primes. Define \(P\) as the first **non-inert** prime, where \(\chi(P)\ne-1\). Through \(1\le n<P\), the ordinary coefficients are the indicators of squares, and PrimeEX retains only 1. A ramified prime can precede the first split prime. Its \(e=1\) mass must be included. [GRH47a split-desert hypothesis](../../RiemannHypothesis/Research/CompletePrimeExContinuumDepthEngine.lean)

Set \(s=\delta+1/2>1,\ c_o=\sqrt\pi/2,\ c_p=\zeta(2)c_o\). With \(j=o,p\), normalize the debit to
\[
 B_{j,k}(t)=\frac{c_j\sqrt{x_De^t}}{L_1\,2^k}\sum_{n\ge1}\frac{r_j(n)}{\sqrt n}F_k(nx_De^t).
\]
Its unweighted mass decreases by the exact law \(\int B_{j,k+1}=\int (1-e^{-t/2})B_{j,k}(t)\,dt\). Define \(J_k(y)=\int_0^\infty e^{t/2}F_k(ye^t)dt\). Direct integration and Tonelli give
\[
 J_0(y)=2\{e^{-y}/\sqrt{\pi y}-F_0(y)\},\qquad
 J_{k+1}(y)=2[J_k(y)-F_{k+1}(y)].
\]
Consequently the individual \(J_k/2^k\) and their weighted masses can be enclosed using only endpoint kernels. For \(\beta=1-\sigma\), let \(A_j=1-\beta\int e^{-\beta t}B_{j,k}(t)dt\). The signed half-line ratio is \(\zeta(2)A_o/[\zeta(2\sigma)A_p]-1\) wherever \(A_p\ne0\). The recurrence propagates a strict mass certificate to every later \(k\). This concerns the Mellin collar in RH-GUARD-28. [Prior half-line derivation](../Codex_GapPlacement_Batch17/ARITHMETIC_IDENTITIES_Batch17.md)

### T3. Abel, hydration removal and mirrored weights

For \(s>0,\ A(t)=\sum_{n\le t}\chi(n)\), partial summation gives \(L(s,\chi)/s=\int_1^\infty A(t)t^{-s-1}dt\). Its period mean is \(\mu=-D^{-1}\sum_{n=1}^D n\chi(n)=2h/w_D\). Replacing \(A(t)\) by \(A(t)-aA(t/b)\) multiplies the integral by \(1-ab^{-s}\). This gives ordinary, dehydrated \(p\)-factor, \(p\)-local \(k\)-free and powered-twist tests with explicit normalization.

On any finite prefix the **full** mirrored squarefree identity is \(2\chi(n)1_{\rm sf}=\chi(n)+\chi(n)(2\,1_{\rm sf}-1)\). Replace squarefree by \(k\)-free for the analogous projector. In the Euler half-plane the all-prime \(k\)-free series equals \(L(s,\chi)/L(ks,\chi^k)\), and this identity continues analytically wherever the denominator permits. For \(k=2\) the denominator has a pole at \(s=1/2\). The mirrored combination alone does not transport a closed-interval positivity bound through that endpoint. On the clipped common head the sum of two separate primitive-error caps dominates the cap after exact recombination by the triangle inequality. [Absorber and Model-B identity](../../RiemannHypothesis/Research/CompletePrimeExSmoothFlickerSiegelWeld.lean)

### T3. Compact Weil form and phase-preserving spectral bounds

Write \(f=\phi(\cdot-h)-2\cosh(h/2)\phi+\phi(\cdot+h)\) for a real even generator of width \(w\). Both exponential moments at \(\pm1/2\) vanish. With \(R=f*\tilde f,\ d=j\Delta t,\ g_j(u)=[R(u-d)+R(u+d)]/2\), the Toeplitz entry for a primitive real character of conductor \(Q\) or zeta is
\[
 a_j=g_j(0)\{\log(Q/\pi)+\psi(a)\}
 +2\int_0^\infty\frac{e^{-2au}(g_j(0)-g_j(u))}{1-e^{-2u}}du
 -2\sum_{n=p^e}\frac{\log p}{\sqrt n}\chi(p)^e g_j(\log n),\quad
 a=(1/2+\mathrm{parity})/2 .
\]
Here \(\tilde f(x)=f(-x)\). The explicit formula and the integral representation for the digamma function give this normalization. Compact piecewise smooth generators are obtained by smooth approximation; their squared transforms have sufficient decay. [Primary explicit formula](https://web.williams.edu/Mathematics/sjmiller/public_html/math/papers/DirichletZeros_DFandSJM_240arxiv.pdf)

The largest support ends at \(T=(M-1)|\Delta t|+2h+w\). Beyond \(T\) every prime-power term is exactly zero. The GRH8 columns are depth 1, even depth, and odd depth at least 3. Even powers carry the principal-character weight, including the ramified zeros. The \(k\)-free filter and its complementary correction have coefficients summing to 1 on every atom. Recombine before taking a Rayleigh quotient or eigenvalue. The \(30,210,720,900\) and lcm hierarchy orders *sets of prime powers* by cutoff. [GRH47b](../../RiemannHypothesis/Research/CompactSupportWeilBasisAndKFreeEngine.lean) · [GRH48b](../../RiemannHypothesis/Research/CompactSupportZeroTailWeilPositivityBridge.lean)

### T1. Whole-shell anchor cost and cofactor spacing

Fix physical \(S\), head size \(m\), stage charges \(r_j\), and anchor \(A\). The initial odd address \(x=(S^2+1)\mathbin{\mathrm{OR}}1\) gives tile offset \(((x\bmod A)-1)/2\). Ranks, populations and distant endpoints are computed on the same head. For a cut partition \(\pi\), write
\[
 C_A(\pi)=\sum_{(i,j]\in\pi}\min(m,\sum_{i<t\le j}r_t)\,G(D_{A,j}),
 \qquad G(d)=2\lfloor d/2\rfloor\lceil d/2\rceil,\quad V_A=\min_\pi C_A(\pi).
\]
Decomposing at the last cut gives the stated DP. For an optimizing partition \(\pi_B\) at reference \(B\), define \(s_A=C_A(\pi_B)-V_A\ge0\). The *exact switching boundary* is
\[
 V_A-V_B=\sum_{(i,j]\in\pi_B}\min(m,\sum_{i<t\le j}r_t)
 [G(D_{A,j})-G(D_{B,j})]-s_A.
\]
This separates the movement of physical stage caps from the saving available by changing the cuts. Interchanging \(A,B\) brackets the difference with the two frozen-partition costs. Equal offsets give identical ranks, tile populations and stage caps for these equally wide tile rules. For every \(S\) divisible by the common anchor \(60{,}060\), all five costs therefore tie.

In the terminal dense sheet let \(e\) be its last occupied address and \(k_1>k_2>\dots\) the distinct active prime cofactors. The exact onset \(W_*=1+e-k_m\) is the sum of the leading gap \(1+e-k_1\) and the \(m-1\) consecutive gaps. It is infinite if the sheet has insufficient support. For a positive multiplicity vector with mass \(Q\), second moment \(L\), maximum \(b\), the support is in
\[
 [s_-,s_+]=[\max(\lceil Q^2/L\rceil,\lceil Q/b\rceil,Q-\lfloor(L-Q)/2\rfloor),
              Q-\lceil(L-Q)/b\rceil].
\]
Use \([0,0]\) for empty support. Cauchy–Schwarz and \(2(v-1)\le v(v-1)\le b(v-1)\) prove the pincer. Subtracting the composite upper support from the total lower support certifies a prime-cofactor count. Its physical product with the other factors is composite.

### T2. Selective repair and synchronized Gate 4

Let \(b\) be the coarse integer surplus and \(P_j,N_j\) the positive and negative child masses of parent \(j\). Splitting a set \(J\) of parents adds exactly \(\sum_{j\in J}\min(P_j,N_j)\). Sort credits as \(u_1\ge\dots\ge u_N\). The minimum fraction is \(\min\{j:b+\sum_{i\le j}u_i>0\}/N\), including 0 and explicitly undefined when the set is empty. This identity applies at every \(X,\alpha\), origin and nested width. The output retains the entire credit histogram.

On a \(q\)-rough clip \(q^2\le n,\ n+2<q^3\), both arms of a live row must have character \(-1\). A composite live arm therefore has two distinct prime factors: multiplicity cannot exceed two, and the square has nonnegative character. Charge its first LPF and the actual quotient once. For \(m\mid D\) count \(X_j=\sum_{n\in C}[\chi(n+mj)=\chi(n+mj+2)=-1]\) on \(h=D/m\) origin-compatible phases. For a portfolio let \(m=\mathrm{lcm}(m_i)\), individual periods \(h_i=D_i/(D_i,m)\) and joint period \(h=\mathrm{lcm}(h_i)\). Use the **same** multiplier \(j\) in all channels and a bit per physical address. Taking their bitwise union before moments counts each address once. This construction enforces CRT compatibility even when the conductors share 59. The second moment is the sum of exact joint incidences on address pairs.

### T4. One-arm transfer and a predictive first-owner cap

On the old/new common donor interval let \(H=W_0-K\) be the retained-domain old stock. Classify releases \(R\), entrants \(J\), and blocks \(B\) on physical addresses. Then \(W_1=H-B+R+J\). A blocked old winner has a unique LPF \(p\) of its new upper endpoint \(n=E+d-a\), with \(p^2\le n\). When all old upper primes exceed the relevant sources, \(p\mid d\) implies \(b_p=0\). This includes every \(p\le k\) for \(d=k!\).

For a threshold \(y\ge13\), remove old donors hit by sources \(p\le y\) in order, before reading the new winner mask. For each remaining \(p>y\), enumerate odd quotients \(t\ge p\) with \(pt\) inside the *clipped new upper interval*. Keep only \(p\nmid d\), quotients passing the small-prime guard through 13, and copies whose old donor tile and residue still contain some old stock. The cap \(U_p\) counts all these potential copies. A real block of LPF \(p\) must give one such copy: no smaller prime can divide its quotient and its old donor occupies the recorded bucket. Therefore \(b_p\le U_p\), even when several offers point into one bucket. Only the head gets a disjoint exact debit. Taking the union debit before applying \(\sum U_p\) precludes double-charging the head.

## Tier B — scope envelopes and failure boundaries

**Siegel endpoints.** For \(\delta>1/2\) write \(s=\delta+1/2\). Any upper bound \(F\) on \(\sum r_j(n)n^{-s}\) gives
\[
 U_{j,k}=\frac{c_j}{L_1}(\delta/e)^\delta F x_D^{1/2-\delta}(2\delta)^{-k},
 \qquad B_{j,k}(t)\le U_{j,k}e^{-(\delta-1/2)t}.
\]
This follows from \(e^{-v}\le(\delta/e)^\delta v^{-\delta}\) and the integral recursion. Thus \(M_{o,2j}(1)\ge2h\,2^{2j}(1-U_{o,2j})\). A sharper boundary enclosure sums the actual positive coefficients through any \(N\) with \(Nx_D\ge1\); the unnormalized series tail is at most \(2e^{-(N+1)x_D}/(1-e^{-x_D})\), using \(\tau(n)/\sqrt n\le2\). Retaining the \(n=1\) term alone supplies a lower bound on the debit and preserves the RH-GUARD-27 dip test.

Classical \(F=\zeta(s)^2\). For \(\delta>1\) an inert desert gives \(F_p\le1+P^{1-\delta}\zeta(3/2)^2\), and \(F_o\le\sum_{j^2<P}j^{-2s}+P^{1-\delta}\zeta(3/2)^2\). GRH47a gives \(1+9/P\) at \(\delta=2\); against the sharp classical mass it wins precisely when \(P>9/(\zeta(5/2)^2-1)\). A known Euler prefix through \(Y\) gives an ordinary bound by multiplying \(\zeta(s)^2\) by \((1-p^{-s})/(1+p^{-s})\) for inert primes and \(1-p^{-s}\) for ramified ones. For the PX bound divide this whole majorant by \(\zeta(2s)\). This quotient is justified prime by prime, treating every unobserved prime as split. Its Dirichlet coefficients are nonnegative. With the same prefix the PX normalized majorant divided by the ordinary one is \(\zeta(2)/\zeta(2s)>1\). The ordinary inert-square contribution determines where an unadjusted PX desert argument fails.

The conditions \(U<1\) and \(U/(\delta-1/2)<c_*=2(1-e^{-\mu_*})\) certify continuum positivity and a negative signed collar throughout \(1/2<\sigma<1\), respectively. Here \(\mu_*\le\sum n^{-2}\log n/\zeta(2)\). Jensen and the normalized integral formula in Batch 17 give the second criterion. The direct mass test uses \(J_k\) above and the tail bound divided by \((N+1)x_D-1/2\). A pass persists at every later order. The half-line boundary term remains in the exact identity; low-order zeros of the PX integral make the ratio undefined. Minimizing the classical and Euler-prefix majorants over all \(\delta>1/2\) is justified by log-convexity of a positive Dirichlet series, strict convexity of \(\delta\log\delta\), and the convex remaining log terms. A floating guide proposes a bracket. Directed evaluations bound the global minimum and certify the preceding integer's failure. The fixed-grid desert estimates and the single-exponent GRH47a estimates are reported separately.

**Abel.** For an ordinary whole-period cut \(T\), the mean contributes \(\mu T^{-s}/s\), with signed error at most \(B T^{-s-1}\) for \(B=\|\int(A-\mu)\|_\infty\) based at a period boundary. For a transformed column \(A-aA(\cdot/b)\), use mean \(\mu(1-a)\) and primitive cap \(B(1+|a|b)\) at a common boundary. Twice the affected primitive cap handles an unaligned tail. Within each bin use the mean exactly, and bound its centered primitive times the variation of \(t^{-s-1}\). Divide by the positive normalization \(1-ab^{-s}\) wherever certified. Linear interpolation of the *reconstructed* \(L/s\) across a step \(d_s\) costs at most \(d_s^2\int |A(t)|(\log t)^2t^{-3/2}dt/8\). For \(\chi(2)^2=1\), the one-source powered twist has a zero normalizer at \(s=1/2\). Its endpoint receives no credit.

**Weil.** If \(T\le\log H\) then \(C_H=0\). More generally use \(C_H=\max_i\sum_j\sup|\text{tail}_{|i-j|}|\). A prefix eigenvalue lower bound above \(C_H\) certifies full positivity. A prefix upper below \(-C_H\) certifies a negative direction. For \(M=2\) the two directional full values are \((a_0\pm a_1)_{\rm prefix}-(t_0\pm t_1)\). A negative prefix eigenvalue cannot satisfy the positive norm test at that horizon even with exact arithmetic. Direct signed continuation still determines the full form.

For arbitrary \(M\), Gershgorin gives the diagonal minus the largest off-diagonal row radius. The Toeplitz symbol \(a_0+2\sum_{j=1}^{M-1}a_j\cos(j\theta)\) bounds all Rayleigh quotients below by its infimum, by integration against the squared trigonometric polynomial of the coefficient vector. On \(J\) equally spaced angles subtract \((2\pi/J)\sum j|a_j|\) from the sampled minimum. These angles may equivalently be parameterized by the Cayley/Hilbert-90 unit-circle coordinate \(z=(1+it)/(1-it)\), including the limiting \(z=-1\); no density-to-positivity inference enters. We enclose the actual eigenvalue using a rational midpoint matrix, integer positive leading minors after shifting, and an integer Rayleigh vector above. Add/subtract the maximum row sum of entry uncertainty. Width \(w\), filter spacing \(h\), separation \(\Delta t\) and conductor \(Q\) all enter the entries. For nested translates interlacing bounds the new smallest eigenvalue above by the old one. A uniform lower bound for arbitrary \(M\) requires more than positivity at each of the tested dimensions.

**Legendre.** If all first \(m\) physical cofactor gaps are at most \(G(S)\), then \(W_*\le mG(S)\). A computable alternative is \(s_-^{\rm total}(W)-s_+^{\rm composite}(W)\ge m\). For a prefix count profile \(g(W)\ge\lambda W-b\), strict \(\lambda W-b>m-1\) suffices. Over the first \(m\) arrivals the largest deficit occurs immediately before a jump (or at 0); the exact envelope uses \(b=\max(0,\max_{i\le m}[\lambda(e-k_i)-(i-1)])\). Extrapolating the density or the maximum gap of a pilot prefix requires a separate bound on subsequent physical placements. A coefficient calibrated at \(10^7\) in the cube-root width law fails at larger shells. The complete shell has \(2S\) addresses; terminal-sheet occupancy does not give its prime count.

**Twins.** From \(s_1=\sum X,\ s_2=\sum X^2\), the exact integer Cauchy–Schwarz floor is
\[
 \max\left(0,\left\lceil\frac{s_1-\sqrt{(h-1)(hs_2-s_1^2)}}h\right\rceil\right).
\]
This bounds the minimum by projecting a coordinate onto the centered subspace. Subtract physical losses \(L_q\) at the specified origin. For \(L_q\ge0\) the sufficient test passes precisely when \(\mathbb E X-L_q>\sqrt{(h-1)\operatorname{Var}X}\). With \(N_q=|C_q|\), one explicit asymptotic envelope is \(\mathbb EX-L_q\ge\epsilon N_q\), \(\operatorname{Var}X\le c N_q^{2-2\eta}\), \(h-1\le H N_q^{2\eta}\) and \(cH<\epsilon^2\) eventually. This is conditional on physical first and second moments on those subperiods. Deducting a fixed origin loss after combining incompatible extrema can exhaust the surplus. Alternatively form the owner-filtered physical union at each joint phase, then compute its moments. This latter certificate consumes the already classified clip.

**Goldbach.** For \(H>0\) the sufficient old-stock test is \(B_{\le y}+\sum_{p>y}U_p<H\). If the head equals \(H\), that route fails exactly. If a coarse cap equals or exceeds \(H\), release and entry information or a sharper owner estimate is needed. The factorial and k-orial anchors change physical clipping as well as prime divisibility. A shift divisible by more small primes still has different strike phases at the other sources.

## Tier C — finite receipts, falsifications and checks

- **Real axis.** The full-range certificate enumerates reduced forms \(|b|\le a\le c\), \(4ac-b^2=D\) with one boundary representative at \(b=0,|b|=a,a=c\). Fundamental discriminants force primitivity. Group \(D\)'s into short intervals. The upper endpoint gives the smallest \(x_D\), hence an upper bound \(b_n\) on \(F_k(nx_D)/\sqrt n\) for every member. Positivity of \(r\) permits replacement by \(b_n\) before using the exact divisor-column identity \(\sum_n r(n)b_n=\sum_j\chi(j)\sum_m b_{jm}\). Compare with \(2^k 2\sqrt2 h/(w_DD^{1/4})\) including the exponential tail. Intervals that touch the threshold receive their own conductor evaluation. Of 3,039,632 discriminants, 6,511 required refinement at \(k=0\) and zero at \(k=2\). All pass strictly. The log-grid table uses monotone rectangles for the suffix integrals, directed MPFR erfc, outward integer weights and an infinite right tail. A separate positive comparison of \(4F_2-F_4\) on 5,662 cells, followed by the analytic tail for \(x\ge1/2\), checks the propagation proof. Its scalar threshold is bracketed in the separate continuation receipt. [Census](census18.py) · [Endpoint continuation](t3_propagation.json) · [All T3 data](t3.json)
- **Independent real transform.** All 70 selected conductors pass direct Abel tests across the closed interval. The 70-case data contain the alternate normalizers, primitive caps and every interpolation-cell floor. The full squarefree and cube-free prefix comparison uses the same underlying sum and all sources on 32,768 addresses. [Abel](abel18.py) · [Continuous benchmarks and full-prefix checks](t3_strength.json)
- **Weil.** All 39 original spans were reevaluated with their original widths, offsets, characters and horizons. All are positive after the full signed arithmetic sum. The quadrature splits every analytic spline/trigonometric branch, bounds the origin cell using \(|g''|\le\|f'\|_2^2\), and rigorously bounds the gamma tail by its exponential series. On a smooth panel \([l,u]\) use disk radius \(r=\min(l/2,w/8)\), step \(u-l\le r/4\), and eight-node Gaussian remainder bounded by \(B(u-l)((u-l)/r)^{16}/[17 {16\choose8}^2]\). Here \(B=10^6w(1+l)/l\) bounds the analytic integrand by the explicit polynomial and cosine branches, the pole filter and \(1-e^{-l}\ge l/(1+l)\). For the cubic cardinal spline at unit width the autocorrelation is \(B_7(4x)/4\), from convolution of eight boxes. Positive truncated powers give a directly evaluable degree-seven polynomial on each branch. Transfer from interval entries to eigenvalues uses exact integer pivots. [Compact integration](weil_function18.py) · [Matrix verification](weil18.py)
- **Legendre.** Five anchors were compared on the archived and recomputed physical stage charts. The exact alias law was evaluated at high common-anchor multiples through \(10^{11}\); the data do not contain an exhaustive DP run for every integer shell. The six terminal-shell scans include \(S=2\cdot10^{11}\), \(m=32\), and the physical window one unit short of each exact onset. The total-minus-composite pincer certifies all tested onset counts. [T1 data](t1.json)
- **Twins.** Fifteen physical \((X,\alpha)\) windows preserve the quarter-root head and square-onset owner fields. All five \(q\)'s include proper-divisor subperiods for three conductors, disjoint-source physical debits, true union bitmaps and a two-conductor synchronized 59-phase comparison. Singletons do not enter the reported proper-subperiod surpluses. [T2 data](t2.json)
- **Goldbach.** The 480 comparisons use two growing widths, all six even rails and five shifts through \(17!\). The prediction takes an old winner mask and source list only. Its three head cutoffs are the cube root, half the square root and \(19/20\) of the square root. For every cutoff the independent new owner mask verifies the head debit, the tail bound and the full transition. The six OMC values are \(n,l,u,l-w,n-l-u+w,w\). Subset-2 physical tensors in the hash-checked fixtures keep quotients, residues, depth, both arm signs and borrow; F37 transports a compatible upper phase by the reduced \(+6\) shift. Products of distinct contributors satisfy their primorial/k-orial minimum and \(p^e\le n\) includes equality. On \(E00/E06\) the two 3-strikes coincide. On \(E04/E10\) bilateral units lie in the square-immune \(2,2\bmod3\) lane. On \(E02/E08\) the full-period count is \(T-2S+J_s\); on the clipped sheet it is \(T-S_L-S_U+J_s\). The signed twin square map carries the eight mod-30 units to \(\{3,21\}\). On the cubic opposite arm \(F=w+s+b\) and \(T_{-1}=F-2s\), so \(w/F=(F+T_{-1})/(2F)-b/F\). The blocked fraction is \(U/F=(F-T_{-1})/(2F)+b/F\) for \(F>0\). The signed Catalan quotient retains \(\chi_4(a)\chi_4(E-a)/[a(E-a)]^2\), bounded by the four endpoint quotients when its denominator has strict sign. [T4 data](t4.json) · [Bilateral ladder and chiral pincer](../Codex_GapPlacement_Batch17/ARITHMETIC_IDENTITIES_Batch17.md)


The full physical factor columns are saved for the 96 old reads and all 480 shifted reads. For each prime-power pulse \(v=p^j\), put \(g=\gcd(A,v)\) and \(T=v/g\). On a compatible \(+6\) shift, solve \((A/g)\Delta\equiv6/g\pmod T\) by choosing \(k\bmod (A/g)\) with \(6/g+kT\equiv0\pmod{A/g}\), then \(\Delta=(6/g+kT)/(A/g)\). The two congruences avoid multiplying a large modular inverse by the physical target. Both arm phases, the upper borrow and the ordered species/chiral census were independently reconstructed for all 3,791,340 row occurrences. [Losslessly encoded factor columns](t4_fibres.json) · [Decoder, tensor and phase verification](fibres18.py)

### Guardrail cross-checks

| Guard | Falsification or retained boundary |
|---|---|
| RH-GUARD-25a/b/c | On the larger compact family Gershgorin has a positive lower bound in 1,376 of 2,560 cases. The certified full floor reaches only 0.000000079501. The smallest sampled symbol requires a Lipschitz remainder, and the conductor/archimedean terms enter with their signed arithmetic debit. Full positivity at fixed spacing and dimension supplies no uniform Nyquist bound. |
| RH-GUARD-27/28 | A large enough single \(n=1\) debit can obstruct a shallow tower at an interior \(v\). The new two-endpoint argument concerns \(v=1\) and imports the odd-order continuum separately. The one-sided Mellin identity keeps its boundary term and needs a nonzero denominator. Only the mass-threshold pass propagates the collar sign. |
| LEG-GUARD-05 | Adding cofactor moments can certify prime cofactors of active composite rows. An exact terminal strip one step short of \(W_*\) has only \(m-1\); the cube-root width fit fails. The whole-shell comparison uses the full clipped stage caps. |
| TP-GUARD-03/04 | Keep \(\alpha=0.60\) as the archived failed-cutoff control. At the larger three exponents record the coarse credit before refinement. Shared-factor union counts and proper subperiods improve the short-clip test. The 2,093-phase triple portfolio at \(q=47\) has variance surplus \(-813\). |
| GB-GUARD-12/13 | Narrow-bank harmonic or fixed-width renewal margins cannot be transferred to a moving aperture. Retain the physical old donors, crossing removals, releases and entrants. At \(+2\) all old stock can be exhausted even on these growing windows. |
| GB-GUARD-15/16 | An interior anchor margin can fall. A higher reciprocal order can reduce safety on an anchored window. Compute every tested shift and clipping anew. Keep the cubic two-species receiver and vary the source cutoff only inside the distinct LPF cap. |

The local prime-source repair at limits below five admits the modulus-4 character without a spurious factor 1. The independent divisor-column check includes its exceptional unit group, the ramified sources and both signs at 2. [Published audit](batch18_audit.json) · [Historical guard specifications](../../Tracking/Closures.MD) · [Goldbach guards](../../Tracking/Goldbach_Unconditional_Theory_Tracker.md)
