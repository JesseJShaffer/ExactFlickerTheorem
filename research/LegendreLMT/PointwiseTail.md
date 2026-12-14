# First ownership and the remaining one-factor sum

The Phase 2 continuation gives the first-strike and cofactor-root test, the fourth-root moment, and the direct prime-only late-sum receiver. The \(8.70\) estimate below applies to the stronger net species margin. [Species continuation](PhaseTwoSpecies.md) · [Prime-only receiver](PhaseTwoWaves.md)

Use \(I_N=(L,U]=(N^2,N^2+2N]\) and the factorial cutoff \(Y=\lfloor N/h\rfloor\) from [the two-large-factor proof](TwoLargeSources.md). The exact Legendre margin is \(P_N-R_N-2F_N-Q_N\). The two-large-factor contribution to the signed earlier sum is \(o(N)\) on every prescribed shell. This note gives a pointwise bound for the separate species debit and a further reduction of the signed source range. [Lean receiver](ShellMargin.lean)

## Centered source and incomplete cofactor

On a **fixed** physical address, increasing the inclusive source cutoff from \(n\) to \(n+1\) changes the profile only for a dividing prime \(n+1\). The source's first proper multiple is \(2(n+1)\). On a **moving** shell the cofactor endpoints also move. For \(N=p+d\), the center of the \(p\)-stream is \(p+2d\) in quotient coordinates, and the two endpoint quotients are

\[
p+2d+\lfloor d^2/p\rfloor,\qquad
p+2d+2+\lfloor(d^2+2d)/p\rfloor .
\]

Thus \(d(d+2)<p\) gives exactly two cofactor slots. Their signed crest contribution depends on their absolute phase even when the number of slots stays two. For \(p=5\), the two endpoint quotients at \(N=6\) are 7 and 9. At \(N=7\) they are 9 and 12. The same prime source gives an extra cofactor on the second shell. [Cutoff update](ShadowStep.lean) · [Centered cofactor lemmas](DoubleLargeCofactor.lean)

For \(F_N\), fix the first prime owner \(p>\lfloor\sqrt N\rfloor\), with exactly one \(p\)-pulse after reading its entire depth. On a hit \(x=p c\) the quotient \(c\) clears all primes through \(p\) and satisfies \(c<p^3\). The second read only needs primes \(p<a\le\lfloor\sqrt c\rfloor\). A hit at the first such \(a\) extracts the last prime from \(c/a\). If \(\lfloor\sqrt c\rfloor^2<c\), those two primes are distinct and the address belongs to \(F_N\). Equality gives a repeated factor. A separate repeated-owner pass covers the case where the first source itself has depth two. The verifier recovers every tested \(F\) row from this first-strike rule and compares with the exact full profile. It also uses the native Cardano band to invert the three ordered factors on the physical shell. [Cofactor and band lemmas](DoubleLargeCofactor.lean) · [Direct profile comparison](receipt_crest_energy.json) · [Inverse band replay](receipt_reciprocal_shell.json)

## Pointwise species cap from the clipped first-owner intervals

For a quotient interval of real length \(M\) use the kernel's squared-divisor bound on the exact integers in the interval. The support consists of all squarefree divisors \(d\le R\). Write \(G(R)=\sum_{d\le R}\mu^2(d)/\varphi(d)\). The optimal weights have \(\lambda_1=1\), exact quadratic main coefficient \(1/G(R)\), and \(|\lambda_d|\le1\). For the last inequality, the Euler-ratio formula has numerator \((d/\varphi(d))\sum_{m\le R/d,\ (m,d)=1}\mu^2(m)/\varphi(m)\). It is at most \(G(R)\) since \(\sum_{v\mid d}1/\varphi(v)=d/\varphi(d)\) and all products \(mv\le R\) are distinct in this sum. Expanding the square on the quotient grid gives the explicit upper bound \(M/G(R)+R^2\), since each union-divisor count has absolute floor error at most one. This bounds any set of rows clearing the chosen small sources. [Kernel quadratic form and optimizer](../../Goldbach/Research/PairedContinuation/SelbergLambdaSquaredAndReversePlacementBridge.lean)

For completeness \(G(R)\sim\log R\) by absolute convergence. Set \(f(n)=n\mu^2(n)/\varphi(n)\) and \(g=f*\mu\), so \(f=\mathbf 1*g\). The local values are \(g(p)=1/(p-1),\ g(p^2)=-p/(p-1)\) and zero at higher powers. Hence \(\sum |g(d)|/d<\infty\) and \(\sum g(d)/d=1\), since the two nonconstant local terms cancel. Now \(G(R)=\sum_{d\le R}(g(d)/d)\sum_{j\le R/d}1/j\). Dividing by \(\log R\) and using the bounded normalized harmonic sum gives the limit. With \(R=\lfloor\sqrt M/(\log M)^2\rfloor\) the quotient upper bound is \((2+o(1))M/\log M\), uniformly when all \(M\)'s tend to infinity.

For \(F_N\), freeze its first prime \(p\) and use \(M=2N/p\). The remaining cofactor clears the support since all its prime factors exceed \(p\). Write \(\alpha=\log p/\log N\). The possible first factors have \(\alpha\) between \(1/2\) and \(2/3+o(1)\). Apply the factorial reciprocal-prime estimate on fixed exponent intervals, then refine the mesh. This yields

\[
\limsup_{N\to\infty}\frac{F_N \log N}{N}
\le 4\int_{1/2}^{2/3}\frac{d\alpha}{\alpha(1-\alpha)}
=4\log 2.
\]

The same argument on \(2/3-\varepsilon<\alpha\le 2/3+o(1)\) bounds the corner contribution by \(4\int_{2/3-\varepsilon}^{2/3} d\alpha/[\alpha(1-\alpha)]\). This is \(O(\varepsilon)\) in the normalized count. The ordered cubic chart locates those rows exactly. [Factorial reciprocal mass and rectangle argument](BlockEstimate.md)

For \(Q_N\) freeze its first **two** distinct middle primes \(p<q\). Let \(\alpha,\beta\) be their exponents relative to \(N\), with \(3/8<\alpha<\beta\le 1/2\). On \(\alpha+\beta\le1-\varepsilon\) the quotient length \(M=2N/(p q)\) grows uniformly. The same squared-divisor bound applies because the remaining two primes exceed \(q\). For \(\alpha+\beta>1-\varepsilon\) we have \(\alpha>1/2-\varepsilon\). Freeze only \(p\) there. Its interval bound and the reciprocal measure give a normalized cost \(O(\varepsilon)\). Taking \(\varepsilon\downarrow0\) then gives

\[
\limsup_{N\to\infty}\frac{Q_N\log N}{N}
\le 4\int_{3/8}^{1/2}\int_{\alpha}^{1/2}
\frac{d\beta\,d\alpha}{\alpha\beta(1-\alpha-\beta)}
=4\int_{3/8}^{1/2}\frac{-\log s}{s(1-s)}\,ds .
\]

To see the last equality, integrate \(1/[\beta(1-\alpha-\beta)]\) by partial fractions. The ratio within the resulting logarithm is \((1-2\alpha)/(2\alpha(1/2-\alpha))=1/\alpha\). The outer integrand extends continuously to \(1/2\). The smallest-factor-only method therefore gives an initial combined coefficient below 14.49, verified by 4,096 directed rational rectangles. [Arithmetic certificate](receipt_crest_energy.json)

## Sharper positive witness cover

For a squarefree triprime row with three prime exponents \(s_i=\log p_i/\log(N+1)\), the exact shell restriction gives \(\sum_i s_i<2\). For \(2/3<t<1\), give each factor a singleton weight \(h_t(s_i)=(t-s_i)_+/(3t-2)\). Since \(\sum_i(t-s_i)_+\ge 3t-\sum_i s_i>3t-2\), these three marks cover the row. Each witness sees a clipped cofactor still clear through \(\lfloor\sqrt N\rfloor\), whether the witness was first or later. The same squared-divisor bound applies with a log-weighted sum of the individual cofactor intervals. All active lengths grow at least as a fixed power of \(N\) because \(s_i<t\). Thus

\[
\limsup_{N\to\infty}\frac{2F_N\log U}{N}
\le \frac{16}{3t-2}\int_{1/2}^{t}\frac{t-s}{s(1-s)}\,ds
=\frac{16[\log2+t\log t+(1-t)\log(1-t)]}{3t-2}.
\]

This bound is minimized in the one-parameter family when \(t^2(1-t)=1/8\) on \(2/3<t<1\). The exact rational cut \(t=81/100\) gives upper coefficient \(7.699506\) rounded outward. Run 33's singleton and pair cover gives \(Q_N\log(N+1)/N\) limsup at most \(0.500088364646371\) using its rational cut. Since \(\log U/\log(N+1)\to2\), together these prove

\[
\boxed{\quad (2F_N+Q_N)\log U < 8.70N
\quad\text{on every sufficiently large prescribed shell.}\quad}
\]

The full coefficient is below \(8.699683\) by directed rational comparison. The physical replay verifies the three-weight cover on every recovered triprime address. [Run 33 witness cover](../Run33_LegendreTripleRemainderGoal_Lab/findings_r33_legendre_triple_remainder_goal.md) · [Exact coefficient and placements](receipt_crest_energy.json)

There is a lower bound on the cost of this class of certificates. Suppose \(h\ge0\) pays for a singleton source and \(\sum_{i=1}^3 h(s_i)\ge1\) on the exponent triangle \(s_i\ge1/2,\ \sum_i s_i=2\). A uniformly chosen point on that triangle has coordinate density \(8(1-s)\). Its covering condition forces \(24\int h(s)(1-s)\,ds\ge1\). Since \(24(1-s)\le3/[s(1-s)]\), the cofactor envelope price \(4\int h(s)/[s(1-s)]\,ds\) is at least \(4/3\). In units of the debit \(2F_N\log U/N\), the minimum price is therefore at least \(16/3\), already above the current crest drift. A sharper result needs information beyond positive singleton charges and their ordinary quotient upper bounds.

## Why freezing one factor changes the two-axis error budget

On one fixed \(p_1=t\asymp N^\tau\) slice, a sharp sawtooth truncation with the ordinary second derivative bound gives a floor-error term \(O((N^2/t)^{1/3})\), up to logarithms, before Selberg level costs. In the region \(p_2\asymp V\) with \(t\le p_2\le\sqrt{U/t}\), the reciprocal slope curvature is of order \(\lambda=N^2/(tV^3)\). Balancing \(V/H\) against \(V\sqrt{H\lambda}\) gives \(V\lambda^{1/3}=(N^2/t)^{1/3}\). Summing absolute slice bounds over \(t\asymp N^\tau\) yields the exponent \((2+2\tau)/3\). It reaches one already at \(\tau=1/2\), the beginning of the \(F\) range. Thus narrowing to the wide band and the cube corner alone does not make the previous per-slice two-axis argument sum to a power saving. For \(Q\), freezing a pair can put \(t\) even higher. The cap above uses exact quotient intervals at the first-owner boundary. A tighter two-axis bound would need cancellation across slices or more of the first-owner restrictions inside each slice. [Second derivative estimate](https://people.math.harvard.edu/~elkies/M259.02/vdc.pdf) · [Two-large setup](TwoLargeSources.md)

## The signed weight above the midpoint source

At \(q=N\) the two regimes have a sharp boundary. If \(q\le N\) then any \(j\) on the shell satisfies \(j\ge N+1\). If \(q>N\) then \(j\le N\), with equality possible. In the first regime the raw per-source sum telescopes. For the period-30 crest this gives a source sign in \(\{-1,0,1\}\), and any fixed rational bank replaces the unit bound by its height span. The receipt records signs before removing paired charges and signed weights after removal, including the two-factor split. [Exact clipped telescope](CofactorPhase.lean) · [Phase measurements](receipt_crest_energy.json)

There is a uniform analytic reduction past \(q=N\). For either endpoint \(Z=L,U\) and any bank divisor \(d\), the exact term is \(\lfloor Z/(d q)\rfloor\). In the crest difference the linear term cancels by \(\sum_d b_d/d=0\), and the constant centered-fractional-part terms cancel between endpoints. For \(Y<q\le N^{9/8}\) the entire cofactor clip is above the first correction eventually. Write \(\rho(x)=x-\lfloor x\rfloor-1/2\). For a dyadic band \(D<q\le D'\le2D\), Li's equation (13), with \(\delta=0\), bounds \(\sum_{D<q\le D'}\log q\,\rho(Z/(d q))\) by

\[
\ll_\epsilon x^\epsilon\bigl(x^{1/6}D^{7/12}+D^{5/6}
+x^{1/3}D^{2/9}+x^{1/2}D^{-1/6}\bigr)+O(D^{1/2}),
\qquad x=Z/d .
\]

The last term drops higher prime powers from the cited von Mangoldt sum. We only use \(D<x^{2/3}\), within the range of the original full-block estimate as well. On \(D\) between \(Y/2\) and \(N^{9/8}\) the four exponents in \(N\) are bounded respectively by \(95/96\), \(15/16\), \(11/12\), and \(5/6+o(1)\) before \(x^\epsilon\). Hence the whole medium-source contribution is \(o(N)\), even for bank divisor size and coefficient mass \(N^{o(1)}\). The reciprocal sum bound acts on the two exact endpoint phases. [Li, clipped estimate, equations (13) and (16)](https://arxiv.org/pdf/2308.16301) · [Liu, Wu and Yang, Proposition 4.1](https://arxiv.org/pdf/2105.10844)

For \(q>N^{9/8}\), eventually \(j\le U/q<Y\). Such a row has exactly one source above \(Y\). No charged \(F\) or \(Q\) incidence has that large a source, so the charge pairing preserves the entire late part. Together with the small-source bound and repeated-factor bound, this reduces the pointwise goal to proving a uniform strict upper bound on

\[
\sum_{j\ge j_0} a_j
\sum_{\max(N^{9/8},\,L/j)<q\le U/j\atop q\ {\rm prime}}\log q
+(2F_N+Q_N)\log U
\]

below \(2A_W N\) with slack of order \(N\), plus the required finite prefix. Only \(j\le U/N^{9/8}\) can contribute. Eventually each late prime can hit at most one slot because its spacing exceeds \(2N\). Consecutive cofactor clips in that range are disjoint since \(U/(j+1)\le L/j\) for \(j\le N/2\). Thus opposite-rail pairing has to compare different prime sources there. The finite measurements give both signs for this late signed sum. The sign and species budget needed at every shell remain open.
