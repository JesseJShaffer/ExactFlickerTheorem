# Complex Gamma anchors for the signed squarefree owner count

Use \(A(w)=\Gamma(1+w)\) for a complex center wherever it is finite. At \(w=N\) this takes the value \(N!\). A centered physical coordinate is \(z=A(w)+u\). Integer strike \(n\) appears at \(u=n-A(w)\). The source list can still be advanced one prime at a time, independently of the choice of center. Below is a meromorphic function that places **the actual Möbius signs** at those strikes, a smooth readout on imaginary Gamma-ratio anchors, and a one-sided bound on that readout equivalent to the requested all-scale bound. The equivalence and sampling estimates are paper results. The final one-sided estimate still needs an independent proof. [Gamma function supplied in the discussion](https://en.wikipedia.org/wiki/Gamma_function) · [NIST Gamma products](https://dlmf.nist.gov/5.8)

## The prime and its descendants in one Gamma update

Let \(G(z)=e^{\gamma z}/\Gamma(1-z)\), where \(\gamma\) is Euler's constant. The Weierstrass product is \(G(z)=\prod_{n\ge1}(1-z/n)e^{z/n}\). This entire base has a simple zero at every positive integer, \(G(0)=1\), and \(\log G(z)=O(z^2)\) near zero. For a finite prime alphabet with product \(W\), start at \(H_1=G\) and advance by
\[
 H_{Wp}(z)=H_W(z)\,H_W(z/p)^{-2}\,H_W(z/p^2),\qquad p\nmid W .
 \tag{1}
\]
Quotients are meromorphic, with removable cancellations taken before evaluation at a strike. Equivalently \(H_W(z)=\prod_{d\mid W^2}G(z/d)^{a(d)}\), where \(a\) is multiplicative on these divisors, \(a(p)=-2,\ a(p^2)=1\). Formula (1) applies to the full address \(z=A(w)+u\), including the center when it is regular. At a zero or pole use its signed order in the local coordinate. The exponential normalization makes the infinite extension converge without introducing a free linear term.

At a positive integer \(n\), write \(n_W=\prod_{p\mid W}p^{v_p(n)}\). The order of \(H_W\) there is \(\sum_{d\mid n,\ d\mid W^2}a(d)=\mu(n_W)\). At a new \(p\) the three local cumulative weights are \(1,\ 1-2=-1,\ 1-2+1=0\), according as \(v_p(n)=0,1,\ge2\). Thus a new prime itself acquires a pole, a squarefree product with one earlier source acquires a zero, and a repeated source acquires order zero. In the physical window \(n\le X\), after the square-root frontier each outstanding \(n=pc\) with \(p>\sqrt X\) has all cofactor sources already present. Its order changes by \(-2\mu(c)\). The prior order was \(+\mu(c)\). The completed order is \(-\mu(c)\), giving \(-1\) at the prime and exactly the correct signs at its descendants. [Native square frontier](../../FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean) · [Original LPF and GPF sums](squarefree_owner_cancellation.md)

For example, adjoining 5 to the sources 2 and 3 changes the orders at \(5,15,25,30\) respectively from \((+1,-1,+1,+1)\) to \((-1,+1,0,-1)\). This single step ties a prime, two distinct squarefree ranks, and a repeated-power address to the same source.

A rank marker \(v\) retains the full squarefree contributor count. Replace the exponent pair \((-2,1)\) for the two scaled copies of the preceding function in (1) by \((v-1,-v)\). The resulting local orders are \(1,v,0\). Upon completion the order polynomial at \(n\) is \(\mu(n)^2 v^{\omega(n)}\), with the unit contributing 1. Its rank-one coefficient gives the primes and its higher coefficients give the pure squarefree composite species. For integer \(v\) all exponents are ordinary meromorphic orders. A formal \(v\) can instead be used in the logarithmic derivative, with polynomial residues and no choice of a complex power. In particular \(v=1\) counts every squarefree address and \(v=-1\) gives the signed ledger.

For the signed specialization the infinite product \(H(z)=\prod_{d\ge1}G(z/d)^{a(d)}\) defines a meromorphic function. On each compact set finitely many small \(d\) account for local zeros and poles. The remaining logarithms converge normally because \(\sum |a(d)|/d^2<\infty\) follows from \(|a|\le {\bf1}*{\bf1}\). Rearranging the absolutely convergent tails of the genus-one products gives
\[
 H(z)=\prod_{n\ge1}\big[(1-z/n)e^{z/n}\big]^{\mu(n)} .
\]
Consequently, for integer \(X\ge1\), the argument-principle integral of \(H'/H\) along the positively oriented circle \(|z|=X+\tfrac12\), divided by \(2\pi i\), equals exactly \(1-\pi(X)-\sum_{p\le\sqrt X}B_p^{(1)}(X)=M(X)\). Here \(z\) is the physical address variable. The Mellin exponent \(s\) appearing below is a separate variable.

## Imaginary-axis readout and the one-sided estimate

For \(R>0\) take the logarithmic derivative with respect to radius,
\[
 S(R)=R\frac{d}{dR}\log |H(iR)|
     =\sum_{n\ge1}\mu(n)\frac{R^2}{n^2+R^2}.
 \tag{2}
\]
Indeed each elementary factor has log modulus \(\tfrac12\log(1+R^2/n^2)\). On compact positive \(R\)-intervals both series and differentiated series converge absolutely. For a finite source list, Euler reflection gives \(|G(iR)|^2=\sinh(\pi R)/(\pi R)\). Its base trace is \(S_1(R)=(\pi R\coth(\pi R)-1)/2\). The trace of \(H_{Wp}\) is \(S_W(R)-2S_W(R/p)+S_W(R/p^2)\). Thus actual source placement and imaginary-axis evaluation use the same update. [Gamma reflection](https://dlmf.nist.gov/5.5)

For \(1<\Re s<2\),
\[
 \int_0^\infty S(R)R^{-s-1}\,dR
 =\frac{\Gamma(s/2)\Gamma(1-s/2)}{2\zeta(s)}
 =\frac{\pi}{2\sin(\pi s/2)\zeta(s)}.
 \tag{3}
\]
Substitute \(R=n\sqrt u\) into each term of (2), use the beta integral and sum \(\mu(n)n^{-s}\). Absolute convergence on this strip justifies the exchange. The numerator has no zeros there or in \(0<\Re s<2\). The project's Li–Laguerre weld uses a different operation on the completed \(L\)-function's Archimedean digamma term and preserves a \(6!\) coefficient bisection. Formula (3) instead takes the Mellin transform of the signed physical species. [Euler beta integral](https://dlmf.nist.gov/5.12) · [Existing Li–Laguerre theorem](../../RiemannHypothesis/Research/LiArchimedeanLaguerreWeld.lean#L312)

Use the meromorphic Gamma coordinate \(z(w)=i[\Gamma(w+1/2)/\Gamma(w)]^4\). Its positive integer parameters give \(z(m)=iR_m\). This is a choice of sampling positions, independent of any observed sign. By the recurrence and log convexity of Gamma,
\[
 \frac{m^4}{(m+1/2)^2}\le R_m\le m^2,\qquad
 \frac{R_{m+1}}{R_m}=(1+1/(2m))^4 .
 \tag{4}
\]
The upper inequality follows by interpolation between \(\Gamma(m)\) and \(\Gamma(m+1)\). The lower follows by interpolating at \(m+1\) between \(m+1/2\) and \(m+3/2\). Adjacent radii differ by \(O(\sqrt{R_m})\). In fact linear interpolation of the *signed trace* between them costs only \(O(1)\). For the individual kernels \(f_n(R)=R^2/(n^2+R^2)\),
\[
 |f_n''(R)|=\frac{2n^2|n^2-3R^2|}{(n^2+R^2)^3}
 \le\frac6{n^2+R^2},\qquad |S''(R)|\le3\pi/R .
\]
The last bound follows by integral comparison. The linear interpolation remainder is bounded by the maximum second derivative times the squared interval length divided by 8. [Gamma recurrence](https://dlmf.nist.gov/5.5) · [Gamma convexity](https://dlmf.nist.gov/5.5#iv)

**Criterion.** The requested Mertens estimate is equivalent to the one-sided bounds \(S(R_m)\le C_\epsilon R_m^{1/2+\epsilon}\) for all \(m\) and each \(\epsilon>0\). Equivalently the population with an odd number of distinct prime sources must satisfy the lower bound below. This population includes the primes and the pure P-3, P-5, and higher odd squarefree species.
\[
 \boxed{\displaystyle
 \mathcal O(R_m):=\sum_{\mu(n)=-1}\frac{R_m^2}{n^2+R_m^2}
 \ \ge\ \frac{3}{2\pi}R_m-C_\epsilon R_m^{1/2+\epsilon}.}
 \tag{5}
\]

For the forward implication integrate (2) by parts against the sharp Mertens bound. If \(|M(t)|\ll t^\alpha,\ 1/2<\alpha<1\), the integral \(\int_0^\infty t^\alpha 2tR^2/(t^2+R^2)^2\,dt\) is \(O_\alpha(R^\alpha)\). Conversely (4) and the chord bound transfer a one-sided bound from the sampled radii to all \(R\ge1\). For fixed \(\alpha=1/2+\epsilon<1\), the Mellin transform on \([1,\infty)\) of \(C R^\alpha-S(R)\) is initially
\[
 \frac{C}{s-\alpha}
 -\frac{\pi}{2\sin(\pi s/2)\zeta(s)}
 +\int_0^1 S(R)R^{-s-1}\,dR .
\]
The last term is holomorphic for \(\Re s<2\) since \(S(R)=O(R^2)\) near zero. Choose \(C\) to make the integrand nonnegative. The displayed continuation is regular on the real interval \((\alpha,2)\): \(\zeta\) is negative on \((0,1)\) by the alternating eta series, and \(1/\zeta\) vanishes at 1. Landau's theorem for a nonnegative Mellin transform now places the abscissa of convergence at most at \(\alpha\). A zeta zero with \(\alpha<\Re s<1\) would give a pole in that holomorphic domain. Taking every \(\epsilon>0\) and using zeta symmetry gives RH and hence the sharp Mertens estimate. For (5) sum \(\mu^2(n)f_n(R)\) by parts using \(\sum_{n\le t}\mu^2(n)=t/\zeta(2)+O(\sqrt t)\). This unsigned mass is \(\pi R/(2\zeta(2))+O(\sqrt R)\), since the half-line integral of the kernel is \(\pi R/2\). Then \(2\mathcal O=\sum\mu^2 f_n-S\) and \(\pi/(4\zeta(2))=3/(2\pi)\). [Landau's argument for Mellin transforms](https://eudml.org/serve/10897/accessibleLayeredPdf/0) · [Mertens criterion](https://arxiv.org/abs/1406.7326)

Two unconditional checks constrain any proposed proof of (5).

* On \(\sigma=1+1/\log R\) for \(R\ge e^2\), the Mellin inversion integral for \(S(R)\) at \(|\Im s|>T\ge1\) costs \(O(R\log R\,e^{-\pi T/2})\) in absolute value. This follows from (3), \(|1/\zeta(s)|\le\zeta(\sigma)\), and the sine factor. The identical estimate holds at every finite source stage because its Dirichlet series has coefficients \(\mu(n_W)\) of modulus at most 1. Thus \(T=(\log R+2\log\log R)/\pi+1\) already puts all higher imaginary Mellin frequencies within \(O(\sqrt R)\). The remaining low-frequency integral must be controlled as \(R\) grows.
* For each \(0<\alpha<1/2\), both \(S(R_m)/R_m^\alpha\) and its negative are unbounded above. An upper or lower bound of that order eventually on these same samples would extend by the \(O(1)\) interpolation error. Applying the preceding Landau argument with the appropriate sign would exclude even the verified zeros on the critical line. Thus the nearly flat finite values below cannot extend to a bounded trace. [Verified critical-line zeros](https://arxiv.org/abs/2004.09765)

## A finite Gamma product with a square-root tail allowance

There is a version of the criterion directly in terms of Gamma **values**. Let \(\ell(R)=\log|H(iR)|\). Its Mellin transform on \(1<\Re s<2\) is (3) divided by \(s\), by integration by parts. Its second derivative satisfies \(|\ell''(R)|\le\sum_{n\ge1}1/(n^2+R^2)\le\pi/(2R)\), by differentiating \(\tfrac12\log(1+R^2/n^2)\). The chord and one-sided Landau arguments therefore work for \(\ell(R_m)\) as well. The forward direction follows by integrating \(S(R)/R\).

Set \(P=m^3,\ W=\prod_{p\le P}p\), and use the finite positive product
\[
 {\cal G}_m=|H_W(iR_m)|^2
 =\prod_{d\mid W^2}\left(\frac{\sinh(\pi R_m/d)}{\pi R_m/d}\right)^{a(d)} .
\]
Its logarithm differs from \(2\ell(R_m)\) by at most \(2\zeta(2)m\). Indeed the physical orders can differ only on multiples of primes \(p>P\), by at most two there. Use \(\log(1+R_m^2/n^2)\le R_m^2/n^2\), sum multiples of each missing prime, and use \(\sum_{p>P}p^{-2}\le1/P\) and \(R_m\le m^2\). Thus a sufficient and necessary **finite Gamma-product inequality** is
\[
 \forall\eta>0\quad \log{\cal G}_m\le C_\eta m^{1+\eta}\qquad(m\ge1).
 \tag{6}
\]
The cutoff \(m^3\) controls the cumulative effect of missing primes on this smooth complex observation. In a sharp physical window \(n\le X\), classification still uses the square frontier of \(X\). Inequality (6) requires cancellation inside a product obtained by the explicit prime rule (1).

The missing prime bias can actually be calculated to much greater accuracy. For an integer \(P\ge1\) write \({\cal G}_P(R)=|H_W(iR)|^2\) with \(W=\prod_{p\le P}p\), and set
\[
 D_P=\zeta(2)\prod_{p\le P}(1-p^{-2})^2-\frac1{\zeta(2)} .
\]
The first expression before subtraction is the second reciprocal moment of \(\mu(n_W)\). The moments match at every address supported by the prime prefix. On the others, use \(0\le u-\log(1+u)\le u^2/2\) with \(u=R^2/n^2\). Summing the error over multiples of each missing prime gives
\[
 \left|\,\log {\cal G}_P(R)-2\ell(R)-R^2D_P\,\right|
 \le R^4\zeta(4)\sum_{p>P}p^{-4}
 \le\frac{\zeta(4)R^4}{3P^3}.                                    \tag{7}
\]
This correction **has a forced sign** whenever \(R\le P+1\): the full difference \(\log{\cal G}_P(R)-2\ell(R)\) is positive. In fact
\[
 D_P=\zeta(2)^{-1}\left[\prod_{p>P}(1-p^{-2})^{-2}-1\right]
 \ \ge\ 2\zeta(2)^{-1}\sum_{p>P}p^{-2}.
\]
The ratio of the error in (7) to this lower estimate for \(R^2D_P\) is at most \(\zeta(2)\zeta(4)R^2/(2(P+1)^2)<1\). At \(P=m^3,\ R=R_m\) the absolute error in the **calculated bias** is at most \(\zeta(4)/(3m)\). Alternatively, taking \(P=\lceil m^{7/3}\rceil\) still gives an error \(O(m)\) after subtracting \(R_m^2D_P\). One may therefore use this smaller source list in (6) provided the known bias is subtracted. These are unconditional estimates for the effect of every omitted source together. The signed size of the corrected prefix itself remains to be bounded.

More precisely, let \(\Theta\) be the supremum of real parts of the nontrivial zeta zeros. Each sign of the sampled trace separately has growth exponent \(\Theta\):
\[
 \limsup_{m\to\infty}\frac{\log(1+\max(\pm S(R_m),0))}{\log R_m}=\Theta .
\]
These are two equalities. For the lower bounds, a one-sided bound with exponent \(0<\alpha<\Theta\) would exclude a zero with real part \(>\alpha\) by the same Landau argument. For the upper bounds, if \(\Theta=1\) use \(|S(R)|\le\pi R/2\). Otherwise take \(\Theta<\sigma<1\) and move the inversion line in (3) to \(\Re s=\sigma\). To justify the shift, \(1/\zeta\) has at most polynomial growth on the intervening vertical strip. For large \(|t|\), take the logarithm of \(\zeta\) on a disk centered at \(2+it\) of fixed radius strictly between \(2-\sigma\) and \(2-\Theta\), with the Euler-product branch at the center. The disk is free of poles and zeros. The elementary integral continuation \(\zeta(s)=s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}dx\) gives \(\log|\zeta(s)|=O(\log(2+|t|))\) as an upper bound there. Borel–Carathéodory bounds \(|\log\zeta|\) by the same order on a slightly smaller disk still reaching \(\Re s=\sigma\). Exponential decay of the sine multiplier now makes the shifted integral absolutely convergent and gives \(S(R)=O_\sigma(R^\sigma)\). Let \(\sigma\downarrow\Theta\). This identifies the exponent that the source-product argument would have to bound from above.

The disk estimate used in the shift is the classical Borel–Carathéodory theorem applied to a branch of the logarithm in a zero-free disk. [Ramaré, local method of Landau](https://ramare-olivier.github.io/GdT-TAN2012/LandauLocal.pdf)

## A finite observation from the local square frontier

At \(R=R_m\) use \(V=2m^2\), \(J\ge1\), and evaluate
\[
 S_{V,J}(R)=\sum_{n\le V}\mu(n)f_n(R)+
 \sum_{j=1}^{J}(-1)^{j-1}R^{2j}
 \left(\frac1{\zeta(2j)}-\sum_{n\le V}\frac{\mu(n)}{n^{2j}}\right).
\]
The bracket gives the signed mass beyond the clip at this moment. The geometric-series remainder at each \(n>V\), followed by an integral comparison, gives
\[
 |S(R)-S_{V,J}(R)|\le
 \frac{R^{2J+2}}{(2J+1)V^{2J+1}}
 \le\frac{m^2}{2(2J+1)4^J}.
\]
Thus \(J=1+\lceil\log_4 m\rceil\) suffices at square-root accuracy. The physical addresses through \(2m^2\) require prime sources only through \(\lfloor\sqrt{2}\,m\rfloor\) to read their exact squarefree signs. The positive even zeta constants are available from rational Bernoulli numbers and powers of \(\pi\). This removes the physical tail at the required cost while preserving the unknown signed finite estimate.

The replay checks 704,512 local orders against independent physical factorization updates and evaluates eight nonreal Gamma product steps and their imaginary-axis reflection identities at 65 decimal digits. The following are outward enclosures for the **infinite** signed trace and for the bias \(\Delta_m=\log{\cal G}_{m^3}(R_m)-2\ell(R_m)\). They use rational interval arithmetic, the Gamma half-integer formula, and the analytic tail estimates above. Two small finite Gamma products were also checked numerically against an independent direct log sum over 5,000 addresses with an unsigned tail enclosure. These new calculations are on paper and in Python. Run the script with the project virtual environment's Python and the flag `-B`. [Replay script](check_gamma_anchor.py)

| \(m\) | Physical cap \(V\) | \(J\) used | Enclosure of \(10^6 S(R_m)\) | Enclosure of \(10^3\Delta_m\) |
|---:|---:|---:|---:|---:|
| 1 | 2 | 6 | [136592, 136593] | [340, 449] |
| 2 | 8 | 7 | [−541791, −541790] | [307, 446] |
| 3 | 18 | 7 | [−1398659, −1398655] | [537, 665] |
| 4 | 32 | 8 | [−1734614, −1734612] | [665, 778] |
| 8 | 128 | 9 | [−1972561, −1972557] | [1130, 1203] |
| 12 | 288 | 9 | [−1993380, −1993366] | [1554, 1607] |
