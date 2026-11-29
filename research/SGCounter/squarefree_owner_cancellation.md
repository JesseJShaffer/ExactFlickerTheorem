# Squarefree cancellation across the primorial square frontier

The [complex Gamma anchor calculation](complex_gamma_anchor.md) encodes each rational owner as a zero or pole, recovers the sharp sum by a contour integral, and gives a one-sided estimate at imaginary Gamma-ratio anchors equivalent to the sharp target. Its high-frequency tail and the interpolation between anchors already meet the error allowance.

The [reciprocal-square follow-up](reciprocal_prime_step.md) derives the exact smoothed next-prime update, locates a moving primorial whose signed bias has a forced sign, and sums all later sources to a rigorously bounded error.

The [one-sided squarefree species criterion](quartic_squarefree_prime_floor.md) gives an equivalent lower bound on \(420m^4\) anchors, its exact next-prime waveform, and the first sign reversal in the large-prime contribution.

For integer \(X\ge1\), put \(M(X)=\sum_{n\le X}\mu(n)\), with \(n\ge1\). Write \(M(0)=0\), and take floors for real arguments. The signed first-owner formula in the question is exact. Two further identities determine which species can supply the cancellation against a particular prime. They also locate a lower bound of order \(X/\log X\) on the error incurred by taking absolute values separately across the largest-prime rows.

## One physical population, two orders of reading it

The least-prime-factor rows give
\[
 M(X)=1-\pi(X)-\sum_{p\le\sqrt X}
 \sum_{\substack{p<c\le X/p\\P^-(c)>p}}\mu(c).
\]
Indeed each squarefree composite \(n=pc\) has the unique owner \(p=P^-(n)\), and \(\mu(pc)=-\mu(c)\). A square factor anywhere in \(c\) gives zero. An \(e=1\) hit at the owner only specifies its own exponent. It leaves the exponents of the other sources free.

For a primorial \(W=\prod_{p\le N}p\) define its clipped divisor sum
\[
 K_W(t)=\sum_{\substack{d\mid W\\d\le t}}\mu(d).
\]
Reading the next prime \(p\nmid W\) gives the exact update \(K_{Wp}(t)=K_W(t)-K_W(\lfloor t/p\rfloor)\). For \(W=1\) the initial value is \(\mathbf1_{t\ge1}\). Every squarefree address factors uniquely as \(n=db\), where \(d\mid W\) takes **all** its prime factors from the anchor and \(b\) has none there. Hence
\[
 M(X)=\sum_{\substack{1\le b\le X\\(b,W)=1}}\mu(b)K_W(\lfloor X/b\rfloor).       \tag{1}
\]
When \(W>1\) and \(bW\le X\), the complete set of divisors contributes zero, by pairing \(d\) with \(qd\) at any fixed \(q\mid W\) for \(q\nmid d\). For clipped sets the update retains the physical boundary. On a factorial frame \(A=N!\), the same physical product reads \(A t_{\rm wave}+r_{\rm slot}=n=db+0\); clipping always uses \(db\le X\). Going from \(A\) to its radical \(W\) preserves the prime alphabet. It does not preserve all prime-power valuations or replace this physical cut. [Flicker square frontier and higher-power placement](../../FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean#L131)

Now take \(y=\lfloor\sqrt X\rfloor,\ W=\prod_{p\le y}p\). A contributing \(b>1\) in (1) must be a prime \(q>y\), since \((y+1)^2>X\). For each such prime, \(X/q<y+1\); every squarefree integer up to \(\lfloor X/q\rfloor\) divides \(W\). Thus
\[
 \boxed{M(X)=K_W(X)-\sum_{\sqrt X<q\le X} M(\lfloor X/q\rfloor).}                \tag{2}
\]
The first term includes the unit and all signed squarefree products made solely of small primes. Each other row has greatest prime factor \(q\). Its cofactor \(1\) supplies the prime term \(-1\); the remaining cofactors give all semiprime and higher-species terms in the same row. This is the exact tie to the prime count. It is valid across square and prime-power onsets. A perfect square of a prime never enters either signed side.

For \(q>\sqrt X\) the first three quotient bands have particularly simple balances.

| Greatest prime \(q\) | Physical cofactors | Signed row |
|---|---|---:|
| \(X/2<q\le X\) | \(1\) | \(-1\) |
| \(X/3<q\le X/2\) | \(1,2\) | \(0\) |
| \(X/4<q\le X/3\) | \(1,2,3\) | \(+1\) |

For \(X\ge4\), the sum of the absolute values of the large-prime rows is therefore at least \(\pi(X)-\pi(X/2)\sim X/(2\log X)\), by the prime number theorem. This exceeds \(X^{1/2+\varepsilon}\) for every fixed \(0<\varepsilon<1/2\) eventually. Consequently an argument summing these rows by magnitude cannot close the proposed bound. A proof using this decomposition has to retain cancellation between distinct greatest primes or between those primes and \(K_W(X)\).

## How much the outer semiprime band actually offsets

Within the square cutoff let \(X^{1/3}<p\le\sqrt X\). Every contributing \(c>p\) is prime because \(c\le X/p<p^2\). The exact positive contribution of this subset of least-owner rows is
\[
 S(X)=\sum_{X^{1/3}<p\le\sqrt X}
       [\pi(\lfloor X/p\rfloor)-\pi(p)].
\]
In fact \(S(X)/\pi(X)\longrightarrow\log 2\). For \(p\) in this band the prime number theorem uniformly gives
\(\pi(X/p)=(1+o(1))X/[p\log(X/p)]\), since \(X/p\ge\sqrt X\).
The total \(\sum\pi(p)\) is at most \(\pi(\sqrt X)^2=O(X/\log^2X)\).
For a continuously differentiable \(f\) on \([1/3,1/2]\), partial summation of the prime number theorem gives
\(\sum_{X^{1/3}<p\le X^{1/2}} f(\log p/\log X)/p
\to\int_{1/3}^{1/2} f(u)\,du/u\).
Taking \(f(u)=1/(1-u)\) gives
\(\int_{1/3}^{1/2}du/[u(1-u)]=\log 2\).
Thus the uncancelled part of the negative prime count after these rows alone is asymptotic to \(-(1-\log 2)\pi(X)\). It must be offset by the lower least-prime rows. This limit uses the prime number theorem and makes no RH assumption.

## A global balance that the quotient bands inherit

For fixed \(k\ge1\) and \(X>(k+1)^2\), the greatest-prime band \(X/(k+1)<q\le X/k\) in (2) contributes exactly
\[
 -M(k)\,[\pi(X/k)-\pi(X/(k+1))].
\]
After division by \(\pi(X)\) its limit is \(-M(k)[1/k-1/(k+1)]\). The corresponding regularized sums obey
\[
 \sum_{k\ge1}M(k)\,[k^{-s}-(k+1)^{-s}]
    =\sum_{n\ge1}\mu(n)n^{-s}=1/\zeta(s),\qquad s>1.
\]
The exchange is absolutely convergent since \(\sum_n|\mu(n)|n^{-s}<\infty\). As real \(s\downarrow1\) the right side tends to zero. This gives a global cancellation of the **regularized** quotient weights. Passing a fixed-band asymptotic through all growing bands of (2) with an \(O_\varepsilon(X^{1/2+\varepsilon})\) error is a separate assertion. The upper limit for a particular band in the finite sum must still be clipped at \(q>\sqrt X\).

### Opposite main terms on the two sides of the square frontier

Let \(G(X)=-\sum_{q>\sqrt X,\,q\le X}M(\lfloor X/q\rfloor)\), so that (2) reads \(M=K_W+G\). Using unconditional classical estimates one can identify even the scale and sign of each of the two remaining terms:
\[
 G(X)=\frac{X}{\log^2X}+O\!\left(\frac{X}{\log^{12/5}X}\right),\qquad
 K_W(X)=-\frac{X}{\log^2X}+O\!\left(\frac{X}{\log^{12/5}X}\right).            \tag{2a}
\]
These are deductions for the physical split from \(|M(t)|\ll_A t/\log^A t\) for each fixed \(A\), and \(\pi(t)=t/\log t+t/\log^2t+O(t/\log^3t)\). Both inputs hold without RH. [Lee and Leong on the Mertens function](https://arxiv.org/abs/2208.06141) · [Axler on prime counts](https://math.colgate.edu/~integers/q22/q22.pdf)

To see the sign, put \(L=\log X,\ z=\exp(L^{1/5})\). Exchange the cofactor and prime sums in \(-G(X)\). The terms with \(c>z\) can be bounded before taking the sum over \(q\): for each contributing \(q\), \(|M(X/q)-M(z)|\ll (X/q)/(\log z)^{40}\). Using \(\sum_{q\le X}1/q\le\sum_{n\le X}1/n\le1+L\) gives a total \(O(X/L^7)\). The remaining terms equal
\(\sum_{c\le z}\mu(c)\pi(X/c)-\pi(\sqrt X)M(z)\); the last term is \(O(\sqrt X\,z)\).
For \(c\le z\), the two-term prime count expands uniformly as
\[
 \pi(X/c)=\frac{X}{c}\left(\frac1L+\frac{1+\log c}{L^2}
               +O\left(\frac{(1+\log c)^2}{L^3}\right)\right).
\]
The sum of the absolute remainders is \(O(X(1+\log z)^3/L^3)=O(X/L^{12/5})\). For the main terms, partial summation with the unconditional \(A=40\) bound gives convergent series \(\sum_n\mu(n)/n=0\) and \(\sum_n\mu(n)\log n/n=-1\). Their values follow from \(1/\zeta(s)=(s-1)+O((s-1)^2)\) as \(s\downarrow1\), by continuity of the series and of its derivative there. Their truncation errors are respectively \(O((\log z)^{-39})\) and \(O((\log z)^{-38})\). Thus \(-G(X)=-X/L^2+O(X/L^{12/5})\). Finally \(K_W=M-G\) gives the second assertion. In particular **even after aggregating all large-prime rows with their signs**, the result and its smooth counterpart are each asymptotically larger than the RH error scale for \(0<\varepsilon<1/2\).

## The remaining all-scale inequality can be tested at squares

It suffices to bound the following discrepancy for every integer \(k\ge1\), with \(W_k=\prod_{p\le k}p\):
\[
 \left|K_{W_k}(k^2)-\sum_{k<q\le k^2}M(\lfloor k^2/q\rfloor)\right|
 \ll_\eta k^{1+\eta}\qquad(\text{each }\eta>0),                 \tag{3}
\]
where \(q\) runs over primes. The inside is exactly \(M(k^2)\) by (2). For \(k^2\le X<(k+1)^2\), \(|M(X)-M(k^2)|\le 2k\) for integer \(X\); take \(\eta=2\varepsilon\). Conversely the proposed full Mertens bound implies (3). Thus the intervals between consecutive **integer** squares already admit the needed error by counting addresses. Estimates only at factorials or primorials do not give this interpolation by interval length. The new prime step updates \(W_k\) whenever \(k\) passes a prime, while the physical endpoints still advance at each integer square. [Mertens criterion and its quantifiers](https://arxiv.org/abs/1406.7326)

### An equivalent smoothed prime count on each square shell

There is a way to use a smoothed comparison at precisely the allowed cost. Let \(L=k^2,\ H=2k+1,\ U=(k+1)^2-1\). Give an address its exact share of the shell prefixes:
\[
 w_k(n)=\#\{L\le x\le U:n\le x\}/H
       =\max(0,\min(1,((k+1)^2-n)/H)).
\]
The complete prime alphabet through the square cutoff is fixed throughout this shell. Write \(\Pi_k(c)=\sum_{q>k,\,q\ {\rm prime}}w_k(cq)\). Averaging (2) at its \(H\) integer endpoints gives the **exact** discrepancy
\[
 \overline M_k=\frac1H\sum_{x=L}^U M(x)
   =\sum_{d\mid W_k}\mu(d)w_k(d)
      -\sum_{c=1}^k\mu(c)\Pi_k(c).                              \tag{4}
\]
Here \(cq\le U\) and \(q\ge k+1\) imply \(c\le k\); hence every squarefree cofactor in the second term lives in the known alphabet. The \(c=1\) term is the physical prime count above \(k\) with the same taper. The other terms count the same prime sources in the clips obtained by dilation by \(c\). This formula requires only signed divisors of the known primorial, earlier cofactor signs, and readings of prime addresses. In particular the right side uses no Mertens values near \(k^2\) as inputs.

For every integer \(x\) in the shell, \(|M(x)-\overline M_k|\le H^{-1}\sum_{t=L}^U|x-t|\le k\), since \(|\mu(n)|\le1\) and the average distance is largest at an endpoint. Therefore a uniform \(O_\eta(k^{1+\eta})\) bound on the signed right side of (4) suffices for RH, and the full Mertens criterion conversely implies it. Smoothing here is exact apart from this explicitly bounded removal of the average. It preserves both the phase and sign of every included source. The unknown estimate is how closely the signed prime counts over these related clips track the primorial divisor sum.

Here is a separate reference count obtainable from the square absorber. If \(O(X)\) counts squarefree addresses with an odd number of prime factors, it includes \(\pi(X)\) and all the pure \(P\)-3, \(P\)-5, and higher odd species. Then \(2O(X)=Q(X)-M(X)\), where \(Q(X)=\sum_{n\le X}\mu(n)^2\). The identity \(\mu(n)^2=\sum_{d^2\mid n}\mu(d)\) gives \(Q(X)=X/\zeta(2)+O(\sqrt X)\) directly: the floor errors cost at most \(y\), and the omitted tail at most \(X\sum_{d>y}d^{-2}\le X/y\). Thus (3) equivalently asks for \(O(k^2)=k^2/[2\zeta(2)]+O_\eta(k^{1+\eta})\). The absorber supplies an unconditional reference density and error for the total squarefree count. The remaining quantity is its division by parity.

## Characters and the active Lean module

For a Dirichlet character \(\chi\), insert \(\chi(d)\mu(d)\) in \(K_W\) and \(\chi(n)\mu(n)\) in \(M\). The update at \(p\) acquires a multiplier \(-\chi(p)\); each greatest-prime row becomes \(-\chi(q)M_\chi(\lfloor X/q\rfloor)\). The prime term is \(-\sum_{p\le X}\chi(p)\). A complete divisor set has total \(\prod_{p\mid W}(1-\chi(p))\). Inert primes double a complete twisted factor and ramified primes contribute a factor one. A split prime gives zero. Thus complete untwisted cancellation does not transfer to an arbitrary twisted alphabet.

At \(k=2\), the Lean continuation is \(\zeta(s)/\zeta(2s)\), with ordinary-series coefficients \(\mu(n)^2\) on \(\Re s>1\). The signed series here is \(1/\zeta(s)\). These have different coefficients and share a connection through the zero-free region in the right half-strip. The Jacobi-theta formula gives a \(\sqrt X\) main term **with explicit corrections** for its smooth square channel. [Continuation equivalence](../../RiemannHypothesis/Research/AllKAbsorberStripContinuationAndRoughTowerBridge.lean#L295) · [Theta identity](../../RiemannHypothesis/Research/SmoothFlickerPSJacobiThetaBridge.lean#L290)

A direct coefficient-level connection to the prime powers in the Li–Laguerre route is
\[
   \mu(n)\log n=-\sum_{p^a\mid n,\ a\ge1}(\log p)\mu(n/p^a).
\]
For squarefree \(n\) the right side collects \(\mu(n)\log p\) once per prime. If exactly one source \(p\) is repeated with exponent \(e\), only the two depths \(e-1,e\) can contribute, and their signs cancel. With two repeated sources every summand vanishes. This identity is a signed connection to the same von Mangoldt prime powers; it does not provide the Laguerre weights or the required growth estimate in their order. [Li–Laguerre equivalence](../../RiemannHypothesis/Research/LiArchimedeanLaguerreWeld.lean#L312)

## Integer replay

The replay checks direct quotient-pulse factorization, the least-owner sum, the primorial update, (1), (2), and the outer semiprime formula in the ordinary weight and two character weights. It covers 280 distinct endpoints through 40,321, including both sides of selected factorials, primorials and squares. A separate loop checks (4) with integer weights and its error at every address on 15 complete shells for all three weights. Sample ordinary results follow. The finite tests check the identities. The asymptotics follow from the paper derivations above. The uniform signed error (3) remains unproved by this argument. [Reproduction script](check_squarefree_owners.py)

| \(X\) | \(\pi(X)\) | Outer semiprimes | \(K_W(X)\) | Large GPF contribution | \(M(X)\) |
|---:|---:|---:|---:|---:|---:|
| 100 | 25 | 7 | 0 | 1 | 1 |
| 2,310 | 343 | 96 | −29 | 28 | −1 |
| 30,030 | 3,248 | 1,323 | −310 | 326 | 16 |
| 40,320 | 4,231 | 1,916 | −409 | 394 | −15 |

~~~sh
python3 -B check_squarefree_owners.py
~~~
