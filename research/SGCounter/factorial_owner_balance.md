# The adaptive factorial cutoff and the remaining squarefree signs

In the [two-window test](two_window_prime_floor.md), the required main term \(3A^2\) can be reached using only divisors through \(D\sim2\sqrt{eA}\). There is an unconditional error estimate for every factorial row through this cutoff. After the crossing, every physical address with a prime factor above the square frontier already has its final weight. The signed corrections from at most three distinct sources, together with the large repeated-factor corrections of every order, have a positive balance. The remaining signs can be read in a strip of divisor and cofactor coordinates, both of square-root size.

## The continuum calculation for the clipped factorials

Write \(A=420m^4\), \(y=\lfloor\sqrt{4A}\rfloor\), \(W=y\#\), \(\tau_A(t)=\max(0,\min(2(t-A),4A-t))\), and \(f(t)=\tau_A(t)\log t\) on its support, zero elsewhere. Let \(T=\sum_p f(p)=\log P(A)\). For \(Y\) a positive integer define
\[
 F_d=\sum_{k\ge1}f(dk),\quad H_Y=\sum_{\substack{d\mid W\\d\le Y}}\mu(d)F_d,\quad
 S_Y=\sum_{\substack{d\mid W\\d\le Y}}\frac{\mu(d)}d,\quad
 I=\int f(t)\,dt=3A^2(\log A+\kappa),\quad \kappa=\tfrac{10}{3}\log2-\tfrac32.
\]
Here the finite sums \(F_d\) are exactly the three clipped log-factorial expressions in the preceding note. To obtain \(I\), apply the same three-scale difference to \(\int_0^z (z-t)\log t\,dt=(z^2/2)\log z-3z^2/4\). For every \(Y\),
\[
 |H_Y-I S_Y|\le \frac{Y(Y+1)}{16}\,[6\log(4A)+8].                      \tag{1}
\]
On a cell of width \(d\), integrating its endpoint chord incurs at most \(d^2/8\) times the variation of \(f'\) on the cell. This follows by integrating the linear-interpolation tent against the second derivative measure. Summing the cells, then dividing by \(d\), gives \(|F_d-I/d|\le d\,\mathrm{Var}(f')/8\). At the three knots the derivative jumps have absolute sum at most \(6\log(4A)\). On the two open intervals, \(\int|2\tau'_A/t-\tau_A/t^2|\,dt\le4\log4+2<8\). Summing this error even with unsigned coefficients gives (1).

## An actual crossing near the square frontier

Set \(m_1(Y)=\sum_{d\le Y}\mu(d)/d\). Throughout \(y\le Y\le2y\) there is an exact tie to a positive prime count:
\[
 S_Y=m_1(Y)+\sum_{y<q\le Y,\ q\ {\rm prime}}\frac1q.                    \tag{2}
\]
The only squarefree \(d\le2y\) which are missing from the divisors of \(W\) are the individual primes \(q>y\). Their coefficient in \(m_1\) is \(-1/q\). Each prime is generated from the square-frontier source alphabet at this scale. The cutoff may also be computed using just the divisors of \(W\) on the left.

Choose the **first** \(D\in[y,2y]\) with \(S_D\ge1/(\log A+\kappa)\). It exists for all sufficiently large \(A\) and \(D/y\to\sqrt e\). Indeed the classical unconditional Mertens estimate and partial summation give \(m_1(Y)\ll_b(\log Y)^{-b}\) for every fixed \(b\). The limiting series \(\sum\mu(n)/n=0\) follows by taking \(s\downarrow1\) in \(1/\zeta(s)\) using the same tail estimate. The prime number theorem with its logarithmic remainder gives, uniformly for \(Y\in[y,2y]\), \(\sum_{y<q\le Y}1/q=\log(Y/y)/\log y+O(1/\log^2 y)\). The two endpoints therefore bracket the threshold because \(\log y/(\log A+\kappa)\to1/2<\log2\). At the first crossing the overshoot is at most \(1/D\), giving the stated limit. These estimates require no RH-scale prime number theorem. [Unconditional Mertens bounds](https://arxiv.org/abs/2208.06141) · [Prime counts with logarithmic remainder](https://math.colgate.edu/~integers/q22/q22.pdf)

Substituting \(D\le2y\) in (1) now gives the one-sided and two-sided head estimates
\[
 3A^2-O(A\log A)\ \le H_D\ \le 3A^2+I/D+O(A\log A).                  \tag{3}
\]
In particular its absolute discrepancy is \(O(A^{3/2}\log A)\). This is a signed sum of known factorial rows. All results below use the same \(D\).

## Predicted corrections on each physical address

For \(A<n<4A\), let \(g\) be the product of the distinct primes dividing both \(n\) and \(W\). Define
\[
 r_D(n)={\bf1}_{\mathbb P}(n)-\sum_{d\mid g,\ d\le D}\mu(d).
\]
If \(g\le D\), then \(r_D(n)=0\) by the exact square-frontier primality test. In particular **every address having a prime factor \(q>y\) is finished**: the remaining cofactor is less than \(\sqrt{4A}\), hence at most \(y\). Otherwise \(g>D\), every prime of \(n\) is at most \(y\), \(g=\operatorname{rad}(n)\), and \(b=n/g\) records all the excess powers. The strict complementary-divisor formula is
\[
 r_D(n)=\mu(g)\!\sum_{\substack{e\mid g\\eD<g}}\!\mu(e).              \tag{4}
\]
It counts the divisors \(d>D\) by setting \(e=g/d\). This includes the equality convention when \(D\mid g\).

For \(g>D\) write \(r=\omega(g)\) for the number of distinct sources. One source cannot occur. With two sources, \(r_D(n)=+1\), regardless of their exponents. With three sources it is \(2-j\), where \(j\) is the number of the three two-prime products at most \(D\). A negative row requires \(j=3\), hence \(g^2\le D^3\) by multiplying those products. It then has \(b=n/g\gg A^{1/4}\). In particular all squarefree three-source rows have nonnegative correction for sufficiently large \(A\). These are statements about the reflected factorial correction. The original Möbius contribution of a squarefree three-prime number is still \(-1\).

## A positive balance after paying for all large excess powers

Use the integer threshold \(U=\max(1,\lfloor\log_2 A\rfloor)^6\). Define the signed amount \(B(A)\) on all rows with \(g>D\) that have either \(r\le3\) or \(b>U\), counting their union once, with weights \(r_D(n)f(n)\). Then
\[
 B(A)\gg \frac{A^2}{\log A}                                             \tag{5}
\]
for all sufficiently large anchors. A subset of squarefree two-source rows already supplies this much. Choose two distinct primes in \((5\sqrt A/4,4\sqrt A/3]\). Their product lies in \((25A/16,16A/9]\), has \(\tau_A(n)\ge9A/8\), and gets one positive correction. The prime number theorem supplies \(\gg A/\log^2 A\) different pairs.

To bound the total loss, let \(x=4A\) and \(h(n)=2^{\omega(n)}(n/\operatorname{rad}(n))^{3/4}\). Then \(\sum_{n\le x}h(n)\ll x(\log x)^2\). Take \(s=1+1/\log x\) and bound the sum by \(x^s\sum h(n)n^{-s}\). The Euler factor of that series is \(1+2p^{-s}/(1-p^{3/4-s})\). Multiplication by \((1-p^{-s})^2\) gives at most \(1+C p^{-5/4}\), uniformly for \(s>1\); the linear terms in \(p^{-s}\) cancel. The product of these upper bounds converges, and \(\zeta(s)\le1+1/(s-1)\). As \(|r_D(n)|\le2^{\omega(n)}\) on composites, the absolute correction over **all** \(b>U,\ g>D\) is
\[
 \ll A^2(\log A)^3/U^{3/4}\ll A^2/(\log A)^{3/2}.
\]
Every three-source negative row lies in this set eventually. All remaining one-, two- and three-source corrections are nonnegative. This proves (5). A correction paid from this positive balance can still individually exceed the final \(A^{3/2+\epsilon}\) tolerance.

## What is still needed at four or more sources

Write \(C(A)=\sum r_D(n)f(n)\) on the remaining rows \(g>D,\ r\ge4,\ b\le U\). The exact comparison is
\[
 T=H_D+B(A)+C(A).
\]
The independent all-scale step is the lower bound \(B(A)+C(A)\ge -O_\epsilon(A^{3/2+\epsilon})\) for every positive \(\epsilon\). By (3) and the two-window theorem it is sufficient, and ordinary RH implies it. Unconditional prime number estimates already give \(T-3A^2=O_k(A^2/\log^k A)\) for every fixed \(k\), by partial summation. Thus \(C(A)=-B(A)+O_k(A^2/\log^k A)\); (5) shows that \(C(A)\) itself is eventually negative and large in magnitude. Absolute-value estimates for \(C\) alone lose the required cross-species cancellation.

The sign left in \(C\) has a specific small-scale location. For each such \(n\), put \(p=P^-(g)\). Pair the \(p\)-free divisors \(u\mid g/p\) with \(pu\) in the head. This gives
\[
 r_D(n)=-\!\sum_{\substack{u\mid g/p\\ D/p<u\le D}}\!\mu(u),\qquad
       n=p\,u\,v\,b,\quad v=g/(pu)<4A/(bD).                              \tag{6}
\]
Here \(p\le(4A)^{1/4}\), \(u\le D\le2y\), \(v<4A/D=O(\sqrt A)\), and \(u,v,p\) are pairwise coprime with all their primes in the source alphabet. The factor \(b\) has support in \(puv\). For a factorial wave \(V=N!\) the same sample satisfies \(Vt_{\rm wave}+r_{\rm slot}=u(pvb)\), with physical clipping \(A<n<4A\). Thus the unresolved signed coefficient is read on \(u\), in a specified multiplicative interval with explicit cofactor. Squarefree four-source losses are real: four distinct primes in \((1.1A^{1/4},1.12A^{1/4}]\) have all six pair products below \(D\) and every triple above it for large \(A\). Their head weight is \(1-4+6=3\) and their correction is \(-3\).

## Independent numerical checks

The script computes (2) with exact rational arithmetic and certifies the first crossing with directed integer bounds for the logarithmic threshold. It builds the head by clipping every physical divisor row, reads each physical factorization separately, and checks (4) and (6) address by address. All column intervals are outward enclosures of log weights. The large-\(A\) proof of (5) is analytic. Finite samples include three-source losses, as predicted by the \(g^2\le D^3\) test. [Exact Python replay](check_factorial_owner_balance.py)

| \(A\) | \(D\) | \(H_D-3A^2\) | \(B(A)\) | \(C(A)\) |
| ---: | ---: | ---: | ---: | ---: |
| 420 | 65 | [23,485, 23,486] | [134,944, 134,945] | [−168,096, −168,095] |
| 6,720 | 303 | [3,559,910, 3,559,911] | [76,114,843, 76,114,844] | [−80,251,974, −80,251,973] |
| 34,020 | 635 | [36,405,790, 36,405,791] | [2,754,326,897, 2,754,326,898] | [−2,799,010,609, −2,799,010,608] |
| 107,520 | 1,177 | [248,088,878, 248,088,879] | [30,211,207,225, 30,211,207,226] | [−30,498,882,157, −30,498,882,156] |

## Fixed even ranks and an explicit five-source loss

The earlier positive balance (5) can be strengthened to \(B(A)\gg A^2\). Take two distinct primes \(A^{.31}<p<q\le A^{.32}\), then choose a third prime \(t\) between \(3A/(2pq)\) and \(7A/(4pq)\). For large \(A\), \(q<t<y\), every pair product exceeds \(D\asymp\sqrt A\), and \(n=pqt\) is in the interior of the tent. Each of these rows has \(r_D=+2\) and \(f(n)\gg A\log A\). The prime number theorem gives \(\gg A/(pq\log A)\) choices for \(t\), uniformly in \(p,q\). Partial summation gives \(\sum_{A^{.31}<p\le A^{.32}}1/p\to\log(.32/.31)>0\), and the diagonal sum of \(1/p^2\) tends to zero. The smallest two primes identify each row uniquely. There are \(\gg A/\log A\) rows, and the absolute cost of the repeat-heavy exceptions in the proof of (5) is \(o(A^2)\). [Prime count input](https://math.colgate.edu/~integers/q22/q22.pdf)

For each **fixed even rank** \(r\ge4\), the weighted absolute correction on \(g>D,\ b\le U\) is
\[
 \sum_n |r_D(n)| f(n)
 \ll_r \frac{A^2(\log\log A)^{r-1}}{\log A}=o_r(A^2).
 \tag{7}
\]
To see the placement, pair the squarefree divisors as \(\{d,g/d\}\). Since \(D^2\ge g\) eventually, every pair has a head member. Both signs agree when \(r\) is even. Taking one sign per pair sums to zero by \(\sum_{d\mid g}\mu(d)=0\). Thus \(r_D(n)\) equals minus the sum of those signs over the pairs with **both** members at most \(D\). The pair \(\{1,g\}\) cannot qualify. Complete each member to the product of the full prime powers it owns in \(n\). This produces \(x_1x_2=n\), both \(x_i\le DU\) and \(x_i>A/(DU)\). Each pair of completed factors recovers its radical pair and its physical address. This includes every placement of repeated primes on these rows.

There are \(O(1+\log U)=O(\log\log A)\) dyadic bins for \(x_1\), since \(D^2/A\asymp1\). For \(x_1\in[T,2T]\) the other factor lies in \((A/(2T),4A/T)\). Both scales have logarithm comparable to \(\log A\). For fixed \(j\ge1\), the number of integers in \([T,2T]\) made from exactly \(j\) distinct prime powers of distinct bases is \(\ll_j T(\log\log T)^{j-1}/\log T\). Indeed, select the largest prime power, at least \(T^{1/j}\). With the other powers of product \(v\) fixed, the number of options is \(\ll_j T/(v\log T)\) by the prime counting upper bound, also valid for prime powers since powers of order at least two contribute \(O(\sqrt t\log t)\) up to \(t\). Each of the other powers costs at most \(O(\log\log T)\) after reciprocal weighting. Apply this estimate on both factors with \(j,r-j\ge1\), sum over the bins, and use \(f\ll A\log A\) to get (7). In particular, the three-source credit covers all four-source losses eventually. The same holds for any fixed finite collection of even ranks, with repeat-heavy rows already included in \(B(A)\).

There is a concrete obstruction to extrapolating this estimate to odd ranks. Choose four distinct primes in \((A^{.197},A^{.199}]\), write \(v\) for their product and choose a fifth prime in \([3A/(2v),7A/(4v)]\). The fifth is larger than the other four. Every pair product is below \(D\) and every triple exceeds \(D\) for sufficiently large \(A\). Each of these rows therefore has correction \(-(1-5+10)=-6\). The same reciprocal-sum argument gives \(\gg A/\log A\) distinct rows, costing \(\gg A^2\) on this subfamily alone. A comparison of the three- and five-source constants, along with other occupied rows, is still needed if those ranks are to be balanced. For any fixed odd \(r=2h+1\ge3\), the same construction works by taking the first \(r-1\) exponents in a sufficiently narrow interval just below \(1/r\). The final exponent is near \(1/r\) from above. Every \(h\)-source divisor falls below \(D\) and every \(h+1\)-source divisor exceeds it because \(h/r<1/2<(h+1)/r\). On this subfamily the correction equals \((-1)^{h+1}\binom{2h}{h}\). Constants depend on the fixed rank.

The Gaussian projection supplies an independent result on the **ordinary** signed sum. It bounds the full contribution of primitive directions of norm \(\le X^{1/3}\) by \(O(\sqrt X\log(2X))\). Its norm cutoff and (7)'s contributor ranks are different partitions. Combining their numerical credits would require intersecting the two physical ledgers first. [Gaussian projection and proof](gaussian_species_owner_bridge.md) · [Physical complementary-pair replay](check_factorial_owner_balance.py)
