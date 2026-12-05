# The four cofactor bands and the split-prime receiver

Write \(Y=D^2, Z=D^8, V=D^{3/2-\epsilon}\), with fixed \(0<\epsilon<1/2\), and let \(a_j=\sum_{d\mid(j,W)} b_d\), \(b_1=1\). The computations below use the normalized harmonic bank \(b_1=1\) with all other coefficients zero and \(\epsilon=1/8\). The analytic statements specify which banks they cover. Both sums in the parity comparison use the same bank, physical windows, and endpoint conventions.

## Unconditional derivations using established analytic inputs

**Three long bands can be removed for the quadratic character.** Put \(B=\sum|b_d|\) and \(\alpha(j)=a_j\chi(j)\). The \(r=2\) Burgess estimate for primitive quadratic characters gives, for every fixed \(\nu>0\),
\[
 \left|\sum_{j\le t}\alpha(j)\right|
 \le \sum_{d\mid W}|b_d|\left|\sum_{v\le t/d}\chi(v)\right|
 \ll_\nu B D^{3/16+\nu}\sqrt t.
\]
For lengths longer than a period, discard complete character periods first. The same bound follows. Abel summation gives \(|\sum_{u<j\le v}\alpha(j)/j|\ll_\nu B D^{3/16+\nu}/\sqrt u\), also if either window boundary is clipped. Sum this bound against \(\log p/p\) on the outer primes. For each of \(\sqrt D< j\le D^2\), \(D^2<j\le D^6\), and \(D^6<j\le D^{13/2+\epsilon}\), the absolute cost is at most \(O_\nu(BD^{-1/16+\nu}\log D)\). This is uniformly \(o(1)\) for \(B=D^{o(1)}\). The whole macroscopic problem therefore reduces to
\[
 T_\chi=
 \sum_{2\le j\le\sqrt D}\frac{a_j\chi(j)}j
       \sum_{Y/j<p\le Z/j}\frac{\chi(p)\log p}{p}+o(1).
\]
Here \(Y/j\ge D^{3/2}>V\) for every displayed cofactor. For every negative fundamental conductor the surviving range reduces further to \(j\le D^{1/4+\kappa}\) for any fixed \(\kappa>0\). Write \(D=2^t d\), \(t\in\{0,2,3\}\), with odd squarefree \(d\). Factor the primitive character into its two local characters. For \(d>1\), split an interval into at most eight residue classes \(n=2^t u+b\). The two-primary character is constant on each progression, and the odd part becomes \(\chi_d(2^t)\chi_d(u+b(2^t)^{-1}\bmod d)\). Apply the arbitrary fixed-\(r\) cubefree Burgess bound to each resulting interval of consecutive \(u\). The bounded number of classes and endpoint rounding cost only an absolute factor for lengths at least one. The cases \(d=1\) have bounded conductor. Hence the prefix of \(\alpha\) is \(O_{r,\nu}(B t_0^{1-1/r}D^{(r+1)/(4r^2)+\nu})\) at length \(t_0\), and the harmonic tail at lower bound \(J\) is \(O_{r,\nu}(B J^{-1/r}D^{(r+1)/(4r^2)+\nu})\). Choose \(1/(4r)<\kappa\), then sufficiently small \(\nu\). Burgess is applied to all integer cofactors; it supplies no prime-character cancellation in the inner window. [Burgess estimates, composite moduli](https://www.homepages.ucl.ac.uk/~ucahpet/Burgess.pdf) · [Cubefree generalization and explicit estimates](https://arxiv.org/abs/2511.17778)

**A normalized change of bank can redistribute the four terms.** In the exact factorial projection, the \(j=1,e=1\) term is \(b_1\sum_{Y<p\le Z}\chi(p)\log p/p\). All other terms except \(T_\chi\) and the projected full sum have the prior absolute \(o(1)\) budget. Subtract the two identities at the same conductor. For any two normalized banks meeting that budget, \(T_\chi(b)-T_\chi(b')=o(1)\). The full normalized leading coefficient is bank-independent; passing from a harmonic bank to a reset remains valuable when their separate terms admit different estimates. Letting \(b_1\) float scales the target prime coefficient along with the late sum.

**The Exact Flicker split survives reversal with the true signs.** For each \(j\) set \(A_j=\max(V,Y/j)\), \(B_j=\lfloor Z/j\rfloor\), \(z_j=\lfloor B_j^{1/4}\rfloor\). On \(A_j<n\le B_j\) clear the proper head strikes through \(z_j\), retaining a head prime at its own address. Let \(h_j(n)\) be the number of distinct remaining proper strike owners, with the individual condition \(p^2\le n\). For any weight \(f\), set \(M_s(f)=\sum f(n)\binom{h_j(n)}s\) on this cleared set; put \(Q_{\rm sq}(f)=\sum f(n)\) on its repeated triprimes of the form \(p^2r,\ p\ne r\). The native identity is pointwise and gives
\[
 \sum_{A_j<p\le B_j}f(p)=M_0(f)-M_1(f)+\tfrac23M_2(f)+\tfrac13Q_{\rm sq}(f).
\]
Apply with \(f(n)=\chi(n)\log(n)/n\) on the four channels indexed by character sign and the two reversal-even reduced mod-12 classes, then multiply by \(a_j\chi(j)/j\). For all sufficiently large \(D\) the clipped prime windows exclude \(2,3\) and conductor primes; for equality channel by channel one may restrict the integer test weight to units modulo \(12D\), since every target prime is a unit. A coprimality head which deletes a head prime at its own address needs that prime added back. With signed \(f\), the face expression is an identity, not a lower estimate. PrimeEX additionally retains the rank-two and rank-three all-split faces, with their distinct-factor multiplicities.

## Liouville parity litmus

For the Liouville replacement, \(\lambda(p)=-1\). All primes are inert, \(h=0\), and the formal dehydrated PrimeEX function is exactly \(\mathbf1_{n=1}\), because \(1*\lambda\) is the square indicator and square Möbius inversion cancels it. Hence \(T_{PX}(\lambda)=0\) exactly. Neither nonnegativity nor the fourth-root carrier alone separates this model. An exact complete character period, quadratic-residue identities and the character's nonzero \(L(1,\chi)\) distinguish it; their consequences must survive normalization by the physical harmonic mass.

For the frozen bank put \(K=\lfloor\sqrt D\rfloor\). Ramaré's \(|\sum_{n\le x}\lambda(n)/n|\le0.79/\log x\) implies that the three bands above \(K\) have total \(O_b(1)\). The small band has prime mass \(6\log D+O(1/\log D)\) per cofactor by Rosser–Schoenfeld. Its coefficient sum with the outer prime sign is \(1+O_b(1/\log D)\). Thus \(T_\lambda=6\log D+O_b(1)\). This invokes an estimate for Liouville itself. Applying the quadratic character's bounded periodic sums to Liouville would be invalid. [Ramaré, Theorem 1.1](https://doi.org/10.4064/aa165-1-1) · [Rosser–Schoenfeld, Theorem 6](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)

**The parity result also holds on the actual distributed growing reset.** The relevant norm here is \(C_1=\sum_{d\mid W}|b_d|/d\). With \(g_i\) the disjoint reset groups and coefficients \(b_d=\mu(d)-K_g^{-1}\sum_{g_i\mid d}\varphi(g_i)\mu(d/g_i)\), triangle inequality gives
\[
 C_1\le \prod_{p\mid W}(1+1/p)+\frac1{K_g}\sum_i\frac{\varphi(g_i)}{g_i}\prod_{p\mid W/g_i}(1+1/p)
 \le 2\prod_{p\mid W}(1+1/p)\ll\log\log D.
\]
The last step uses Mertens' prime product and the primorial endpoint \(W\le D^{1/500}\) (one may also use the looser \(O(\log D)\)). The classical zeta zero-free region implies \(\sum_{n\le t}\lambda(n)/n\ll\exp(-c\sqrt{\log t})\) for some \(c>0\). Indeed, write \(\lambda=\mu*\mathbf1_{\rm squares}\), split the square root variable at \(t^{1/4}\) in the summatory Mertens bound, then use partial summation and \(\sum\lambda(n)n^{-s}=\zeta(2s)/\zeta(s)\) as \(s\downarrow1\). Thus full or truncated harmonic crest tails at \(u\ge\sqrt D\) are \(O(C_1\exp(-c'\sqrt{\log D}))\), as \(u/d\ge\sqrt D/W\). Each of the three late cofactor bands is \(o(1)\). In the first band, the untwisted prime number theorem with the same type of error gives \(\sum_{Y/j<p\le Z/j}\log p/p=6\log D+O(\exp(-c''\sqrt{\log D}))\), uniformly. Its total error is \(o(1)\) since \(\sum_{j\le\sqrt D}|a_j|/j\le C_1(1+\log D)\). As \(a_1=1\), the first band is \(6\log D+o(1)\). The weak statement \(B=D^{o(1)}\) alone would not control an arbitrary bank against a stretched-exponential saving. [Mertens bound from the classical zero-free region](https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/on-some-effective-results-involving-zeros-of-the-riemann-zeta-function/8D885EAF542CEA62250CDF37719DC7B0) · [Rosser–Schoenfeld, Theorem 11](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=8)

## PrimeEX and the small-prime Euler product

Let \(g=r^{PX}\) and \(G_Y=\prod_{p\le Y}(1-\chi(p)/p)\). A unique factorization of each \(n\le Z\) into its \(Y\)-smooth part and \(Y\)-rough part gives
\[
 (1+T_{PX})\frac{\prod_{p\le Y}(1+1/p)}{G_Y}
 \ \ge\ \sum_{n\le Z}\frac{g(n)}n .
\]
The smooth Euler factors are exactly \((1+1/p)/(1-\chi(p)/p)\), including ramification. When \(n\) has no rough part, it contributes to the factor 1. A positive rough part other than 1 lies in the true target band. The inequality follows by extending the smooth factor to infinity and uses positivity only on this exact multiplicative split.

There is a wider unconditional range for the unrestricted mean than starting at \(Y\). For \(r=1*\chi\), Dirichlet hyperbola at \(v\) and Burgess with exponent two give
\[
 \sum_{n\le t}r(n)=L(1,\chi)t+O_\nu(v+D^{3/16+\nu}t/\sqrt v).
\]
For \(d\le v\), replacing \(\lfloor t/d\rfloor\) costs \(O(v)\); extending the character harmonic series costs \(O_\nu(tD^{3/16+\nu}/\sqrt v)\). For \(d>v\), the outer complementary variable \(m\le t/v\) gives \(O_\nu(D^{3/16+\nu}\sum_{m\le t/v}\sqrt{t/m})\). Choose \(v\asymp D^{1/8}t^{2/3}\) when \(v\le t\). For smaller \(t\) the trivial divisor sum \(O(t\log(2t))\) and \(L(1,\chi)\ll\log(2D)\) give the same power bound with \(D^\nu\) slack. Consequently square Möbius inversion gives, for \(t\le Z\),
\[
 \sum_{n\le t}g(n)=\frac{L(1,\chi)}{\zeta(2)}t+
 O_\nu(D^{1/8+\nu}t^{2/3}+L(1,\chi)\sqrt t).
\]
The first error sums over square divisors with convergent weight \(a^{-4/3}\). At \(X=D^{3/8+\kappa}\) for fixed \(0<\kappa<1\), taking \(\nu<\kappa/3\) makes both endpoint and integrated harmonic errors \(o(1)\) on \((X,Z]\). Using the positive subset \((X,Z]\) and Mertens' product in the preceding inequality yields the unconditional estimate
\[
 1+T_{PX}\ \ge\
 \left[\left(\frac{61}{16}-\frac\kappa2\right)e^{-\gamma}+o(1)\right]
 L(1,\chi)G_Y - o(1).
\]
For the divided additive error, the smooth product is at least one. All \(o(1)\) here refer to \(D\to\infty\), with \(\kappa\) fixed. This gives a sufficient condition: an eventual lower bound for \(L(1,\chi)G_Y\) exceeding \(16e^\gamma/61\) by a fixed margin yields \(T_{PX}\gg1\) and then \(h\gg1\) by the prior Exact Species upper sandwich. For all negative fundamental conductors the bounded two-primary reduction above allows arbitrary fixed Burgess exponents. The same hyperbola calculation improves the threshold to \(8e^\gamma/31\). Indeed \(v=t^{r/(r+1)}D^{1/(4r)+o(1)}\) gives a mean down to \(D^{(r+1)/(4r)+\kappa}\), and \(2r/(r+1)>1\) makes square convolution summable. No uniform lower bound above either threshold has been established. Treating the truncated Euler product as if it approximated \(1/L(1,\chi)\) uniformly at \(D^2\) would import precisely the missing information. No optimal classical sieve barrier is asserted.

## Exact finite receipts and theorem-based numerical enclosures

At \(D=7\) the verifier sums every admissible physical \((j,p)\) pair, grouping by the outer prime and the two exact signed cofactor prefixes. All seven conductors pass a squarefreeness and discriminant check, including the composite \(427=7\cdot61\). At each of the six larger conductors the reported intervals enclose the entire requested bands. Their widths reflect explicit analytic bounds. Each receipt also tabulates an exactly identified narrower physical subface inside each band. Its signed contribution serves as a coordinate test and is never extrapolated.

For the six larger conductors define \(P(x)=\sum_{p\le x}\log(p)/p\). For \(x\ge319\), write \(P(x)=\log x+C+e(x)\) with \(|e(x)|\le1/(2\log x)\). For each cofactor in a finite head, create its two physical integer events at \(\max(\lfloor V\rfloor,\lfloor Y/j\rfloor)\) and \(\lfloor Z/j\rfloor\). The step at the former applies to larger primes and the latter includes an endpoint prime. Group all events at the same physical \(p\). For the character take the absolute value of the **combined** cofactor coefficient; for Liouville retain its sign with \(\lambda(p)=-1\). A step function \(f\) formed this way contributes \(-\sum_x\Delta f(x)\log x\) when integrated against \(d\log x\); the explicit error against \(dP\) is bounded by \(\sum_x |\Delta f(x)|/(2\log x)\). The constant cancels because the step function starts and ends at zero. On the first band every \(j\) participates on \((Y,Y+2048D]\) for these six conductors. With common coefficient \(C_\chi=\sum_{2\le j\le\sqrt D}\chi(j)/j\), sign-resolved prime mass on that one interval subtracts at least \(2|C_\chi|\min(P_+,P_-)\) from the absolute envelope. Each mass is bounded below from native split and inert counts on 64 adjacent cells, keeping the weight \(\log p/p\) on its own physical cell.

For remaining \(j>A\), the exact span of the character's within-period prefix bounds interval harmonic coefficients by \(\mathrm{span}/(A+1)\), by Abel summation starting at the clipped lower endpoint. For Liouville use twice the applicable bound in Ramaré's Theorem 1.1. The last prime is at most \(Z/(A+1)\), providing a further explicit clip. The head size \(\max(2D,3310)\) controls only the precision of the enclosure; all remaining cofactors are included in the tail budget. The 3310 threshold comes from Ramaré's stated improvement to 0.155. The computations keep integer ticks and outward logarithm intervals. There are no floating-point decisions about signs.

**Complete physical sum at conductor 7.**

| Cofactor band | Physical pairs | Character contribution | Liouville contribution |
|---|---:|---:|---:|
| 1 | 208,928 | [-0.0471666, -0.0470635] | [5.6781153, 5.6782185] |
| 2 | 1,429,805 | [0.0929184, 0.0929813] | [4.5100823, 4.5101564] |
| 3 | 6,606,086 | [-0.0056873, -0.0056847] | [0.4484426, 0.4484472] |
| 4 | 772,193 | [-0.0000037, -0.0000036] | [0.0012075, 0.0012076] |

**Full-band absolute upper bounds for the actual character at the six requested conductors.** The exact signed intervals are symmetric about zero. Columns follow the four cofactor bands in order.

| D | Band 1 | Band 2 | Band 3 | Band 4 |
|---:|---:|---:|---:|---:|
| 163 | 23.9157 | 3.1238 | 0.0134 | 0.000000001 |
| 427 | 26.2126 | 2.3038 | 0.0034 | 0.000000001 |
| 907 | 26.0092 | 2.2621 | 0.0014 | 0.000000001 |
| 1483 | 17.7554 | 2.5740 | 0.0007 | 0.000000001 |
| 2683 | 32.8082 | 0.9744 | 0.0004 | 0.000000001 |
| 5923 | 37.0770 | 1.0422 | 0.0002 | 0.000000001 |

**Full-band Liouville intervals on the identical physical windows.**

| D | Band 1 | Band 2 | Band 3 | Band 4 |
|---:|---:|---:|---:|---:|
| 163 | [25.7583, 26.0547] | [2.7900, 5.0267] | [-0.7196, 0.7196] | [-0.0336, 0.0336] |
| 427 | [34.0428, 34.3499] | [0.0191, 2.6914] | [-0.7188, 0.7188] | [-0.0332, 0.0332] |
| 907 | [37.1012, 37.4158] | [1.2476, 4.2741] | [-0.7184, 0.7184] | [-0.0330, 0.0330] |
| 1483 | [37.5192, 37.8350] | [3.6161, 6.8826] | [-0.7182, 0.7182] | [-0.0329, 0.0329] |
| 2683 | [43.7092, 44.0272] | [1.1575, 4.4898] | [-0.7180, 0.7180] | [-0.0329, 0.0329] |
| 5923 | [49.8484, 50.1695] | [-0.0296, 3.3310] | [-0.7178, 0.7178] | [-0.0328, 0.0328] |

**Finite parity separation and independent Euler-product check.** The margin column lower-bounds \(6-T_\chi/\log D\). Every interval is rounded outward.

| D | Upper bound for Tχ | Lower bound for Tλ | Verified margin | L(1,χ) G at Y |
|---:|---:|---:|---:|---:|
| 163 | 27.05276 | 27.79531 | 0.68902 | [1.00006866, 1.00006868] |
| 427 | 28.51962 | 33.31009 | 1.29129 | [1.00080478, 1.00080480] |
| 907 | 28.27254 | 37.59750 | 1.84846 | [1.00025275, 1.00025277] |
| 1483 | 20.32996 | 40.38438 | 3.21576 | [0.99988457, 0.99988459] |
| 2683 | 33.78287 | 44.11602 | 1.72081 | [0.99999498, 0.99999500] |
| 5923 | 38.11927 | 49.06833 | 1.61171 | [1.00002824, 1.00002826] |

The product evaluation counts reduced positive primitive forms for each class number and uses the negative fundamental class number formula. The product uses every prime through the given endpoint, exact local signs, three logarithmic reciprocals at primes above 255 and a rigorous integrated fourth-order tail. The threshold comparison for the unrestricted mean is asymptotic; the finite signed-sum margins above have their own direct certificates. [Quadratic class number formula](https://jvoight.github.io/quat-book-v1.0.5.pdf#page=427)

## Remaining open obligations

An all-conductor character-specific saving is needed on the first cofactor band, or an eventual Euler-product lower bound exceeding the sufficient threshold. The common-prime correction measured here uses an additive window of length 2048D starting at D². Its relative width tends to zero, so those six gains cannot produce a uniform harmonic margin unaided. The numerical tests neither assume nor measure a near-real zero. No new Lean declaration is claimed.

Run `python twist/twist.py` from the package root to recompute the certificates and compare the entire JSON object. The local proof ledger consists of the signed projection, Burgess reduction, Liouville comparison, multiplicative PrimeEX inequality, and replay data in this directory.
