# A disk test for the Jensen frontier in §5(1)

An all-degree proof using the externally verified completed-zero locations and the three arithmetic normalizations appears below. It includes explicit growth, coefficient, root-spacing, signed-area and reflected-join bounds. A second argument gives a cofinal criterion using only arithmetic totals and the physical theta inventory. [All-degree proof](#transfer-from-all-completed-zeros-to-all-jensen-rows) · [Physical criterion](#a-cofinal-logarithmic-budget-for-the-physical-theta-signs)

The target is hyperbolicity of the *complete* Jensen polynomial for each degree. In the square-variable normalization, an equivalent sufficient input is a sequence of disks exhausting the complex plane on which all the zeros are real. Disk radii and degrees can grow at different rates. This gives a way to use finite coefficient packets without assuming that truncation preserves real roots. [Frontier ledger, §5(1)](../../Tracking/Closures.MD) · [Project coefficient normalization](PrefixScaffold.lean)

## Why exhausting disks suffice

Write \(F(z)=\sum_{k\ge0}\gamma_k z^k/k!\) and \(H_d(z)=J^{d,0}(z/d)\). Suppose there are integers \(d_j\to\infty\) and radii \(R_j\to\infty\) such that all zeros of \(H_{d_j}\) in \(|z|<R_j\) are real. The falling-factorial weights lie in \([0,1]\) and tend to one at each fixed order, so \(H_{d_j}\to F\) locally uniformly. A nonreal zero of \(F\) would have a closed isolating disk disjoint from the real axis with nonzero boundary minimum. For large \(j\) the disk is inside \(|z|<R_j\), and Rouché gives a nonreal zero of \(H_{d_j}\) there. Consequently \(F\) has only real zeros.

For the three project families, positivity of the coefficients and the order bound \(<1\) give a genus-zero product with only negative zeros. Truncate this product to polynomials \(\prod(1+\lambda_i z)\), \(\lambda_i>0\), retaining the positive constant term. In reciprocal coordinates their degree-\(d\) Jensen polynomials are the products of the operators \(1+\lambda_i\partial_t\) applied to \(t^d\). Each operator preserves hyperbolicity by Rolle with multiplicities. Coefficientwise convergence at fixed \(d\) transfers hyperbolicity to every \(J^{d,0}\). Degree descent and differentiation then give every shift, including every requested prefix. Conversely global hyperbolicity supplies the disk condition for any radii and degrees tending to infinity. The current disk receipts have bounded radii, so this equivalence identifies the remaining quantifier. [Project degree descent](DegreeDescent.lean) · [Order, normalization and finite-prefix status](Prefix_proof_results.md)

## Counting physical zeros for infinitely many degrees in one certificate

Fix \(d\ge13\), let \(v=13/d\), and write \(a_k=\gamma_k/k!\). Choose a radius \(r(v)=R-hv>0\). In the disk variable \(w\), the physical point is \(z=r(v)w\). If \([\underline a_k,\overline a_k]\) is a directed enclosure, let \(m_k\) be its midpoint. The comparison polynomial is

\[
 P(v,w)=\sum_{k=0}^{K}m_k r(v)^k w^k
                  \prod_{j=0}^{k-1}(1-jv/13).
\]

At a physical integer degree the factors are exactly the binomial weights of \(H_d\). For \(k>d\) the product is zero. A continuous parameter \(0\le v\le1\) allows an exact homotopy of the comparison polynomial. Only the integer samples require comparison to the full Jensen polynomial.

**Bounding every omitted coefficient.** Take \(Y=(s-1/2)^2>R\) with \(s\) a positive integer for which the gamma factor is a factorial. For character conductor \(q\), parity \(\epsilon\), and \(b=(s+\epsilon)/2\), an upper bound for \(F(Y)\) is

\[
 U=(q/\pi_{\rm lo})^b(b-1)!\left(1+2^{-s}\left(1+\frac2{s-1}\right)\right).
\]

For \(\xi\) use \(q=1,\epsilon=0\) and multiply by \(s(s-1)/2\). The factor in parentheses majorizes \(\zeta(s)\) by the integral test and hence also \(|L(s,\chi)|\). The verifier obtains the rational lower bound on \(\pi\) from Machin's identity and alternating arctangent sums. Since all actual \(a_k\) are positive and all integer-degree weights are in \([0,1]\), a common error on \(|w|\le1\) is

\[
 B=\sum_{k=0}^{K}\frac{\overline a_k-\underline a_k}{2}R^k+
 \left(\frac{R}{Y}\right)^{K+1}
 \left(U-\sum_{k=0}^{K}\underline a_k Y^k\right).
\]

This estimate includes the entire infinite coefficient tail and the input uncertainty. It applies even at \(v=0\) with \(H_\infty=F\). The program selects the best of its rational bounds and rounds it upward. [Completed character factors](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) · [Exact verifier](uniform_jensen_disks.py)

**Certifying the circle.** With \(u=(1+\cos\theta)/2\),

\[
 S(v,u)=|P(v,e^{i\theta})|^2-B^2
\]

is a bivariate polynomial over the rationals. Its cross terms at \(i,j\) use \(2T_{i-j}(2u-1)\) for \(i>j\), and a diagonal term occurs once. The verifier converts both variables to the Bernstein basis, with positive common scaling. It proves \(S>0\) on the closed unit square using positive coefficients on each accepted rectangle. Where needed it bisects the rectangle by exact de Casteljau subdivision. Hence the zero count of \(P(v,\cdot)\) inside the circle is constant, even at a drop in its exterior degree. Rouché gives the same count for \(H_d(r(v)\,\cdot)\) for every integer \(d\ge13\).

At \(v=1\) the comparison polynomial has degree exactly 13. Exact rational root isolation checks that all thirteen roots are real, and a Sturm count gives the number inside each requested circle. Nested circles with consecutive integer counts place one root, counted with multiplicity, in each intervening annulus. Complex conjugation then forces each such root to be real and simple. Positivity places it on the negative axis. These conclusions concern the full degree-\(d\) row even when \(d>K\). They use no sub-Hutchinson test, partial-Taylor hyperbolicity inference, finite moment-matrix test, or mixed-sign composition.

**Increasing the starting degree.** More generally set \(v=A/d\) for any positive integer \(A\) and replace 13 in each binomial weight by \(A\). The exact reference count works at \(v=0\) even if the reference polynomial has nonreal roots. For \(p(w)=\sum_{j=0}^m b_j w^j\) with real coefficients, set \(p^*(w)=w^m p(1/w)\). On the unit circle the two moduli agree. If \(|b_0|<|b_m|\), Rouché gives one plus the disk count of \((b_m p-b_0p^*)/w\). If \(|b_0|>|b_m|\), it gives the disk count of \(b_0p-b_mp^*\). This descends in degree with exact integer arithmetic. The verifier uses strict pivots and checks the result at *both* ends of every homotopy, with the foregoing Sturm count as an independent check at degree 13.

Keeping a single starting degree \(A\) permanently imposes a cardinality limit: the constant winding count across that chart cannot exceed \(A\). A proposed sequence of disks containing more and more real zeros requires growing starting degrees as well as growing radii. The reduction above avoids assuming global hyperbolicity at the new anchor. One must still produce enough real roots inside each certified circle and establish the analytic tail margin on its boundary.

## Certified counts for every \(d\ge13\)

In each row the listed radii occur in increasing order at both \(v=0\) and \(v=1\). They are affine, so the disks stay nested throughout. Count multiplicities in the \(z\)-plane of \(J^{d,0}(z/d)\). Divide each radius by \(d\) for the original \(x\)-plane.

| Family | Successive radii at \(v=13/d\) | Exact successive counts |
| --- | --- | --- |
| \(\xi\) | \(240,\ 480-145v,\ 650-205v,\ 965-392v\) | \(1,2,3,4\) |
| \(\chi_{-4}\) | \(45,\ 110,\ 174,\ 282-80v,\ 350-85v,\ 470-142v\) | \(1,2,3,4,5,6\) |
| \(\chi_{+12}\) | \(24,\ 52,\ 84,\ 135-28v,\ 180-35v,\ 245-55v,\ 290-68v\) | \(1,2,3,4,5,6,7\) |

For example, the outer \(\xi\) radius is 573 at degree 13 and tends to 965. Its four zeros are simple and negative at every integer degree in this range. Two further proposed circles, \(1125-440v\) for \(\xi\) and \(435-110v\) for \(\chi_{-4}\), failed the boundary test with these inputs. Their zero counts are undetermined by this calculation.

The larger circles use 49 moments, at orders 0 through 48. Real quadrature on \([0,4]\) uses 1,024 panels, 64 interpolation nodes per panel, and \(2^{480}\) as coefficient scale. The half-panel to Cauchy-radius ratio is \(1/64\). All 51 shared coefficient intervals are contained in the earlier degree-16 packet. [Extended moment intervals](disk_moments48.json) · [Quadrature and error budgets](moment_certificates.py)

For the tightened source budget, put \(r=\pi m^2e^{2u}/12\ge m^2/4\) on these real panels. An omitted source has \(r\ge512\), including every \(m>80\). Its absolute contribution to each kernel is at most \(2^{17}(m+1)e^{-r}\). For the two character kernels this follows from the prefactors \(4e^{u/2}\) and \(4me^{3u/2}\) and the Gaussian powers 1 and 3. For \(\xi\) use \(2e^{u/2}(576r^2+72r)e^{-12r}\). Retaining one quarter of the exponential for summation bounds the total omitted kernel by
\[
2^{17} e^{-384}\sum_{m\ge1}(m+1)e^{-m^2/16}
  <2^{27} e^{-384}<2^{-480}.
\]
Here \(e^{-m^2/16}\le(16/17)^m\). The integration tail on \(u\ge4\) uses \(|\Phi_f(u)|\le2^{20}e^{2u}\exp(-e^{2u}/8)\). The inequalities \(96\log u\le34u\) and \(e^{2u}/8\ge40u+190\) there give an integrated error smaller than \(2^{-200}\) through order 48. The remaining quadrature terms use the actual order in the powers of 4 and 5 in the Cauchy estimate. [Baseline integration estimates](README.md#external-enclosure-and-reproduction)

From this directory, the following command recomputes the quadrature and then checks every rational continuum certificate. Confidence is 1.00 for the algebra and root-count implications given the input intervals, and 0.98 for the end-to-end calculation with the external directed quadrature. These scores describe verification, not an estimated probability of RH.

~~~sh
~/VirtualFiles/venv/bin/python -B uniform_jensen_disks.py --replay-moments
~~~

## An explicit starting degree for a fixed circle

On a fixed radius \(R\), write \(Q_R(w)=\sum_{k=0}^K m_kR^k w^k\) and set \(D_K(R)=\sum_{k=0}^K {k\choose2}m_kR^k\). For the exact degree weights one has \(0\le 1-c_{d,k}\le {k\choose2}/d\). When \(k\le d\), the upper estimate follows by summing \(j/d\) in the product. When \(k>d\), the weight vanishes and the upper bound is at least one. Thus on the closed unit disk,
\[
 |H_d(Rw)-Q_R(w)|\le B(R)+D_K(R)/d.
\]
Here \(B(R)\) includes all unknown coefficients as in the earlier tail estimate. Given a rational certified lower boundary modulus \(m>B(R)\) for \(Q_R\), every integer \(d>D_K(R)/(m-B(R))\) inherits its exact disk count. This determines a starting degree without a two-parameter homotopy. The untruncated version gives the general rate \(\sup_{|z|\le R}|H_d(z)-F(z)|\le R^2 F''(R)/(2d)\) by positive coefficients and termwise summation.

The verifier checked the combined inequality directly. It found four roots inside the fixed radius 990 for \(\xi\) at every \(d\ge 2^{58}\), and six inside the fixed radius 480 for \(\chi_{-4}\) at every \(d\ge 2^{59}\). The smaller nested circles already account for that many simple negative roots. These fixed-radius certificates therefore exclude additional roots out to their respective boundaries. The powers of two are sufficient starting degrees. Growing radii still require a supply of certified reference counts and real-root locations. [One-variable boundary calculation](uniform_jensen_disks.py)

## Multiple zeros on larger verified disks

The bounded disks above admit a second, non-effective extension in physical radius. For a fixed \(R\), suppose \(F\) has real zeros only in \(|z|\le R\) and none on its boundary. Then, for every sufficiently large \(d\), **all** the zeros of \(H_d\) in this disk are real and simple, including the clusters converging to multiple zeros of \(F\). The explicit disk certificates above give a starting degree of 13 on their particular radii. The argument below gives no numerical starting degree on a larger disk.

Here are the details at a real zero \(r\ne0\) of multiplicity \(m\). Let \(c_{d,k}\) be the falling-factorial weight in \(H_d\), and \(e_j(k)\) the elementary symmetric sum of order \(j\) of \(0,\ldots,k-1\), with \(e_0=1\). For any fixed \(h\ge0\) and \(d\ge1\),

\[
 \left|c_{d,k}-\sum_{j=0}^{h}(-1)^j e_j(k)d^{-j}\right|
 \le C_h (1+k)^{2h+2}d^{-h-1}.
\]

For \(k\le d+1\), Bonferroni for the product of \(1-j/d\) bounds the remainder by \(e_{h+1}(k)d^{-h-1}\). For \(k>d+1\) the actual weight vanishes and \(k^2/d\ge1\) bounds every retained term by a constant times \((k^2/d)^{h+1}\). The recursion \(e_j(k+1)-e_j(k)=k e_{j-1}(k)\) makes \(e_j\) a polynomial of degree \(2j\) with leading coefficient \(1/(2^j j!)\). Expanding \(e_j\) in the falling-factorial basis thus expresses its action on \(F\) as a linear combination of \(z^\ell F^{(\ell)}(z)\), \(\ell\le2j\). The error after summing the displayed estimate against \(a_k z^k\) is uniform on compact sets by entire convergence.

Set \(h=\lfloor m/2\rfloor,\ z=r+x/\sqrt d\), and multiply by \(d^{m/2}\). Only the terms with \(\ell=2j\) survive in the limit. Taylor expansion at \(r\) yields, uniformly for bounded complex \(x\),

\[
 d^{m/2} H_d(r+x/\sqrt d)
   =\frac{F^{(m)}(r)}{m!}|r|^m
      \mathrm{He}_m(x/|r|)+O_{F,r,m}(d^{-1/2}).
\]

Here \(\mathrm{He}_m\) is the probabilists' monic Hermite polynomial. Its \(m\) distinct real roots give disjoint conjugation-invariant circles, each containing exactly one simple real zero of the scaled polynomial by Rouché. Applying Rouché also to fixed isolating circles of \(F\) accounts for the full multiplicity in the original disk. In particular, for each of the project's previously verified heights \(T\), any fixed \(R<T^2\) with zero-free boundary satisfies this local all-real conclusion: an off-line completed zero \(s\) with \(|\Im s|>T\) gives \(|(s-1/2)^2|>T^2\). Uniformity here is in degree for the chosen disk only. The exhausting-disk condition still needs unbounded radii. [Verified height inputs](Prefix_proof_results.md#an-explicit-all-shift-extension-using-the-zero-free-region)

## The large-degree bulk for the two individual characters

Ono's saddle-point argument counts at least \(d-O(\sqrt{d\log d})\) distinct negative row-zero roots for \(\xi\). The following is a paper adaptation to each individual primitive character in this scaffold. It uses the phase and Gaussian estimates of the preprint and verifies the character-specific amplitude hypotheses. [Ono, §§2–6](https://arxiv.org/html/2610.38870v1)

For fixed conductor \(Q\), put \(\alpha=1/4+\epsilon/2,\ \mu=\alpha-1/2,\ a=2\pi/Q\) and \(s=1/2+w\). In the right half-plane, the project's exact completion is

\[
 F(w^2)=C w^\mu
     \exp\!\left(\frac w2(\log(w/a)-1)\right)L(s,\chi)g(w),
 \quad
 C=\sqrt{2\pi}\,(Q/\pi)^\alpha 2^{-\mu},
 \quad
 g(w)=\frac{\Gamma(w/2+\alpha)}
 {\sqrt{2\pi}(w/2)^{w/2+\alpha-1/2}e^{-w/2}} .
\]

Use principal branches and large \(|w|\). Uniform Stirling on a slightly larger sector gives \(\log g=O(1/|w|)\); Cauchy's estimate there gives \((\log g)'=O(1/|w|^2)\). The odd conductor-four normalization has \(\mu=1/4\), the even conductor-twelve normalization \(\mu=-1/4\). The power has constant modulus along a fixed semicircle in the \(w\)-plane for either real exponent. The limits and sector constants may depend on the fixed conductor. [Project completion factors](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) · [Project Taylor expansion](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean)

Take \(T\) solving \(2\pi d=T(\log(T/a)-1)\) and set \(\Lambda=2(\log(T/a)-1)\). Substitution \(w=T\sqrt u\) gives exactly the phase of Ono's equation (3.2), with \(N=1\) and \(T\Lambda=4\pi d\). The geometric estimates in §3 use this phase and \(T\asymp d/\log d\). To verify the input replacing Lemma 13, bounded partial sums of the nonprincipal periodic character and Abel summation give \(|L(s,\chi)|\le Q|s|/\Re s\) for \(\Re s>0\), providing the required \(O_Q(T)\) amplitude ratio on the semicircle. At each saddle and on its local interval \(\Re s\ge4\) after choosing the same sufficiently small cutoff constant. Absolute Euler products give \(\zeta(\sigma)^{-1}\le |L(s,\chi)|\le\zeta(\sigma)\). The Euler-product logarithm is bounded there by \(\log\zeta(4)\), and its derivative by \(2^{-\sigma/2}\sum_{m\ge2}(\log m)m^{-2}\). Together with the local angular speed bound (4.9) and (4.7)'s change of variable, this gives a bounded \(C^1\) norm for the saddle-normalized amplitude. The continuous correction to the phase is bounded as well. These are the only arithmetic factors in the two-saddle integral. [Ono, Lemmas 12–17](https://arxiv.org/html/2610.38870v1)

Conjugation combines the two local integrals because the characters and Taylor coefficients are real. The Gaussian estimate and the §6 alternating signs give \(d-O_Q(\sqrt{d\log d})\) distinct negative roots, with constants independent of \(d\). For all large \(d\) the counted bulk roots have \(dx\le-c_Qd/\log d\), disjoint from the bounded physical disks tested above. Differentiating the row of degree \(d+n\) for \(n\le d\), and applying the Kim–Lee tail for \(n>d\), yields \(O_Q(\sqrt{d\log d})\) nonreal roots with multiplicity uniformly in \(n\). This deduction concerns an individual \(L\)-factor and does not divide Jensen polynomials of Dedekind zeta-functions. It supplies no bound below two for the last possible conjugate pair. Confidence is 0.95 for this transfer from the cited saddle estimates; the character adaptation was checked on paper. [Uniform-shift deduction](Prefix_proof_results.md#which-shifts-can-still-fail-above-those-degrees) · [Kim–Lee](https://arxiv.org/pdf/2105.05386)

## Tier A · A growing-disk comparison without a zero-spacing hypothesis

Let \(F(0)>0\) and let \(F\) have a real genus-zero product with every zero \(\rho\) satisfying \(-\Re\rho\ge |\rho|/2\). All three project functions satisfy this by the verified heights and the critical strip. For \(Y>0\) choose an integer \(B\ge1\) with \(F(8Y)/F(0)\le 2^B\). For every integer \(d\ge 88^B\), the nonreal multiplicity of \(H_d\) in \(|z|\le Y\) is at most the nonreal multiplicity of \(F\) in \(|z|<2Y\). If the latter disk contains only real zeros, all Jensen roots in the former disk are simple and negative. The constants are sufficient and deliberately allow rational replay.

**One circle for every partial product.** Put \(I=[Y,2Y]\). At most \(B\) zeros have modulus at most \(4Y\), since each satisfies \(|1-8Y/\rho|\ge1+4Y/|\rho|\ge2\), and the other factors at \(8Y\) have modulus at least one. For any such modulus \(s\), the mean over \(R\in I\) of \(\log^+(s/|R-s|)\) is at most \(1+\log8\). Indeed \(s\le4Y\), and the fraction of the interval with \(|R-s|<4Ye^{-u}\) is at most \(\min(1,8e^{-u})\). Integrate this inequality for \(u\ge0\). Some interior radius \(R\) therefore has total loss at most \(B(1+\log8)\), with no zero on its boundary. The integral estimate also covers an empty list. For a far factor put \(v=R/|\rho|\le1/2\). Then \(|1-z/\rho|\ge 1-v\ge(1+2v)^{-1}\ge |1-8Y/\rho|^{-1}\) on the circle. Absolute convergence permits multiplication.

Remove every real zero inside \(R\) from the product, then restore them individually, writing \(F_j\) for the partial functions including the original constant \(F(0)\). Every partial function retains positive or nonnegative Taylor coefficients because negative real factors and conjugate pairs in the left cone have such coefficients. The preceding calculation gives simultaneous bounds on the *same* circle
\[
  \min_{|z|=R}|F_j(z)|\ge F(0)(16e)^{-B},\qquad
  \max_{|z|=R}|H_{d,j}(z)-F_j(z)|\le F_j(2R)/d\le F(0)2^B/d .
\]
The second inequality is the earlier falling-weight estimate followed by the positive Taylor expansion at \(R\). Since \(32e<88\), Rouché gives the same disk count at every restoration. The sign of \(H_{d,j}(-R)\) is the sign of \(F_j(-R)\), which changes at every restoration.

**Why the zeros are real.** In reciprocal coordinates \(P_j(t)=t^d H_{d,j}(1/t)\), restoring a factor \(1+\lambda z\) gives \(P_{j+1}=P_j+(\lambda/d)P_j'\), with \(\lambda>0\). Set \(b=-1/R\). If \(P_j\) has \(k>0\) real roots to the left of \(b\), counted with multiplicity, the new polynomial has at least \(k\) there. A root of multiplicity \(m\) retains \(m-1\) copies, each gap contains a root by Rolle applied to \(e^{dt/\lambda}P_j(t)\), and there is one root strictly before the first by the logarithmic derivative. For \(k=0\) the lower bound is immediate. The leading coefficient stays positive, and the sign at \(b\) flips. Parity therefore increases the lower bound to \(k+1\). If there were \(M\) real and \(K\) nonreal zeros of \(F\) inside \(R\), at least \(M\) of the final \(M+K\) Jensen roots are real. If \(K=0\), at each stage the count is exactly \(j\). Starting with simple roots at the first restoration, the new roots in the exterior and intervening gaps are distinct. One additional root lies between the last old root and \(b\) by the endpoint sign. This proves simplicity even for a repeated zero of \(F\). No spacing among the removed zeros enters the degree threshold.

**Growth and verification boundary.** For each completed family, \(\log F(8Y)=O_f(\sqrt Y\log(2+Y))\) by the real gamma factor. Thus the required starting degree satisfies \(\log A(Y)=O_f(\sqrt Y\log(2+Y))\). On a sufficiently small family-dependent multiple of \(Y(d)=(\log d/\log\log d)^2\) the comparison holds for all sufficiently large degrees. A hypothetical nonreal Jensen root in that window would require an off-line completed zero with ordinate of absolute value below \(\sqrt{2Y(d)}\). Conversely the verified height \(T\) certifies the whole inner disk for \(2Y\le T^2\) once the explicit degree condition holds. This improves the earlier non-effective cluster argument and quantifies the boundary-versus-tail tradeoff at unbounded radii. An unrestricted reality theorem still requires control of the completed zeros at unbounded heights, or a direct Jensen sign argument avoiding that input. Confidence is 0.98 for the paper proof.

## Tier A · Matched real and conjugate factors in a whole Jensen row

Fix a degree \(d\ge3\). A block \(G\) acts as \(G(\partial_t)\) on polynomials. If its degree-\(d\) symbol \(G(\partial_t)t^d\) is hyperbolic, it preserves reality on real-rooted inputs of degree \(d\) by Walsh's finite additive convolution theorem. In its symmetric derivative formula the convolution of \(p\) with this symbol is exactly \(G(\partial_t)p\). Blocks with nonzero constant preserve degree. Products of such blocks therefore work in any order. Genus-zero product convergence transfers the conclusion to the complete Jensen polynomial at fixed degree. [Walsh theorem and normalization in Marcus–Spielman–Srivastava](https://arxiv.org/abs/1504.00350)

For a conjugate pair write its block as \((1+a z)^2+b^2z^2\) with \(a>0\). Rescale so that \(a=1\), put \(w=(b/a)^2\), and let \(L=\lambda/a\) for a real factor \(1+\lambda z\). Before restoring that factor the symbol is \(p(t)=t^{d-2}[(t+d)^2+B_*]\), where \(B_*=d[(d-1)w-1]\). For \(B_*\le0\) it is already hyperbolic. For \(B_*>0\), the matched block is hyperbolic whenever an upper bound \(h\ge\sqrt{B_*}\) satisfies
\[
 h<d,\qquad h\left(|1/L-1|+\frac{h+2}{d-h}\right)<1 .
\]
Indeed the new symbol is \(p+Lp'\). At \(t=-d+x\) its nonzero-root equation away from zero is
\[
  1/L-(d-2)/(d-x)+2x/(x^2+B_*)=0 .
\]
At \(x=-\sqrt{B_*},+\sqrt{B_*}\) this expression is respectively negative and positive by the displayed bound. At \(t\to-\infty\) it is positive, and at \(t\to0^-\) it tends to minus infinity. This supplies three distinct negative roots; the other \(d-3\) are at zero. The original quadratic alone has a nonreal conjugate pair whenever \(B_*>0\).

Consequently any injective assignment of eligible negative real factors to **all** failing conjugate factors of the actual function proves the complete row at that degree. Eligible factor sets can depend on the pair. A cofinal sequence of such matchings proves every row and shift by degree descent. This is a whole-product sufficient test, and applies without identifying individual Jensen roots. It uses the real-rooted degree-\(d\) additive symbol of every block. [Cofinal descent](DegreeDescent.lean) · [Rational verifier](matched_zero_factors.py)

## Tier C · Degrees beyond the standalone sector threshold

Let \(D(t)\) be the sector floor from the existing zero-free region, evaluated at an argument \(t\). We use \(D_0=D(T)\) and \(d=D(T+H)\). Heights above \(T+H\) are sector-safe because \(h(t)/t\) in the earlier sector argument decreases. Heights at most \(T\) are verified. The only possible failing quadratic blocks thus come from pairs of positive-height zeros at \(s=1/2\pm\alpha+it\) with \(T<t\le T+H\). Their squared-coordinate roots are conjugates. The existing angle bound gives \(w\le1/(D_0-1)\) and \(B_*\le d(d-D_0)/(D_0-1)\). A verified critical-line zero at ordinate \(u\in(T-A,T]\) gives a negative real factor of rate \(\lambda=1/u^2\). Direct inversion gives
\[
   1/L=u^2(t^2-\alpha^2)/(t^2+\alpha^2)^2
   \in\left[\left(\frac{T-A}{T+H}\right)^2
              \frac{1-1/(4T^2)}{(1+1/(4T^2))^2},\ 1\right].
\]
Each available donor works for every potential pair in its row of the table. Multiplicities count as separate factors.

For the inventory let \(N_+(t)\) count positive-height zeros with multiplicity. At each of the three endpoints the elementary main term has derivative \(\log(qt/(2\pi))/(2\pi)\); any constant cancels in differences. For \(\xi\) we use the Hasanalizade–Shen–Wong error bound \(0.1038\log t+0.2573\log\log t+9.3675\). For the real characters we halve the Bennett–Martin–O'Bryant–Rechnitzer bound on the two-sided count, with \(\ell=\log(q(t+2)/(2\pi))\). Positive and negative ordinates correspond by conjugation and the central value is nonzero. The verifier bounds the main term differences by endpoint slopes. The number of possible quadratic blocks is at most half the upper bound on \(N_+(T+H)-N_+(T)\) by reflection. The number of donors is at least the lower bound on \(N_+(T)-N_+(T-A)\). The verified-height hypotheses are used only on the donor side. [Zeta count](https://arxiv.org/abs/2107.06506) · [Character count](https://arxiv.org/abs/2005.02989) · [Zeta height](https://arxiv.org/abs/2004.09765) · [Character heights](https://arxiv.org/abs/1305.3087) · [Zeta region](https://arxiv.org/abs/2212.06867) · [Character region](https://arxiv.org/abs/math/0510570)

| Family | \((A,H)\) | Donors at least | Possible pairs at most | Upper bound on cubic sign debit | Proved row-zero ceiling \(d\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(\xi\) | (3072,4096) | 13,115 | 9,208 | 0.759 | 9,230,808,785,029,417,482,910,304 |
| \(\chi_{-4}\) | (64,80) | 159 | 115 | 0.743 | 649,962,823,439,741 |
| \(\chi_{+12}\) | (54,48) | 133 | 71 | 0.706 | 72,218,460,852,352 |

These calculations yield every triangle \(d'+n\le d\) by the existing descent theorem. The older sector method gives **every** shift through \(D_0\). The matching by itself does not extend the all-shift ceiling to \(d\). Exact rational checks include the logarithm remainder from the sector verifier, outward integer square roots and conservative rational slope bounds. Confidence is 1.00 for that arithmetic and 0.97 for the paper deduction using the cited theorems. The code also compares the degree-uniform cubic criterion with 90 exact Sturm cases and checks the isolated failing quadratic.

~~~sh
~/VirtualFiles/venv/bin/python3 -B matched_zero_factors.py
~~~

## Tier A · Polynomial starting degrees for growing Jensen disks

Let \(F(0)>0\) and suppose \(F\) has a real genus-zero product with \(-\Re\rho\ge |\rho|/2\) at each zero, including multiplicities. For \(Y>0\) take an integer \(B\ge1\) with \(F(8Y)/F(0)\le2^B\). Set
\[
 L=\lceil\log_2(1+4B)\rceil,\qquad K=B(1+8L),\qquad A(Y)=K(K+1).
\]
For every integer \(d\ge A(Y)\), the number of nonreal roots of \(H_d\) in \(|z|\le Y\) is bounded by the nonreal multiplicity of \(F\) in \(|z|<2Y\). If the latter disk has only real zeros, every Jensen zero in the former disk is simple and negative. The degree bound is \(O(B^2\log^2(2+B))\). This replaces the earlier sufficient anchor \(88^B\) for the same conclusion.

**A relative estimate on one circle.** Define the linear functional \(\mathcal L_d(v^k)=(d)_k/d^k\), where the numerator is falling and the weight vanishes for \(k>d\). At a point \(z\) away from the zeros of a finite subproduct \(G\), put \(\alpha_i=z/(z-\rho_i)\), \(S=\sum_i|\alpha_i|\). The product keeps the actual complex factors and their multiplicities. Then
\[
 \frac{G(zv)}{G(z)}=\prod_i(1+\alpha_i(v-1)),\qquad
 \frac{H_d[G](z)}{G(z)}=\sum_k e_k(\alpha)\,\mathcal L_d((v-1)^k).
\]
Writing \(c_k=\mathcal L_d((v-1)^k)/k!\), application to the exponential series gives the exact generating function
\[
 E_d(t)=\sum_{k\ge0}c_kt^k=e^{-t}(1+t/d)^d.
\]
In particular \(c_0=1,c_1=0\). On \(|t|<d\) the absolute coefficients of \(\log E_d(t)\) have generating series \(\sum_{j\ge2}t^j/(j d^{j-1})\) at nonnegative \(t\). Since \(|e_k|\le S^k/k!\), exponentiating that series coefficientwise gives, for \(S<d\),
\[
 \left|H_d[G](z)/G(z)-1\right|
 \le \exp\!\left(\sum_{j\ge2}\frac{S^j}{j d^{j-1}}\right)-1
 \le \exp\!\left(\frac{S^2}{2(d-S)}\right)-1 .
\]
The estimate passes to any convergent genus-zero subproduct by compact convergence of its factors and convergence of the finitely many coefficients used at degree \(d\). If \(S\le K\) and \(d\ge K(K+1)\), the right side is at most \(13/20\). Indeed \(e^{1/2}\le1+1/2+(1/8)/(1-1/6)=33/20\). This leaves an explicit boundary margin of \(7|G(z)|/20\).

**Choosing one radius for every restoration.** There are at most \(B\) zero moduli \(s\le4Y\), because \(|1-8Y/\rho|\ge1+4Y/s\) in the cone and every other factor has modulus at least one. From \((Y,2Y)\) remove a neighborhood of radius \(\delta=Y/(4B)\) about each such modulus. The remaining set has length at least \(Y/2\). For each removed center, integration on the remaining set gives
\[
 \int \frac{dR}{|R-s|}\ \le\ 2\log(1+Y/\delta).
\]
On either side of the center the nearest possible interval has initial distance \(\delta\) and length at most \(Y\). Since \(R\le2Y\), averaging the sum over centers gives one interior \(R\) with near contribution \(\sum R/|R-s|\le8B\log(1+4B)\). For a far modulus \(s>4Y\), put \(v=4Y/s<1\). Then \(R/(s-R)\le v\) and \(v\log 2\le\log(1+v)\le\log|1-8Y/\rho|\). The total far contribution is at most \(B\). Thus \(S\le K\) at every point of the *same* circle for every subproduct, including each partial restoration of the negative real factors.

Rouché now gives equality of the zero counts of \(G\) and \(H_d[G]\) there, and their boundary signs agree at \(-R\). Restoring a negative real factor flips that sign. The reciprocal-coordinate Rolle argument above therefore puts at least one additional real root in the disk per restoration, and gives simplicity when all enclosed zeros of \(F\) are real. Even multiple or arbitrarily close real zeros of \(F\) need no individual isolation radius. [Restoration and multiplicity argument](#tier-a--a-growing-disk-comparison-without-a-zero-spacing-hypothesis)

For the three completed families, \(B=O_f(\sqrt Y\log(2+Y))\) by their positive-real gamma bounds. Hence \(A(Y)=O_f(Y\log^4(2+Y))\). For all sufficiently large \(d\) the comparison is valid on \(Y(d)=c_f d/\log^4(2+d)\) for a sufficiently small positive \(c_f\). The old estimate gave \(Y(d)\) of order \((\log d/\log\log d)^2\). Both statements compare the Jensen row with the completed zeros on a larger physical disk. Verification confidence is **0.98** for this paper proof and **1.00** for the exact falling-weight identities.

## Tier B · Sharpness of the relative-error scale

Take the real-rooted family \(G_m(z)=(1+z)^m\) and the fixed boundary point \(z=(-1+i)/2\). All \(m\) normalized factors satisfy \(\alpha_i=i\), so \(S=m\). If \(d_m/m^2\to c>0\), then
\[
 H_{d_m}[G_m](z)/G_m(z)\longrightarrow \exp(1/(2c)).
\]
Indeed \(E_{d_m}(mt)\to\exp(-t^2/(2c))\) uniformly on each fixed compact disk by the logarithm series. The normalized transform sums its coefficients evaluated at \(i\), weighted by \((m)_k/m^k\) for \(k\le m\) and zero afterwards. These weights converge to one for fixed \(k\) and are bounded by one. Cauchy estimates on \(|t|=2\) give a common summable tail, proving the limit. For \(c<1/(2\log 2)\) the relative error eventually exceeds one. Thus the quadratic dependence on the local sum \(S\) has a genuine boundary-error obstruction even for polynomials with only real zeros. This example concerns the specified point. The extra logarithm in the common-radius selection has no sharpness claim here. Exact rational checks at \(d=m^2/2\) give errors larger than one for \(m=8,16,32,64\).

## Tier C · Three unconditional all-degree disks

Write \(T\) for a published verified height. A nonreal squared zero \(\rho=(s-1/2)^2\) satisfies \(|\rho|=|s-1/2|^2\ge(\Im s)^2\). Thus \(2Y\le T^2\) suffices for reality of all completed zeros needed by the comparison. Take the project’s standalone sector ceiling \(D_0(T)\), which gives complete real-rooted rows for every degree through \(D_0\). Joining these to the relative comparison for \(d\ge A(Y)\) gives an all-degree reality disk whenever \(A(Y)\le D_0\). Simplicity is asserted by the comparison only in its own degree range. [Sector calculation](zero_free_sector.py) · [Verified zeta height](https://arxiv.org/abs/2004.09765) · [Verified character heights](https://arxiv.org/abs/1305.3087)

The following bit bounds avoid quadrature. Each central value exceeds \(1/32\) in the project normalization. For \(\xi\), use \(\eta(1/2)\ge1-1/\sqrt2>1/4\), \(1/(\sqrt2-1)>2\), \(\pi^{-1/4}>1/2\), and \(\Gamma(1/4)\ge4/e>1\) in the completed expression including its factor \(1/8\) in absolute value. For \(\chi_{-4}\), the alternating series gives \(L(1/2)\ge1-1/\sqrt3>1/3\), and \(\Gamma(3/4)\ge4/(3e)>1/3\). For \(\chi_{+12}\), the residues \(1,5,7,11\) in every complete 12-wave contribute with signs \(+,-,-,+\). For \(f(x)=x^{-1/2}\), the drop \(f(x)-f(x+4)\) decreases with \(x\), so each complete wave is positive. Wave zero contributes more than \(1-1/2-1/2+1/4=1/4\). The conductor factors at the center exceed one for both characters. These bounds use Euler’s integral on \([0,1]\) and ordinary convergent grouped or alternating Dirichlet series. [Completion and normalization](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) · [Euler integral](https://dlmf.nist.gov/5.2.E1)

Choose the least integer \(s\ge2\) of the required parity with \((s-1/2)^2\ge8Y\), put \(b=(s+\epsilon)/2\), and \(h=\lceil\log_2\lceil qb/3\rceil\rceil\). Positivity on the real axis, \(\zeta(s)\le2\), \(\pi>3\), and \((b-1)!\le b^b\) give the sufficient integer \(B=6+bh\), with the additional term \(\lceil\log_2(s(s-1)/2)\rceil\) for \(\xi\). The computation uses integer comparisons throughout. The selected all-degree radius is the last passing integer for this particular conservative test. The right-hand starting degree certifies the still larger radius \(\lfloor T^2/2\rfloor\).

| Family | Published height used | Radius valid at every degree | Starting degree at the full height disk |
|---|---:|---:|---:|
| \(\xi\) | \(3\cdot10^{12}\) | 75,794,169,107,828,052 | 2,224,065,600,004,818,855,960,002,610,239,190 |
| \(\chi_{-4}\) | 25,000,000 | 63,949,567 | 25,800,393,184,559,438,481,056 |
| \(\chi_{+12}\) | \(10^8/12\) | 8,387,584 | 2,520,877,284,704,127,068,412 |

The exact receiver also checks 115 Taylor-difference coefficients, six normalized subproduct identities and the four sharpness examples above. Three finite products, including clustered real factors and a nonreal pair, also reproduce their exact inner-disk counts at both the new starting anchor and the next integer degree. Confidence is **1.00** for the rational controls, **0.98** for the analytic application with published height and sector inputs, and **0.00** for an unrestricted all-degree proof. These scores measure verification coverage. No numerical quadrature enters the new receiver.

~~~sh
~/VirtualFiles/venv/bin/python3 -B growing_disk_controls.py
~~~

## Effect of the whole-row tail on growing disks

In the polynomial disk comparison take \(Y=c_f d/\log^4(2+d)\) with a sufficiently small constant to ensure \(d\ge A(Y)\). For all sufficiently large degrees, shifts \(n\ge C_f\sqrt d/\log(2+d)\) now put the entire derivative zero set outside \(|z|\le2Y\). Indeed the whole-row argument gives a zero-free radius asymptotic to \(4n^2/\log^2 n\); choose \(C_f\) with strict room at the lower endpoint and use monotonicity of the sufficient test thereafter. The relative comparison gives zero Jensen roots on \(|z|\le Y\) throughout this range. The argument still uses the much larger radius \(D=d\) to conclude hyperbolicity of a complete row. [Phase concentration and the first-zero scale](Prefix_proof_results.md#tier-a--whole-rows-from-concentration-of-the-bessel-phase)

## Reciprocal power packets on the whole spectral strip

The physical sources give an approximation at every ordinate with a single error budget. Put \(w^2=z\), \(a=(\log 2)/2\), and take a smooth function \(0\le h\le1\) with \(h(u)+h(-u)=1\), equal to 1 on \(u\ge a\). For instance use \(h(u)=b(a+u)/(b(a+u)+b(a-u))\), with \(b(t)=e^{-1/t}\) for \(t>0\) and zero otherwise. If \(P\) is any subseries of the project Gaussian sources that includes all nonzero sources through \(N\), use
\[
 B(u)=h(u)P(u)+h(-u)P(-u),\qquad
 F_B(w^2)=\int_0^\infty B(u)\cosh(uw)\,du .
\]
The join makes the kernel even and smooth. The full sum gives \(B=\Phi_f\) by the project's reflection. For \(q=1,4,12\), putting \(c=\pi/(2q)\), we have, for all \(N\ge3\),
\[
 \sup_{|\Re w|\le 1/2}|F_f(w^2)-F_B(w^2)|
 \le C_q e^{-\pi N^2/(4q)},\qquad C_q=160(1/c+1/2)/c .          \tag{8}
\]
In a stopped packet the clip is on the source \(m=At+r\), including both ends of the half-open wave bookkeeping. In an infinite \(k\)-free packet the eligible sources retain all depths below \(k\), with exact core and root supplied by (4). Both constructions converge locally uniformly on the entire \(w\)-plane as their first omitted address grows. On compacts, insert the majorant \(e^{|\Re w|u}\) and apply dominated convergence.

To verify (8), each source at \(v\) has magnitude at most \(160m e^{3|v|/2}e^{-cm^2e^{2v}}\). For \(\xi\), bound \((8x^2+12x)e^{-x/2}\) by 152 for \(x\ge0\). For the two characters the bound follows directly from their first-power or unit weights. On \(v=u\ge0\), split \(e^{-cm^2e^{2u}}\le e^{-cm^2/2}e^{-ce^{2u}/2}\). After allowing \(e^{u/2}\) from the spectral factor, integration costs at most \(1/c\), since \(\int_0^\infty e^{2u}e^{-ce^{2u}/2}du\le1/c\). The reflected contribution has \(v=-u\) only for \(0\le u\le a\). There \(e^{-2u}\ge1/2\) and \(\int_0^a e^{2u}du=1/2\). The discarded source sum is at most \(\sum_{m>N}m e^{-cm^2/2}\le c^{-1} e^{-cN^2/2}\) by monotonicity beyond 3. This proves the uniform bound for an arbitrary subset of the tail.

For the smooth \(k\)-free packet set \(N=\ell_f^k-1\), where \((\ell_\xi,\ell_4,\ell_{12})=(2,3,5)\). The first omitted sources at \(k=3\) are 8, 27 and 125. The corresponding bounds in (8) are below \(2^{-45},2^{-170},2^{-1358}\), respectively. On a contour with a proved lower modulus \(\delta>0\) for the packet in this strip, (8) transfers the zero count as soon as \(\pi(\ell_f^k-1)^2/(4q)>\log(C_q/\delta)\). In particular, a margin \(e^{-BT}\) at height \(T\), for fixed \(B>0\), would require only \(k=(\log T)/(2\log\ell_f)+O(1)\) for the source error. To get reality, the contour counts must also locate individual real zeros, for example by conjugation-invariant isolating disks and a count for the enclosing region. No lower modulus or such mesh at unbounded heights follows from (8). [Power inversion, source definitions and signed test](Prefix_proof_results.md#smoothflicker-and-the-all-order-reciprocal-source)

**Why the reflection matters.** There is a concrete failure if the finite eta product itself is treated as a real-zero approximant. For \(p=1,3\) let
\[
 A_{p,K}(u)=4\exp(pu/2-p\pi e^{2u}/12)\prod_{j=1}^K(1-e^{-2\pi j e^{2u}})^p.
\]
On the half-line these converge rapidly to the two actual densities. For every finite \(K\), the missing terms in the first log derivative at zero give
\[
 -A_{p,K}'(0)/A_{p,K}(0)=4\pi p\sum_{j>K}j/(e^{2\pi j}-1)>0 .
\]
Two integrations by parts and the Riemann–Lebesgue lemma give \(\int_0^\infty A_{p,K}(u)\cos(Tu)du=-A_{p,K}'(0)/T^2+o(T^{-2})\). Thus the transform is eventually positive on the frequency line and has only finitely many real frequencies where it vanishes. Its square-variable entire function has positive coefficients of every order and order at most \(1/2\) by the same double-exponential bound used earlier. Hadamard factorization would make it a polynomial if it had finitely many zeros altogether. Hence **every finite one-sided product has infinitely many nonreal square-variable zeros**. This is an endpoint effect of the finite product. The even join above removes its odd derivatives at the origin. It yields a strip error certificate, while the signs at the required ordinates still require proof.

There is a second, analytic even join for the two characters. Define \(B_{p,K}(u)=\sqrt{A_{p,K}(u)A_{p,K}(-u)}\) on the real axis. These smooth kernels decrease to \(\Phi_f\) and are bounded by \(B_{p,0}=4\exp[-(p\pi/12)\cosh(2u)]\). Dominated convergence transfers the transforms locally uniformly. The starting transform is \(2K_{w/2}(p\pi/12)\). Its square-variable zeros are negative real by the Dirichlet integration argument in the previous section on Bessel kernels, with the potential scaled to \((p\pi/12)^2e^{2t}\). A proof that a cofinal sequence of these products preserves reality on exhausting disks would give a character route to §5(1). The first multiplicative update already requires a zero-location argument. The bound (8) applies to the linear join of physical sources defined above. [Bessel integral](https://dlmf.nist.gov/10.32.E9) · [Dirichlet argument](Prefix_proof_results.md#tier-b--a-smooth-positive-kernel-preserving-every-positive-shift)

**Tier A · Growing disks for the complete Jensen rows.** There is a direct bound in the squared variable that applies before taking the Jensen limit. Let \(M=N+1\) be the first possible missing source, \(N\ge4\), and set \(H_{d,0;B}(z)=J_B^{d,0}(z/d)\) using the moments of the even join. For every \(d\ge1\), simultaneously on \(|z|\le R\) with \(\sqrt R+3/2\le cM^2/2\),
\[
 |H_{d,0}(z)-H_{d,0;B}(z)|
 \le \frac{320}{c}\left(\frac1{cM^2}+a\right)e^{-cN^2/4}.         \tag{9}
\]
The same holds for the limiting transforms. Indeed the absolute Jensen integrand multiplier is bounded by \(\cosh(u\sqrt R)\) because its degree weights \((d)_j/d^j\) (falling factorial) belong to \([0,1]\). Put \(h=\sqrt R\). On \(u\ge0\) the positive-arm exponent is at most \(-cm^2-(2cm^2-h-3/2)u\), costing at most \(e^{-cm^2}/(cM^2)\) after integration. On the reflected piece \(u\le a<1/2\) the exponent is at most \((h+3/2)a-cm^2/2\le-cm^2/4\). Finally \(\sum_{m>N}m e^{-cm^2/4}\le(2/c)e^{-cN^2/4}\), since the summand decreases past 4 for every conductor here. Thus every order \(k\) supplies a disk radius growing as a constant times \(\ell_f^{4k}\) with an explicit absolute error independent of the Jensen degree. Root counts transfer on contours carrying a larger signed or modulus margin.

**Keeping overlapping power channels.** More generally retain every physical source with fewer than \(j\) distinct depth-\(k\) hits, including all allowed higher exponents on those owners. For the contributing primes \(\ell_1<\ell_2<\cdots\) coprime to the conductor, the first possible missing source is **exactly**
\[
 M_{k,j}=(\ell_1\cdots\ell_j)^k .
\]
Indeed the product of the \(k\)th powers of any \(j\) such primes divides the source. The displayed address attains equality and has nonzero weight. This extends the G2.49 contributor limit to a signed smooth packet, with each physical address included once. The same estimates (8) and (9) use \(N=M_{k,j}-1\). For cubes, retaining the entire one-owner channel moves the first omissions from \(8,27,125\) to \(216,3375,42875\). The corresponding signed Gaussian, including the actual \(\chi\) coefficient, is preserved on every earlier address. Increasing either the order or the number of retained owners gives an exhausting sequence. Whether the approximating rows have the required sign margins on this sequence is the remaining zero-location question. [Primorial and rough contributor limits](../../Goldbach/Research/PairedContinuation/PrimorialPkLimitsAndAllKReciprocityTower.lean) · [Reproducible numeric bounds](smooth_flicker_receipt.json)

**The first omitted address determines the sign on every physical sample.** For these masks one can recover more than the absolute disk error. Let \(M=M_{k,j}\), let \(P_M\) be the even join of just its single physical source, and let \(B\) be the joined retained kernel. There is an explicit \(\varepsilon_M<1\) such that on the whole real line
\[
 |\Phi_f-B-P_M|\le\varepsilon_M |P_M| .
\]
Consequently the kernel error and **every moment error** have sign \(\chi(M)\), with positive sign for \(\xi\). At a negative Jensen node \(-x\), any degree \(d\) and shift \(n\), the remaining error after adding this signed first correction is bounded by \(\varepsilon_M J^{d,n}_{|P_M|}(x)\) for \(x\ge0\). The same holds with degree rescaling on both sides.

For both characters take \(r=(1+1/M)^\kappa\exp[-\pi(2M+1)/(2q)]\), with \(\kappa=1,0\) for conductors 4 and 12. On either active arm of the smooth join, \(e^{2v}\ge1/2\). At address \(M+h\) the ratio of absolute source weights to the first is at most \(r^h\), by \((1+h/M)\le(1+1/M)^h\) and \((M+h)^2-M^2\ge(2M+1)h\). Thus one may use \(\varepsilon_M=r/(1-r)\). At the smallest eligible \(M=3,5\) respectively, \(r<1/2\), and it decreases afterwards. For \(\xi\) use \(q=1,\kappa=4\) and \(\varepsilon_M=(4/3)r/(1-r)\). For \(M\ge2\) the polynomial factor satisfies \(1-3/(2\pi M^2 e^{2v})>3/4\); each later polynomial factor is at most its leading quartic in the source. Already at \(M=2\) this error is below one. The physical source at \(M\) has the same sign on both arms, so the convex join preserves the relative bound. The moment and node estimates follow by integration with the positive moment weight and by taking absolute values in the finite Jensen sum. This proves a one-sided correction for an entire family of signed source packets, including all odd orders with negative character channels. The table records conservative relative bounds \(\varepsilon_M<2^{-b}\).

| Family | Cubefree packet, sign of error | \(b\) | Retain one cube owner, sign of error | \(b\) |
|---|---:|---:|---:|---:|
| \(\xi\) | \(+\) | 34 | \(+\) | 956 |
| \(\chi_{-4}\) | \(-\) | 28 | \(-\) | 3735 |
| \(\chi_{+12}\) | \(-\) | 45 | \(+\) | 15822 |

The negative-to-positive reversal at conductor twelve is fixed by the two distinct owner signs \(\chi_{+12}(5)=\chi_{+12}(7)=-1\). Even orders remove this sign on coprime sources. At negative nodes the signed Laguerre weight can still produce cancellations. The estimate gives the exact error criterion to compare with the integral at each such node. [Exact rational replay](smooth_flicker_replay.py)

## Geometric eta joins — exact update, strip convergence and six nonreal zeros

**Tier A.** Put $b=p\pi/24$, $c=2\pi$, $a=p/2$, and $x=e^{2u}$. Define $V_K(\alpha,\beta;w)$ as the Mellin integral on $0<x<\infty$ with weight $x^{w/2-1} e^{-\alpha x-\beta/x}$ times $\prod_{j=1}^K[(1-e^{-cjx})(1-e^{-cj/x})]^a$. For this project's normalization, $F_{p,K}(w^2)=\int_0^\infty B_{p,K}(u)\cosh(wu)\,du=V_K(b,b;w)$. With $d_h=(-1)^h\binom{a}{h}$ the update at $j=K+1$ is exactly
\[
 V_{K+1}(\alpha,\beta;w)
 =\sum_{h,l\ge0}d_h d_l\,V_K(\alpha+cjh,\beta+cjl;w).
\]
This is a translation on **two damping parameters**. For either arm let $C_K(m)$ be the coefficient of $X^m$ in $\prod_{j\le K}(1-X^j)^a$. The full transform is consequently
\[
 2\sum_{m,n\ge0} C_K(m)C_K(n)
 \left(\frac{b+cn}{b+cm}\right)^{w/4}
 K_{w/2}\!\left(2\sqrt{(b+cm)(b+cn)}\right).
\]
Each coefficient has its own physical address $m=\sum jh_j$. Interchanging the two addresses produces the reflected term. The binomial sequence has absolute sum 2 for $p=1$ and 3 for $p=3$, from its coefficient signs and its value at $X=1$. Domination by the zeroth Bessel kernel times $e^{|\Re w|\,|u|}$ justifies the expansions on every compact spectral set. The receiver checks the clipped address convolution independently by $mC_K(m)=-a\sum_{j\le K}j\sum_{h\ge1}C_K(m-jh)$, with negative addresses zero. Its finite grid retains the head, arm quotients, square-cutoff first owner, even and odd residue channels, and reflected borrow. [Exact arithmetic and interval receiver](eta_geometric_zeros.py)

There is an explicit convergence bound specific to these even joins. For every $S\ge0$, integer $L\ge\max(1,S/2)$, and $A=\max(1,a)$,
\[
 \sup_{|\Re w|\le S}|F_{p,K}(w^2)-F_{p,\infty}(w^2)|
 \ \le\
 4A\left[(L-1)!(16/p)^L+\frac{L!}{6}(16/p)^{L+1}\right]
 e^{-\pi\sqrt{p(K+1)/6}} .
\]
To see this, $1-(1-v)^a\le A v$ for $0\le v\le1$. Telescope the omitted factors on both arms, bound the leading kernel by $4e^{-bx}$ for $x\ge1$, and use $(1-e^{-c/x})^{-1}\le 1+x/c$. After the substitution $du=dx/(2x)$ the error is at most
\[
 4A\int_1^\infty (1+x/c)x^{S/2-1}e^{-bx-c(K+1)/x}\,dx .
\]
Keeping $bx/2$ for integration and minimizing $bx/2+c(K+1)/x$ proves the bound. Retaining both full exponents and enlarging the integration range to $x>0$ gives a sharper two-Bessel majorant with argument $2\sqrt{bc(K+1)}=\pi\sqrt{p(K+1)/3}$. The bound applies at every imaginary height on the stated strip. A finite root count or exclusion for the limiting character transfers to sufficiently large $K$ whenever this error is smaller than its certified boundary modulus.

**Tier B.** The $K=0$ Bessel transform has only negative real square-variable zeros by the Dirichlet argument above. The $K=0\to1$ update already produces a simple nonreal zero for each character. Consequently the proposed all-step preservation of real zeros fails for the actual arithmetic multipliers. These finite products cannot all have a self-adjoint realization with spectral variable $-w^2$ whose eigenvalues give their entire zero sets. For every tested nonempty join, $B_{3,K}=B_{1,K}^3/16$ also holds exactly. Finite nonreal zeros of these approximants give no nonreal zero for the limiting character. A cofinal growing-disk argument would still need boundary margins and reality on the particular disks used.

**Tier C.** In Fourier frequency $t$ write $f(t)=F_{p,K}(-t^2)$. Each center below is rounded for display. The exact center is rational with denominator $10^{60}$ and has exactly **one simple zero** within $2^{-124}$. Its image under $z=-t^2$ is nonreal. Conjugation gives a second square-variable zero.

| $p$ | $K$ | Frequency center $t$ | Approximate square-variable root $z$ |
|---:|---:|---|---|
| 1 | 1 | $13.77216313+0.30252141i$ | $-189.581-8.333i$ |
| 1 | 2 | $13.98783635+1.14967328i$ | $-194.338-32.163i$ |
| 1 | 3 | $10.91120252+1.51541736i$ | $-116.758-33.070i$ |
| 3 | 1 | $11.47503611+1.70139821i$ | $-128.782-39.047i$ |
| 3 | 2 | $17.00227084+3.94840494i$ | $-273.487-134.264i$ |
| 3 | 3 | $21.85494510+6.11814111i$ | $-440.207-267.423i$ |

For the integration error use the analytic continuation on $|\Im u|\le1/2$. On this strip each $1-e^{-cje^{\pm2u}}$ has positive real part, so its principal power continues the real branch. Along either boundary $|B_{p,K}(x\pm i/2)|\le 2^{11}\exp(-e^{2|x|}/16)$ for $K\le3$. For $0<\Re t<24$, $0<\Im t<7$, the line integrals of $\tfrac12(iu)^j B(u)e^{itu}$, $j=0,1$, have absolute-integral bounds $2^{80}$. Split at $|x|=4$, using $e^8>2900$ and $e^{2v}\ge1+2v$ on the tail. Poisson summation with the two contours shifted to height $\pm 1/2$ bounds the infinite-trapezoid error by $2^{81}/(e^{\pi/h}-1)$ at mesh $h$. This follows by summing the geometric bounds on the nonzero Fourier aliases. On the real lattice the two discarded tails beyond $|u|=4$ have combined error below $2^{-400}$ by the same estimate with $1/8$ in the exponential. Both the $1/128$ and $1/137$ meshes give total error strictly below $2^{-300}$ per component. Splitting the real integral at 4 also gives $|f''(t)|<2^{55}$ on each testing disk.

The 320-bit interval integrations use the value and first derivative. For each rational center $t_0$ the stored rational upper bound $U\ge |f(t_0)|$ and lower bound $D\le|f'(t_0)|$ satisfy $U+2^{55}r^2/2<rD$ with $r=2^{-124}$. Rouché comparison with $f'(t_0)(t-t_0)$ gives the claimed count. Each center passes the nonnested mesh comparison. Verification coverage is **1.00** for the exact rational certificate inequalities and clipped coefficient identities, **0.99** for the external interval computations with the stated analytic error budget, and **0.00** for an unrestricted §5(1) conclusion. [Compact six-zero receipt](eta_geometric_zeros.json)

~~~sh
~/VirtualFiles/venv/bin/python3 -B eta_geometric_zeros.py
~~~

## Uniform recovery of the nested character disks by every sufficiently long even join

Write $H_{p,K,d}(z)=\sum_{k\ge0}(d)_k d^{-k}a_{p,K,k}z^k$ for the rescaled row-zero polynomial of the geometric join, taking the weight to be zero past $d$. At $d=\infty$ use weight one and $H_{p,K,\infty}=F_{p,K}$. Let $v=13/d$, with $v=0$ at infinity.

**Tier A.** The monotone pointwise inequality $B_{p,K}\ge\Phi_f$ gives $a_{p,K,k}-a_{f,k}\ge0$ separately at every order. The real majorant at the positive perimeter consequently controls the perturbation of **every** rescaled row on the complete disk:
\[
 \sup_{|z|\le R}|H_{p,K,d}(z)-H_{f,d}(z)|
 \le F_{p,K}(R)-F_f(R).
\]
For $m$ the smallest nonnegative integer with $2m+1\ge\sqrt R$, put $y=\sqrt{48(K+1)/p}$, $x=\pi\sqrt{p(K+1)/3}$ and
\[
 P_j(x)=\sum_{h=0}^j\frac{(j+h)!}{h!(j-h)!(2x)^h}.
\]
The preceding physical integral for the join error has the following upper bound:
\[
 E_{p,K}(R)=8\max(1,p/2)\sqrt{6/p}\, y^m e^{-x}
  \left[P_m(x)+\frac{y}{2\pi}P_{m+1}(x)\right].
\]
Indeed, on the original range $X\ge1$ replace $X^{\sqrt R/2-1}$ by $X^{m-1/2}$ and then extend the positive integral to $X>0$. Evaluate the two terms by the half-integer Bessel formula, using $\pi y/(2x)=6/p$. Before evaluation the integrand is positive and decreases in $K$. A strict margin at one $K$ therefore applies to every later join.

**Tier C.** The following sufficient cutoffs recover the full count in every indicated disk, simultaneously for every integer $d\ge13$ and the limiting transform. The entries in each of the last three columns correspond in order.

| Family | Radii | Exact counts | Sufficient $K$ on each radius |
|---|---|---|---|
| $\chi_{-4}$, $p=3$ | $45,\ 110,\ 174,\ 282-80v,\ 350-85v,\ 470-142v$ | $1,2,3,4,5,6$ | $170,\ 111,\ 421,\ 492,\ 569,\ 650$ |
| $\chi_{+12}$, $p=1$ | $24,\ 52,\ 84,\ 135-28v,\ 180-35v,\ 245-55v,\ 290-68v$ | $1,2,3,4,5,6,7$ | $478,\ 406,\ 1165,\ 1410,\ 1685,\ 1982,\ 1923$ |

For the assertion of simplicity and reality **take the maximum of the cutoffs up through the chosen circle**. The individual cutoff in the table suffices for that circle's count with multiplicity. In particular $K\ge650$ suffices for all six simple negative roots on the first family's outer disk, and $K\ge1982$ suffices for all seven on the second family's outer disk.

The reference polynomials are the rational midpoints of the earlier 17- or 49-moment comparisons. Their verified boundary modulus exceeds the original rounded debit $\beta$ on the entire inverse-degree rectangle. The new actual-family error calculation only needs those old numbers to *define* the rational comparison polynomial and $\beta$. It obtains actual coefficient enclosures $[l_i,h_i]$ independently from the 73-moment physical theta packet, widening both ends by the packet's missing-source bound before dividing by $i!$. For a midpoint list $M_0,\ldots,M_{q-1}$ the full new debit is
\[
 A_R=\sum_{i<q}\max(|h_i-M_i|,|l_i-M_i|)R^i
 +\sum_{q\le i\le72}h_iR^i
 +\left(\frac RY\right)^{73}\left(U(Y)-\sum_{i\le72}l_iY^i\right).
\]
Here $U(Y)$ is the rational completed-function majorant used above, with the physical conductor and parity. The receiver checks $A_R+E_{p,K}(R)<\beta$ using rational arithmetic, dyadic outward square roots and a positive Taylor lower bound for the exponential reciprocal. Thus Rouché transfers the historical count directly to the join. Successive disks are nested at both ends of the affine parameter range, so one root counted with multiplicity occurs in each annulus once its adjacent counts hold. Real conjugation and positive coefficients give its simplicity and negative sign. The receipt preserves separate errors for all thirteen circles and hashes the three input tables. [Recovery receiver](eta_join_recovery.py) · [Per-circle certified margins](eta_join_recovery.json) · [Physical theta packet](signed_lobe_packet.json)

**Tier B.** These results recover bounded radii following the six explicit low-$K$ counterexamples. The bounds permit every degree simultaneously. The radii stay bounded as $K$ increases. Unbounded recovery would require a new sequence of enclosing and separating circles with controlled boundary margins. Verification coverage is **1.00** for the exact rational replay given the stated analytic enclosures, **0.99** including the physical integration error bounds, and **0.00** for an unrestricted §5(1) claim.

~~~sh
~/VirtualFiles/venv/bin/python3 -B eta_join_recovery.py --recheck-charts
~~~

## Quantitative near-reality on growing disks for the arithmetic packets

**Tier A · Localization with an explicit schedule.** For \(R\ge2\) set \(\delta=1/R\). Write \(F\) for the true square-variable transform and \(H_d\) for its rescaled row-zero Jensen polynomial. The following construction allows conjugate pairs in the finite joins and does not require any assumption about the spacing or simplicity of real zeros. Let \(T\ge1\) be an integer satisfying \(F(8R)/F(0)\le2^T\), and put \(b=T[4+\lceil\log_2(4R^2)\rceil]\). Then
\[
 |F(z)|\ \ge\ F(0)2^{-b}\qquad
 (|z|\le2R,\ \operatorname{dist}(z,Z(F))\ge1/R).
\]
Indeed all zeros of these three genus-zero functions are in the left half-plane by the verified low heights and the critical strip. Each zero of modulus at most \(4R\) contributes a factor of modulus at least 2 at \(8R\), so there are at most \(T\), counted with multiplicity. Each costs at most a factor \(4R^2\) in the reciprocal lower bound at \(z\). At zeros of modulus \(u>4R\), the inherited parabola gives \(-\Re\rho/u\ge1-1/(2u)\ge1/2\). At \(4R\), \(\log|1-4R/\rho|\ge\log(1+2R/u)\ge R/u\). The other factors there have modulus at least one. Thus \(R\sum_{u>4R}1/u\le T\log2\). For \(|z|\le2R\) these far factors have product modulus at least \(\exp[-4R\sum1/u]\). Multiplication proves the bound.

The exact falling-weight estimate gives \(|H_d-F|\le F(4R)/d\) on \(|z|\le2R\). For \(d\ge2^{T+b+3}\) this costs at most one eighth of the displayed lower bound. The same applies to \(d=\infty\) with zero debit. For a kernel perturbation the error in *any* rescaled Jensen row is bounded by the integral of its absolute physical discrepancy against \(\cosh(u\sqrt{2R})\). For a reflected SmoothFlicker packet containing every eligible source through \(N\), take \(c=\pi/(2q)\), \(S=\sqrt{2R}\), and an integer \(L\ge\max(1,(S+3/2)/2)\). The error is at most
\[
 \frac{160}{c}\left[\tfrac12(L-1)!(2/c)^L+2^L\right]e^{-cN^2/2}
 \qquad(N\ge3).
\]
Use the physical source majorant preceding (8). The positive arm costs the integral of \(e^{(S+3/2)u-ce^{2u}/2}\), bounded by the first bracketed term after setting \(x=e^{2u}\). The reflected arm occurs only for \(u\le(\log2)/2\) and costs at most \(2^L\). Summing \(m e^{-cm^2/2}\) by integral comparison gives the remaining factor. All signed chiral and power channels inherit this absolute bound when every source through \(N\) is retained with its actual coefficient. In particular a \(k\)-free packet suffices when \(\ell_f^k-1\ge N\) for \(\ell_f=2,3,5\), respectively. For the geometric eta join use the earlier explicit bound with these same \(S,L\).

Choose \(N\), or \(K\) for the eta join, to make its physical debit at most \(F(0)2^{-b}/8\). Every zero of the scheduled approximate row in \(|z|\le2R\) then lies within \(1/R\) of a zero of the actual \(F\). When \(2T<R^2\), some radius in \([R,2R]\) differs by at least \(1/R\) from every source-zero modulus. Deleting intervals of length \(2/R\) about the at most \(T\) nearby moduli proves this assertion. On any such circle the true and approximate rows have the same zero count as \(F\), with multiplicity, by Rouché. This is growing-disk counting even in the presence of unknown nonreal zeros.

An explicit \(T=O(\sqrt R\log R)\) comes from evaluating the completed Dirichlet series on the next positive square-variable point with integral gamma argument. Its positive Taylor coefficients give monotonicity. Bound the Dirichlet series there by \(1+2^{-s}(1+2/(s-1))\), with the completed gamma and ξ prefactor as in the physical tail certificate above. The resulting sufficient schedules are
\[
 \log d=O(\sqrt R\log^2R),\quad N=O(R^{1/4}\log R),\quad
 k=\tfrac{\log R}{4\log\ell_f}+O(\log\log R),\quad
 K=O(R\log^4 R).
\]
Rounding each budget upward is permitted. The constants are conservative. For the \(k\) estimate one can choose \(N\) of order \(R^{1/4}\log R\) and then take the least qualifying \(k\).

**Tier B · Equivalent remaining sign condition.** Pick dyadically growing \(R_j\) and the above approximants, using the true physical arithmetic family on each occasion. All zeros of \(F\) are negative real if and only if, along some cofinal subsequence, every approximant zero in \(|z|\le R_j\) has \(|\Im z|\le1/R_j\). For the forward implication the preceding localization is uniform, including multiple real zeros. Conversely, around any fixed nonreal zero take a small disk disjoint from the real axis with zero-free boundary. Local uniform convergence and Rouché give an approximate zero in that disk at every sufficiently large stage. Positivity of the actual coefficients excludes positive real zeros and \(F(0)>0\). The established genus-zero Jensen equivalence then gives exactly the all-degree row-zero contract and its finite prefixes. This replaces exact finite real-rootedness in the joins with a shrinking bound on their imaginary parts. No estimate in this section proves that shrinking bound for the approximate rows at every stage. The result also explains why a nonreal zero at one fixed \(K\) does not refute the route.

**Tier C · Arithmetic budgets.** At \(R=4096\), the sufficient SmoothFlicker source cutoffs are \(118,288,566\) for ξ, χ₋₄, χ₊₁₂, corresponding to \(k=7,6,4\). The sufficient exponents in \(d\ge2^e\) are \(10{,}419,\ 15{,}689,\ 20{,}215\). For the character eta joins the corresponding \(K\)'s are \(53{,}437{,}121\) and \(265{,}707{,}530\). These are calculated parameters of the theorem. No such high-degree polynomial was expanded. The receiver uses \(F(0)>1/4\) from the signed theta packet, \(\pi>3\) and \(e>2\). Verification coverage is **1.00** for exact parameter arithmetic, **0.97** for analytic localization and **0.00** for the unproved shrinking-imaginary-part condition. [Exact parameter calculations](localization_budget.py) · [Four radii for each family](localization_budget.json)

The signed-circle margins also give a direct finite **return after all six nonreal counterexamples**. On the largest three successful circles use the smaller of the certified reference boundary modulus and all alternating diameter-node magnitudes. Subtract the physical tail, coefficient and finite-degree debits from the signed-packet receipt. The remaining room is positive on each circle. A kernel perturbation smaller than that room preserves both the winding count and the full set of diameter sign changes. Thus for every \(d\ge2^{88}\), including the transform limit, every reflected smooth packet retaining all eligible sources through \(13,28,48\), respectively, has six simple negative zeros inside 1,550 for ξ, ten inside 920 for χ₋₄, and eleven inside 600 for χ₊₁₂; these account for every enclosed zero. This includes the 4-free, 4-free and 3-free infinite source packets, respectively. The geometric joins pass the same criterion for χ₋₄ at every \(K\ge1224\) and χ₊₁₂ at every \(K\ge3172\). The exact rational frequency disks of all six early nonreal examples map strictly inside the corresponding large circle and away from its real diameter, so their locations are zero-free for all these later joins. The thresholds are sufficient. [Large-circle parameters](localization_budget.json) · [Signed-node and boundary margins](signed_lobe_margins.json)

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B localization_budget.py | cmp - localization_budget.json
~~~

## A scalar Green defect for the arithmetic reality condition

**Tier A.** Fix $a=1+i$ and let $\Omega_R=\{z:\Im z>0,\ |z|<R\}$. For a scheduled polynomial $P$ with $P(a)\ne0$, its harmonic-measure defect is
\[
 E_R(P)=\int_{\partial\Omega_R}\log|P|\,d\omega_a-\log|P(a)|
       =\sum_{\zeta\in\Omega_R:P(\zeta)=0}g_{\Omega_R}(a,\zeta)\ge0 .
\]
Poisson–Jensen counts multiplicities. A boundary zero contributes an integrable logarithm. The map $h_R(z)=-z/R-R/z$ takes the half-disk conformally onto the upper half-plane, giving the explicit Green kernel by reflection. If all true zeros are real, the preceding localization and safe-circle count give at most $T$ approximate zeros inside $R$, all at height $\le1/R$. Domain monotonicity and $R\ge2$ give $g_{\Omega_R}\le g_{\mathbb H}=\tfrac12\log(1+4\Im\zeta/|\zeta-a|^2)\le 8/R$ for each such upper zero. Thus $E_R(P)\le8T/R\to0$. Conversely, any fixed upper zero of $F$ forces a zero of each sufficiently late approximant in a small compact neighborhood by Rouché. A fixed smaller half-disk containing that neighborhood and $a$ supplies a strictly positive lower bound for its Green weight. Consequently a **single nonnegative scalar tending to zero along a cofinal subsequence** suffices. A zero far from $a$ may have a small Green weight even when its own distance from the real axis is large.

For the actual square-variable arithmetic transform, the full-line identity avoids constructing the scheduled polynomials:
\[
 D(F)=\frac1\pi\int_{\mathbb R}\frac{\log|F(x)|}{(x-1)^2+1}\,dx-\log|F(1+i)|
     =\sum_{\Im\rho>0}\frac12\log\left(1+\frac{4\Im\rho}{|1+i-\rho|^2}\right).
\]
The true zeros lie in the left half-plane, so the base value is nonzero. Apply the half-plane Poisson formula to each genus-zero factor $1-z/\rho$, reflecting an upper zero across the real axis to evaluate its boundary integral. Real factors follow by a boundary limit. For $u=|\rho|\ge4$ the Poisson integral of the absolute log of one factor is $O((1+\log u)/u)$ uniformly in the angle of $\rho$. On $|x|<u/2$ use $2|x|/u$. On $|x|>2u$ integrate $\log(1+|x|/u)$. In the middle region rescale by $u$ and bound the negative log by the integrable singularity at $|x/u|=1$. The count $N_{\mathrm{sq}}(u)=O(\sqrt u\log u)$ makes the integrated factor series absolutely summable. This proves the identity directly, including real zeros of arbitrary multiplicity. Thus $D(F)=0$ is equivalent to the all-degree reality condition. On bounded real intervals a certified uniform approximation $|F-P|\le\varepsilon$ gives the integrable upper envelope $\log(|P|+\varepsilon)$. As the error tends to zero the integrals converge there by domination between $\log|F|$ and $\log(|F|+2\varepsilon)$. For $R\ge64$, the omitted positive log tail, including the Poisson weight, costs at most $(16/\pi)(\log R+2)/\sqrt R$. Indeed $|F(x)|\le F(|x|)$, and at $X=|x|\ge64$ take the next admissible integer $s$ with $(s-1/2)^2\ge X$. Then $s\le3\sqrt X/2$, the integer gamma argument is at most $\sqrt X$, and $q/\pi\le4$. The earlier majorant gives $\log^+F(X)\le\log(4X)+\sqrt X\log(4\sqrt X)\le2\sqrt X\log X$. Integrate this on both tails with Poisson weight at most $2/(\pi x^2)$. This route requires no lower spacing between real zeros.

For an arithmetic evaluation, split the real integral at \(x=0\) and put \(x=\pm t^2\). The weights on the two arms are \(2t/[\pi((\pm t^2-1)^2+1)]\). The negative arm samples the completed function on its critical line. On the positive arm \(s=1/2+t\) is in the absolute Euler-product region for \(t>1/2\). The interior value also lies in that region because \(\Re\sqrt{1+i}=\sqrt{(\sqrt2+1)/2}>1\). After the explicit completing factors have been extracted, the source at \(p^\nu\) contributes \(\Re[\chi(p)^\nu p^{-\nu s}]/\nu\) to \(\log|L(s,\chi)|\), using \(\chi=1\) for zeta. The discarded physical addresses \(p^\nu>X\) have total absolute contribution at most \(X^{1-\sigma}/(\sigma-1)\) for integer \(X\ge1\) and \(\sigma=\Re s>1\), by comparison with the sum over all integers greater than \(X\). This gives a uniform \(2/\sqrt X\) debit both at the interior value and on the positive arm \(t\ge1\), before multiplication by that arm's harmonic mass. The finite residual positive segment uses the original positive theta transform. A proof via this integral may therefore concentrate on an upper envelope for the critical-line log integral while retaining signs and exact prime-power depths in the absolutely convergent parts.

**Tier B/C.** Let $t$ denote an original positive Dirichlet ordinate and let $T$ be a published verified height. An upper square-variable zero above that height satisfies $0<\Im\rho\le t$ and $|1+i-\rho|\ge t^2$, from $\rho=(\sigma+it)^2$, $|\sigma|\le1/2$. Its Green weight is at most $2/t^3$. Each such zero uses two original positive-height zeros, at deviations $\pm\sigma$ with the same multiplicity. Hence $D(F)\le\sum_{t>T} t^{-3}$ over the full positive-height inventory. The simple count $N_+(t)\le t\log(qt)$ gives $3(\log(qT)+1/2)/(2T^2)$. Keeping the counting theorem's main term gives the sharper computable upper bound
\[
 D(F)\le\frac{\log(qT/(2\pi))+1/2}{4\pi T^2}
             +\frac{4\log(qT)+2/3}{T^3}.
\]
Indeed $|N_+(t)-t\log(qt/(2\pi e))/(2\pi)|\le2\log(qt)$ throughout the required tail. The zeta theorem counts positive heights. For each real primitive character the published two-sided count is halved, with the central value nonzero and no zero at a real argument in the open critical strip by the verified low height. Its parity constant has magnitude $1/8$ after halving. Stieltjes integration of the main derivative gives the first term. The lower endpoint and integrated count-error terms give the second. [Zeta count, Corollary 1.2](https://arxiv.org/pdf/2107.06506) · [Character count and conventions](https://arxiv.org/html/2005.02989v1)

| Family | Verified height used | Outward upper bound on $D(F)$ |
|---|---:|---:|
| $\xi$ | $3\cdot10^{12}$ | $2.4220\cdot10^{-25}$ |
| $\chi_{-4}$ | $25\,000\,000$ | $2.1751\cdot10^{-15}$ |
| $\chi_{+12}$ | $25\,000\,000/3$ | $1.9576\cdot10^{-14}$ |

These small upper bounds permit a positive defect. To establish equality by the integral route one still needs arithmetic upper envelopes approaching the interior log value. The receiver checks the factor identity for finite real and conjugate-pair controls, positive Green weights at six radii, and the published-height budget using rational outward logarithms. Coverage is **1.00** for those checks, **0.98** including the paper and published-height inputs, and **0.00** for a proof of zero defect. [Zeta verified height](https://arxiv.org/abs/2004.09765) · [Platt, Theorem 7.1](https://arxiv.org/pdf/1305.3087) · [Exact receipt](green_defect.json)

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B green_defect.py | cmp - green_defect.json
~~~

## A prime-only test on growing physical intervals

**Tier A.** For each of the three arithmetic families there is a finite prime sum at each integer stage. A subexponential bound on these sums on any unbounded sequence of stages is equivalent to the all-degree Jensen contract for that family. Only a short block of consecutive coefficients per stage is needed. The square contribution can be removed with an explicit correction and a square-summable error. This section proves the reduction on paper.

Write `q=1,4,12`, with the corresponding real primitive character, and put \(\delta=1\) for \(q=1\), zero otherwise. Use the Cayley coordinate
\[
 s(v)=\tfrac12+\tfrac32\frac{1+v}{1-v}=\frac{2+v}{1-v},\qquad
 z(v)=(s(v)-1/2)^2.
\]
In the project's upper-half-plane coordinate take \(w=i(s-1/2)/3\). Its #085 disk coordinate is then \(-v\). The physical Dirichlet series converges at the center \(s(0)=2\). Let \(\mathcal L(s)=F((s-1/2)^2)\) be the completion in the existing theta normalization and \(H(v)=\mathcal L'(s(v))/\mathcal L(s(v))\), where the derivative is with respect to \(s\). Reflection about the critical line and the positive square-variable coefficients give the equivalence between reality of the square-variable zeros and the absence of a zero in this open disk. Here \(F(0)>0\). In particular a real off-center zero in \(s\) would give an impossible positive zero in \(z\). The genus-zero Jensen implication at the start of this document then supplies every shift and finite prefix. [Project Cayley convention](../../RiemannHypothesis/Research/SouthernHemisphereSubdiskJensenBridge.lean) · [Functional equation](https://dlmf.nist.gov/25.15)

**Physical weights.** For \(k\ge0\), define
\[
 W_k(x)=x^{-2}L_k^{(-1)}(3\log x)=[v^k]x^{-s(v)},\quad
 I_k=[v^k]\frac1{s(v)-1},\quad C_k=[v^k]\frac1{2s(v)-1}.
\]
Thus \(I_0=1,\ C_0=1/3\), and \(I_k=-3(-2)^{k-1},\ C_k=2(-1)^k/3\) for \(k\ge1\). Also \(I_k=\int_1^\infty W_k(x)\,dx\) by expansion near zero. Define
\[
 A_k=\sum_p\chi(p)\log p\, W_k(p)-\delta I_k+C_k .
\]
Each sum converges absolutely at fixed order. At a physical prime power \(m=p^e\), the weight in the full logarithmic derivative is \(\chi(p)^e\log p\,W_k(m)\). All these addresses have a unique prime owner. Mixed-owner composites have zero von Mangoldt weight. The finite receiver takes the least prime divisor by square onset, keeps 2 as its own channel, assigns an odd composite prime power to the disjoint Pven class of its least divisor, and records \(210t+r=m=pu+\mathrm{rem}\) on both clipped children. The receipt retains owner and physical mod-4 rails and the conductor sign separately. This preserves, for instance, the positive sign of every coprime square and the signed contributions of the odd depths. [Laguerre generating function](https://dlmf.nist.gov/18.12.E13)

**Removing higher powers.** Near \(v=0\), write \(B(v)=-(L'/L)(s(v),\chi)-\delta/(s(v)-1)\). The coefficients of \(B\) equal the full prime-power sum less \(\delta I_k\). The sum at \(e\ge3\) is bounded and analytic throughout the unit disk, since its absolute value is bounded by
\[
 \sum_p\frac{\log p}{p^{3/2}(1-p^{-1/2})}<64.
\]
Indeed \(\log m\le4m^{1/4}\), integral comparison gives \(\sum_{m\ge2}m^{-5/4}\le4\), and \((1-2^{-1/2})^{-1}<4\). Parseval on disks of radius tending to one gives square summability of the Taylor coefficients.

For the squares put \(\vartheta_q(x)=\sum_{p\le x,\ p\nmid q}\log p\) and \(D_q(u)=e^{-u}(\vartheta_q(e^u)-(e^u-1))\). The unconditional estimate \(\vartheta(x)=x+O(x/\log x)\) gives \(D_q\in L^2(0,\infty)\). Removing the finitely many ramified primes preserves this property. Stieltjes integration by parts, initially for \(\Re s>1\), gives
\[
 \sum_{p\nmid q}\log p\,p^{-2s}-\frac1{2s-1}
 =2s\int_0^\infty D_q(u)e^{-(2s-1)u}\,du .
\]
Both sides extend to \(\Re s>1/2\). Set \(h_j=\int_0^\infty D_q(u)e^{-3u}L_j(6u)\,du\). Orthogonality gives \(\sum|h_j|^2\le\|D_q\|_2^2/6\). The Laguerre generating function changes the right hand side into \((4+2v)\sum h_jv^j\), first near zero and hence everywhere on the disk. Thus the square residual has coefficient norm at most \(\sqrt6\|D_q\|_2\). In particular \(B_k-A_k\in\ell^2\), unconditionally for each conductor. [Dusart, Theorem 5.2](https://arxiv.org/pdf/1002.0442) · [Laguerre orthogonality](https://dlmf.nist.gov/18.3)

The completion gives \(B=-H+G\), with \(G=\tfrac12\log(q/\pi)+\tfrac12\psi((s+\epsilon)/2)+\delta/s\), \(\epsilon=1\) only for conductor 4. On this half-plane \(G=O_q(1+\log(2+|s|))\) by Stirling's formula and compactness away from the gamma poles. This is square-integrable uniformly on the Cayley circles. Indeed \(2+|s|\le7/|1-v|\), and \(-\log(1-v)\) has square-summable Taylor coefficients. Consequently
\[
 A_k=-[v^k]H(v)+e_k,\qquad \sum_{k\ge0}|e_k|^2<\infty. \tag{P1}
\]
The error is unconditional and need not have a known sign. The meromorphic functions need only be compared near the center to deduce this coefficient identity. [Digamma asymptotic](https://dlmf.nist.gov/5.11.E2)

**An explicit norm budget.** In (P1) one may take \(\|e\|_2<20\). For the square term, the \(k=1\) estimate of Dusart's Theorem 5.2 bounds \(|e^{-u}\vartheta(e^u)-1|\) by \(5/(4u)\) for \(u\ge1\). For \(0<u<1\) it is at most 1 by direct inspection. Also \(|1-\sum_{p\mid q,\,p\le e^u}\log p|\le1\), since \(\log 6<2\). Hence \(\|D_q\|_2\le\sqrt{1+25/16}+1/\sqrt2<7/3\) and the square residual costs less than 6. The cube-and-higher norm is less than 3. The receiver sums the majorant \(\log p/[p(\sqrt p-1)]\) through \(X=30030\) and bounds its remaining tail by \((2\log X+4)/(\sqrt X-1)\), integrating \((\log t)t^{-3/2}\) over all larger addresses. This refines the elementary bound 64.

For \(w=(s+\epsilon)/2\), \(\Re w\ge1/4\). In the convergent digamma series take \(M=1+\lceil |w|\rceil\). The terms of \(\sum_{n\ge0}[(n+1)^{-1}-(n+w)^{-1}]\) from \(n=M\) onward cost at most \((|w|+1)/M\le1\). The first \(M\) terms cost at most \(6+2\log M\) by harmonic comparison. Including the Euler constant gives \(|\psi(w)|\le8+2\log(|w|+2)\). Since \(|w|+2\le7/|1-v|\), \(|\delta/s|\le2\), and \(|\log(q/\pi)|/2<1\), we obtain \(|G|\le9+\log(2/|1-v|)\). Its radial root-mean-square norm is less than \(9+\log2+\pi/\sqrt6<11\), by Parseval for \(-\log(1-v)\). Adding the three bounds gives the claimed 20. Thus under reality, for any \(\tau>0\) fewer than \(400/\tau^2\) distinct positive orders can have \(|A_k|\ge2H(0)+\tau\). This is a total count over all orders. The clipping debit (P2) must be added when testing a finite prime sum. [Dusart, Theorem 5.2](https://arxiv.org/pdf/1002.0442) · [Digamma series](https://dlmf.nist.gov/5.7.E6)

**What a zero would contribute.** Under reality, each completion zero \(\rho=1/2+it\) of multiplicity \(m_\rho\) gives
\[
 b_\rho=-\frac{1+\rho}{2-\rho},\quad |b_\rho|=1,\qquad
 w_\rho=\frac{3m_\rho}{|2-\rho|^2},\qquad
 H_k=\sum_{\rho}w_\rho b_\rho^k\quad(k\ge1).
\]
In fact \([v^k](s(v)-\rho)^{-1}=-3b_\rho^{k-1}/(2-\rho)^2\) for \(k\ge1\). Pair opposite ordinates in the logarithmic derivative of the square-variable genus-zero product. Its absolutely summable weights satisfy \(\sum w_\rho=2H(0)=6F'(9/4)/F(9/4)\). Simultaneous approximation on a finite torus yields arbitrarily large \(k\) with the first finitely many phases all close to 1. The omitted mass tends to zero as the finite set grows. It follows from (P1) that under reality \(\limsup |A_k|=2H(0)\) and \(\liminf A_k=-2H(0)\).

For an interior zero, let \(r<1\) be the smallest modulus of an interior pole of \(H\). There are finitely many distinct nearest poles \(v_1,\ldots,v_h\). All have nonzero simple principal parts, including at multiple completion zeros. Pick \(r_1\in(r,1)\) enclosing no further poles. Subtract their principal parts and apply Cauchy's inequality on \(r_1\). This gives \(H_k=\sum_i c_i v_i^{-k}+O(r_1^{-k})\), each \(c_i\ne0\). For the indices \(N,N-1,\ldots,N-h+1\) the main terms are the Vandermonde matrix \((v_i^j)_{0\le j<h}\) times \((c_i v_i^{-N})_i\). Its inverse has finite norm independent of \(N\). Therefore the largest magnitude in that block is bounded above and below by positive constants times \(r^{-N}\) for all sufficiently large \(N\). Equation (P1) preserves this conclusion for \(A_k\). The lower bound holds at *every* large terminal index even if cancellation annihilates some individual coefficients.

**A finite carrier sufficient at each stage.** For \(X\ge4\) integral, use
\[
 A_k(X)=\sum_{p\le X}\chi(p)\log p\,W_k(p)-\delta\int_1^X W_k(x)\,dx+C_k .
\]
If \(0<b<1/2\), then on \(|v|=b\), \(\Re s(v)\ge1+\eta\) where \(\eta=(1-2b)/(1+b)>0\). Cauchy's bound, the decreasing integral test for \(x^{-1-\eta}\log x\), and the continuum tail give, for all \(k\le N\),
\[
 |A_k-A_k(X)|\le b^{-N} X^{-\eta}
 \left(\frac{\log X+1}{\eta}+\frac1{\eta^2}\right). \tag{P2}
\]
For \(X_N=210\lceil23^N/210\rceil\), take \(b=4/25\), giving \(\eta=17/29\). The exact integer inequality \(25^{29}<4^{29}23^{17}\) makes the right hand side tend to zero exponentially up to a linear factor. Any fixed wave size in place of 210 also works. A roomier alternative \(X_N=2^{10N}, b=1/3\) gives the simpler budget \(3^N X_N^{-1/4}(4\log X_N+20)\).

Let \(h_N=1+\lfloor\log_2 N\rfloor\) and \(M_N=\max_{N-h_N<k\le N}|A_k(X_N)|\). For every prescribed unbounded increasing sequence \(N_j\), the all-degree contract for the family is equivalent to
\[
 \limsup_{j\to\infty}(1+M_{N_j})^{1/N_j}=1. \tag{P3}
\]
Under reality the sequence is bounded. In the presence of an interior pole the displayed root tends to \(1/r>1\) even on the full sequence. The upper bound for an entire logarithmic block follows from \(k\le N\), and its lower bound from its eventual inclusion of the last \(h\) indices. Thus the \(N_j\) may themselves be primorials. The sharp amplitude \(2H(0)\) applies to the limsup over *all* orders using (P2). A sharp limsup on every arbitrarily prescribed subsequence is unnecessary for (P3).

**A one-sided estimate on most orders suffices.** The actual arithmetic completions are positive on the real \(s>1/2\) axis because \(F((s-1/2)^2)>0\) there. Thus no nearest pole \(v_i\) can be positive real. In the interior-pole case write \(u_i=r/v_i\). Combining (P1), (P2) and the finite pole expansion gives
\[
 r^k A_k(X_N)=x_k+o(1),\qquad x_k=\sum_i a_i u_i^k,\quad
 |u_i|=1,\quad u_i\ne1 .
\]
Here the sign of the logarithmic derivative is absorbed in \(a_i\), all \(a_i\ne0\), and the error tends to zero uniformly on \(N-h_N<k\le N\). The \(x_k\) are real by conjugation. Put \(V=\sum_i|a_i|\), \(\mu=\sum_i|a_i|^2>0\). On any consecutive block \(J\) of length \(L\), summing the geometric progressions gives
\[
 \left|\sum_{k\in J}x_k\right|\le D,\qquad
 \left|\sum_{k\in J}|x_k|^2-L\mu\right|\le D',
\quad
 D=2\sum_i\frac{|a_i|}{|1-u_i|},\quad
 D'=2\sum_{i\ne j}\frac{|a_i a_j|}{|1-u_i\bar u_j|}.
\]
In particular \(\sum |x_k|\ge(L\mu-D')/V\). Each of the sums of the positive and negative parts is at least \(L\mu/(4V)\) once \(L\mu\ge2(D'+DV)\). Since \(|x_k|\le V\), at least \(\mu L/(8V^2)\) entries exceed or equal \(\mu/(8V)\) and at least as many entries are at most \(-\mu/(8V)\). These lower densities are independent of the starting index. They may depend on all nearest poles and their mutual separation.

Consequently (P3) remains equivalent to the contract if one proves the following weaker-looking assertion for **one preselected sign**, on **any one** cofinal sequence \(N_j\). There are sets \(S_j\) of orders in the terminal block such that
\[
  \frac{|S_j|}{h_{N_j}}\longrightarrow1,\qquad
  \limsup_j\frac1{N_j}
  \log\!\left(1+\max_{k\in S_j}(\,\pm A_k(X_{N_j})\,)_+\right)=0 . \tag{P4}
\]
Indeed, under an interior pole, the retained orders include points of each sign with magnitude at least \((\mu/(16V))r^{-k}\). Throughout the block \(k/N_j\to1\). Under reality the two-sided upper bound already holds. Either sign works, fixed once for the family. This permits a vanishing fraction of unclassified orders on each selected growing block. The one-sided argument uses the true completion on the positive real axis. A solitary positive-real pole, for example in \(-1/(1-2v)\), would invalidate its positive-excursion conclusion. This reduction suggests a specific use of first-omitted-source sign control: an upper bound for the *total* weighted single-prime discrepancy on the retained orders would suffice. A sign for one omitted source in isolation does not bound that total.

**A count at a fixed threshold.** Write \(S=2H(0)\). The finite enclosures below give \(S<1\) for each family. Under reality \(\limsup_k |A_k|=S\), so eventually every scheduled order has \(|A_k(X_N)|<1\). With an interior pole, for either chosen sign a positive fraction of each sufficiently late terminal block exceeds 1. Thus it suffices to prove that the proportion exceeding **one** for one sign tends to zero along one cofinal ladder.

The same equivalence works even at the sharp threshold \(S\), counting equality as an exceedance. Under reality there are infinitely many distinct support points \(b_\rho\) by the zero count for each completion. Hence \(|H_m|<S\) for every \(m\ge1\): equality in the triangle inequality would force \(b_\rho^m\) constant throughout this infinite set. Fix \(L\) and write \(g_L=S-\max_{1\le m\le L}|H_m|>0\). If \(|H_k|,|H_{k+m}|\ge S-\epsilon\), choose signs \(\tau,\sigma\) matching these real moments. The weighted sums \(\sum w_\rho |b_\rho^k-\tau|^2\) and \(\sum w_\rho |b_\rho^{k+m}-\sigma|^2\) are each at most \(2\epsilon\). By the triangle inequality in weighted \(L^2\), \(\sum w_\rho|b_\rho^m-\sigma\tau|^2\le8\epsilon\). It follows that \(S-|H_m|\le4\epsilon\). Therefore near-maxima with \(\epsilon<g_L/4\) are separated by more than \(L\) orders. The clipping error and the \(\ell^2\) residual tend uniformly to zero on the moving block. Its upper limiting fraction of sharp exceedances is at most \(1/(L+1)\) for every \(L\), hence zero. With an interior pole the positive fraction supplied by (P4) exceeds any fixed threshold. This gives a counting problem on signed finite prime sums at the actual arithmetic threshold, without an asymptotic estimate for their average magnitude.

For a quantitative version under reality, when (P2) is at most \(g_L/16\), discard all indices with \(|e_k|\ge g_L/16\). Fewer than \((320/g_L)^2\) distinct indices in the entire sequence can be discarded by the norm budget. All remaining sharp exceedances in a single terminal block are separated by more than \(L\), since \(4(g_L/8)<g_L\). The receipt encloses a positive \(g_{16}\) on the actual three functions using physical theta data without assuming reality. The corresponding rational lower bounds are 0.0009864110 for ξ, 0.0226083414 for χ₋₄ and 0.1172195076 for χ₊₁₂. Using these gaps for the separation count takes the stated reality hypothesis.

**A monotone test with a numerical budget.** Choose a preassigned sign, for example the upper sign. At order \(k\) use \(X_k\) from (P2), with any explicit upper bound \(d_k\) for that clipping error tending to zero. Define
\[
 Q_n^\pm=\sum_{k=1}^n \left(\pm A_k(X_k)-S-d_k\right)_+^2.
\]
Under reality each summand is bounded by \(|e_k|^2\), so \(Q_n^\pm<400\) for every \(n\). Under an interior pole, (P4)'s geometric-sum argument applied to the exact \(A_k\) gives infinitely many positive excursions and infinitely many negative excursions of exponential magnitude. Using the order-specific clips costs at most \(d_k\to0\). Thus **each** of \(Q_n^+\) and \(Q_n^-\) increases without bound in that case. Boundedness by 400 of either preselected sum on one cofinal ladder is therefore equivalent to the all-degree contract. The same dichotomy holds if the threshold \(S\) in the definition is replaced by the rational number 1 for all three families, since the enclosures below prove \(S<1\). This is a monotone test on physical prime addresses with an absolute error allowance. It permits a single finite prefix to falsify the contract if a rigorous lower enclosure ever exceeds 400. The deductions above do not bound the monotone sum for the actual families independently of the contract.

**Unconditional finite prefixes from verified heights.** Use the rational threshold 1 in \(Q_n^\pm\). Suppose all nontrivial zeros with \(|\Im\rho|\le T\) have been verified on the line. Without any assumption above \(T\),
\[
 |H_k|\ \le\ S+\frac{12(\log(qT)+1)}{T}
                   \exp\!\left(\frac{3(k-1)}{2T^2}\right),
 \qquad k\ge1. \tag{P5}
\]
To prove this, differentiate the genus-zero square-variable product, grouping the reflected completion factors. At \(s=2\) this gives \(S=\sum_\rho 2m_\rho\Re(2-\rho)^{-1}\) with positive, summable terms, including the zeros above \(T\). For every verified zero its Taylor coefficient has modulus \(3m_\rho/|2-\rho|^2=2m_\rho\Re(2-\rho)^{-1}\). Their total contribution costs at most \(S\). For a remaining zero \(\rho=\beta+it\), use the exact coefficient formula above and
\[
 |b_\rho|^2=1+\frac{6\beta-3}{|2-\rho|^2}\le1+\frac{3}{t^2}.
\]
Thus the unknown part costs at most \(6\exp(3(k-1)/(2T^2))\sum_{t>T}m_\rho/t^2\), counting only positive ordinates in the last sum. The expression converges for each \(k\); alternatively differentiate the locally normally convergent reflected product sum at the center. For the three listed heights the positive zero count satisfies \(N_+(u)\le u\log(qu)\) for \(u\ge T\). This follows from the explicit count errors used in the preceding Green-defect section, since their absolute error is at most \(2\log(qu)\) there. Dropping the nonpositive lower endpoint term in Stieltjes integration gives \(\sum_{t>T}m_\rho/t^2\le2\int_T^\infty\log(qu)/u^2\,du=2(\log(qT)+1)/T\). This proves (P5). [Verified zeta height](https://arxiv.org/abs/2004.09765) · [Verified character heights, Theorem 7.1](https://arxiv.org/pdf/1305.3087) · [Zeta count](https://arxiv.org/abs/2107.06506) · [Character count](https://arxiv.org/abs/2005.02989)

Let \(\overline S\) be the ten-decimal upper endpoint from the physical theta packet and let \(U\) bound \(\log(qT)\) from above. Compute
\[
 K=\left\lfloor \frac{2T^2}{3}\,
 \underline{\log}\!\left(\frac{(1-\overline S)T}{12(U+1)}\right)
 \right\rfloor .
\]
The logarithm is rounded downward. Then \(|H_k|<1\) simultaneously for \(1\le k\le K\). Hence **both monotone sums with threshold 1 are less than 400 through order \(K\)**, by charging the entire prefix once to \(\|e\|_2^2\). The result uses published verified heights and allows every zero above those heights to be off-line. It covers the following auxiliary coefficient orders without enumerating their prime carriers.

| Family | Verified \(T\) | Last coefficient order covered |
|---|---:|---:|
| ξ | 3,000,000,000,000 | 136,223,572,554,495,020,860,978,276 |
| χ₋₄ | 25,000,000 | 4,572,497,925,185,788 |
| χ₊₁₂ | 25,000,000/3 | 360,756,233,800,561 |

These are finite prefixes of the new test. A single Cayley coefficient order has no implication for a Jensen polynomial of the same degree. With \(T\) fixed, the exponential in (P5) grows with \(k\). A uniform bound for the prime sums beyond the finite-height transfer remains the independent arithmetic input.

**Tier B · Two limits on sampling.** On the entire disk \(|x^{-s(v)}|\le x^{-1/2}\) for \(x\ge1\). Hence any physical prefix \(X_N=\exp(o(N))\) passes the subexponential test automatically, since its entire absolute sum plus continuum is bounded by \(2\sqrt{X_N}(1+\log X_N)+1\). A prefix growing this slowly can be *removed* from a sufficient carrier in (P3). Using only that prefix discards the discriminating part of the test. For fixed \(X\) the clipped sum and clipped continuum apart from \(C_k\) are coefficients of bounded analytic functions, so \(A_k(X)=2(-1)^k/3+o(1)\). The table below excludes \(2/3\) from the true conditional amplitude for each family. Likewise a single coefficient on an arbitrary sparse sequence can miss both nearest poles. For example \(8v/(1+4v^2)\) vanishes in every even order although its nearest pole radius is \(1/2\). These facts identify the roles of both physical address growth and consecutive orders. The estimate on the square channel alone supplies no subexponential bound on the signed single-prime sum in the intervening carrier.

**Tier C · Independent theta comparison.** Form \(T_n=(t_{|i-j|})_{0\le i,j<n}\) where \(t_0=2H(0)\), \(t_j=H_j\) for \(j\ge1\). The atomic formula makes these positive semidefinite under reality by integration of a polynomial modulus squared. Conversely, positive semidefiniteness at unbounded sizes implies \(|H_j|\le2H(0)\) for every \(j\) by the two-by-two principal minors. The pole argument then gives reality. The finite receiver computes the actual \(t_j\) from both reflected theta arms, with 73 physical moment bands. For \(\phi=(1+v)/(1-v)\) it divides the Taylor series of \(3\phi F'(9\phi^2/4)\) by \(F(9\phi^2/4)\). The nonnegative coefficients of \(\phi^m\) for integer \(m\ge0\) follow from \((1-v^2)(\phi^m)'=2m\phi^m\). On \(|v|=1/3\) the absolute value of the square-variable argument is at most 9. With \(Y=(s_*-1/2)^2\) at \(s_*=14,15,14\) and the completed majorant \(U(Y)\) above, denominator and numerator errors at order \(k\) are bounded respectively by
\[
 3^kU(Y)(9/Y)^{73},\qquad (6\cdot73/9)\,3^kU(Y)(9/Y)^{73}.
\]
The derivative tail uses \((j+1)9<jY\) for \(j\ge73\). Physical coefficient intervals are widened by their missing-source budget before division by \(j!\). For high ξ moments their lower bounds may be replaced by zero owing to positivity. Division rounds outward to 320 fractional bits. Each matrix certificate subtracts from the midpoint matrix the largest row error and a reported positive spectral margin. Fraction-free integer elimination verifies positivity of every leading minor of the result independently of the Levinson recursion.

| Family | \(2H(0)\) from theta, outward | Cayley scalar bounds \(\lvert H_k\rvert<2H(0)\) | Certified matrix size | Lower eigenvalue bound |
|---|---:|---:|---:|---:|
| ξ | [0.1381324630, 0.1381324631] | \(1\le k\le16\) | 16 | \(2^{-144}\) |
| χ₋₄ | [0.4561850179, 0.4561850180] | \(1\le k\le16\) | 17 | \(2^{-122}\) |
| χ₊₁₂ | [0.9322678469, 0.9322678470] | \(1\le k\le16\) | 17 | \(2^{-103}\) |

Here \(2H(0)\) itself is unconditional. Its interpretation as the sharp limsup uses the all-degree hypothesis. A second enclosure sums the Euler derivative at \(s=2\) on all primes through 30,030, including every power of each retained prime by geometric summation. For \(2H(0)\) the omitted mass is at most \(4(1+\log X)/X\). The Euler constant lies between \(H_{1024}-\log(1024)-1/1024\) and \(H_{1024}-\log(1024)\). All three independent intervals contain the corresponding theta intervals. The Laguerre ledger also splits the physical addresses 2 through 30,030 at \(14910=71\cdot210\), computes orders 0–8, and replays the rounded \(23^N\) schedule in full for \(N=1,2,3\). At those stages the physical endpoints are 210, 630 and 12,180. Both monotone sums through order 3 are exactly zero for all three families with the recorded clipping allowance. The verifier takes \(d_k=(25/4)^k[(\overline{\log X_k}+1)/\eta+1/\eta^2]/\lfloor X_k^\eta\rfloor\) at \(\eta=17/29\), which satisfies (P2) and tends to zero. These early debits are large enough that these zero excesses supply only a replay check. The verifier also encloses the infinite sum at \(k=1\) for each conductor. Its tail costs at most \(3[(\log X)^2+2\log X+2+\delta(\log X+1)]/X\) by decreasing integral comparison for the prime and continuum tails. Each resulting interval lies strictly between \(-S\) and \(S\). Coverage is **1.00** for the exact rational comparisons, **0.98** for the paper argument including the published analytic inputs and inherited physical moment estimates, and **0.00** for (P3) on any specified cofinal ladder for the actual three families. The general reduction and finite matrix tests have not been replayed in Lean. [Verifier](prime_laguerre_blocks.py) · [Numeric receipt and exact tail budgets](prime_laguerre_blocks.json) · [Inherited physical error budgets](Prefix_proof_results.md#signed-arithmetic-packets-at-critical-points-and-on-larger-circles)

~~~sh
set -o pipefail
python3 -B prime_laguerre_blocks.py | cmp - prime_laguerre_blocks.json
~~~

## Collective restoration of a Jensen row by distinct real factors

**Tier A · Exact test at arbitrary degree.** Take one conjugate square-variable factor \((1+az)^2+b^2z^2\) of the actual completion or one of its derivatives, with \(a>0\). In the degree-\(d\) reciprocal Walsh symbol put \(w=b^2/a^2,\ B=d[(d-1)w-1]\). The sector-safe case is \(B\le0\). For \(B>0\) rescale the independent variable by \(a\). Starting with \(P_0(t)=t^{d-2}[(t+d)^2+B]\), attach any \(m\) genuine real factors \(1+\lambda_j z\) by applying \(P_{j+1}=P_j'+c_{j+1}P_j\), where \(c_j=a/\lambda_j>0\). Positive scalar multiples leave the zeros unchanged. If \(m\le d-2\), remove the known factor \(t^{d-2-m}\). In \(x=t+d\) the remaining polynomial is given exactly by
\[
 R_0=x^2+B,\qquad R_{j+1}=(x-d)R_j'+[c_{j+1}(x-d)+d-2-j]R_j. \tag{D1}
\]
Its degree is \(j+3\) after step \(j+1\), and \(R_j(d)>0\).

At every step there are at most two nonreal roots, counting multiplicity. Indeed \(e^{ct}P\) has the real zeros of \(P\). Its derivative retains all but one copy at each multiple root and has a zero between consecutive distinct real roots. There is also a zero before the first real root because \(c+P'/P\) is positive near minus infinity and tends to minus infinity at the first real pole from the left. This preserves the lower bound on total real multiplicity, initially \(d-2\). Consequently, for \(U=R_m/\gcd(R_m,R_m')\) there is an exact scalar test:
\[
 \text{the entire block restores hyperbolicity}\quad\Longleftrightarrow\quad
 \operatorname{disc}(U)>0 .
\]
A real square-free polynomial has discriminant sign \((-1)^s\) for \(s\) conjugate pairs, and here \(s\) can only be zero or one. Removing the repeated real factors handles exact contact. The same test uses \(P_m\) itself for \(m>d-2\), with the usual discriminant convention for degree one. Disjoint blocks passing this test, together with the individually safe factors, act on the whole row by finite Walsh convolution and genus-zero convergence. Use each real factor no more often than its multiplicity. [Walsh normalization and real-root preservation](https://arxiv.org/abs/1504.00350) · [Earlier one-factor symbol](#tier-a--matched-real-and-conjugate-factors-in-a-whole-jensen-row)

**Why several weak donors can suffice.** Choose \(h>0\) with \(B\le h^2\), put \(\beta=B/h^2,\ \delta=h/d,\ \eta=h^2/d,\ v_j=h(c_j-1)\), and write \(x=hy\). After division by \(h^2(-d/h)^j\), (D1) is the recurrence
\[
 f_0=y^2+\beta,\qquad
 f_{j+1}=(1-\delta y)f_j'
       +[v_{j+1}+(j+2)\delta-(\eta+v_{j+1}\delta)y]f_j . \tag{D2}
\]
With fixed nonzero limiting velocities, \(\delta,\eta\to0\), and \(\beta\) tending to a limit, division by \(\prod_{i\le j}v_i\) gives the limiting quadratic
\[
 g_j(y)=\prod_{i\le j}(1+v_i^{-1}\partial_y)(y^2+\beta)
       =\left(y+\sum_{i\le j}v_i^{-1}\right)^2
           +\beta-\sum_{i\le j}v_i^{-2}. \tag{D3}
\]
Use limiting parameters on the right. Each reciprocal distance contributes its **square** to the root test. Opposite signs can cancel the displacement of the quadratic's center while both contribute positively to its discriminant.

If \(\sum v_i^{-2}>\beta\), the two inner zeros are distinct and real for all sufficiently late blocks. The other \(m\) nonzero roots are real as well, even when velocities coincide. Choose fixed endpoints \(\pm R\) outside the two inner zeros with every \(g_j(\pm R)>0\). At \(t_\pm=-d\pm hR<0\), the sign of \(P_j\) is \((-1)^{d-2}\operatorname{sgn}\prod_{i\le j}v_i\). On the left of \(t_-\) the weighted Rolle argument retains the existing real count. A negative new \(v_i\) flips the endpoint sign and increases that count by at least one. Between \(t_+\) and 0 the existing nonzero real count is also retained, using the zero at 0 before the attachment to get a Rolle zero after the last negative root. The sign just to the left of 0 flips at every attachment since its multiplicity drops by one. A positive new \(v_i\) therefore increases the count on this right interval by at least one. With \(d\ge m+2\) these arguments account for \(m\) outer roots. Opposite signs on either side of the negative inner minimum yield the other two. If \(\sum v_i^{-2}<\beta\), the simple conjugate pair of (D3) persists by local uniform convergence. This is a sharp criterion in both strict regimes for a fixed packet. Extra real factors remain free for other blocks when a smaller subpacket already passes.

**A uniform estimate allowing the packet size to grow.** Let \(a_0=\min|v_i|>0\), \(\mu=\sum1/v_i\), \(C=\sum1/v_i^2\). Set
\[
 R=2+(m+\sqrt m)/a_0,\quad R_*=R+2m/a_0,\quad
 e=(m+2)\delta/a_0+(\eta/a_0+\delta)R_*,\quad
 G=(R_*+m/a_0)^2+1+m/a_0^2 .
\]
When \(\delta R_*\le1,\ me\le1/2,\ hR<d\), at each partial product the coefficient norm of the difference from (D3) on radius \(R\) is at most
\[
 \mathcal E=2m\big[2\delta R_*(R_*+m/a_0)/a_0+eG\big].
\]
Here (D3) uses the actual finite parameters. For the proof use \(\|p\|_r=\sum|p_k|r^k\) and \(r_j=R+2(m-j)/a_0\). The normalized operator in (D2) maps the \(r_j\) norm to the \(r_{j+1}\) norm with factor at most \(1+e\). Indeed the derivative costs at most \(2\|p'\|_{r_{j+1}}/a_0\) and the binomial theorem absorbs \(\|p\|_r+2\|p'\|_r/a_0\) into \(\|p\|_{r+2/a_0}\). The error of one step on its exact comparison quadratic is at most the expression in brackets, since \(\|g_j\|_{R_*}\le G\) and \(\|g_j'\|_{R_*}\le2(R_*+m/a_0)\). Telescope, using \((1+e)^m<2\). At both outer endpoints every partial comparison quadratic exceeds 1. At \(y=-\mu\) its final value is \(\beta-C\). Thus \(\mathcal E<\min(1,C-\beta)\) certifies all roots by the same endpoint and Rolle argument.

For example, suppose \(|v_i|\) lie between two fixed positive multiples of \(\sqrt m\), \(h\ge\sqrt m\), and \(C-\beta\) is bounded below by a positive constant. Then \(R_*=O(\sqrt m),\ e=O(h^2/d)\), and \(\mathcal E=O(m^2h^2/d)\). Thus \(m=o(\sqrt d/h)\) is sufficient along a growing sequence. In the earlier derivative-edge schedule \(h^2/d\sim2\log\log n/\log n\), this permits \(m=o(\sqrt{\log n/\log\log n})\) comparable donors, subject to their actual positions and disjointness. In the real zero-radius coordinate \(s=1/a\) a donor at radius \(u=1/\lambda\) has exactly \(v=h(u/s-1)\). The admissible distances can be of order \(\sqrt m\,s/h\). This quantifies how much farther out one can use genuine donor placements in the derivative-edge matching theorem. [Earlier derivative-edge schedule](Prefix_proof_results.md#height-ordered-walsh-donors-and-a-local-matching-theorem-at-the-catalan-edge)

**Tier B · Resolving the neutral case.** Set \(\beta=1\) and keep the nonzero \(v_i\) fixed with \(\sum v_i^{-2}=1\), \(h\to\infty,\ h^2/d\to0\). The limiting inner quadratic has a double root at \(y_*=-\sum1/v_i\). For fixed \(m\), (D2) differs from \(\partial_y+v_i-\eta y\) by \(O(\delta)\) on compact polynomial coefficients. Conjugating this latter operator by \(\exp(\eta y^2/2)\) gives the first perturbation of the normalized polynomial as \([y^2g_m-P(y^4+y^2)]\eta/2\), where \(P=\prod(1+v_i^{-1}\partial_y)\). Expanding the centered moment generating expression \(e^{ty_*}\prod(1+t/v_i)\), the centered second and fourth moments are \(-1\) and \(3-6\sum v_i^{-4}\). The minimum near \(y_*\) is consequently
\[
 \eta\big(3\sum v_i^{-4}-1\big)+o(\eta).
\]
A negative value restores two real roots. A positive value leaves a conjugate pair. The minimum is unique in a fixed small neighborhood by convergence of the second derivative. The two local zeros persist there with multiplicity by Rouché.

For three identical velocities \(v=\pm\sqrt3\) the displayed coefficient vanishes. In that case the minimum is
\[
 (4/v)\delta+\tfrac23\eta^2+o(\delta+\eta^2).
\]
To verify the constants, in a product of \(m\) equal \(L=\partial_y+v\), the sum of the first-order \(\delta\) perturbations is \(2mL^{m-1}-myL^m\), by \(L^j y=yL^j+jL^{j-1}\). At the triple contact this gives \(4/v\) after normalization. The centered third, fourth and sixth moments of \(P\) are \(2/v,1,15\) by the same generating polynomial. The order-\(\eta\) slope at \(y_*\) is \(-4/v\). The order-\(\eta^2\) value at \(y_*\) is \((15+1)/8=2\). Shifting to the minimum subtracts \(4/v^2=4/3\). In particular, for \(c_i=1-1/l,\ B=3l^2,\ d\sim b l^3\) with \(b\ne3/2\), full restoration occurs eventually for \(b>3/2\) and fails for \(b<3/2\). On the exact boundary \(d=3l^3/2\) it also succeeds for every even integer \(l\ge2\). The verifier constructs \(256l^4\operatorname{disc}_x R_3(x)\) symbolically by (D1) and checks that its polynomial in \(l-2\) has exclusively positive coefficients. Positivity and the at-most-one-pair argument prove this entire boundary ray. The sign here depends on the specified tuning of the velocities and \(B\).

**Tier C · Source checks and direct application.** The physical arithmetic theta packet supplies two distinct real factors in each family by certified opposite signs at the endpoints of two disjoint intervals. At \(d=10^6\) an explicit model pair has \(B=25/16,\ 1/a=10000\). The individually attached cubics have strictly negative discriminant for every actual donor position in these intervals. Attaching both gives a real-rooted quartic. Only the model pair is introduced for the test. The donor intervals come from the actual completions. The model is separate from the height theorem, which covers every potentially offending factor of each actual completion. The exact script also checks strict, neutral and growing-packet controls, including \(m=1024\). Coverage is **1.00** for the rational and symbolic comparisons, **0.97** for the paper arguments and external analytic inputs, and **0.00** for a cofinal supply of disjoint actual packets. [Whole-row degrees, physical data and error budgets](Prefix_proof_results.md#whole-jensen-rows-from-one-and-two-donor-assignments) · [Verifier](collective_donors.py) · [Receipt](collective_donors.json)

## Pairing neighboring completion factors of either type

**Tier A · A direct quartic test.** A potentially unsafe conjugate factor can also be paired with a second conjugate factor, including one that is itself unsafe. Normalize the first as in (D1). Write \(a_2\) for the real rate of the second factor, \(c=a/a_2\), and \(w_2\) for its squared imaginary-to-real rate ratio. Its differential operator, up to a positive scalar, is \((\partial_t+c)^2+w_2\partial_t^2\). Disjoint neighboring pairs can therefore be certified without assuming that a fixed fraction of the zeros lie on the line above a verified height.

Let \(L=\sqrt d,\ t=-d+Ly,\ \beta=(d-1)w_1-1,\ \theta=L(c-1)\), \(\kappa=d w_2\), \(p=y^2+\beta\), \(S=1-y/L\), and \(l_j=\theta-cy+(j+1)/L\) for \(j=1,2\). The nonzero-root quartic after division by the positive scale \(d^2\) and removal of \(t^{d-4}\) is exactly
\[
 V(y)=2(1+w_2)S^2
 +2yS\{l_1+l_2-1/L+w_2(-2L+4/L)\}
 +p\{l_1l_2-cS+w_2(d-5+6/d)\}. \tag{D4}
\]
This follows by using (D1) twice with inverse rate \(c\), then adding \(w_2\) times the same recurrence with both inverse rates zero. The leading coefficient of \(V\) is positive. Compare it with
\[
 V_0(y)=(y^2+\beta)\big((y-\theta)^2+\kappa-1\big)-4y(y-\theta)+2 .
\]
At \(\beta=0,\kappa=1\), its zeros satisfy \(y(y-\theta)=2\pm\sqrt2\), giving four distinct real roots for every real \(\theta\). This includes coincident ordinates and the collision of two individually borderline symbols.

Here are finite bounds for the comparison. Assume \(0<\beta\le\epsilon\), \(0\le w_2\le W=(1+\epsilon)/(d-1)\) and \(|\theta|\le A\). Put \(K=A+2,\ u=K/L,\ e=(AK+3)/L\). At the two points \(y_-<0<y_+\) defined by \(y(y-\theta)=2\), both \(|y|\) and \(|y-\theta|\) are at most \(K\). Thus
\[
 V_0(y_\pm)\le -2+(\epsilon+dW-1)K^2+\epsilon(dW-1).
\]
A common absolute upper bound for \(|V-V_0|\) at these points is
\[
 2[(2+u)u+W(1+u)^2]
 +2K[2uK+(1+u)((2AK+4)/L+W(2L+4/L))]
 +(K^2+\epsilon)[2Ke+e^2+A/L+(1+A/L)u+5W].
\]
The three terms bound the constant, linear and \(p\)-weighted parts of (D4), using \(|S-1|\le u\) and \(|l_j-(\theta-y)|\le e\). At the origin \(V(0)\ge 2-\epsilon(1+A/L+1/(4d))\), since \(l_1(0)l_2(0)\ge-1/(4d)\) and \(d\ge4\). Whenever both outside test values are negative and the origin value is positive, the signs at \(-\infty,y_-,0,y_+,+\infty\) give four distinct real roots. The bounds use the full range of the second factor's shape, including safe partners. Negative signs at the two separated sample points avoid cancellation in a discriminant close to zero.

**Growing-degree consequence at the derivative edge.** For two unsafe factors let \(B_i=d[(d-1)w_i-1]>0\). Suppose \(B_i\le h^2=o(d)\), \(c\to1\), and \(h|c-1|\le b<\sqrt2\). The joint block is real-rooted for all sufficiently large stages. To prove it, consider subsequences. If \(L(c-1)\) stays bounded, pass to a limit and use the four simple roots of \(V_0\) at \(\beta=0,\kappa=1\). If \(L|c-1|\to\infty\), work first on the scale \(H=1/|c-1|\) around the first center. Here \(H^2/d\to0\), \(H(c-1)=\pm1\), \(B_1/H^2\le b^2\) and \(w_2 H^2\to0\). The twice-applied (D2) for the \(c\) terms tends to \((\partial_y\pm1)^2(y^2+\beta_1)\). The additional \(w_2\partial_t^2\) term tends to zero on compacts since (D2) with \(c=0\) costs \(O(H^2)\) for the two operations. Passing to a limit of \(\beta_1=B_1/H^2\) gives \((y\pm2)^2+\beta_1-2\) with two simple real zeros. Interchanging the factors gives two more in the other neighborhood since \(B_2(c^{-1}-1)^2\le b^2(1+o(1))\). The centers in the first \(t\) coordinate are \(-d\) and \(-d/c\), separated by order \(d|c-1|\). Both neighborhoods have width \(O(1/|c-1|)\), so are disjoint. Conversely a limit \(\beta_i>2\) at an isolated center on this scale gives a persistent nonreal pair there.

In the earlier derivative-edge setup put \(\beta_n=h_n^2/d\to0\). All actually unsafe centers \(s_i=1/a_i\) lie between \(r_n\sim d\) and \(d+O(1)\). Partition that range into bins of width \(d/(2h_n)\). Two centers in one bin have reciprocal rate ratio satisfying \(h_n|c-1|\le1/2+o(1)\) and \(c\to1\). The latter follows also from the whole interval having relative width \(o(1)\). The preceding subsequence argument is uniform over such pairs by contradiction. Pair the unsafe factors inside each bin, leaving at most one unmatched in each occupied bin. This gives the unconditional bound
\[
 1+O\!\left((1+(d-r_n)_+)\,h_n/d\right)
\]
on the number of factors still requiring a separate certificate. In the specific computed edge schedule \(d=\lfloor4n^2/\log^2 n\rfloor\), the earlier lower bound \(r_0\) and \(\beta_n\sim2\log\log n/\log n\) give \((d-r_n)_+=O(d\beta_n)\). The remaining number is \(O(1+n(\log\log n)^{3/2}/(\log n)^{5/2})\). This counts outstanding factor blocks. A root-count bound for the final Jensen row requires a further argument for those blocks. The earlier real-donor matching condition may now be applied to just this residual list. [Derivative-edge radii and explicit lower bound](Prefix_proof_results.md#height-ordered-walsh-donors-and-a-local-matching-theorem-at-the-catalan-edge)

**Tier B · Fixed-height limitation.** The finite theorem below exploits the small excess \(d/D(T)-1\) for every potentially unsafe source. Extending the Jensen degree does not establish that the actual completed zeros in the added height interval are on the critical line. Replacing \(T\) by a newly verified line height in a further application requires evidence for that height. For a fixed off-line source the excess grows with \(d\), and (D4)'s small-excess proof eventually loses its sign margin. The unresolved step is to control such sources at unbounded stages by arithmetic placement or another sign argument.

**Tier C.** The receiver verifies the four compact sign inequalities at the actual parameters of the three families, and checks (D4) against the unfactored operator on five rational arguments in each of 36 independent shape controls. Four-root Sturm counts were obtained for all 36. An independent calculation starts directly with \(t^{d-2}(y^2+\beta)L^2\), differentiates twice, and substitutes \(\theta=y-2/y\) at the two test points. Multiplication by \(y^2\) makes the result a polynomial. On each of \([-K,-2/K]\) and \([2/K,K]\) all Bernstein coefficients are negative at all four corners in \((\beta,w_2)\). The expression is multiaffine in those two parameters. This checks the entire continuous chart, including every actual neighboring factor permitted by the bounds. Over the four applications the least certified lower margin for \(-y^2V(y)\) is 0.017681095. Coverage is **1.00** for the exact comparisons, **0.97** for the paper argument including the published estimates, and **0.00** for an unrestricted §5(1) conclusion. [Physical application and new ceiling](Prefix_proof_results.md#complete-rows-from-neighboring-zeros-above-the-verified-height) · [Verifier](collective_donors.py)

## A positive count of missing zeros from an Euler derivative at moving height

**Tier A.** Let \(F\) be any of the three complete square-variable transforms, \(z=(s-1/2)^2\). Its genus-zero product has zeros \(\rho=-u+ib\) satisfying \(b^2\le u+1/4\). Fix \(T>2,\ A=T^2\) and an integer \(1\le k\le\sqrt{A-1/4}\). Lifting the logarithm locally at \(A\) gives the absolutely convergent identity
\[
 M_k(T)=-k[v^k]\log F(A(1-2v))
       =\sum_\rho \left(\frac{2A}{A-\rho}\right)^k .                 \tag{T1}
\]
Indeed \(A+u\ge A-1/4>0\), and
\((A+u)^2-4(A-1/4)(u+1/4)=(u-A+1/2)^2\).
Thus \(k|\arg(A-\rho)|\le k/(2\sqrt{A-1/4})\le1/2\). The real part of each summand is at least \(7/8\) of its modulus, since \(\cos x\ge1-x^2/2\). For \(|\rho|\le A\), the modulus is at least one. A real zero in this disk costs at least **one** unit, and an unlisted conjugate pair costs at least **\(7/4\)**.

Take any certified list of actual negative real zeros \(-x_i\), respecting multiplicity. They may lie on either side of the disk boundary. If only \(x_i\in[l_i,r_i]\) is known, the following upper bound is conservative:
\[
 \mathcal U=\overline M_k(T)-\sum_i\left(\frac{2A}{A+r_i}\right)^k. \tag{T2}
\]
If \(\mathcal U<7/4\), the entire closed disk \(|z|\le A\) contains only real zeros. If \(\mathcal U<1\), every zero in the disk has already been listed with its full multiplicity. In particular an interval certified by a sign change and debited once contains a simple zero when the whole interval is in this disk and disjoint from all others. An upper bound can cross 1 owing to uncertainty even if the list is complete. A single strict upper bound suffices in the positive direction. No prior completeness or nonvanishing boundary assumption enters (T1)–(T2).

**How far the real inventory needs to extend.** Write a completed zero in ordinate coordinates as \(\rho=(\alpha+it)^2\) with \(t\ge0,\ |\alpha|\le1/2\), resolving the conjugation symmetry once in the square variable. For \(T+h\le t\le2T,\ h\ge1\), the summand modulus is at most \((1+h/T)^{-k}\). When \(k\ge cT\), this is at most \(e^{-ch/2}\). The published local zero counts give \(O_q(\log(2+t))\) zeros with multiplicity per unit interval. On \([2^jT,2^{j+1}T)\), \(j\ge1\), the respective bounds are \(2^{(1-2j)k}\) per zero and \(O_q(2^jT\log(2^{j+1}T))\) for their number. Consequently the absolute contribution of all ordinates beyond \(T+H\), for \(1\le H\le T\), is
\[
 O_{q,c}\!\left(\log(2T)e^{-c\lfloor H\rfloor/2}+T\log(2T)2^{-k}\right).
\]
For \(H=(4/c)\log\log(3T)+2\) this tends to zero. If all zeros are real, a multiplicity-aware inventory through this collar and sufficiently fine rational brackets therefore passes (T2) for all sufficiently large \(T\). Conversely passes at any unbounded sequence of heights force all the zeros real, hence the complete Jensen contract by the existing genus-zero bridge. Restricting an inventory to sign changes additionally requires visibility of the relevant multiplicities. The forward existence assertion allows all real multiplicities. The earlier disk-transfer theorem also gives simple negative Jensen roots in \(|z|\le A/2\) whenever \(d\ge88^B\) and \(F(4A)/F(0)\le2^B\). [Positive-ordinate zeta count](https://arxiv.org/abs/2107.06506) · [Positive-ordinate character counts](https://arxiv.org/abs/2005.02989) · [Disk transfer with a degree threshold](#tier-a--a-growing-disk-comparison-without-a-zero-spacing-hypothesis)

**Exact prime-side computation.** Write \(s_0=T+1/2\) and \(\ell(s)=\log F((s-1/2)^2)\) near \(s_0>1\). Put
\[
 W_{kj}=\frac{T^{j+1}}{2^{k-1-j}}\binom{2k-2-j}{k-1-j},\qquad
 M_k(T)=\sum_{j=0}^{k-1}W_{kj}\frac{(-1)^j}{j!}\ell^{(j+1)}(s_0). \tag{T3}
\]
For \(s=s_0+w\) one has \(w=-2T^2v/(2T+w)\). Lagrange inversion followed by the binomial expansion gives (T3), including its positive weights. For a physical prime-power address \(n=p^m\) the signed contribution is exactly
\[
 -\chi(p)^m K_T(n,p),\qquad
 K_T(n,p)=\frac{\log p}{n^{s_0}}
           \sum_{j=0}^{k-1}W_{kj}\frac{(\log n)^j}{j!}.             \tag{T4}
\]
The remaining terms in (T3) come from the conductor, gamma factor and, for ξ, the factor \(s(s-1)\). They are explicitly included. The transform evaluated on the positive axis and the real-zero brackets evaluated on the critical line are independent computations of different quantities.

**First omitted prime power on an unbounded ladder.** Suppose \(k/T\to c>0\). For each fixed \(n>1\), with \(u_n=\sqrt{1+(\log n/c)^2}\),
\[
 \lim_{T\to\infty}\frac{\log K_T(n,p)}{T}
      = I(c,\log n)=c[1-u_n+\log(1+u_n)].                          \tag{T5}
\]
For a direct proof put \(v=j/k,\ h=\log n/c\). Stirling's estimate in the positive sum (T4), uniformly up to the endpoints with \(0\log 0=0\), gives the maximum of
\[
 -\log n+c[v(1+\log(h/v))+(2-v)\log(2-v)
               -(1-v)\log(1-v)-(1-v)\log2].
\]
Taking the largest term in a sum of \(k\) terms costs at most \(\log k\). The unique maximizer solves \(2h(1-v)=v(2-v)\), giving \(1-v=\sqrt{1+h^2}-h\). Substitution gives (T5). Its value strictly decreases with \(n\).

This rate also governs the **whole omitted signed tail**. At \(|v|=r<1/2\) the Euler series for the logarithm has \(\Re s\ge \sigma=1/2+T\sqrt{1-2r}\). The normalized contribution of all omitted addresses \(\ge N\) has absolute value at most \(kr^{-k}N^{-\sigma}(1+N/(\sigma-1))\). This follows from Cauchy's coefficient estimate and the decreasing integral bound on the integers. For fixed \(N>1\) optimize at \(r=1/(1+\sqrt{1+(\log N/c)^2})\). The resulting upper exponential rate is \(I(c,\log N)\). Apply this with \(N=n_0+1\) after separating the first omitted physical prime power \(n_0\) with \(\chi(p_0)\ne0\). All later addresses are exponentially smaller than (T4) at \(n_0\), whatever their signs. In particular the full omitted correction eventually has sign \(-\chi(p_0)^{m_0}\) and rate \(I(c,\log n_0)\). A zero rate specifies only exponential order.

At \(c=1\) the rate is positive at 5 and negative at 7. Thus the four possible physical addresses \(2,3,4,5\) determine \(M_k\) to exponentially small absolute error at all sufficiently large stages. Removing the active prime 5 from this prefix gives an exponentially growing error in each of these three families. At \(c=1/4\) even the rate at 2 is negative, so the archimedean part, including the ξ pole correction, already has exponentially small absolute error. Real-zero placement in (T2) still uses the actual family. For finite verification let \(K_T^*(m)\) denote the right side of (T4) with \(\log p\) replaced by \(\log m\). For \(s_0-k/\log m>1\), the absolute sum over all integers from \(m\) is bounded by
\[
 K_T^*(m)\left(1+\frac{m}{s_0-k/\log m-1}\right).                 \tag{T6}
\]
Indeed \(\log n/\log m\le(n/m)^{1/\log m}\). Apply this to each of the \(j+1\) logarithms, then use \(j+1\le k\) and the integral bound. This calculation needs only the first possible omitted integer and does not query any later prime addresses.

**A sufficient inequality in physical theta amplitudes.** This version makes the real-placement target an explicit correlation of adjacent samples. Take ordered physical frequencies \(0\le t_0<\cdots<t_N\), let \(f_i=F(-t_i^2)\), and choose positive upper scales \(C_i\ge|f_i|\). Any choices of sites are allowed. Put
\[
 v_i=f_i/C_i,\quad S_h(v)=\frac{(1+v)^h-(1-v)^h}{(1+v)^h+(1-v)^h},
 \quad y_i=S_h(v_i),\quad \phi(x)=(x^2-x)/2 .
\]
For an integer \(h\ge1\), \(S_h\) is increasing, odd and sign preserving on \([-1,1]\), with positive denominator. For every \(i\),
\(\phi(y_i y_{i+1})\le{\bf1}_{f_if_{i+1}<0}\). Indeed on \([0,1]\) the polynomial is nonpositive, and on \([-1,0]\) it is at most one. A strict opposite-side pair supplies a real zero in its open interval. These open intervals are disjoint. With \(g(x)=(2A/(A+x))^k\), monotonicity gives the unconditional lower bound
\[
 \sum_{i=0}^{N-1} g(t_{i+1}^2)
    \frac{y_i^2 y_{i+1}^2-y_i y_{i+1}}{2}
 \ \le\ \sum_{\rho\ {\rm real}}g(-\rho).                         \tag{T7}
\]
More precisely the sum is bounded by the weight of distinct real witnesses in those intervals, which is what permits its use in (T2). If the upper total less the left side of (T7) is below \(7/4\), the disk has no nonreal zeros. If it is below one, one can assign a distinct real zero to every strict sign change so that every zero in the disk belongs to that assignment. To identify the exact disk count from the grid, also resolve any interval straddling the boundary. An exact zero at a sample contributes zero to both adjacent products. The modular theta transform provides the actual \(f_i\) from both reflected arms. Once the positive \(C_i\) are fixed, clearing the positive denominators makes the remaining comparison a polynomial inequality in those arithmetic amplitudes and the total \(M_k\).

There is an explicit cost for replacing the signs. Suppose \(|v_i|\ge\delta>0\) at the chosen sites. Then \(1-|S_h(v_i)|\le2[(1-\delta)/(1+\delta)]^h\). Since \(\sup_{[-1,1]}|\phi'|=3/2\), the loss from the exact right-endpoint sign-change sum is at most \(6N2^k[(1-\delta)/(1+\delta)]^h\). Thus fixed \(\delta>0\) costs \(h=O_\delta(k+\log N+\log^+(1/\varepsilon))\) for any desired absolute debit \(\varepsilon\). The recurrence \(S_{2h}=2S_h/(1+S_h^2)\) gives it in \(O(\log h)\) operations per site for dyadic \(h\). Measurable local scales avoid an assumption that every unscaled Fourier value stays large. No estimate on \(h\) can recover two missed crossings between the same two samples. The finite experiment used adaptively refined sites. An analytic lower bound in (T7) on an unbounded ladder remains to be proved for the arithmetic transforms.

**An equivalent signed-sample criterion allowing real zeros of arbitrary multiplicity.** Fix any sequence \(T\to\infty\), with admissible \(k/T\to c>0\), and a rational \(\lambda_*\ge F'(0)/F(0)>0\). Set \(m=\lceil2A(1+\lambda_*)\rceil\), \(0<\delta\le16^{-(k+1)}/[m(1+\lambda_*)]\), and
\[
                  G=(1+\delta\,\partial_z)^m F .                    \tag{T8}
\]
At each stage form the left side \(V\) of (T7) on samples of \(G\). Then \(F\) has only real zeros **if and only if** on a cofinal subsequence there are finite rational grids, positive scales and integers \(h\) with
\[
                         M_k(F)+k4^{-k}-V<7/4.                     \tag{T9}
\]
In the forward direction the comparison can even be made less than one for all sufficiently large stages. Strict inequalities admit rational interval certificates. The four-address estimate (T5) still applies to the total on the left. Thus the equivalence needs neither an assumption of simple completed zeros nor Euler factors for a differentiated completion.

Here are the details. First, \(P\mapsto P+\delta P'\) preserves the critical-strip parabola for these entire functions. Approximate \(F\) by finite genus-zero products. Apply Gauss–Lucas to the derivative of each product times \((1+z/(N\delta))^N\), whose extra zeros are negative real. Pass to the compact limit \(e^{z/\delta}(F+ \delta F')/\delta\) and apply Hurwitz. Repeat a finite number of times at each stage. Positive coefficients, positive value at zero, and order less than one persist. The original cone \(u=-\Re\rho\ge|\rho|/2\) used below also follows from the parabolic bound for \(|\rho|\ge1\) and the already certified low disk.

For \(\Re z\ge0\), the product differentiation formula gives
\[
 \left|\frac{F^{(j)}(z)}{F(z)}\right|
 \le\left(\sum_\rho |z-\rho|^{-1}\right)^j\le(4\lambda_*)^j .
\]
Indeed \(1/|z-\rho|\le1/u\le4u/|\rho|^2\) and the last masses sum to \(F'(0)/F(0)\) before the factor four. Thus \(|G/F-1|\le e^{4m\delta\lambda_*}-1\). On \(|v|\le1/4\) this has an analytic logarithm with \(|\log(G/F)|\le16m\delta\lambda_*\le16^{-k}\): here \(e^x-1\le2x\) for the stated range and \(-\log(1-y)\le2y\) for \(0\le y\le1/2\). Cauchy's estimate yields \(|M_k(G)-M_k(F)|\le k4^{-k}\).

On the real frequency axis, \(|F^{(j)}(-t^2)|\le F^{(j)}(0)\) for every \(j\). Differentiate the physical \(\cosh(u\sqrt z)\) transform under the integral. At \(z=-t^2\) the normalized kernel for \(j\ge1\) is an average of \(\exp(itu v)\) against a positive beta density on \([-1,1]\); for \(j=0\) it is a cosine. The three full modular densities are nonnegative. At zero the product gives \(F^{(j)}(0)/F(0)\le(2\lambda_*)^j\), using \(\sum |\rho|^{-1}\le2\lambda_*\). In particular a uniform error budget for retaining the original theta samples in a finite check is
\[
       |G(-t^2)-F(-t^2)|\le F(0)(e^{2m\delta\lambda_*}-1)
                              \le F(0)16^{-k}.
\]
If this debit loses an important sign, the exact finite derivative expression in (T8) gives the regularized arithmetic signal. [Physical differentiated kernel](Prefix_proof_results.md#tier-a--whole-rows-from-concentration-of-the-bessel-phase)

If \(F\) is real-rooted, every regularization is real-rooted. At a root of multiplicity \(l\), one application leaves precisely \(l-1\) copies. Away from roots any new zero is simple, since \((F'/F)'=-\sum_\rho(x-\rho)^{-2}<0\); the constant case is immediate. The same argument applies at later steps. There are at most \(2A\lambda_*\) original zeros, counted with multiplicity, in \([-2A,0]\). Hence every zero of \(G\) there is simple. Also \(G'(0)/G(0)\le\lambda_*\), since one application changes the rate by \(\delta(\log F)''(0)/(1+\delta F'(0)/F(0))\le0\). Outside \(x=2A\), the sum of the real weights of \(G\) is at most \(2A\lambda_*(2/3)^{k-1}\), by summing the first reciprocal power and bounding the remaining \(k-1\) powers. This tends to zero. Bracket each simple zero up to \(2A\) by rational points with strict opposite signs, refine the finitely many intervals until their weight debit is small, and apply (T7) with sufficiently large \(h\). If adjacent inserted endpoints create extra intervals, their contributions converge to zero or a nonnegative sign-change weight as \(h\to\infty\). The combined real, approximation and \(2k4^{-k}\) debits tend to zero with these choices. This proves the forward assertion.

Conversely (T9) and (T1) for \(G\) exclude any nonreal zero of \(G\) in \(|z|\le A\). On every fixed compact disk \(|z|\le R\), Cauchy's derivative estimate gives \(|G-F|\le\max_{|z|\le R+1}|F(z)|\sum_{j=1}^m(m\delta)^j\to0\). Any fixed nonreal zero of \(F\) would persist in a small disk disjoint from the real axis by Rouché, contradicting cofinal passes. A single finite regularized pass speaks about \(G\) at that stage. The unperturbed finite censuses in the results use (T2) directly on \(F\).

**Tier B.** Low zeros carry nearly \(2^k\) units at large \(T\). A fixed missed negative zero has weight \(2^k(1+o(1))\), and a fixed missed nonreal conjugate pair has real weight \(2^{k+1}(1+o(1))\), for \(k/T\to c>0\). This follows by expanding \((1-\rho/T^2)^{-k}\) at fixed \(\rho\). An on-line proportion or a gamma-only approximation to (T1) cannot supply the missing signed-theta inventory. The local zero-count estimate bounds the cost of the far collar. It supplies no sign changes on the critical line. For the moving Catalan derivative edge (T1)–(T2) also apply to \(F^{(n)}\) by its inherited parabola and genus-zero product. In that application the measurable left side is the log derivative of \(F^{(n)}\). The Euler weights (T3)–(T5) above have been evaluated for the three original completions.

**Tier C.** The arithmetic and real-axis certificates and their separate truncation budgets are recorded in the results. Coverage is **1.00** for the exact rational arithmetic, **0.98** for the analytic transfer on paper, and **0.00** for strict (T2) on an unbounded sequence for an actual family. [Physical checks and error budgets](Prefix_proof_results.md#zero-counts-from-a-positive-axis-derivative-and-reflected-theta-signs) · [Verifier](tilted_zero_count.py) · [Receipt](tilted_zero_count.json)

## A prescribed theta grid whose deficit counts the off-line zeros

**Tier A.** Write \(\mathcal L(s)=F((s-1/2)^2)\) for each actual completion, \(\Xi(t)=\mathcal L(1/2+it)\), and let \(\nu\) be the number of nonreal zeros of \(F\), with multiplicity, allowing \(+\infty\). This is the positive-ordinate off-line count in the original \(s\)-plane. The following limit uses one predetermined grid at each height. In particular it does not need zero brackets from an earlier stage. The half-unit finite grids in the results test the same counting identity at smaller heights.

### The circular weight and its arithmetic total

For \(T>2,\ R=T^2,\ 1\le k\le T/2\) put \(g(x)=1/(1+(x/R)^k)\). For \(0\le\eta\le1/4\) use the shifted, even completion
\[
 G_\eta(w^2)=\tfrac12[\mathcal L(1/2+w+\eta)+\mathcal L(1/2+w-\eta)] .
\]
This is the symmetric horizontal translate studied by Lagarias for fixed shifts. Here the shift shrinks with the grid height. [Lagarias, *Zero Spacing Distributions for Differenced L-Functions*](https://arxiv.org/abs/math/0601653)

Its physical frequency signal \(G_\eta(-t^2)=\Re\mathcal L(1/2+\eta+it)\) multiplies the full reflected theta kernel by \(\cosh(\eta u)\). With \(z_l=w_l^2,\ w_l=T e^{i\theta_l},\ \theta_l=-\pi/2+(l+1/2)\pi/k\),
\[
 M=\sum_{G_\eta(\rho)=0}g(-\rho)
   =\frac1k\sum_{l=0}^{k-1}z_l\,\frac{G_\eta'(z_l)}{G_\eta(z_l)}.       \tag{C1}
\]
The rational identity follows by averaging \(z_l/(z_l+x)\) over the roots of \(z^k=(-1)^{k+1}R^k\); the result is \(g(x)\). The entire square-variable function still has order less than one, \(G_\eta(0)>0\), and its genus-zero logarithmic derivative permits summation term by term.

For clarity about zero location, consider the spectral variable \(t=x+iy,\ y>0\). The squared-modulus difference for a conjugate source pair at \(\gamma\pm i\alpha\), evaluated at \(t+i\eta\) and \(t-i\eta\), equals
\(8y\eta[(x-\gamma)^2+y^2+\eta^2-\alpha^2]\). A real source gives the strict positive difference \(4y\eta\). Group the product of \(\Xi\) symmetrically at both ordinates; this is the genus-zero product in \(t^2\). Outside every disk \((x-\gamma)^2+y^2+\eta^2\le\alpha^2\), every modulus ratio is greater than one, hence so is the product. A common translated source zero is inside such a disk as well. Thus for \(\eta>0\) each nonreal spectral zero of the shifted signal has such a parent. In particular \(|y|\le1/2\). The case \(\eta=0\) uses the original strip. Purely imaginary spectral zeros are excluded by positivity of the shifted kernel at positive squared argument.

For \(x=-\rho\), \(|\sin(\arg(x)/2)|\le1/(2\sqrt{|x|})\). When \(|x|\ge R/2\), the angle \(k|\arg x|\) is less than \(\pi/2\), by \(\arcsin v\le\pi v/2\) and \(k\le T/2\). When \(|x|<R\), \(\Re[1/(1+(x/R)^k)]\ge1/2\). Consequently every zero contributes positive real mass, each interior or boundary zero contributes at least \(1/2\), and every such conjugate pair contributes at least one. Also \(|g(x)|\le2\) globally, and \(|g(x)|\le(R/|x|)^k\) for \(|x|\ge R\). These estimates exclude poles at the evaluation nodes. A sum of right-endpoint weights \(g(b^2)\) from disjoint strict sign changes \((a,b)\) is a lower weight for their distinct real witnesses. A residual strictly below \(1/2\) certifies completeness; below one it excludes all nonreal pairs in the disk. For a statement through physical ordinate \(T\), the outer sliver \(|\rho|\le R+1/4\) gives pair cost at least \(2/[1+(1+1/(4R))^{2k}]\). This follows from \(\Re(1/(1+v))\ge1/(1+|v|^2)\) for \(|v|\ge1,\ \Re v\ge0\).

A strict margin also certifies complete rows at every shift. Let \(U\) denote a rigorous upper residual for the unshifted completion. Put \(c_0=1-k^2/[2(R-1/4)]\). For \(|x|\ge R\), one has \(k|\arg x|\le k/\sqrt{R-1/4}\), by \(\arcsin v\le v/\sqrt{1-v^2}\). The reciprocal \(g(x)\) has argument bounded in absolute value by \(k|\arg x|\). Hence \(\Re g(x)\ge c_0/(1+(|x|/R)^k)\). If \(U<1\) and \(U(1+(d/R)^k)<2c_0\) for an integer \(d\ge R\), there is no nonreal source inside \(|\rho|\le d\). Beyond that radius the critical-strip parabola gives \(\sin^2\arg(-\rho)\le1/|\rho|<1/d\). The resulting closed left-pointing cone is convex and persists for every derivative by Gauss–Lucas on finite products and compact convergence. For degree \(d'\le d\), each conjugate quadratic then has \((d'-1)\tan^2\arg(-\rho)\le1\). Its degree-\(d'\) symbol is hyperbolic, so the Walsh product proves the entire row for **every derivative order**. [Sector and Walsh factor argument](#tier-a--matched-real-and-conjugate-factors-in-a-whole-jensen-row)

The main term has an explicit midpoint correction. Set \(a=1\) for \(\chi_{-4}\) and \(a=0\) otherwise, \(\delta=1\) for ξ and zero otherwise, and \(v=\pi/(2k)\). At an unshifted node the gamma, conductor and pole contribution is
\[
 \frac{w_l}{4}\log\!\left(\frac{qw_l}{2\pi}\right)
            +\delta+\frac a4-\frac18+O_q(1/T).
\]
Indeed \(\psi(Z)=\log Z-1/(2Z)+O(1/|Z|^2)\) in the closed right half-plane at large modulus. The Euler term is \(w_l(L'/L)(1/2+w_l)/2\). Average the gamma expression using
\(k^{-1}\sum_l e^{ib\theta_l}=\sin(\pi b/2)/(k\sin(\pi b/(2k)))\) and its derivative at \(b=1\). The answer is
\[
 D_k=\frac{T}{4k\sin v}\left(\log\frac{qT}{2\pi}-v\cot v\right)
       +\delta+\frac a4-\frac18 .
\]
In particular \(D_k=D+O_q(T\log(2T)/k^2)\), where
\[
                 D=\frac{T}{2\pi}\log\frac{qT}{2\pi e}
                         +\delta+\frac a4-\frac18 .                  \tag{C2}
\]
For the shifted completion each node is a weighted average of the two logarithmic derivatives, with weights \(\mathcal L_\pm/(\mathcal L_++\mathcal L_-)\). On a chart with \(\Re w_l\ge3\) their absolute sum is bounded for small \(\eta\): the phase difference is at most \(2\eta\sup|\Im(\mathcal L'/\mathcal L)|=O_q(\eta)\) on their connecting segment by the gamma and absolutely convergent Euler estimates. Each shifted gamma expression changes by \(\pm\eta/4+O_q(1/T)\). These arguments concern the actual arithmetic completions. [Digamma expansion and remainders](https://dlmf.nist.gov/5.11)

### A deterministic limit

For integers \(j\to\infty\) take \(T=2^j,\ L=\lceil\log_2(j+1)\rceil,\ \eta=1/L,\ k=\lfloor T/(8j)\rfloor\), starting when \(k\ge1\) and \(\eta\le1/4\). Sample the ordinate interval \([0,2T+1]\) at **every multiple** of \(h=1/(jL^2)\). Use \(G_\eta(-t^2)\) with interval width at most \(\tau/8\), where \(\tau=2^{-4T}\). Retain a site if its whole interval lies above \(\tau\) or below \(-\tau\). Sum \(g(b^2)\) over consecutive retained sites of opposite signs, using the right endpoint \(b\); call the sum \(V_j\). This involves \(O(T\log T(\log\log T)^2)\) physical frequency sites. The count is of sample locations, not of arithmetic operations or bit complexity. The result is
\[
                   \boxed{\lim_{j\to\infty}(D-V_j)=\nu.}             \tag{C3}
\]
The right side counts each exceptional conjugate pair twice. In particular \(\liminf(D-V_j)<2\) is equivalent to all-degree row-zero hyperbolicity and hence the finite-prefix contract. No simplicity assumption is needed.

One can also retain the amplitude products of (T7). At retained sites choose the smallest dyadic upper scale for the absolute enclosure and use \(S_{4j}\) there. The normalized lower absolute value is at least \(1/3\). The signed product receiver \(\phi(x)=(x^2-x)/2\) loses at most \(6N2^{-4j}\) relative to \(V_j\) across \(N\) adjacent pairs, because \(0\le g\le1\). The same bound up to an absolute constant applies to outward interval evaluation on the normalized boxes, with any final arithmetic rounding made \(o(1/N)\) per pair. Thus (C3) holds with this two- and four-amplitude expression as well.

Here is the proof of the limit.

1. All contour nodes have \(\Re w_l\ge T/k\ge8j\), by the sine chord bound. The Euler terms, even on the small horizontal translations, cost \(O_q(T2^{-8j})\) after averaging. Consequently \(M=D+O_q(\eta+1/T+T\log(2T)/k^2+T2^{-8j})=D+o(1)\), unconditionally. As \(\eta\to0\), \(G_\eta\to F\) uniformly on compact sets by the translated-completion formula. Every fixed nonreal zero persists, with multiplicity, in a small disk off the real axis. Its weight tends uniformly to one there. All other contributions have positive real part. Therefore for infinitely many off-line zeros, \(D-V_j\to+\infty\); for finitely many the lower limit is at least their number.
2. Suppose the exceptional list is finite, possibly empty. By the parent-disk argument all nonreal spectral zeros of the shifted signal lie in a fixed compact set. On any fixed compact band a real spectral zero \(t_0\) of multiplicity \(m\) splits into \(m\) real simple zeros: in \(t=t_0+\eta y\), divide the shifted signal by \(c\eta^m\), with \(c\) the leading Taylor coefficient. It converges together with its derivative on bounded \(y\) to \(\Re(y+i)^m\) on the real axis. This polynomial has \(m\) distinct real zeros \(\cot((2r+1)\pi/(2m))\), \(0\le r<m\). Rouché exhausts the multiplicity on a fixed disk. The prescribed mesh has \(h=o(\eta)\); at lattice sites one to three steps to either side of each split zero the amplitude is bounded below by a positive constant times \(\eta^{m-1}h\). These sites survive the absolute threshold. Compact complements are handled by uniform convergence. Thus exactly the original nonreal multiplicity remains off the real axis for small \(\eta\), and its total mass tends to \(\nu\).
3. Beyond a fixed height containing all exceptional disks consider the continuous phase \(\theta(t)=\arg\mathcal L(1/2+\eta+it)\). A real spectral source of ordinate \(\gamma\) contributes \(\eta/[(t-\gamma)^2+\eta^2]\) to \(\theta'\). A pair with horizontal offsets \(\pm\alpha\) contributes the sum with numerators \(\eta\pm\alpha\) and the corresponding squared denominators. Its sign is that of \((t-\gamma)^2+\eta^2-\alpha^2\). These identities follow by logarithmically differentiating the symmetrically grouped product. Hence on this upper part of the band
\[
          c_q\eta/T^2\ \le\ \theta'(t)\ \ll_q\ \log(2T)/\eta .
\]
The lower bound uses one already known real zero. For the upper bound, each unit interval contains \(O_q(\log(2+|t|))\) original zeros, and the squared-distance denominators are summable over the other intervals. All shifted real zeros here are simple half-integer-\(\pi\) phase crossings. Their spacing is much greater than \(h\).
4. Their flanking samples also have sufficient amplitude. At \(s=2+it\) the reciprocal Euler product bounds \(|L(2+it)|\) below by a positive constant. The gamma factor then gives \(\log|\mathcal L(2+it)|\ge-\pi|t|/4-O_q(\log(2+|t|))\). By the paired product, the logarithmic loss on moving to \(1/2+\eta+it\) costs \(O_q(\log(2T)\log(2/\eta))\). In fact each nearby real source costs at most \(\log((3/2)/\eta)\), from the ratio of its two distances. The remaining unit intervals cost \(O_q(\sum_{m\ge1}\log(2T+m)/m^2)\) in total. The finitely many exceptional factors have bounded cost in this upper band. At sites one to three steps from a crossing, the phase difference is between \(c_q h\eta/T^2\) and \(O_q(h\log(2T)/\eta)=o(1)\). Multiplying its sine by the modulus lower bound gives amplitude greater than \(2\tau\), since \(t\le2T+1\). There is therefore a distinct detected transition for every real zero through \(2T\), with right endpoint within \(3h\). This conclusion also holds across the fixed separation between the compact and upper arguments by overlapping the two bands.
5. Write \(w(t)=g(t^2)\). The absolute derivative is unimodal, has integral one on the positive half-line, and supremum at most \(2k/T\). The sum of its suprema over unit intervals enlarged by one unit on either side is \(O(1+ k/T)\): compare each monotone half with its integral and retain the cells at its maximum. The number of crossings per unit interval on the upper band is \(O_q(\log(2T)/\eta)\) by the phase bound. Thus using right endpoints costs \(O_q(h\log(2T)/\eta)=O_q(1/L)\) in total. The finitely many compact crossings cost \(o(1)\). Beyond \(2T\) the real weights total at most \(O_q(T^2 4^{-(k-1)})\), by summing \(1/t^2\) over the shifted real zeros. This sum is uniformly bounded: \(G_\eta'(0)/G_\eta(0)\) stays bounded by compact convergence, and the finitely many nonreal reciprocal terms stay bounded as well. The same argument certifies any extra transitions by distinct real witnesses. This proves the upper limit in (C3).
6. The physical enclosures have a prescribed construction too. Use modular reflection and the \(\Phi(u)\cosh(\eta u)\) kernel, lattice spacing \(1/(32T)\), cut \(u\) at \(\lceil\log_2(16T)\rceil\), and keep original physical theta addresses \(m\le\lceil16\sqrt T\rceil\) on the positive half. The strip \(|\Im u|=1/4\) has an absolute integral bound independent of \(\eta\le1/4\), as in the finite implementation below. At \(t\le2T+1\) Poisson aliasing is \(O(e^{(2T+1)/4-16\pi T})\). The time tail is \(O(\exp[-e^{2\lceil\log_2(16T)\rceil}/20])\) by the Gaussian theta estimates, and for the source tail the same real envelopes give \(O_q(\mathrm{poly}(T)e^{-256\pi T/q})\). These are \(o(\tau)\). Enclosing each retained weighted summand to absolute width \(2^{-8T}\) also costs \(o(\tau)\) after summation. Directed rational Taylor evaluation can attain this accuracy on each finite input; no destination prime or zero table is required. These are resource bounds for eventual stages. The finite implementation uses its own checked budgets.

All frequency samples at one stage can share a single convolution. For \(\omega=h/(32T)\), the complete lattice evaluates sums of \(f_d e^{i\omega nd}\). Use \(c_l=e^{i\omega l^2/2}\), so \(e^{i\omega nd}=c_n c_d\overline{c_{n-d}}\). The middle terms form one zero-padded linear convolution with its physical coefficients intact. In its real and imaginary parts it takes three integer polynomial products after dyadic rounding: multiply real parts, imaginary parts, and their sums. Packing nonnegative shifted digits in a radix larger than the maximum possible coefficient allows exact integer multiplication and recovery of every clipped output. Subtract the two offset contributions with prefix sums. The convolution length is \(O(T\log T(\log\log T)^2)\). This length does not include source construction or the \(O(T)\)-bit precision per sample. Point and chirp errors can each be made \(O(2^{-8T})\) times a polynomial in the lattice sizes, which still fits the prescribed budget. The finite receiver cross-checks this construction against separate cosine evaluations.

[Zeta zero counts](https://arxiv.org/abs/2107.06506) · [Character zero counts](https://arxiv.org/abs/2005.02989) · [Physical receiver and finite bounds](Prefix_proof_results.md#prescribed-grid-tests-of-the-circular-count)

### An unconditional bound on the measured deficit

There is quantitative information on (C3) even without assuming the finite-exception case. Let \(B_T\) count original upper-half zeros with \(\Re s\ge1/2+\eta/2\) and ordinate at most \(2T+4\), including multiplicity. Mark unit neighborhoods of radius two about their ordinates and the reflected ordinates. Outside them the phase and modulus arguments above still work: near sources now have \(|\alpha|\le\eta/2\), and more distant symmetric source pairs have positive phase derivative and summable inverse-square bounds. In the modulus comparison each near distance on the shifted line is at least \(\eta/2\); for far sources the logarithmic distance-ratio is \(O(1/(t-\gamma)^2)\). Shrink the good region by one further unit when using flanking nodes. The remaining marked region occupies \(O(B_T)\) unit intervals. Every shifted nonreal zero below \(2T\) falls there by the parent-disk result.

Uniformly for small \(\eta\), all shifted zeros together have local count \(O_q(\log(2+t))\) per unit band. To see this, apply Jensen on concentric disks of radii 4 and 5 about \(3+it\) in the \(s\)-plane. The smaller contains the critical strip at heights within one of \(t\). At the center the two shifted completions have phase difference \(O_q(\eta)\) by the right-half-plane bounds and the bounded Euler logarithmic derivative there. Each magnitude is at least \(e^{-\pi |t|/4}(2+|t|)^{-C_q}\). On the larger disk the maximum is at most \(e^{-\pi|t|/4}(2+|t|)^{C_q}\) by Stirling and polynomial growth in a fixed vertical strip (functional equation and the standard convexity bound). Bounded heights are handled by compact convergence on a larger fixed disk with zero-free boundary. The contribution of all shifted zeros above \(2T\) is \(O_q(T\log(2T)4^{-k})\) by dyadic summation. In the marked region each weight has modulus at most two. It follows that
\[
 -O_q(1/L)\ \le D-V_j\ \ll_q\ 1/L+B_T\log(2T).
\]
Montgomery's density bound at \(\sigma=1/2+\eta/2\) gives, for these fixed conductors, the upper bound \(O_q(1/L+T^{1-2\eta/(3-\eta)}\log^{15}(2T))\). In particular \(D-V_j=o_q(T/\log^b T)\) for every fixed \(b>0\). This is an unconditional estimate on the measured **absolute** deficit, allowing divergence. A uniform bound less than two along a cofinal subsequence would give \(\nu=0\). [Montgomery density estimate in Jutila, equation (1.1)](https://www.acadsci.fi/mathematica/1972/no520pp01-13.pdf) · [Uniform primitive-character version, Inoue, Lemma 1](https://numdam.org/item/10.5802/jtnb.1162.pdf)

There is a tunable separation in this estimate. For \(0<\delta\le\eta/2\), mark the original zeros of displacement at least \(\eta-\delta\), and denote their positive-side count by \(B_T(\eta-\delta)\) with the same height cutoff. On the good intervals every nearby Poisson kernel now has numerator at least \(\delta\) and at most \(2\eta\). Its pointwise upper bound is \(1/\delta\), and the modulus loss uses \(\log(2/\delta)\). The existing known real source still gives the same lower phase speed. Choosing, for instance, \(\delta=\eta^{3/2}\) at large stages keeps the modulus loss \(O_q(\log T\log(2/\eta))\) and the total rounding debit \(O_q(h\log T/\delta)=O_q(\sqrt\eta)\). The resulting deficit upper bound is
\[
 O_q\!\left(\sqrt\eta+
 T^{\,1-4(\eta-\eta^{3/2})/(3-2(\eta-\eta^{3/2}))}\log^{15}(2T)\right).
\]
This gives an improvement in the sublinear term while preserving the absolute limiting criterion in (C3).

### Transferring the off-line count to the actual row-zero Jensen polynomials

The deterministic limit also has a direct Jensen interpretation at polynomial starting degrees. Use \(w=s-1/2\), so the original spectral zeros \(\lambda\) satisfy \(|\Re\lambda|\le1/2\) and the squared coordinate is \(z=w^2\). Compare \(H_d(w^2)\) with \(F(w^2)\) on the same components. The following bound counts multiplicity even when true zeros approach one another or coincide.

For \(T\ge4,\ 0<e\le1\), let \(C\ge1\) be an integer upper bound on the number of spectral zeros with \(|\lambda|\le4T\) in any horizontal band of height 8. Choose
\[
 r=\frac{e}{16(C+1)},\qquad
 K=\left\lceil T C\bigl(r^{-1}+2+2\log(6T+2)\bigr)
             +8T^2\!\!\sum_{|\lambda|>4T}|\lambda|^{-2}\right\rceil .
\]
Any upper bound on the last sum can be used. For every \(d\ge K(K+1)\), all components meeting \(|w|\le T\) in the construction below have equal Jensen and source zero counts. Within a component the two multisets can be put in bijection with displacement \(< e/2\) in \(w\). This is a statement about whole components including any portion outside the target circle.

Indeed the relative Jensen bound uses \(S=\sum_\rho|w^2/(w^2-\rho)|\) in the square variable. At \(|w|\le2T\) and distance at least \(r\) from the spectrum, pair \(\lambda\) and \(-\lambda\) for each \(\rho=\lambda^2\). For \(|\lambda|\le4T\) this bounds their combined square-factor contribution by \((|w|/2)(|w-\lambda|^{-1}+|w+\lambda|^{-1})\). The ordinates within one unit of \(\Im w\) contribute at most \(C/r\) to the reciprocal-distance sum, and the other unit bands on both sides contribute at most \(2C(1+\log(6T+2))\). For \(|\lambda|>4T\) use \(|w^2-\lambda^2|\ge3|\lambda|^2/4\). Thus \(S\le K\). The established relative bound gives \(|H_d(w^2)/F(w^2)-1|\le13/20<1\) at all these points. [Relative Jensen estimate](#tier-a--polynomial-starting-degrees-for-growing-jensen-disks)

Take the union of disks of common radius \(r'\in(r,2r)\) about the finitely many spectral centers through \(4T\), avoiding the finitely many exceptional radii where boundary arcs are tangent or meet degenerately. A component touching \(|w|\le T\) cannot span a distance one from a given point in it: a chain reaching that distance would require more than \(C\) centers in a band of height 8 before reaching it, by \(4r(C+1)<1\). Hence all its centers fit in one such band, and its diameter is at most \(2Cr'<4Cr<e/2\). Its boundary lies in \(|w|\le2T\) and has distance at least \(r\) from every spectral zero. Rouché on the component, with inner boundary curves included if there are holes, gives the asserted multiplicity count. The relative bound excludes other Jensen roots inside \(|w|\le T\). The argument treats roots lying at the target-circle boundary by keeping the entire component.

For each of the three completions the unit zero-count bound gives \(C=O_q(\log(2T))\), and dyadic summation gives \(\sum_{|\lambda|>4T}|\lambda|^{-2}=O_q(\log(2T)/T)\). Thus
\[
  K=O_q(T\log^2(2T)/e),\qquad K(K+1)=O_q(T^2\log^4(2T)/e^2).
\]
A Jensen zero with \(|w|\le T,\ |\Re w|\ge e\) can be charged injectively, with multiplicity, to a source with \(|\lambda|\le T+1,\ |\Re\lambda|\ge e/2\). This works simultaneously for all degrees above the threshold. Montgomery's bound therefore gives \(O_q(T^{1-2e/(3-e)}\log^{14}(2T))\) such zeros in the upper spectral half-plane. The upper/lower spectral halves remain separated in these local counts for large stages: all three families have an independently certified zero-free neighborhood of the real \(w\)-axis at small ordinate, and otherwise the components have diameter \(<1/2\). Equivalently one can count both halves and divide by the symmetry. There is no assertion here of exact reality for roots *inside* the shrinking strip.

On the stated \(T=2^j,\ e=1/L\) ladder, take the prescribed integer \(d_j=T^2 j^5 L^2\). Its extra factor \(j\) eventually dominates every fixed implicit constant. For every choice of degrees \(d\ge d_j\), the number, in the square variable, of row-zero roots in \(|z|\le T^2\) with \(|\Re\sqrt z|\ge1/L\) tends to \(\nu\) in the same extended sense as (C3). If \(\nu\) is finite, after some stage this integer is exactly \(\nu\) for every such \(d\): the local matching gives the upper bound, and each of the finitely many genuine off-line roots eventually has a whole matched cluster inside the disk and outside the strip. If \(\nu\) is infinite, apply the latter argument to any fixed finite sublist. Thus the arithmetic deficit, the count in the actual Jensen polynomials, and the unrestricted exceptional multiplicity have a common limit. The shrinking-strip transfer is a polynomial-degree strengthening of the earlier absolute-error localization, for these original Jensen polynomials.

### Exact reality in individual height intervals

There is a second conclusion at the same starting degree \(K(K+1)\). It counts *all* nonreal Jensen zeros in a band, even those arbitrarily close to the critical line. Group the positive ordinates of the source centers through \(4T\) by the connected components of their closed intervals of radius \(r'\in(r,2r)\). For a component meeting \([0,T]\), write its endpoints as \(b,c\). Its length is at most \(2Cr'<e/2\), by the chain argument above applied now to real ordinates. The three families have a verified empty initial frequency interval, so the occupied bands have \(b>0\). On the boundary of the rectangle \(|\Re w|\le1,\ b\le\Im w\le c\), the distance to every source is at least \(r\). This follows from the ordinate endpoints on the horizontal edges and the half-unit critical strip on the vertical edges. The whole rectangle lies in \(|w|\le2T\). The same bound \(S\le K\) works for every subproduct. Also, in \(|w|\le T\) the relative estimate excludes Jensen zeros outside the bands or at \(|\Re w|\ge1\). Work in the upper spectral half-plane, which represents each square-coordinate zero in these bands once.

Let \(m\) be the real square-coordinate multiplicity of the source in this rectangle and \(u\) its nonreal multiplicity. The final Jensen row has exactly \(m+u\) zeros there, **at least \(m\) of them on the critical line**. If \(u=0\), all \(m\) are simple and exactly on the line, even when the original \(m\) zeros coincide. Off-line source multiplicity elsewhere in the spectrum does not enter this local conclusion.

To prove this, remove just the \(m\) negative real factors from the product and restore them successively. At each stage Rouché on the same rectangle counts the restored factors plus \(u\). Set \(P(t)=t^dH_d(1/t)\). The interval of reciprocal coordinates is \(I=(-1/b^2,-1/c^2)\). At both endpoints, the relative estimate gives the Jensen value the sign of the corresponding subproduct. For a restoration \(1+\ell z\), with \(-\ell\in I\), the new reciprocal polynomial is \(P+(\ell/d)P'\). Its sign at the left endpoint agrees with the old polynomial there, since \(1+\ell/t>0\); at the right its sign reverses. If the old polynomial has no root in \(I\), these two signs already give a new root. Otherwise each distinct old root of multiplicity \(v\) retains exactly \(v-1\) copies. Weighted Rolle applied to \(\exp(dt/\ell)P(t)\) supplies a new root in every intervening gap. Immediately left of the first old root the sign of \(P+(\ell/d)P'\) is opposite to that of \(P\), and immediately right of the last it is the same as that of \(P\). Comparison with the two endpoint signs supplies a new root in each outer gap. The interval thus gains at least one root with multiplicity at every restoration. If \(u=0\), the rectangle count forces equality at every step, with distinct simple roots in the gaps by induction.

Consequently each nonreal Jensen zero below the target height can be assigned, respecting multiplicities, to a distinct off-line source whose ordinate differs by less than \(e/2\). The earlier disk matching gives simultaneous control of horizontal and vertical displacement for *all* roots. The interval assignment gives the stronger species information for nonreal roots. At one finite degree an off-line source can give rise to real Jensen roots. The rational example in the results checks this strict-inequality case.

The same restoration applies to \(G_\eta\). Its local counts and reciprocal tails give the same order of \(K\) uniformly for small \(\eta\), by the shifted Jensen disk bound above. Its nonreal sources lie in the parent disks of original zeros with horizontal displacement greater than \(\eta\). For example on the (C3) ladder, take \(e=1\) for the interval grouping. Its small ordinate gap persists by compact convergence and its parent strip. Through \(|w|\le T\), at all degrees above \(O_q(T^2\log^4(2T))\), the number of **all nonreal zeros** of the shifted Jensen row is \(O_q(B_T(\eta)\log(2T))\), hence \(O_q(T^{1-4\eta/(3-2\eta)}\log^{15}(2T))\). In fact all charged shifted sources occur in the union of \(O(B_T(\eta))\) marked unit intervals, each carrying \(O_q(\log(2T))\) zeros. For the original row the interval theorem bounds its nonreal count by actual local off-line source multiplicity, including displacements smaller than \(\eta\). Transferring the shifted density estimate to *all* nonreal zeros of the original row would require controlling those displacements.

### Spending a measured sign bracket on a Jensen disk

A finite circular certificate can also give a substantially smaller explicit starting degree. Suppose its unshifted signs certify all zeros through \(|\rho|\le T^2\). Take distinct real witnesses with frequency brackets \((a_i,b_i)\), one for each observed sign change, including every zero inside that disk. Extra measured brackets beyond \(T\) can be used. Every omitted zero satisfies \(|\rho|>T^2\), so the critical strip gives \(\Re(-1/\rho)\ge(1-T^{-2})/|\rho|\). An upper enclosure \(\Lambda\) of \(F'(0)/F(0)\) comes from just the first two physical moments. The genus-zero product gives the unused reciprocal mass bound
\[
  \sum_{\text{omitted }\rho}|\rho|^{-1}
  \ \le\ \frac{\Lambda-\sum_i b_i^{-2}}{1-T^{-2}} .
\]
For a radius \(0<Y<T^2\) outside every \([a_i^2,b_i^2]\), it follows that simultaneously on \(|z|=Y\) and for every source subproduct,
\[
 S\ \le
 \sum_i\frac{Y}{\operatorname{dist}(Y,[a_i^2,b_i^2])}
 +\frac{Y(\Lambda-\sum_i b_i^{-2})}{(1-T^{-2})(1-Y/T^2)}.
\]
The first term uses the physical positions of the measured roots. For each remaining factor, \(|z-\rho|\ge|\rho|(1-Y/T^2)\). With \(K\) the ceiling of the right side, the established relative estimate and real-factor restoration give exactly \(\#\{i:b_i^2<Y\}\) simple negative row-zero roots through this disk for **every** \(d\ge K(K+1)\). If a separately certified whole-row degree ceiling is at least \(K(K+1)-1\), all row-zero degrees have only real roots on the disk. Equality in the root count and simplicity are asserted from the calculated starting degree. The proof uses actual frequency placement even for real zeros whose separation is very small.

### The prime signal when the transition width stays fixed

For unshifted \(F\), consider instead \(k/T\to c\) with \(0<c\le1/2\). The Euler correction to (C2) is
\[
 -\sum_{p^m=n}\frac{\chi(p)^m\log p}
  {2c\sqrt n\,\sinh(\pi\log n/(2c))}\,\sin(T\log n)+o(1).           \tag{C4}
\]
For the pair of nodes nearest each end, indexed inwards by \(l\ge0\), the positive imaginary node has \(\Re w\to(2l+1)\pi/(2c)\) and \(\Im w=T+O_l(1/T)\). Its contribution with its conjugate is \(k^{-1}\Re(wL'/L)\). Expand the absolutely convergent Euler sum at these nodes, pair them, and sum the resulting geometric series over \(l\). Dominated convergence for the difference from the oscillatory expression follows by truncating both indices first: \(\Re w\ge(2l+1)T/k\) provides a summable majorant, using any fixed upper bound for \(k/T\) strictly below one. Any unpaired real node contributes \(o(1)\). This establishes the sign and the factor \(2c\) in (C4). The distinct frequencies \(\log n\) give mean square equal to half the sum of squared amplitudes, by absolute convergence and elementary time averaging. In particular the Euler correction on a fixed-width chart need not tend to zero. On the wider transition used in (C3), the Euler error does tend to zero uniformly.

**Why the independent total matters.** Multiplying an unshifted completion by the physical square-coordinate factor \((z+u)^2+b^2\), \(b\ne0\), preserves every real sign. The change in the exact residual from those sign crossings is \(2\Re g(u+ib)\). A sufficiently distant conjugate pair has arbitrarily small effect on any finite set of fixed charts, since \(|g(x)|\le(R/|x|)^k\) in the indicated sector. At fixed \(u,b\) it contributes two units in the growing limit. Repeating the factors gives the corresponding even multiples. The pole and Euler inventory of an arithmetic completion fixes its independent total. These polynomial modifications are controls for the inference, not alternative completions.

**Tier B.** Neither (C3) nor the density estimate establishes the required upper bound below two at unbounded heights. Uniform sampling, multiplicities, precision and omission of Euler addresses on the broad chart have now been addressed. Finite counts on the unshifted chart are direct statements about \(F\); counts at one positive shift concern \(G_\eta\). Passing to \(F\) from the latter uses a sequence with \(\eta\to0\).

**Tier C.** The finite verification uses the circular weight directly and replays exact comparisons on three completions, two shifts and predetermined meshes. Verification coverage is **1.00** for the rational computations, **0.98** for the paper argument and external analytic inputs, and **0.00** for the unbounded bound below two for the three actual families. [Receipts and error budgets](Prefix_proof_results.md#prescribed-grid-tests-of-the-circular-count) · [Verifier](circular_zero_count.py) · [Receipt](circular_zero_count.json)

## A constant threshold on physical dilations at every height

**Tier A.** Work in the original half-plane. Write \(w=1/2+h+i\tau\), and let \(\mathcal H=L^2([1,\infty),dx/x^2)\). Extend each physical function by zero below one. Its Mellin transform is \(\widehat f(s)=\int_1^\infty f(x)x^{-1-s}\,dx\). Evaluation at \(w\) is the inner product with \(k_w(x)=x^{1-\bar w}\), of squared norm \(1/(2h)\). Plancherel on the boundary, with measure \(dt/(2\pi)\), follows from Fourier transformation after \(x=e^u\).

For the two characters take the single bounded function \(A(x)=\sum_{n\le x}\chi(n)\). For ξ use the **two** bounded functions \(A_b(x)=\lfloor x\rfloor-b\lfloor x/b\rfloor\), \(b=2,3\). Their Mellin transforms, by summing their jumps for \(\Re s>1\) and then continuing to \(\Re s>0\), are
\[
    F_\chi(s)=L(s,\chi)/s,\qquad F_b(s)=(1-b^{1-s})\zeta(s)/s .
\]
Both ζ masks cancel the pole with nonzero limit at one. Their other extraneous zeros lie on \(\Re s=1\). They have no common such zero, since \(2^m=3^n\) for integers implies \(m=n=0\). The common zeros in the open evaluation half-plane are exactly the right-of-line zeros of the actual family, with the same minimum multiplicity. The functional equation supplies the other half. The theta and Euler descriptions enter independently: the periodic sources give the Mellin evaluations, and the reflected theta signs below certify the boundary zeros used for division.

Let \(V\) be the closed span of positive dilations \(A(x/a)\), \(a\ge1\), of the indicated sources. Rational \(a\) suffice by strong continuity. The Mellin image of \(V\) is \(B H^2(\Re s>1/2)\), where \(B\) is the Blaschke product of its common interior zeros. Here we apply the translation-invariant Hardy subspace theorem used in the general Nyman–Beurling criterion. The common inner divisor has the common zero multiplicities just computed. Each nonzero generator extends holomorphically across the boundary, so has no finite singular inner part (local isolated boundary zeros have finite order). No positive exponential delay divides even a single generator: each equals one on a right neighborhood of physical address one. These facts exclude the remaining inner factors. Thus the optimal captured fraction of \(k_w\) is \(|B(w)|^2\), by the reproducing kernel of \(BH^2\). For any one finite direction \(v\in V\), a certified fraction is
\[
           g_v(w)=\frac{2h|\widehat v(w)|^2}{\|v\|^2}
             \ \le\ |B(w)|^2 .                                      \tag{H1}
\]
The one-sided test also follows directly by projecting off the evaluation kernel of a putative zero and needs no cyclicity theorem. The continuous-dilation Hilbert-space framework and the zero-free disks are classical. The two integer ζ masks, physical finite certificates, sharp covering constant for the specified grid, and the boundary-source tests here specify how to apply it on this workbench. [Delaunay, Fricain, Mosaki and Robert, §§5–6](https://delaunay.perso.math.cnrs.fr/zero_free_regions.pdf)

A single right-of-line zero \(\rho=1/2+\alpha+i\gamma\) imposes, at every center,
\[
  1-g_v(w)\ \ge\ 1-|B(w)|^2\ \ge\
  \frac{4h\alpha}{(h+\alpha)^2+(\tau-\gamma)^2}.                     \tag{H2}
\]
Test centers \(h=2^{-j}\), \(j\ge1\), with \(\tau\in h\mathbb Z\). Some center sees the right side at least \(c_*=4\sqrt3-6\). It follows that the all-degree and finite-prefix contracts for each family are equivalent to the following: **at every one of its dyadic centers a finite physical direction captures more than \(7-4\sqrt3\) of the normalized squared norm**. This threshold is about 0.071797. No prescribed rate of decrease of a numerical error is required. Each finite direction may have rational complex coefficients by strictness. Reflexion in \(\tau=0\) halves the tests. A growing implementation may exhaust all pairs \((j,\tau)\) diagonally. Omitting a fixed depth forever could omit the centers that detect a fixed zero.

For the constant, choose neighboring heights \(h,2h\) with \(a=\alpha/h\in[1,2]\). Scale the distance of \(\gamma\) to the coarse ordinate grid by \(h\), writing it as \(u\in[0,1]\). The fine-grid distance is \(\min(u,1-u)\). For \(u\le1/2\) both costs decrease as \(u\) increases. For \(u\ge1/2\) the two costs are \(4a/((1+a)^2+(1-u)^2)\) and \(8a/((2+a)^2+u^2)\). For fixed \(a\) the former increases in \(u\) and the latter decreases. At \(u=1/2,1\) or their crossing, the minimum over \(a\) can be checked as follows. At fixed \(u\) the second increases on \([1,2]\), and the first has a single maximum. Thus their maximum takes its minimum at an endpoint or their crossing. The endpoints \(a=1,2\) give at least \(16/17\). At the crossing \(a^2=4u-u^2\), the common value is \(2a/(1+u+a)\). The maximum of \((1+u)^2/(4u-u^2)\) on \([1/2,1]\) is \(4/3\), by differentiation and checking the endpoints. Equality occurs at \(u=1,a=\sqrt3\). Finer or coarser horizontal scales there have even the on-ordinate bound \(4h'\alpha/(h'+\alpha)^2<c_*\). This proves sharpness of the **one-zero response** on this grid. Other zeros may strengthen the test.

### Physical resolution and a forward integral at the test frequency

There is a scale restriction even if every step function on a grid is available. On cells \([m/D,(m+1)/D)\), \(m\ge D\), the maximum captured fraction equals the sum of the squared cell means of the normalized kernel times the cell masses. Each mass is \(D/[m(m+1)]\). The contribution is explicitly
\[
 \frac{2h D^{2h}}{|w|^2}m(m+1)\,|m^{-w}-(m+1)^{-w}|^2 .
\]
For integer \(|\tau|\ge D\) and \(0<h\le1/2\), the sum is at most \((1+16h)(D/|\tau|)^{2h}\): below \(m=|\tau|\) use the two decreasing moduli and sum \(m^{1-2h}\); the remaining normalized target has squared mass \((D/|\tau|)^{2h}\). In particular arbitrarily many dilations with one fixed denominator do not suffice at a fixed horizontal scale and unbounded height.

More precisely for fixed \(h\), as \(D\to\infty\) and \(|\tau|/D\to\lambda\) finite, the maximum fraction tends to
\[
 2h\int_1^\infty x^{-1-2h}\operatorname{sinc}^2(\lambda/(2x))\,dx ,
 \qquad \operatorname{sinc}(v)=\sin(v)/v .
\]
On any compact interval in \(x=m/D\) this is the Riemann sum of the exact cell means, using \(\tau\log(1+1/m)\to\pm\lambda/x\); at \(\lambda=0\) use the integral form of the cell mean. The discarded target beyond \(x=X\) has mass \(X^{-2h}\). For \(|\tau|/D\to\infty\), including fixed \(D\), the sum is asymptotic to \((2D/|\tau|)^{2h}2h\int_0^\infty y^{2h-1}\operatorname{sinc}^2(y)\,dy\). To justify the moving-scale limit, put \(m=|\tau|v\); the small-\(v\) contribution after rescaling is \(O_h(\epsilon^{2-2h})\) up to \(v=\epsilon\) by the two-moduli bound, and the tail above \(v=K\) costs \(O_h(K^{-2h})\). This law is for the full cell space. Arithmetic columns span a subspace.

A second obstruction arises from an actual boundary zero of order \(m\). For any fixed finite bank with a nonzero leading response, its optimal captured fraction at \(w=1/2+h+i\gamma\) is of order \(h^{2m+1}\): after removing exact column dependencies its Gram matrix is fixed positive definite, and the evaluation vector is \(h^m\) times a vector with nonzero limit. At a point where the sources do not vanish this order is \(h\). The following construction addresses both the narrow-frequency scale and the loss at a known zero.

For bounded physical \(A\) write \(F=\widehat A\). At the test center put \(a=1-\bar w\) and form the forward integral
\[
 v_a(x)=x^a\int_1^x A(y)y^{-a-1}dy.
\]
It belongs to the closed dilation span: in the physical dilation integral it is \(\int_1^\infty u^a A(x/u)du/u\), whose norm tail converges since \(\|A(\cdot/u)\|=u^{-1/2}\|A\|\). Its transform is \(F(s)/(s-a)\). Define the bounded backward integral \(b_w(x)=-\int_1^\infty A(xu)u^{-w-1}du\), of transform \((F(s)-F(w))/(s-w)\), and \(\|b_w\|\le\|A\|_\infty/\Re w\). The transform identity follows by Fubini first to the right of both arguments and then by analytic continuation. On the critical line \(|s-w|=|s-a|\). The analytic function \((F(s)-F(w))/(s-a)\) is orthogonal to the kernel at \(w\) because it vanishes there. Plancherel therefore gives the exact fraction
\[
 g_{v_a}(w)=
 \frac{|F(w)|^2}{|F(w)|^2+2h\|b_w\|^2}.                             \tag{H3}
\]
This identity permits finite strict witnesses by norm approximation with rational dilations. It also supplies a computable sufficient inequality involving one periodic transform and one bounded physical tail. At any nonzero boundary value the fraction tends to one as \(h\downarrow0\). At a boundary zero of order \(m\) it is of order \(h^{2m-1}\) along the horizontal approach, since \(b_w\) converges in norm by domination to a nonzero backward integral. Passing just the vanishingly small scales at a single ordinate cannot establish the full grid criterion.

### Dividing out a verified boundary zero

If \(F(\rho)=0\) at \(\Re\rho=1/2\), the forward and backward expressions at \(\rho\) agree. The latter gives a bounded source \(B_\rho\), with \(\|B_\rho\|_\infty\le2\|A\|_\infty\) and \(\widehat B_\rho(s)=F(s)/(s-\rho)\). It belongs to the original closed span: its transform is in \(H^2\), and still has every common interior zero with its full multiplicity, hence belongs to the previously identified \(BH^2\). Repeating at a verified zero of order \(m\) costs at most \(2^m\|A\|_\infty\) in the pointwise source bound and removes all \(m\) copies. A trial center \(\rho_*\) on the line whose ordinate is within \(\delta\) of the proved zero changes the backward source pointwise by at most \(4\delta\|A\|_\infty\), by integrating \((\log u)u^{-3/2}\). Exact division requires the existence of the actual zero inside the bracket.

For the resulting transform \(G\), the elementary bound \(|G'(s)|\le4\|B_\rho\|_\infty\) on the closed right half-strip follows directly from the physical integral. Suppose \(|G(\rho)|\ge b>0\). At centers with \(|w-\rho|\le b/(8\|B_\rho\|_\infty)\), applying (H3) to this bounded divided source gives
\[
 1-g_{v_a}(w)\le\frac{8h\|B_\rho\|_\infty^2}{(b/2)^2+8h\|B_\rho\|_\infty^2}.
\]
In particular a whole box of positive ordinate width passes for every sufficiently small \(h>0\), with a computable rate. This is an estimate through *every* small scale in that box. Root multiplicity, absolute bounds and exact placement determine the applicable width. The finite audit implements the simple-root case using the actual theta signs and a separate evaluation of \(F\).

### Cancelling the backward waveform with other physical sources

There is an exact way to use the divisions without introducing a small divisor in the measured numerator. Choose any correction \(C\in V\), and put
\[
 \widehat v(s)=\frac{F(s)}{s-a}-\frac{s-w}{s-a}\widehat C(s),\qquad a=1-\bar w .
\]
Both terms belong to the Mellin image of \(V\). The second multiplier is \(1-2h/(s-a)\), so its implementation is a source and a convergent forward dilation integral. It is isometric on the boundary and vanishes at \(w\). Hence \(\widehat v(w)=F(w)/(2h)\). Subtract its reproducing-kernel part \(F(w)/(s-a)\); the orthogonal remainder is precisely \((s-w)/(s-a)\) times the transform of \(b_w-C\). Thus, whenever \(F(w)\ne0\),
\[
       g_v(w)=\frac{|F(w)|^2}{|F(w)|^2+2h\|b_w-C\|^2}.                \tag{H4}
\]
In particular, at every required center it suffices to find a source with \(F(w)\ne0\) and a bounded physical correction satisfying
\[
          2h\|b_w-C\|^2 < (6+4\sqrt3)|F(w)|^2.                       \tag{H5}
\]
This test is also necessary under the full zero-free assertion. Then \(V=\mathcal H\) and bounded finite dilation combinations are dense, so \(b_w\) can be approximated arbitrarily well. For ξ at least one of its two channels is nonzero at each center under this assertion. Conversely (H5) implies (H1) at every center and excludes all right-of-line zeros by (H2). More generally when \(F(w)\ne0\) the infimum of \(\|b_w-C\|^2\) in \(V\) equals \(|F(w)|^2(|B(w)|^{-2}-1)/(2h)\): two vectors in \(V\) agreeing at \(w\) differ by a member of \(((s-w)/(s-a))V\), as follows by factoring out \(B\) and then the zero at \(w\). This identifies the optimal direction in (H4).

The full physical phases enter through an elementary formula. Write \(A_j=A(j)\), \(S_j(w)=\sum_{m\le j}(A_m-A_{m-1})m^{-w}\), and take \(j\le x<j+1\). Then
\[
             w b_w(x)=x^w\bigl(S_j(w)-wF(w)\bigr)-A_j .
\]
A correction may use ordinary quotient rows, previous verified zero divisions, or their combinations. In particular \(C=b_\rho\) at a known boundary zero is bounded, belongs to \(V\), and \(\|b_w-b_\rho\|_\infty\le4\|A\|_\infty|w-\rho|\). The finite calculation uses (H4) and tests the actual corrected energy. Controlling the sharp inequality cofinally in (H5) is still an arithmetic approximation problem.

### The omitted periodic tail and its first nonzero energy term

Let \(q\) be the period of \(A\), \(m_0\) its mean, and \(V_0\) its total variation on the closed period including the wrap. At \(x\ge q|\tau|/\pi\),
\[
      |b_w(x)+m_0/w|\le qV_0/(2x).
\]
Indeed the nonconstant Fourier coefficients of this periodic function of bounded variation satisfy \(|c_n|\le V_0/(2\pi|n|)\). In the \(n\)-th tail integral the phase is \(2\pi n y/q-\tau\log y\). On \(y\ge x\), its derivative is monotone, of constant sign and of modulus at least \(|2\pi n/q|/2\). Integration by parts bounds its indefinite oscillatory integral by \(6/|2\pi n/q|\). Partial summation against \(y^{-1-\Re w}\) gives the same factor times \(x^{-1-\Re w}\). Summing the product of the two reciprocal-frequency bounds gives \(qV_0/(2x)\) after using \(\sum_{n\ne0}n^{-2}=\pi^2/3\). One can first use the Fejér sums, which are uniformly bounded and converge almost everywhere, and pass by dominated convergence. This cutoff is a frequency-tail estimate. Primality and species on the input integers use the existing square-cutoff address ledger.

Let \(P_1\) be the mean-zero periodic primitive of \(A-m_0\), \(B_1=\sup|P_1|\), \(\mu_1=q^{-1}\int_0^q P_1^2\), and \(V_1=\int_0^q|A-m_0|\). One integration by parts followed by the preceding estimate on \(P_1\) gives
\[
   |b_w(x)+m_0/w-P_1(x)/x|\le K/x^2,\qquad K=|w+1|qV_1/2 .
\]
For \(X\ge\max(1,q|\tau|/\pi)\) this proves
\[
 \left|\int_X^\infty |b_w(x)+m_0/w|^2\frac{dx}{x^2}
       -\frac{\mu_1}{3X^3}\right|
 \le \frac{q(B_1^2+\mu_1)+B_1 K/2}{X^4}+\frac{K^2}{5X^5}.
\]
The mean-zero part of \(P_1^2\) has a primitive from \(X\) bounded by \(q(B_1^2+\mu_1)\). Partial summation against \(x^{-4}\) gives the first error term, and direct integration controls the two cross and square errors. Thus for \(|\tau|/X\to0\) the displayed leading coefficient is an actual asymptotic, uniform for the horizontal scales of the grid. The conductor-12 waveform has zero mean, so this is its raw omitted energy. For the other waveforms the constant term is explicitly available. The implementation also uses the actual piecewise-polynomial suprema of successive mean-zero primitives before the nonstationary range and retains the best valid upper bound.

**Tier B.** The criterion requires witnesses at every depth and ordinate. The construction settles neighborhoods of verified boundary zeros. Control of the captured fraction over all remaining boxes at unbounded height is the unresolved inference. The optimal fraction being positive at a particular center is weaker than its specified threshold. **Tier C.** The finite physical tests, accuracy budgets and replay are recorded in the results. Verification coverage is **1.00** for exact rational comparisons, **0.98** for the analytic deductions and enclosed MPFR transfers, and **0.00** for an unrestricted pass on all three families. [Numerical tests](Prefix_proof_results.md#physical-dilation-tests-at-dyadic-centers)

## Local zero counts from one Euler sample and a logarithmic collar

**Tier A.** There is a second half-plane in which the functional equation yields an exact normalization. Put \(L_1=\zeta\), \(L_4=L(s,\chi_{-4})\), \(L_{12}=L(s,\chi_{+12})\) and define
\[
 d_1(s)=(s+1)(s+2)/(s-1),\qquad d_4(s)=s+1,\qquad d_{12}(s)=s,
 \qquad U_q(s)=\frac{2\pi L_q(s)}{q\,d_q(s)L_q(s+2)} .
\]
Take removable values at 0 and 1 where applicable. In \(\Re s>-1/2\) these are pure Blaschke products up to constant phase. Their zeros are precisely the **nontrivial** zeros of the original arithmetic functions, with multiplicity.

Indeed on \(s=-1/2+it\) the numerator gamma argument in the modulus of the functional equation is conjugate to the denominator argument plus one. Gamma recurrence gives \(|L_q(s)|=(q/(2\pi))|s+a|\,|L_q(s+2)|\), with parity \(a=0,1,0\) respectively. Here \(|s|=|s+1|\) and \(|s-1|=|s+2|\). Hence \(|U_q|=1\) on this boundary. The rational factor in \(d_1\) cancels the ζ pole; the factor in \(d_{12}\) removes its simple trivial zero at zero (the functional equation and the nonzero value at 1 give simplicity). The Euler product at \(s+2\) has a bounded reciprocal throughout the half-plane. Standard polynomial vertical-strip growth and the maximum principle for a strip give boundedness between the boundary and \(\Re s=2\), and the Dirichlet series gives it farther right. The resulting bounded analytic function with unimodular boundary values is inner. Analytic continuation and nonvanishing on the boundary exclude finite singular inner factors. The exponential delay in the canonical factorization is zero because \(U_q(x)\sim2\pi/(qx)\) as real \(x\to+\infty\). This proves the product assertion without assuming zero locations within the critical strip. [Dirichlet functional equation](https://dlmf.nist.gov/25.15) · [Zeta reflection](https://dlmf.nist.gov/25.4) · [Gamma recurrence](https://dlmf.nist.gov/5.5) · [Half-plane inner factorization](https://delaunay.perso.math.cnrs.fr/zero_free_regions.pdf)

For \(s=c+i\tau\), \(c>1\), taking minus the logarithm of the squared modulus therefore gives a positive sum
\[
 \begin{split}
 M_c(\tau)&=\sum_{\rho=\beta+i\gamma}
  \log\frac{(c+\beta+1)^2+(\tau-\gamma)^2}{(c-\beta)^2+(\tau-\gamma)^2}\\
 &=2\log\frac{q|d_q(c+i\tau)|}{2\pi}
 -2\sum_{n=p^k}\frac{\chi_q(p)^k(1-n^{-2})\cos(\tau\log n)}{k n^c}.
                                                                    \tag{H6}
 \end{split}
\]
For ζ take \(\chi_1=1\). Both signs of each ordinate belong to the sum. At \(c=2\) discarding every address \(n>P\) costs at most \(2/P\) at **every height**. This gives a finite per-center arithmetic computation. A known critical-line root in an ordinate bracket contributes at least its weight at the farther bracket endpoint. Disjoint strict sign changes can each be debited once, and a certified cluster of arbitrary type can be debited by its multiplicity times the minimum weight on its box.

On the target interval \(|\gamma-\tau|\le1/2\) a missing on-line root costs at least \(\log5\). Any missing off-line pair there costs at least \(\log5+\log(37/17)\), by monotonicity of the weight in \(\beta\), using one member at \(\beta\ge1/2\) and the other at \(\beta\ge0\). Thus a residual strictly below \(\log5\) after subtracting individually certified on-line witnesses exhausts the zeros there with multiplicity. A residual strictly below the pair threshold suffices for reality. For arbitrary already debited clusters, one otherwise unlisted zero of either type costs at least \(\log(37/17)>1/2\).

Only a logarithmic ordinate collar is needed to **make the exterior debit small**. At \(c=2\) each exterior contribution is at most \(15/(\tau-\gamma)^2\). The unit-band zero count \(O_q(\log(q(3+|\gamma|)))\) and summation over the two tails give an upper bound \(O_q((1+\log(q(4+|\tau|+J)))/J)\) beyond distance \(J\ge2\). Thus \(J=C_q\log(q(4+|\tau|))\) for a sufficiently large family constant makes that tail smaller than \(1/8\) uniformly. Fix \(P=128\). The following growing test is equivalent to §5(1). At stages \(T\to\infty\), for each integer \(0\le\tau\le T\), debit disjoint certified clusters in its collar that lie inside \(|\beta-1/2|\le e_T\), for some prescribed \(e_T\downarrow0\), and require the resulting upper residual to be below \(1/2\). A fixed off-line zero eventually lies outside every eligible box; the nearest integer center then violates the bound. Conversely, when all zeros are on line, enclose the finitely many zeros in each slightly enlarged collar in arbitrarily narrow disjoint boxes. The argument principle certifies full multiplicities on zero-free boundaries by compactness and convergent physical theta evaluation. Shrinking boxes makes total debiting error below \(1/8\). The two-sided Euler truncation can overestimate the true total by at most \(4/P\). These costs together are below \(1/2\). This converse selects boxes adaptively and imposes no simplicity or separation hypothesis. The unproved step is producing adequate near-line clusters throughout every required collar.

The local count also records how a symmetric pair changes a signal. Write \(K_c(\beta,x)\) for its individual summand at offset \(x\). The integral over \([-D,D]\) of \(K_c\) has second derivative in \(\beta\) equal to
\[
 4D\left(\frac1{(c-\beta)^2+D^2}-\frac1{(c+\beta+1)^2+D^2}\right)>0 .
\]
Consequently moving a pair from \(1/2,1/2\) to \(1/2\pm\alpha\) at the same ordinate strictly increases its integrated weight on **every finite interval centered on that ordinate**. On the entire real axis the individual mass equals \(2\pi(2\beta+1)\), by integrating the log ratio. The pair has exactly the same total mass before and after the displacement. A whole-axis average loses the information kept by local placement.

### A collective bound for using previously verified zeros

The backward source also has a stable interpolation bound. At \(0<\sigma_0<1/2\), \(s\mapsto b_s\) is analytic, valued in the physical Hilbert space, and bounded by \(M/\sigma_0\) throughout \(\Re s>\sigma_0\), where \(M=\|A\|_\infty\). For a list \(Z\) of distinct verified line zeros, let \(P\) project orthogonally onto the span of \(b_\rho\), \(\rho\in Z\). Apply the half-plane Schwarz lemma successively to scalar evaluations of \((I-P)b_s\), which vanish at these points. This gives
\[
 \operatorname{dist}(b_w,\operatorname{ran} P)
 \le \frac{M}{\sigma_0}\prod_{\rho\in Z}
       \left|\frac{w-\rho}{w+\bar\rho-2\sigma_0}\right|.
\]
The norm bound is independent of the number of factors. For a zero of multiplicity \(m\) one can include the successive derivatives of \(b_s\) at that zero up to \(m-1\), since their Mellin transforms still divide only verified boundary factors. The receipt tests the simple-root product for the 139 verified positive ordinates through 96 and their negatives.

The same reasoning on the larger half-plane in (H6) cancels known zero factors before one compares the numerator of (H5) with its residual. Write \(\Psi(s)=s b_s/(1+s)\) and \(\phi(s)=sF(s)/(1+s)\). Both extend boundedly to \(\Re s>-1/2\), and \(\|\Psi\|\le58\) for the four bounded waveforms used here. For the vector assertion, periodic integration by parts continues \(b_s=-m_0/s+P_1(x)/x+(s+1)b^{P_1}_{s+1}(x)/x\) to \(\Re s>-1\) meromorphically; the normalization removes the pole. On the line \(\Re s=-1/2\) the far-tail Fourier proof still applies to the mean-zero part because \(y^{-1-\Re s}\) decreases to zero. Put \(X=q_A\max(1,|\Im s|)\) with waveform period \(q_A\le12\). For \(x\ge X\) one has \(|b_s(x)|\le2M+V_0/2\). For \(1\le x\le X\) the partial-sum formula, \(|S_j(s)|\le2x^{3/2}\), and \(|s|\ge1/2\) give \(|b_s(x)|\le 4q_A+2M+|F(s)|\le58\). In the last step the functional equation gives \(|F(s)|\le6\), including the masked ζ channels, using \(\zeta(3/2)<3\). Also \(|s/(1+s)|=1\) on this line. On \(\Re s\ge1/2\) the elementary bound suffices, and the continued integral has uniform polynomial growth in the intervening strip. Applying the strip maximum principle against each unit vector gives the claimed bound.

On this wider half-plane \(\phi\) is the product of its full zero Blaschke factor and an explicitly invertible outer multiplier. For each character its multiplier in modulus is \((q/(2\pi))|L_q(s+2)|\); for ζ mask \(b\) it is \((b^{3/2}/(2\pi))|(1-b^{-s-2})\zeta(s+2)|\). These follow by the same boundary recurrence as for \(U_q\), with the possible trivial zero at zero and mask zeros included in the product. The extra character-zero factor for \(\chi_{+12}\) is \(s/(1+s)\). The ζ mask adds its zeros on \(\Re s=1\) other than 1. Normalizing these extra factors gives inner functions by the same boundary and positive-axis arguments. The outer multiplier has modulus at least \(q/16\) on \(\Re s\ge1/2\) (use \(|1/L_q(s+2)|\le\zeta(5/2)<2\), \(\pi<4\), and for the masks \(b^{3/2}(1-b^{-5/2})>1\)).

Project off the available divided sources as above. Schwarz's lemma for \(\Psi\) now gives
\[
 \frac{\operatorname{dist}(b_w,\operatorname{ran} P)}{|F(w)|}
 \le \frac{928}{q}\prod_{\rho\ \mathrm{unremoved}}
                   \left|\frac{w+\bar\rho+1}{w-\rho}\right|.           \tag{H7}
\]
Here \(q=1\) for a ζ mask. At zero for the even character, \(\Psi(0)=0\) as its waveform has zero mean. At each extraneous mask zero, its divided source belongs to the joint space since the other mask does not vanish there and ζ is nonzero on \(\Re s=1\). These explicit factors can all be removed using the closed span and limits of finite products. A zero used with multiplicity supplies the corresponding derivative conditions. Formula (H7) applies where its denominator is nonzero. At a ζ mask zero choose the other generator.

For example the computed complete local inventory implies that **every** \(|\tau|\le198.5\), \(0<h\le2^{-20}\), has a direction meeting (H5) for every family. Use all the measured on-line sign brackets through 220 as available sources. All unremoved nontrivial zeros have \(|\gamma|>200.5\), hence \(|\tau-\gamma|\ge2\). For the nearest integer \(n\), the log cost in (H7), for the *square* of the product, is at most twice the corresponding summand in (H6) at \(2+in\). Indeed the ratio of the two increments inside \(\log(1+x)\) is at most \((3/5)[4+(|\tau-\gamma|+1/2)^2]/|\tau-\gamma|^2<2\). The width-32 upper residual in (H6) is less than 0.77 on every tested chart. Thus the squared product in (H7) is less than \(e^{1.54}<5\), and \(2h(928/q)^2\,5<6+4\sqrt3\). This continuous bound has no lower cutoff on \(h\) and uses the same constants at each ordinate. At greater heights the argument applies wherever the required local inventory and residual are available.

**Tier B.** A uniform upper bound on the exterior contribution controls the width to inspect. It does not certify the species of the zeros inside a new collar. **Tier C.** The finite test uses the original sign brackets individually and the actual prime powers through 128. [Local chart coverage, error budgets and replay](Prefix_proof_results.md#physical-dilation-tests-at-dyadic-centers)

### Positive combinations reduce the collar to order log log height

The logarithmic width for a single uncompensated sample has a sharp scale. For \(T=|\tau|\to\infty\) with \(1\ll J\le T/2\), its actual exterior mass at \(c=2\) is
\[
 \frac{10}{\pi J}\log(qT/(2\pi))
 +O_q\!\left(\frac{\log(qT)}{J^2}+\frac{\log(qT)}{T}\right).
\]
In the tail expand the individual log as \(5(2\beta+1)/(\tau-\gamma)^2+O(|\tau-\gamma|^{-4})\). Symmetry about \(1/2\) makes the mean of \(2\beta+1\) exactly two *at each individual ordinate*, with multiplicities. The ordinary positive-ordinate count has main derivative \((2\pi)^{-1}\log(qt/(2\pi))\) and error in the count of order \(\log(q(3+t))\). Partial summation on the two sides of the center up to distance \(T/2\) costs \(O_q(\log(qT)/J^2)\). Replacing the main logarithm by its value at \(T\) costs \(O(\log T/T)\) there. Beyond that range the absolute contribution is \(O_q(\log(qT)/T)\). Thus if \(J\sim A\log(qT/(2\pi))\), even an exact accounting of every interior zero leaves \(10/(\pi A)+o(1)\) before any exterior subtraction. This law concerns the specified single-sample receiver. The combination below changes the exterior decay.

Write \(a=c+1/2,\ b=\beta+1/2\in(1/2,3/2),\ d=\tau-\gamma\). For distinct \(a_j>3/2\) form
\[
 R(z)=\prod_{j=1}^m\frac{a_j^2}{a_j^2+z^2},\qquad
 d_j=\frac{\prod_i a_i^2}{2a_j\prod_{i\ne j}(a_i^2-a_j^2)},\qquad
 W(d,b)=\int_{-b}^b\Re R(d+iv)\,dv .
\]
Then \(W(d,b)=\sum_j d_j K_{a_j-1/2}(\beta,d)\). Indeed the symmetrized integral of \(\Re[1/(a_j^2+(d+iv)^2)]\) is the log ratio divided by \(2a_j\), and partial fractions give the formula. Consequently its exact total is \(\sum_j d_j M_{a_j-1/2}(\tau)\), including each physical arithmetic correction with its sign. Each zero has positive weight whenever \(\sum_j\arcsin((3/2)/a_j)<\pi/2\). The largest argument of an individual quadratic denominator at fixed \(v\) has magnitude \(\arcsin(|v|/a_j)\), by maximizing \(2|dv|/(a_j^2+d^2-v^2)\) in \(|d|\). This is what permits signed Euler samples to give a positive census.

Here is an explicit cofinal schedule. At stage \(T\to\infty\) take
\[
 m=\max(1,\lceil\log_2\log(q(10+T))\rceil),\quad
 a_j=8m+j\ (1\le j\le m),\quad J=18m.
\]
Every unlisted zero within distance \(1/2\) of the target ordinate costs more than \(3/4\). In fact \(\sum\arcsin(1.5/a_j)\le3\pi/32\), while the product of denominator moduli divided by \(\prod a_j^2\) is at most \(e^{2.5/(64m)}\) there. The integration length \(2b\) is at least one. At \(|d|\ge J\) the weight is at most \(3(9m/|d|)^{2m}\). The unit zero-count bound and a dyadic sum give total exterior mass \(O_q(m\log(q(10+T+m))4^{-m})=o(1)\), uniformly over all integers \(|\tau|\le T\). Fixed-order portfolios similarly have tail \(O_{q,m}(\log(q(4+T+J))/J^{2m-1})\) on growing charts.

Even the whole prime-power correction to the elementary logarithms can be omitted eventually on this schedule, with an explicit upper debit. Since \(|a_i^2-a_j^2|\ge16m|i-j|\), one has
\[
 \sum_j |d_j|
 \le (81m/16)^m 2^{m-1}/(m-1)!\le m\,28^m .
\]
Use \(m!\ge(m/e)^m\). At \(c_j=a_j-1/2\ge8m+1/2\) the full absolute Euler sum in (H6) is at most \(2\,2^{-c_j}(1+2/(c_j-1))\le4\,2^{-8m}\). The combined debit is at most \(4m(28/256)^m=o(1)\). Thus the arithmetic identity still uses the Euler product, while the prescribed growing total needs only the conductor, the appropriate rational factor \(d_q\), and its elementary logs with controlled precision. The finite experiments used their actual prime-power corrections. Alternating coefficients amplify independent log errors by at most \(m28^m\), which specifies the required working accuracy.

Bracket accuracy also has a direct bound independent of that alternating sum. On \(|v|\le b\), put \(C=\prod(1-b^2/a_j^2)^{-1}\). Then \(|\partial_d W|\le4b C\sum_j(a_j-b)^{-1}\) by logarithmic differentiation of \(R\), and \(|\partial_b W|\le2C\) by the endpoint rule. Both are uniformly bounded on the scheduled ladder. There are \(O_q((1+J)\log(q(4+T+J)))\) source zeros per collar. Thus for sufficiently fine enclosing boxes the debit loss is below \(1/8\), even if a single box contains a multiple zero. As for (H6), finite root counts in those boxes can use convergent theta enclosures on their contours.

The all-degree Jensen assertion is therefore equivalent to producing, cofinally, certified near-line boxes of prescribed shrinking horizontal tolerance on these **order-\(\log\log T\) collars**, with an upper residual below \(1/2\) on every target half-unit interval. Under reality the exterior, arithmetic error and box losses fit this allowance. Conversely a fixed off-line zero eventually falls outside all allowable boxes and exceeds the allowance at its nearest center. This reduces the required local data. The hypothesis that those boxes can be produced at every height is still unproved. [Finite positive-combination tests](Prefix_proof_results.md#physical-dilation-tests-at-dyadic-centers)

The growing total has an explicit scale. On the schedule above, \(H_m=(\sum_j a_j^{-2})^{-1/2}\sim\sqrt{72m}\), since \(\int_0^1(8+x)^{-2}dx=1/72\). At fixed \(y\), \(R(H_m y)\to e^{-y^2}\) by expanding the logarithm of the product. Also \(R(H_m y)\le(1+y^2)^{-1}\) by multiplying out the first-order positive terms. Thus
\[
 2\pi\sum_j d_j=\int_{\mathbb R}R(x)dx\sim H_m\sqrt\pi .
\]
At the stage center \(\tau=T\), the elementary log in (H6) differs from \(2\log(qT/(2\pi))\) by \(O_q((m+1)^2/T^2)\) for every sampled argument. Multiplication by the proved absolute coefficient sum still gives \(o(1)\). Hence the total is asymptotic to \(\sqrt{72m/\pi}\log(qT/(2\pi))\). The same local expansion of \(R(H_m y+iv)\) is uniform for \(|v|\le3/2\), giving \(W(H_m y,b)=2b e^{-y^2}+o(1)\) on bounded \(y\) sets. At one ordinate the two horizontal displacements have mean \(b=1\), so the leading profile alone does not detect an exceptional pair. The strict absolute residual in the test retains that distinction.

### One fixed hyperbolic secant and the width obstruction

A fixed test function attains the same locality with a closed arithmetic formula. Write \(\alpha=\beta-1/2\), \(\kappa=\pi/2\) and let \(a\) be character parity. For \(z=3/8+a/4+i\tau/4\) the identity is
\[
\begin{split}
 S(\tau)&=\sum_{\rho}\Re\operatorname{sech}\!\left(\kappa(\gamma-\tau-i\alpha)\right)\\
 &=\frac{\log(2q/\pi)+\Re\psi(z)}{\pi}
 +2\mathbf1_{q=1}\Re\operatorname{sech}\!\left(\kappa(\tau+i/2)\right)
 -\frac4\pi\sum_{n=p^k}\frac{\chi_q(p)^k\log p\,\sqrt n}{1+n^2}\cos(\tau\log n).
                                                                    \tag{H8}
\end{split}
\]
Here \(\psi=\Gamma'/\Gamma\). This is a specialization of the classical Guinand–Weil explicit formula. Use its even test function obtained by averaging the translates of \(\operatorname{sech}(\kappa t)\) at \(\pm\tau\); the symmetric ordinate set gives the displayed left side. Its angular-frequency Fourier transform is \((\pi/\kappa)\operatorname{sech}(\pi u/(2\kappa))\cos(\tau u)\), by a rectangle contour translated by \(i\pi/\kappa\). At \(u=\log n\) the second secant is \(2n/(1+n^2)\), giving the stated square-cutoff prime-power sum. To see the gamma constant, insert the integral of the digamma function into the real gamma contribution. After applying the Fourier transform, its nonconstant integrand is
\[
  \frac{e^{-v}}{1-e^{-v}}
  -\frac{2 e^{-(3/4+a/2)v}\cos(\tau v/2)}{1-e^{-2v}} .
\]
In the second term substitute \(u=2v\); the lower-cutoff difference contributes \(+\log 2\). Together with the conductor, the constant \(-\gamma_{\rm Euler}\), and the remaining convergent digamma integral, this gives the first term of (H8). The ζ pole term is the sum of the test at \(i/2,-i/2\). These manipulations can first be made with the digamma integral cut off at both ends and then passed to the limit by exponential decay and cancellation at zero. [Guinand–Weil formula for ζ](https://doi.org/10.1007/s00209-021-02820-9) · [Dirichlet functional equation](https://dlmf.nist.gov/25.15)

The omitted prime terms are at most \(12/\sqrt P\) for every height when keeping \(n\le P\). Indeed \(\psi_{\rm Ch}(x)=\sum_{n\le x}\Lambda(n)\le4(\log2)x<3x\): on dyadic intervals use \(\psi_{\rm Ch}(2k)-\psi_{\rm Ch}(k)\le\log\binom{2k}{k}\le2k\log2\), then extend monotonically. Stieltjes integration majorizes the remaining sum of \(\Lambda(n)n^{-3/2}\) by \(9/\sqrt P\). Multiply by \(4/\pi\). The test weights are positive on the whole critical strip because
\[
 \Re\operatorname{sech}(x+iy)=\frac{\cosh x\cos y}{\sinh^2 x+\cos^2 y}.
\]
A single zero with \(|\gamma-\tau|\le1/2\) costs at least \(\cos(\pi/4)\operatorname{sech}(\pi/4)>1/2\). A missing real zero costs at least \(\operatorname{sech}(\pi/4)\), and an off-line pair costs more than that. These give the two finite completeness thresholds. Beyond distance \(J\ge1\), each weight is \(O(e^{-\kappa|\tau-\gamma|})\), so the unit-band count bounds the total exterior by \(O_q(e^{-\kappa J}\log(q(4+|\tau|+J)))\). In particular
\[
 J=\kappa^{-1}\log\log(q(10+T))+C_q
\]
with a sufficiently large constant makes the exterior smaller than \(1/8\) at all centers through \(T\). With \(P=16384\) the two-sided prime-truncation interval can overestimate the true total by at most \(3/16\). Accurate near-line cluster debits then leave an upper residual below \(1/2\) under reality, and any fixed off-line zero contradicts cofinal success exactly as for (H6). The fixed-function version trades a larger fixed prime clip for a single digamma value and a smaller collar.

This width has a converse for this method. With fixed \(0<\kappa<\pi\), the real part of the secant is at least \(\cos(\kappa/2)\operatorname{sech}(\kappa d)\) for every true displacement. An exterior band of sufficiently large fixed length \(L_q\) starting at \(T+J\) contains \(\gg_q\log T\) zeros at high \(T\) for \(J=o(T)\). Subtract the two Riemann–von Mangoldt counts and choose \(L_q\) to dominate their \(O_q(\log T)\) errors. Thus the exterior mass is also \(\gg_{q,\kappa}e^{-\kappa J}\log T\). A bounded exterior mass requires \(J\ge\kappa^{-1}\log\log T-O_{q,\kappa}(1)\) even if all interior placements are known. More generally, a holomorphic test with positive real part on \(|\Im z|<b\) and real part one at zero has \(\Re f(x)\ge e^{-\pi|x|/(2b)}\) by disk Harnack after the strip map \(\tanh(\pi z/(4b))\). On the all-on-line case this prevents an order smaller than \(\log\log T\) for such direct positive exterior bounds. Independent compensation of the exterior is a different inference. The present equivalence leaves the interior near-line placements to be proved.

## Transfer from all completed zeros to all Jensen rows

**Tier A · Mathematical result for the three physical families.** Put
\(F(z)=\sum_{k\ge0}\gamma_k z^k/k!\). The completion identities give
\(F((s-1/2)^2)=\mathcal L_q(s)\), with \(q=1,4,12\),
\(a=0,1,0\), respectively, and \(\delta=1\) for \(q=1\), zero otherwise. Use
\(\mathcal L_q(s)=[s(s-1)/2]^\delta(q/\pi)^{(s+a)/2}\Gamma((s+a)/2)L_q(s)\).
All three families have strictly positive Taylor coefficients. In particular \(F(0)>0\) and
\(\max_{|z|=R}|F(z)|=F(R)\). Stirling's formula on the positive real axis gives
\(B(R)=\log(F(R)/F(0))=O_q(\sqrt R\log(2+R))\). Thus the square-variable function is entire of order at most one half. [Project normalization](RealZeroJensenTransfer.lean) · [Stirling expansion](https://dlmf.nist.gov/5.11)

The external statements are Mathlib's Riemann hypothesis and nonvanishing of a Dirichlet L-function for \(\Re s>1/2\), with the principal pole excluded. Both appear in the independently checked challenge. The local theorem `family_zero_locations` takes precisely these two propositions and proves that the zeros of each project function have zero imaginary part and nonpositive real part. The two conductor characters are nonprincipal. Every nonzero square coordinate outside the negative real axis has a square root in the open right half-plane. Positivity excludes the origin. This supplies all negative real zeros, counted with multiplicity, including at heights beyond every finite census. [Verification record and statements, items 1 and 3](https://math.mit.edu/~drew/grh/) · [Lean FRO and Mathlib statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

**Effective finite products.** Choose a radius \(R\) whose circle contains no zero. Write the zeros inside as \(-x_i\) with multiplicities and put \(P_R(z)=F(0)\prod(1+z/x_i)\). The rational factors
\[
 b_i(z)=\frac{1+z/x_i}{1+x_i z/R^2}
\]
have constant boundary modulus \(R/x_i\). After removal of common zeros,
\(G=F/(F(0)\prod b_i)\) has an analytic logarithm \(h\) on the disk, normalized by \(h(0)=0\). The boundary maximum principle gives \(\Re h\le B(R)\). Borel–Carathéodory gives \(|h|\le 2rB(R)/(R-r)\) at \(|z|\le r<R\). Each denominator log costs at most \(r/(R-r)\), since \(x_i<R\). By Jensen's formula at \(2R\), the number of factors is at most \(B(2R)/\log2\), including multiplicities. Thus the analytic quotient across the common zeros satisfies
\[
 |\log(F/P_R)|\le\eta(r,R)=\frac{r}{R-r}\big(2B(R)+B(2R)/\log2\big).
\]
Consequently \(\sup_{|z|\le r}|P_R-F|\le F(r)(e^\eta-1)\), and the error in the \(k\)-th derivative at zero is at most \(k!F(r)(e^\eta-1)/r^k\) for \(r>0\). Relative error tends to zero even for \(r=o(\sqrt R/\log R)\). For uniform absolute convergence on each fixed disk, take any cofinal sequence of such \(R\). This proof uses no boundary lower bound or separation between successive zeros.

The Lean construction uses a shorter estimate. Normalize \(F(0)=1\), and remove all disk zeros \(\rho\) with \(|\rho|\le R\) using the factors \(1-z/\rho\), repeated to the analytic order of each zero. If all these zeros are real, the resulting polynomial \(P\) has real coefficients. On \(|z|=2R\) every factor has modulus at least one. Consequently the entire quotient \(g=F/P\) satisfies \(|g|\le e^B\) throughout the outer disk whenever \(|F|\le e^B\) on its boundary. The quotient has a logarithm \(L\) on the inner disk with \(L(0)=0\). Borel–Carathéodory gives \(|L(z)|\le2B|z|/(R-|z|)\). This also permits zeros on the inner circle. Taking \(B=R/(4(k+1))\) for a suitable \(R\ge2\) gives \(|P_k(z)-F(z)|\le2|F(z)|/(k+1)\) for \(|z|<1\). The estimate needs only an upper bound for the original function. [Kernel-checked construction](SquareDiskZeroProducts.lean)

The square-coordinate growth hypothesis follows from the actual reflected theta source. In \(|\Phi(u)|\le A\exp(au-ce^{2u})\), the ξ constants are \(A=12\pi+8\pi^2+53,\ a=9/2,\ c=\pi\). For conductor \(q=4,12\) they are \(A=4/(1-e^{-\pi/q})^2,\ a=3/2,\ c=\pi/q\). For every \(\eta>0\) set \(b=1/(4\eta)\), \(H=a+1+2b\). Using \(u\le e^u,\ u^2\le2e^u\) for \(u\ge0\) and \(|w|u\le\eta|w|^2+bu^2\) gives
\[
 a u-ce^{2u}+|w|u \le H^2/(4c)+\eta|w|^2-u .
\]
Integrating against the cosh kernel gives \(|F(z)|\le A\exp(H^2/(4c))\exp(\eta|z|)\) at \(z=w^2\). The choice of arbitrarily small \(\eta\) supplies the circles above. Reality of the zeros enters separately. Coefficient convergence, Schur composition and shift transfer now give every \(J^{d,n}\) in Lean from the two arithmetic zero-location statements. The original and shorter external proofs have separate build environments. The project declaration takes their statements as inputs. [Family growth and all-degree theorem](PhysicalThetaJensen.lean) · [Coefficient transfer](RealZeroJensenTransfer.lean) · [Arithmetic verification](https://math.mit.edu/~drew/shortgrh/)

### Logarithmic savings from prescribed physical samples

**Tier A.** In the square coordinate take \(0<S<R\). Write \(D(R)\) for the mean of \(\log|F|\) on \(|z|=R\) less \(\log|F(0)|\). Jensen's formula gives every nonzero interior zero \(z\) the weight \(\nu_z\log(R/|z|)\), with multiplicity \(\nu_z\). Boundary zeros have zero weight. Assign credits bounded by these weights to distinct verified real addresses. If \(D(R)-\sum\mathrm{credit}<2\log(R/S)\), every zero in \(|z|\le S\) is real. Indeed an unseen nonreal \(z\) contributes together with its distinct conjugate, each with weight at least \(\log(R/S)\). Conversely, if every zero is real, the finite full divisor at \(R=2S\) gives residual zero. The existence of a passing inventory for each \(S>0\) is therefore equivalent in Lean to every Jensen row and shift. [Finite exclusion and equivalence](PhysicalThetaJensen.lean)

At physical sample height \(T_j\), the outer square radius is \(T_j^2\). Write \(U_j\ge0\) for a certified upper bound on the residual of the prescribed inventory. A missing nonreal zero at square address \(z\) would force
\[
 4\log T_j-U_j\ \le\ 2\log|z|
\]
at every sample with \(T_j^2>|z|\). This inequality also holds when \(T_j^2\le |z|\) by \(U_j\ge0\). Thus **unbounded additive savings \(4\log T_j-U_j\) suffice**. This includes estimates with leading coefficient exactly four and an unbounded additive improvement along a subsequence. In finite applications the inner height \(t\) passes when \(U_j<4\log(T_j/t)\). The rational sufficient condition \(U_j<4(1-t/T_j)\), \(0<t<T_j\), follows from \(\log x\le x-1\). Both exclusion formulations and the unbounded-saving implication are kernel-checked. [Physical-height theorems](PhysicalThetaJensen.lean)

**Tier B.** Finite sign changes yield lower credits for actual real zeros. The converse of the equivalence allows the *full* real divisor and supplies no algorithm for recovering it from those signs. Multiplicity matters here. If two units of real-zero multiplicity at square addresses \(x_1,x_2\) are permanently missed, their combined debit at large heights is \(4\log T-\log|x_1x_2|\), even when \(x_1=x_2\). The saving then has a finite ceiling. For instance, the real-rooted control \(F(z)=(1+z/a)^2\), \(a>0\), has no sign change at \(-a\). With zero credit its exact saving is \(2\log a\) at every \(T^2\ge a\). An independent proof must justify the actual receiver's multiplicity coverage or obtain a sufficiently strong residual estimate directly. Coverage for unbounded physical savings is **0.00**.

**Tier C.** At height 192 the lower savings in the order ξ, χ₋₄, χ₊₁₂ are 20.941432, 20.925429 and 20.914563. The exact logarithmic debit certifies the inner heights 187, 187 and 186. These use a conservative upper debit rounded up to millionths, with each of the incoming real-address and circle-mean bounds retaining the error allowance specified for (R1). Coverage is **1.00** for the conditional Lean implications and the directed rational comparison, **0.98** for the physical measurements with those upstream enclosures. [15 family-height samples, arithmetic budgets and replay commands](Prefix_proof_results.md#all-degrees-from-the-completed-zero-theorems) · [Finite data](radial_saving.json)

### A lower bound at every critical point

Under the completed-zero conclusion, take \(d\ge2\) and a height \(T\) containing at least \(n+d-1\) positive ordinates, counted with multiplicity. Rolle's theorem with multiplicities gives at least \(d-1\) zeros of \(F^{(n)}\) in \([-T^2,0)\). Derivative convergence of the real-rooted partial products and Hurwitz exclude nonreal derivative zeros. Positive Taylor coefficients exclude nonnegative zeros. Cauchy's estimate preserves order less than one after differentiation. Hence \(F^{(n)}\) also admits a genus-zero product, with constant \(\gamma_n\). Select \(d-1\) inverse root magnitudes \(\lambda\ge a_*=T^{-2}\) from this product.

Write \(A_{d,n}(t)=t^d J^{d,n}(1/t)\). Applying the factors \(1+\lambda\,d/dt\) to \(t^d\) gives the finite-product approximants to \(A_{d,n}/\gamma_n\), with coefficient convergence by differentiation at zero. After the first factor the two distinct roots are \(-d\lambda,0\). At each later stage the old roots \(r_i\) of multiplicities \(h_i\) lose one copy and the new roots \(s_i\) solve \(\sum_i h_i/(s-r_i)=-1/\lambda\), one to the left of each pole. Only zero can persist with multiplicity during these first stages. With old distinct-root spacing \(g\), if \(r_i-s_i<g/2\), the positive terms from poles on the left total at most \(2d/g\), so \(r_i-s_i\ge(1/\lambda+2d/g)^{-1}\). For the exterior pole gap one has \(r_1-s_1\ge\lambda\). Interlacing bounds the new gaps below by \(\min(g,a_*)/(2d+1)\), including the gap to a persisting zero. After \(d-1\) factors the roots are simple and have gap at least \(g_*=a_*/(2d+1)^{d-2}\).

Any further positive factor preserves that mesh. For ordered simple poles, if \(s_i+g\le r_i\), interlacing suffices. Otherwise \(r_i<s_i+g<r_{i+1}\). Pair each term at pole \(r_j\) of the sum at \(s_i\) with pole \(r_{j+1}\) at \(s_i+g\). The paired reciprocal increases, since the two denominators have the same sign and \(r_{j+1}-r_j\ge g\). The additional first term is positive and the discarded last one is negative. The new sum exceeds \(-1/\lambda\) there and decreases up to the next solution, proving \(s_{i+1}-s_i\ge g\). The monic coefficient limit preserves this lower bound. For the full row all coefficients are positive, so all roots are strictly negative.

At the critical point \(c_j\) between roots \(j,j+1\), indexed from one, the vanishing log derivative shows both adjacent distances are at least \(g_*/d\). For example, if the left distance is \(x\), then \(1/x\le(d-j)/(g_*-x)\) whenever \(x<g_*\). Thus
\[
 (-1)^{d-j} A_{d,n}(c_j)\ \ge\ \gamma_n [dT^2(2d+1)^{d-2}]^{-d}.
\]
The critical points are precisely the roots of \(A_{d-1,n}\) since \(A'_{d,n}=d A_{d-1,n}\). In (6) multiply this signed height by \(-(d+b-1)/(a_n c_j^d)\) to obtain the corresponding signed integral with its actual normalization. This is a consequence of completed zero placement. Proving these signs directly from the unbounded EFT packets would supply independent provenance. No simplicity assumption on the original L-function zeros enters the bound.

### A cofinal logarithmic budget for the physical theta signs

**Tier A · Independent arithmetic criterion.** With no zero-line hypothesis, let \(I_q(T)=\sum_\rho\log^+(T^2/|\rho|)\), summing the square-variable zeros with multiplicity. Write \(b=(1/2+a)/2\). The family-specific asymptotic is
\[
 I_q(T)=\mathcal E_q(T)+O_q(\log^3 T/T),\qquad
 \mathcal E_q(T)=\frac{T}{\pi}(\log(qT/(2\pi))-2)+(b-1/2+2\delta)\log T+c_q,
\]
\[
 c_q=b\log(q/\pi)+\tfrac12\log(2\pi)+(1/2-b-\delta)\log2-\log F(0).
\]
To see the error, use the genus-zero product, permitting nonreal factors. Take \(k=\lfloor T/(4\log T)\rfloor\) for large \(T\) and the midpoint angles \(\theta_\ell=-\pi/2+(\ell+1/2)\pi/k\), \(0\le\ell<k\). The square points of \(w_\ell=T e^{i\theta_\ell}\) form a rotated roots-of-unity grid and \(\Re w_\ell\ge T/k\). A single factor contributes \(k^{-1}\log|1+(-T^2/\rho)^k|\) to the average. When \(T^2/2\le|\rho|\le2T^2\) the critical strip gives \(|\arg(-\rho)|=O(1/T)\). Thus the cosine of its multiplied argument is nonnegative for large \(T\), and the difference from its clipped log mass is bounded by \(k^{-1}\exp(-k|\log(|\rho|/T^2)|)\). Beyond this annulus the same bound with factor two follows by expanding the smaller term. In square coordinates \(|\rho|=\gamma^2+(\beta-1/2)^2\) for an original zero \(\beta+i\gamma\), one square zero per positive ordinate with multiplicity. The standard unit-interval count \(O_q(\log(2+|\gamma|))\), summed in successive unit intervals about \(T\), bounds the annular error by \(O_q((1+T/k)\log T/k)\). Dyadic annuli on either side have geometric suppression by increasing powers of \(2^{-k}\).

Independently evaluate the same mean on the right-half-plane samples using the absolute Euler series. Its log costs \(O(2^{-T/k})\). Uniform Stirling at \((1/2+w+a)/2\) gives the elementary part \(\tfrac12\Re(w[\log(qw/(2\pi))-1])+(b-1/2+2\delta)\log T+c_q\) with \(O_q(1/T)\) error. The extra pole factor for ξ contributes \(2\log T-\log 2+O(T^{-2})\). The midpoint rule for the elementary part costs \(O(T\log T/k^2)\). Both \(\cos\theta\) and \(\theta\sin\theta\) average to \(2/\pi\), giving the asserted main term and error. These asymptotic constants depend on the fixed conductor. The finite receipt evaluates the observed difference directly. [Stirling in complex sectors](https://dlmf.nist.gov/5.11)

Let \(V_q(T)=2\sum_i\log^+(T/t_i)\) for disjoint certified critical-line zeros, using an upper ordinate \(t_i\) and only certified multiplicities. This is a lower bound for \(I_q(T)\). Any one fixed off-line conjugate pair contributes exactly \(4\log T-2\log|\rho|\) eventually, even when every sampled real sign is unchanged. It follows that
\[
 \liminf_{T\to\infty}\frac{\mathcal E_q(T)-V_q(T)}{2\log T}<2
 \quad\Longrightarrow\quad F_q\text{ has only negative real zeros}.
\]
One can use any unbounded schedule of radii. The total loss from ordinate brackets \([l_i,t_i]\) is at most \(2\sum_i\log(t_i/l_i)\) when \(l_i>0\). Finite low-height losses cost a constant. A sublogarithmic total loss suffices if every true zero is certified there. A factor \((1-z/\rho)(1-z/\bar\rho)\) is strictly positive on the real axis and contributes the full limiting normalized debit two, so mere equality at the threshold cannot exclude a pair by this argument. The cofinal lower bound for the *physical* inventory is the independent EFT input still to establish. The 15 finite tests use the original reflected theta sources and preserve the prior square-cutoff and source-ownership conventions. [Finite error budget and replay](Prefix_proof_results.md#all-degrees-from-the-completed-zero-theorems)

### A whole-row cutoff for the geometric eta joins

For either character set \(p=1\) (conductor 12) or \(p=3\) (conductor 4). At the unit square-variable circle the reflected eta bound above, with \(S=L=1\), gives the family-specific error
\[
 \varepsilon_{p,K}\le C_p e^{-\pi\sqrt{p(K+1)/6}},\qquad
 C_p=4\max(1,p/2)\big(16/p+(16/p)^2/6\big).
\]
Suppose an actual limit row has simple negative roots and normalized signed height at its critical points at least \(h>0\). Set \(B_d=d\gamma_{n+1}/\gamma_n\). By Viète, \(B_d\) is the sum of the absolute values of all roots of \(A_{d,n}\), so every critical point belongs to \([-B_d,0]\). Cauchy's inequality on that unit circle bounds the perturbation of moment \(n+k\) by \((n+k)!\,\varepsilon_{p,K}\). The whole reciprocal row thus changes by at most \(\varepsilon_{p,K}(n+d)!(1+B_d)^d\) at the old critical points. If this quantity is strictly below \(\gamma_n h\), their signs persist. The leading and constant coefficients remain positive by the real eta integral. The tests at minus infinity, the \(d-1\) old critical points, and zero force one distinct negative root in each gap for **every** later join of this row. This argument also applies at any finite row with externally *or independently* certified critical margins.

An integer cutoff avoiding transcendental rounding is obtained by choosing \(m\ge1\) with \(C_p(n+d)!(1+B_d)^d<2^m\gamma_n h\). Every integer
\[
 K\ge\max\big(0,\lceil 6m^2/(9p)\rceil-1\big)
\]
suffices because \(\pi>3\) and \(e>2\). With the arithmetic zero-location input take \(h=[dT^2(2d+1)^{d-2}]^{-d}\) above. This gives a growing diagonal of finite reflected eta joins for arbitrary degrees and shifts, without inferring real-root preservation at each multiplier step. On the nine measured rows per character, the verifier instead takes a lower bound from physical moments and needs no external zero-location theorem. These are sufficient lengths, not the first passing lengths. [Exact integer verifier](zero_product_margins.py)

### A finite upper bound for the unseen mass

The radial test also has a computable **one-sided** bound at an individual height. It needs no completed zero-location theorem, pre-existing census, asymptotic remainder constant or complex destination zero table. Take integers \(3\le k\le T/2\), \(T\ge6\); the central value bound \(F(0)>1/4\) for these families is certified by the stored moment intervals. Write \(u=T/2\), \(v=b/u\), \(h=\pi/(2k)\), \(L=\log(qT/(2\pi))\), \(y=(k/T)^{2k}\), and \(m=\lfloor 1/2+3T/(2k)\rfloor\). Then
\[
 I_q(T)\le\mathcal E_q(T)
 +\frac{10(k+2)^2y}{k(1-y)}
 +\frac{T}{\pi}h^2\!\left(\frac{(L-1)_+}{6-h^2}+\frac12\right)
 +\frac1{3T}+|b-1/2|v+\frac{(u+|b-1/2|)v^2}{2(1-v)}
 +\frac{\delta}{4T^2-1}
 +2^{-m}\left(1+\frac2{m-1}\right). \tag{R1}
\]

For a squared zero \(\rho=(\beta-1/2+i\gamma)^2\), \(|\arg(-\rho)|\le2\arcsin(1/(2\sqrt{|\rho|}))\) whenever \(|\rho|\ge k^2\). Thus \(k|\arg(-\rho)|\le 2k\arcsin(1/(2k))\le\pi/3\). On every such factor the rotated grid **overestimates** the clipped log mass: its binomial has nonnegative cross term. Every smaller zero can lower the grid estimate by at most \(-\log(1-y)/k\le y/[k(1-y)]\). Jensen's formula bounds their number by \(\log_2(F(2k^2)/F(0))\le10(k+2)^2\). For this last coarse bound take \(s=1/2+\sqrt2 k\le2k\). On the real axis \(|L_q(s)|\le2\), the conductor power is at most \(4^{k+1}\), the polar factor at most \(2k^2\), and the gamma factor is at most \((k+1)^k\) by log convexity between 1 and \(\lceil(s+a)/2\rceil\le k+1\). These prove the first debit for any allowed \(k\).

For the midpoint debit, the exact exponential sum at frequency \(x\) is \(\sin(\pi x/2)/(k\sin(hx))\). Its value and negative derivative at one are the respective grid means of \(\cos\theta\) and \(\theta\sin\theta\). Use \(h(1-h^2/6)\le\sin h\le h\), \(\cos h\ge1-h^2/2\) to upper bound their signed difference from the continuous mean. The Euler term uses \(\Re s\ge1/2+T\sin h\ge1/2+3T/(2k)\) (concavity of sine on \([0,\pi/6]\)), and \(\log\zeta(m)\le\sum_{j\ge2}j^{-m}\le2^{-m}(1+2/(m-1))\). For \(z=w/2+b\), \(|z|\ge T/2\), \(|\arg z|\le\pi/2\). The first Stirling remainder is bounded by \(\sec^2(\arg z/2)/(12|z|)\le1/(3T)\). Expand \(\log(1+2b/w)\) to first order and bound all remaining orders by \(v^2/[2(1-v)]\), giving the next two terms. The pole logarithm uses \(|1/(4w^2)|=1/(4T^2)\). All terms in (R1) are thus explicit; in the receipt the angle and log bounds are rounded in the outward direction. [Complex Stirling remainder, §5.11(iii)](https://dlmf.nist.gov/5.11#iii)

Using \(k=\lfloor T/4\rfloor\) for large \(T\) already makes (R1) differ from \(\mathcal E_q(T)\) by \(O(1)\), sufficient on the logarithmic cofinal scale. At finite heights use the upper bound minus the **lower** sum from certified real signs. If this residual is below \(4(1-S/T)\) for \(0<S<T\), a nonreal squared zero of modulus at most \(S^2\) is impossible: the pair alone costs at least \(4\log(T/S)\ge4(1-S/T)\). This inference uses no completeness assumption on the sign brackets. It bounds pair placement across the actual square disk; a bound on all zeros through *ordinate* \(t\) uses \(t^2+1/4\le S^2\). [Rational debit and fifteen tests](zero_product_margins.py)

### One arithmetic certificate for a triangle of rows

There is a finite version of the critical-height theorem that permits nonreal zeros beyond the physically certified disk. Suppose the sign receiver supplies \(M\) real zeros in \([-T^2,0)\), and (R1) excludes all nonreal zeros in \(|z|\le S^2\). Let \(2\le D\le M+1\), \(S-D-2>0\), \((S-D-2)^2\ge D\). Then for **all** \(d+n\le D\), \(d\ge2\), the normalized signed heights of \(A_{d,n}\) at its critical points are at least
\[
 H_D=[D T^2(2D+1)^{D-2}]^{-D}.
\]
The associated separation bound for an individual row remains \(T^{-2}(2d+1)^{2-d}\).

Indeed Rolle supplies \(d-1\) real factors of \(F^{(n)}\) with inverse root magnitudes at least \(T^{-2}\). First apply them to \(t^d\) to obtain the mesh bound above. To handle all remaining factors, write a nonreal zero of the derivative as \(-u+iv\) and \(h=\sqrt{u+1/4}\). Its ancestor before differentiation has positive ordinate greater than \(S-1\) by the critical strip. The earlier derivative-disk argument gives \(h\ge S-1-n\), and \(|v|\le h\). Therefore \(u/|v|\ge h-1/(4h)\ge S-D-2\). A conjugate pair with inverse rates \(a\pm ib'\) satisfies \((a/b')^2=(u/v)^2\ge d-1\). Its differential symbol on \(t^d\) has a real-rooted quadratic part by direct discriminant calculation. The Walsh theorem gives real-root preservation on polynomials of degree at most \(d\). Constants and linear real factors have the same property. Each operator commutes with translations and preserves the leading coefficient. Consequently each preserves the mesh already obtained: \(p(t)\) and \(p(t-g)\) interlace for \(g\le\operatorname{mesh}(p)\); apply the operator to every real linear combination of the two and recover interlacing of their images. The minimum gap is still at least \(g\) at the monic coefficient limit. This proves the signed height by the critical-point argument above. The same proof admits a partition of the remaining factors into larger blocks with hyperbolic degree-\(d\) symbols. If a Walsh donor is used in a matched block it must be disjoint from the \(d-1\) factors reserved for spacing. [Derivative displacement argument](Prefix_proof_results.md#tier-a--the-same-disks-for-every-shift) · [Walsh convolution and mesh](https://helper.ipam.ucla.edu/publications/qlaws1/qlaws1_14799.pdf)

A single eta cutoff now handles this **entire triangle**. Put \(B=\gamma_1/\gamma_0\). The established degree-two rows at every shift imply \(\gamma_{n+1}/\gamma_n\le B\). In the genus-zero product for \(F\), conjugate factors have positive middle and final coefficients, since all squared zeros are in the left half-plane. Extracting \(n\le M\) of the known negative real factors therefore gives \(\gamma_n\ge F(0) n!\binom{M}{n}T^{-2n}\ge F(0)T^{-2D}\) for \(T\ge1\). Choose an integer \(m\ge1\) satisfying
\[
 C_p D!(1+DB)^D < 2^m F(0)T^{-2D}H_D .
\]
The preceding eta cutoff formula applies to every row at once. The degree-one case follows directly from positive coefficients. The finite applications use only the physical brackets, (R1), the sector and the two initial moment bands. They give strict margins even for rows whose high moments have never been numerically integrated.

With external all-zero reality, the sector conditions on \(S\) drop out. Taking \(T=O_q(D+1)\) to contain \(D-1\) ordinates is sufficient by the classical zero count. The displayed choice gives \(m=O_q(D^2\log(D+2))\). A **single join length of order \(D^4\log^2(D+2)\)** accordingly suffices for every row of each character with \(1\le d,\ d+n\le D\) and every subsequent join. This explicit diagonal rate concerns finite Jensen rows of the physical eta joins. The unbounded independent EFT version would follow from physical sign inventories and (R1) satisfying the stated growing \(S,D,M\) conditions, or from enough disjoint matched Walsh blocks at those degrees.

## Unit frequency disks, multiplicities and a finite arithmetic test in every cell

**Tier A · Kernel-checked criterion.** Let \(Z_f(t)=F_f(-t^2)\) for the three native theta sequences. Euler nonvanishing to the right of one and the reflection built into the square coordinate put every zero \(t=x+iy\) in \(|y|\le 1/2\). At real center \(c\) take the open disk of radius one. Its two children have closed radius \(1/2\) and centers \(c\pm1/2\). Write \(L_f(c)\) for the sum of analytic orders strictly inside the parent and outside the union of its children. A real zero at the split belongs to the union and receives its full multiplicity once. At three zero-free boundaries this is exactly the parent winding count minus the two child winding counts. [Native strip, count definition and equivalence](FrequencyDiskBisection.lean)

For \(d=x-c\) the union condition is \(d^2+y^2\le |d|\). If \(y\ne0\), every center with \(|d|<\min(1/2,y^2)\) places this zero inside the parent and outside both children. The conjugate contributes another unit. Hence **every Jensen degree and shift is hyperbolic if and only if every open interval of centers contains a center with \(L_f(c)\le1\)**. One can use any dense bank of centers. Both the fixed parent radius and the bound one are independent of height, degree, shift and multiplicity. At a passing chart with \(|x-c|\le h\le1/2\), the sharp finite bound is \(y^2\le h(1-h)\). A bank with fixed mesh can miss a conjugate pair indefinitely. [Count theorem and mesh bound](FrequencyDiskBisection.lean)

The geometry measures the size of an exception. For a parent of real diameter \([a,b]\) and an interior address \(x+iy\), the cuts leaving it outside both closed children form exactly
\[
 \left(x-\frac{y^2}{b-x},\;x+\frac{y^2}{x-a}\right).
\]
Indeed the left child contains it when \((x-a)(c-x)\ge y^2\), and the right child when \((x-c)(b-x)\ge y^2\). This lost interval has length \(y^2(b-a)/[(x-a)(b-x)]\). Alternatively hold the unit radius fixed and sweep its center over the real line. The parent is present over length \(2\sqrt{1-y^2}\) and the two half-radius counts over combined length \(2\sqrt{1-4y^2}\). Boundary conventions affect only finitely many centers per address. The net length is
\[
 K(y)=\frac{6y^2}{\sqrt{1-y^2}+\sqrt{1-4y^2}}\,,\qquad 3y^2\le K(y)\le4\sqrt3\,y^2 .
\]
Lean proves the two length formulas. Integrating the count loss on a finite interval sums the individual clipped lengths with multiplicity. The full-line equality follows by monotone convergence of the nonnegative missed-address indicators. A single conjugate pair costs at least \(6y^2\) once the center interval contains its two complete sweeps. A bare height average tending to zero can still allow such a finite cost. [Measure identities](FrequencyDiskBisection.lean)

The angular radial test can also consume a whole cluster. If an inventory contains \(m\) units of divisor order at addresses of modulus at most \(B\le R\), it earns at least \(m\log(R/B)\). Disjoint clusters can add their credits. Let \(|\Im z|\le\delta_j |z|\) on those clusters in the square coordinate. If arbitrarily small \(\delta_j\) and arbitrarily large \(4\log T_j-U_j\) occur **on the same samples**, the zero pairs outside them force every Jensen row. This accepts an unresolved double zero. [Cluster credit and angular saving](PhysicalThetaJensen.lean)

**Tier A · Paper construction of boundary-clear centers.** The density of *testable* centers can be supplied unconditionally for the three arithmetic functions. Start with a dyadic cell of width \(0<h\le1\) and midpoint \(t\). Set \(s=\sigma+it\) with \(\sigma=2\) for ξ and χ₊₁₂, and \(\sigma=3\) for χ₋₄. The frequency anchor is \(t_0=t-i(\sigma-1/2)\). Every one of the three circles with center parameter in the cell is within distance four of \(t_0\). The Euler product gives \(|L(s)|\ge1/\zeta(\sigma)\ge1/2\). The gamma factors at the anchor involve \(\Gamma(1+it/2)\) or \(\Gamma(2+it/2)\). Reflection and recurrence give \(|\Gamma(1+iv)|^2=\pi |v|/\sinh(\pi|v|)\ge e^{-\pi |v|}\), continuously at zero. The conductor factors are at least \(1/4\), and the ξ polar factor has modulus at least one. Thus \(|Z_f(t_0)|\ge 2^{-3-2\lceil|t|\rceil}\). [Completion factors](RealZeroJensenTransfer.lean) · [Gamma reflection and recurrence](https://dlmf.nist.gov/5.5)

On the disk of radius 16 about this anchor, \(|\Im z|<19\). The native theta envelope \(A e^{au-ce^{2u}}\) gives \(|Z_f(z)|\le A\exp((a+20)^2/(4c))<2^{1024}\) by extracting \(e^{-u}\) from the integral. For ξ use \(A<256,\ a+20<25,\ c>3\). For either character use \(A\le100,\ a+20<22,\ c>1/4\), from \(1-e^{-c}\ge c/(1+c)\). Put \(K=1028+2\lceil |t|\rceil\) and \(G(w)=Z_f(t_0+w)/Z_f(t_0)\). Then \(G(0)=1\) and \(|G|\le2^K\) on that disk. Jensen bounds the number of its zeros through radius 8 by \(K\), with multiplicity. Remove their normalized linear factors. Each factor has modulus at least one on radius 16. The remaining quotient is zero-free in radius 8 and bounded by \(2^K\) there. Borel–Carathéodory gives a logarithm bounded by \(2K\log2\) through radius four. At distance at least \(\eta\le1\) from each of the removed zeros it follows that
\[
 |G(w)|\ge 2^{-2K}(\eta/8)^K .
\]
This finite-disk estimate allows complex factors. The local Lean disk-product theorem uses real factors for its separate Jensen approximation. [Theta envelope](PhysicalThetaJensen.lean) · [Disk estimate](SquareDiskZeroProducts.lean)

For any one zero and one of the three circles, the centers passing within \(\eta\) of that zero occupy at most two intervals of total length \(4\sqrt\eta\). This follows by subtracting the two squared radii \((r+\eta)^2-(r-\eta)^2=4r\eta\), with \(r=1\) or \(1/2\), then taking horizontal square roots. Set \(\eta=[h/(48(K+1))]^2\). All bad intervals together have total length at most \(h/4\) and number at most \(6K\). Among the \(M=16(K+1)\) equally spaced cell midpoints at most \(6K+M/4<M\) can be bad. At least one candidate therefore clears all three circles by the displayed modulus bound, irrespective of the count outcome.

More explicitly, put \(b=K[2+\lceil\log_2(8/\eta)\rceil]\). On a clear contour \(|G|\ge2^{-b}\). Cauchy's inequality at radius eight bounds the Taylor tail through radius four by \(2^{K-m}\) at degree \(m\). Degree \(m=K+b+4\) suffices. Allow an additional coefficient error at order \(i\) of at most \(2^{-b}/[16(m+1)4^i]\), giving total error at most \(2^{-b}/8\). The unnormalized Taylor coefficient of order \(k\) is the original physical theta integral with multiplier \(u^k\cos(t_0u+k\pi/2)/k!\). They can be enclosed to the prescribed absolute tolerance by truncating the already bounded physical source and time tails and refining quadrature on the compact head, followed by division by the certified nonzero anchor. Accept a candidate if the rational reference polynomial exceeds \(3\,2^{-b}/4\) on each boundary. A sufficient chart exists. Any accepted chart has true raw modulus greater than \(2^{-b_0}/2\), with \(b_0=b+3+2\lceil|t|\rceil\). This turns each cell into a finite arithmetic test. The outstanding statement is that every required cell supplies the passing **count**. The existence and precision of usable contours are settled by the estimate.

**Transfer to the three research paths.** Every translated unit circle in the frequency plane has \(|\Im t|\le1\). The physical SmoothFlicker tail bound above therefore uses the same strip parameters \(S=1,L=2\) at every height. Its error after source \(N\ge3\) is at most \(C_q e^{-3N^2/(4q)}\) with \(C_q=(320q/3)((4q/3)^2/2+4)\). It suffices that \(3N^2\ge4q(b_0+\lceil\log_2 C_q\rceil+3)\). A power-free packet may use the existing onset \(\ell_f^k-1\ge N\), retaining all lower source addresses and the reflected-arm signs. For the geometric eta joins use \(C_p e^{-\pi\sqrt{p(J+1)/6}}\) on the same strip, with \(C_p\) from the whole-row estimate. Every join from \(J=\lceil 2(b_0+\lceil\log_2 C_p\rceil+3)^2/(3p)\rceil-1\) suffices for the selected counts. This retains the falsification at early join steps. For the rescaled Jensen polynomials themselves set \(R=(|t|+2)^2\). The native error \(R^2F''(R)/(2d)\) is below \(2^{-b_0}/4\) for \(d>2^{b_0+1}R^2F''(R)\). This provides a growing degree anchor for the same three contours. These sufficient budgets can transfer a conserved count or a strict loss. [Physical tail and power onsets](#quantitative-near-reality-on-growing-disks-for-the-arithmetic-packets) · [Eta tail](#a-whole-row-cutoff-for-the-geometric-eta-joins)

**Tier B and C.** A calculation at a fixed mesh cannot force the all-height count bound. A multiple real zero, however, is now counted without a sign change or a spacing assumption. The checked physical experiment, the induced nonreal-pair controls, the local scope of its continuum conclusion and the separate sufficient-budget examples are in the results ledger. Coverage is **1.00** for the Lean equivalences and comparisons on exact rational inputs, **0.98** for the independent paper schedule and the physical count enclosures, and **0.00** for unrestricted count conservation from the native sources. [Results and replay](Prefix_proof_results.md#multiplicity-counts-in-physical-unit-disks)

## Lower credits on an annulus from the physical theta waveform

**Tier A · Exact annular test.** Use the previous square-variable Jensen mass \(I_q\) and main term \(\mathcal E_q\). Let \(0<T<H\). A zero of square modulus \(s^2\) and unit multiplicity contributes to \(I_q(H)-I_q(T)\) the weight
\[
 w(s)=2\log^+\!\frac{H}{\max(T,s)}.
\]
It is constant at \(w_0=2\log(H/T)\) through the inner boundary, including equality. Take one physical catalog for the two ends of this calculation. Each disjoint strict sign bracket with upper endpoint \(b\) earns at least \(w(b)\) from a real zero. Certified multiplicities earn the corresponding multiples. If \(m\) real units are already known through \(T\), their total contribution is exactly \(mw_0\) regardless of their positions. Let \(W\) be the lower credit from the later disjoint brackets. For any independent upper bound \(D\ge I_q(H)-I_q(T)\), a sufficient **integer lower bound on the prefix** is
\[
 m\ \ge\ \left\lfloor\frac{D-W}{w_0}\right\rfloor-1 . \tag{A1}
\]
Indeed it says \(D-mw_0-W<2w_0\). A nonreal conjugate pair of square modulus at most \(T^2\) costs exactly \(2w_0\). Every other uncredited unit has nonnegative cost. Thus one passing test excludes such a pair in the entire inner disk. Passing along any unbounded sequence of inner radii suffices for all degrees and shifts. The catalogs can change between windows. Charging a previously unseen old root at the outer end alone can overstate its increment. The formal declarations use square radii \(S=T^2,R=H^2\). [Finite and cofinal Lean theorems](PhysicalThetaJensen.lean) · [Verifier](annular_lower_bound.py)

If later brackets lie entirely above \(T\), the number of outstanding inner units is at most \(\lfloor(D-mw_0-W)/w_0\rfloor\). When the sign samples include strict signs at 0 and \(T\), all observed flips on this mesh have the parity of the true count of real zeros through \(T\), with multiplicity. There are no positive square-variable zeros since the physical Taylor coefficients are positive. Each nonreal square-variable conjugate pair has equal modulus and adds two even at the boundary. Hence the difference between the full closed inner count and the observed prefix is even. An upper cap of one certifies a complete census, with one simple zero per strict sign bracket. For an arbitrary subset of brackets the parity of the credited count must be checked separately. [Native coefficient positivity and mass](PhysicalThetaJensen.lean)

**Tier A · A lower bound for the total mass at the inner radius.** This supplies the inner endpoint for the independent upper bound on the increment. Use the rotated \(k\)-point square grid in (R1), with \(T\ge6,\ 3\le k\le T/2\). Call its normalized mean \(A_k\). The genus-zero product shows that the grid contribution of a single factor exceeds its Jensen mass by at most
\[
 k^{-1}\log(1+\min(x,x^{-1})^{2k})
 \ \le\ [k(1+k(2k-1)(s-T)^2/T^2)]^{-1},\qquad x=s/T.
\]
The finite grid product gives the first bound by the triangle inequality. For \(x\ge1\) expand \(x^{2k}\) through its quadratic term about one. For \(x\le1\) use \(x^{-1}\ge1+(1-x)\) and the same expansion. The inequality holds at a circle zero by taking its clipped log weight as zero. The sampling points are in the zero-free Euler half-plane.

Write \(s^2=\gamma^2+(\beta-1/2)^2\), \(d=|\gamma-T|\), with one representative at nonnegative ordinate per squared zero, counted with multiplicity. Then \(d^2\le2(s-T)^2+1/2\). In the positive Euler sum (H6) at \(c=2\), the kernel at this ordinate has the lower bound
\[
 K_2(\beta,d)\ge \frac{5(1+2\beta)}{13/2+\beta+\beta^2+d^2}
 \ge \frac{5(1+2\beta)}{17/2+d^2}.
\]
This follows from \(\log(1+y)\ge2y/(2+y)\). The functional equation pairs \(\beta\) with \(1-\beta\) at the same positive ordinate. At \(\beta=1/2\) the single numerator is already 10. Consequently, summed over the square zeros, the grid excess satisfies
\[
 A_k-I_q(T)\le C_{T,k}M_2(T)/k,\qquad
 C_{T,k}=\tfrac1{10}\max\{9,2T^2/[k(2k-1)]\}. \tag{A2}
\]
Dropping the negative ordinates of (H6) is valid by positivity. A computable upper bound is \(M_2(T)\le2\log(q(T+4)/3)\). Indeed the absolute Euler sum costs at most \(2\log\zeta(2)<2\log2\), \(2\pi>6\), and \(|d_q(2+iT)|\le T+4\). For ξ its squared magnitude equals \(T^2+24+120/(T^2+1)\). The two character estimates follow directly. This argument uses the full reflected zero divisor of the actual completed function and assumes no zero-location theorem inside the strip. [Positive arithmetic formula (H6)](#local-zero-counts-from-one-euler-sample-and-a-logarithmic-collar)

For an explicit lower estimate of \(A_k\), retain the absolute gamma and pole errors of (R1). On \([-\pi/2,\pi/2]\) the elementary angular summand is \((T/2)[(L-1)\cos\theta-\theta\sin\theta]\), where \(L=\log(qT/(2\pi))\). The midpoint integration debit is at most \(T\pi^2(|L-1|+2+\pi/2)/(48k^2)\) by its second derivative. In **both** endpoint bounds use the arithmetic mean of the Euler errors. For grid index \(j=0,\ldots,k-1\) let \(i=\min(j,k-1-j)\) and
\[
 m_j=\left\lfloor\tfrac12+\max\{3T/(2k),(2i+1)T/k\}\right\rfloor.
\]
The sine lower chord on \([0,\pi/2]\) gives the second term. The sine lower chord on \([0,\pi/6]\) at the first angle gives the first. Absolute convergence bounds each Euler cost by \(2^{-m_j}(1+2/(m_j-1))\). Add the midpoint, averaged Euler, gamma, pole, and (A2) debits to form \(e^-(T)\). Let \(e^+(H)\) be (R1)'s upper error with the same averaging. Then
\[
 \mathcal E_q(T)-e^-(T)\le I_q(T),\qquad
 D=\mathcal E_q(H)-\mathcal E_q(T)+e^+(H)+e^-(T). \tag{A3}
\]
The conductor-dependent additive constant cancels. With \(k=\lfloor T/2\rfloor\), the Euler sum before division by \(k\) is bounded by a convergent geometric series, the alias cost in (A2) is \(O_q(\log T/T)\), and the midpoint and other errors have the same or smaller order. This gives the two-sided paper estimate \(I_q(T)=\mathcal E_q(T)+O_q(\log T/T)\) and explicit finite debits on each side. In particular a window of additive width \(h=o(T)\) with \(h/\log T\to\infty\) has analytic error \(o(h/T)\), smaller than the cost of an inner pair. Its real theta credits still have to meet (A1). [Directed finite formulas](annular_lower_bound.py)

**Tier A · An integrated lower bound requiring only the physical waveform.** Write \(Z(t)=F_q(-t^2)\). For any \(0<h<H\), define
\[
 C_h=\frac1h\int_0^{H-h} w(t+h)\,\mathbf1_{Z(t)Z(t+h)<0}\,dt.
\]
Each sign change has a real root in \((t,t+h)\). A fixed real root at \(s\) can account for a set of starting addresses of length at most \(h\), and \(w(t+h)\le w(s)\) there. Integrating this pointwise covering inequality gives \(C_h\le\sum_{s\ \mathrm{real}} w(s)\), with multiplicities allowed on the right. This holds at every physical window. Arithmetic signs come from the two-arm modular theta packet. It is possible to use smooth arithmetic amplitudes throughout the integrand. For \(\epsilon>0\), take \(y(t)=Z(t)/\sqrt{Z(t)^2+\epsilon^2}\) and replace the indicator by \(\phi(y(t)y(t+h))\), with \(\phi(v)=(v^2-v)/2\). This lies below the indicator and tends to it almost everywhere as \(\epsilon\downarrow0\). Dominated convergence on each finite interval shows that any strict pass of \(C_h>D-2w_0\) also has a positive regularization parameter giving a strict pass. No uniform value of that parameter has been deduced.

The sign indicator also gives \(C_{h/2}\ge C_h\) by splitting each observed change at the midpoint and integrating both half-steps on their domains. As \(h\downarrow0\) it counts the weighted interior odd-order real zeros once each. Even-order roots and additional units of odd multiplicity can be absent. Independently of the waveform, \(C_h\le h^{-1}\int_0^H w(s)\,ds=2(H-T)/h\). Thus on doubling windows a passing integration step must satisfy, as \(T\to\infty\), \(h\le(2\pi+o(1))/\log(qT/(2\pi))\). The step can be made smaller to resolve close zeros. For two simple roots distance \(g<h\) apart, away from the boundary under constant unit weight and with no neighbors within \(h\), the integrated sign count is exactly \(2g/h\) by the symmetric difference of their two length-\(h\) intervals. These two restrictions explain why a fixed physical frequency shift can fail. [Signed polynomial minorant](#a-prime-only-test-on-growing-physical-intervals) · [Physical tests of five shifts](annular_lower_bound.json)

**Tier B · Arithmetic input for closure.** On unbounded inner heights it suffices to show either (A1) for assigned physical zeros, or \(C_h>D-2w_0\) for a suitable physical shift, or the same lower bound for the smooth minorant. These tests allow different windows and shifts for each conductor. One permanent hidden conjugate pair saturates the allowance on every sufficiently high window, even for arbitrarily small horizontal displacement. A strict lower estimate at unbounded heights from the native source amplitudes remains unproved. Verification coverage is **1.00** for the kernel-replayed annular implications, **0.98** for the physical estimates including the analytic enclosures, and **0.00** for that independent, unrestricted lower estimate.

### Explicit smoothing loss at every height

**Tier A · Paper estimate.** Set \(G(z)=F_q(-z^2)/F_q(0)\) so that \(G(0)=1\). Fix \(H\ge6\), let \(n=\lceil H\rceil\), \(p=8n^2\) for ξ and \(p=1\) for the two characters. The positive Taylor coefficients and the real-axis completed Euler product give
\[
 \max_{|z|\le4H}|G(z)|\le F_q(16n^2)/F_q(0)\le
 8(2n)!\lceil q/3\rceil^{2n+1}p\le 2^L .
\]
At \(s=1/2+4n\), the Euler factor is at most two, \(F_q(0)>1/4\), and gamma log-convexity between \(2n\) and \(2n+1\) bounds \(\Gamma(2n+b)\) by \((2n)!\). The ξ pole factor is below \(8n^2\). Choose \(L\) as the bit length of the integer bound and \(K=3L\). Jensen on radius \(4H\) bounds the zero count through \(3H\) by \(K\), since \((4/3)^3>2\).

Choose any zero-free boundary of radius \(r\) between \(2H\) and \(3H\) and divide out its interior zeros using disk Blaschke factors. Call the zero-free quotient \(A\). On this circle \(|A|\le 2^L\), and \(|A(0)|\ge1\). Harnack's inequality for \(L\log2-\log|A|\) yields \(|A|\ge2^{-2L}\) on \(|z|\le H\). Away from real intervals of radius \(\delta\le H\) about the real parts of the removed zeros, each Blaschke factor has magnitude at least \(\delta/(r+H)\). Thus, except on intervals of total length at most \(2K\delta\), one has
\[
 |G(t)|\ge \ell=2^{-2L}(\delta/(4H))^K.
\]
No root locations enter the choice of parameters. With the two samples \(t,t+h\) the exceptional length is at most \(4K\delta\). On its complement each normalized amplitude \(y=G/\sqrt{G^2+\epsilon^2}\) differs from its sign by at most \(\epsilon^2/(2\ell^2)\). Since \(|\phi'|\le3/2\) and the one-sided loss on the exceptional set is at most one, the corresponding smooth integral satisfies
\[
 0\le C_h-C_{h,\epsilon}\le
 \frac{w_0}{h}\left(4K\delta+\frac{3H}{2}(\epsilon/\ell)^2\right). \tag{A4}
\]
For any prescribed loss \(\eta>0\), take \(\delta=H2^{-d}\) with \(2^d\ge\max(1,8KHw_0/(\eta h))\), and choose a nonnegative integer \(e\) with \(4^e\ge3Hw_0/(\eta h)\). Then \(\epsilon=2^{-2L-K(d+2)-e}\) suffices at **every height**. This gives an explicit normalized smooth lower bound for every strict sign-correlation receipt. It leaves the arithmetic size of that correlation as the cofinal question. The finite implementation uses \(\eta=1/16\) log-mass unit. [Parameter calculation and finite evaluation](annular_lower_bound.py)

The smooth comparison also has a finite receiver which can be run before certifying the reality of the inner zeros. On \([0,H]\), obtain an independent integer upper bound \(n^+\) on all square zeros through radius \(H^2\), for instance \(\lfloor D(H,H+8)/(2\log((H+8)/H))\rfloor\) from (A3). Sample the actual signs on a mesh with strictly signed endpoints and maximum distance \(\Delta\) between consecutive resolved sites. Suppose \(m\) sign changes occur. Bisect each flipped cell around one retained change to a bracket of width \(e_i\), and form the reference sign function that flips once at each bracket midpoint. A cell with the minimum permitted multiplicity has no sign mismatch except possibly on length \(e_i/2\) in a flipped cell. Any other cell that contributes additional sign error consumes at least two extra units. This follows from parity between its strictly signed endpoints and holds also for multiple zeros. The total length of possible mismatch is bounded by
\[
 \tfrac12\sum_i e_i+\Delta\left\lfloor(n^+-m)/2\right\rfloor .
\]
The resulting absolute error in the sliding integral of the reference signs is at most twice this length times \(w_0/h\). The reference integral is piecewise elementary. Its primitive in the variable \(x=t+h\) is \(2[x\log(H/\max(T,x))+(x-T)_+]\). This construction gives certified smooth lower estimates using signed physical samples, an upper count admitting unseen zeros, and (A4). Even the coarse choice \(m=0\) in the error allowance permits arbitrary absolute precision by shrinking \(\Delta\) and the retained widths when evaluating a given sign correlation. To obtain an arbitrarily fine resolved mesh one can choose interior rational sites in short open cells, since zeros of the nonzero analytic waveform are isolated and its physical series has converging enclosures. The finite tests use the actual \(m\) and allow unseen pairs. [Implementation and directed enclosures](annular_lower_bound.py)

**Growing physical source cutoff.** The finite theta head used for the sign checks cannot be frozen for this integral at all future heights. For the ordinary reflected positive-time truncations through the source addresses 8, 27, 125, let \(f_M\) be their positive-time densities. The full modular density has derivative zero at the join. For the ξ head the derivative of each omitted summand at zero is \(2e^{-z}(-8z^3+30z^2-15z)<0\), with \(z=\pi m^2\), \(m\ge9\). For the character heads the omitted derivatives are \(4m\chi(m)e^{-z}(3/2-2z)\) and \(4\chi(m)e^{-z}(1/2-2z)\), respectively, with \(z=\pi m^2/q\). The first omitted eligible addresses are 29 and 127. For exponent \(a=1,0\) of the leading address factor the ratio of consecutive unsigned envelopes is at most \(2(1+1/m)^{a+2}\exp(-3(2m+1)/q)<1/3\) beyond the first omitted address. The first omitted sign therefore determines the whole derivative tail. The retained derivatives at the join have signs \(+,+,-\) in family order. Integration by parts gives \(\int_0^\infty f_M(u)\cos(tu)\,du=-f_M'(0)/t^2+O_M(t^{-4})\) since all derivatives decay super-exponentially. Each such frozen head eventually has constant sign. On doubling windows its weighted sign-change mass stays bounded. Earlier finite signed charts used a certified truncation allowance at their physical frequencies. [Source formulas](tilted_zero_count.py) · [Related finite eta-product obstruction](#reciprocal-power-packets-on-the-whole-spectral-strip)

For direct evaluation of the smooth minorant, a schedule in physical source addresses follows from the same formulas. With \(z=\pi m^2 e^{2u}/q\), \(u\ge0\), every source magnitude is at most \(64(1+z)^3e^{-z}\le 2^{14}e^{-z/2}\). Integrate using \(e^{2u}\ge1+2u\) and sum \(m^{-2}\). After division by the true \(F_q(0)>1/4\), removing all eligible addresses above \(M\) costs at most \(2^{20}\exp[-\pi(M+1)^2/(2q)]\) uniformly in real frequency. A normalized amplitude error \(\tau\) costs at most \(3Hw_0\tau/(h\epsilon)\) in the integral by the derivatives of \(y\) and \(\phi\). For loss at most \(\eta\), put \(b=-\log_2\epsilon+20+\max(0,\lceil\log_2(3Hw_0/(\eta h))\rceil)\). It suffices that \(3(M+1)^2\ge2qb\). All eligible addresses within the chosen cutoff keep their physical signs, square locations and original ownership. This is a sufficient analytic budget for direct evaluation. The finite receiver uses the cheaper sign-cell enclosures above. A direct time quadrature also has a finite budget. Cauchy's derivative estimate from \(|G|\le2^L\) on radius \(4H\) gives \(|G'(t)|\le2^L\) on the band. A left endpoint rule of mesh \(\Delta\) incurs at most \(H\Delta(2/T+3w_0 2^L/\epsilon)/h\) on the continuous, piecewise differentiable integral. This controls approximation at arbitrarily large heights separately from the required lower value.

**Multiplicity inside shrinking angular bands.** Lean also accepts full orders in clusters satisfying \(|\Im z|\le\delta|z|\) in the square coordinate. A conjugate pair outside the band still spends two inner units. If for every aperture \(\delta>0\) and every prescribed inner radius some larger annulus passes, every zero is real. For a squared completed zero \(z=(\alpha+i\gamma)^2\), the strip gives \(|\Im z|/|z|=2|\alpha\gamma|/(\alpha^2+\gamma^2)\le1/\sqrt{|z|}\). At fixed aperture, all zeros with \(\sqrt{|z|}\ge1/\delta\) are automatically eligible, including their full orders. Shrinking the aperture moves the remaining finite range outward. The sign integral is one sufficient receiver. The band theorem also accepts multiplicities that an endpoint sign change cannot detect. [Annular angular theorem and cofinal transfer](PhysicalThetaJensen.lean)

In particular the physical inner counts in this run give an all-height lower bound at three fixed apertures. Put \(B_q=212,208,208\) in family order and \(\delta_q=1/B_q\). Every zero inside the square disk of radius \(B_q^2\) was certified real. Outside it the strip supplies \(|\Im z|/|z|\le\delta_q\). Thus the full multiplicity-weighted mass eligible for that band on **any** annulus \(H>T\ge6\) equals \(I_q(H)-I_q(T)\), and is at least
\[
 \mathcal E_q(H)-\mathcal E_q(T)-e^-(H)-e^+(T).
\]
The positive aperture is fixed here. The formal closure theorem quantifies over every positive aperture. To decrease the aperture by this argument, the finite certified disk must reach its reciprocal in physical height.


## A multiplicity-sensitive lower bound from the physical waveform

**Tier A · The two mass conventions.** Let \(Y(t)=F_q(-t^2)/F_q(0)\) and \(T<H\). Put \(w(s)=2\log^+(H/\max(T,s))\), \(w_0=2\log(H/T)\), and \(B_q=2[I_q(H)-I_q(T)]\). The symbol \(B_q\) here denotes the full frequency mass. Both square roots of each square-coordinate zero occur, so \(B_q=\sum_{Y(\zeta)=0}w(|\zeta|)\), including orders. A frequency zero off the real axis occurs with its negative, conjugate and negative conjugate. All four are distinct because \(Y(iy)=F_q(y^2)/F_q(0)>0\). An inner quartet costs exactly \(4w_0\), equal to \(8\log2\) on a doubling window. In the square coordinate the same loss costs \(2w_0\). The square-coordinate test for the physical strip of half-width \(\eta\) is \(|z|+\Re z\le2\eta^2\), by the identity at \(z=-t^2\). Lean proves the identity, the exclusion implication for any conjugation-invariant eligible set, and the implication from strict credits at unbounded radii and arbitrarily small strip widths to every Jensen degree and shift. [Square-coordinate implication](PhysicalThetaJensen.lean) · [Frequency identity](FrequencyDiskBisection.lean)

**Tier A · A positive integral retaining every order.** Define \(\Theta(v)=1-\exp[-v/(1-v)]\) for \(0\le v<1\) and \(\Theta(v)=1\) above. Write \(D(v)=\Theta'(v)\) and \(k_r(a)=D(|a|^2/r^2)/(\pi r^2)\) for \(r>0\). This smooth nonnegative kernel integrates to one. For a holomorphic \(V\), use the physical integral
\[
 {\cal A}(V)=\int_{\substack{|\Im z|\le\eta\\|z|\le H}}
       w(|z|+d)\,k_r(V(z))\,|V'(z)|^2\,dx\,dy. \tag{T1}
\]
The two factors are evaluated on the same complex physical address. For the actual theta waveform they are obtained from the physical cosine transform and its derivative with factor \(-u\sin(zu)\), retaining the reflected source signs, exponents and addresses. Normalizing a waveform and its image radius by the same positive factor preserves the integral. Holomorphic change of variables expresses (T1) as the \(k_r(a)\)-average of the weighted preimages of \(a\), with orders. To see this, discard the null set of critical values and cover the regular points by countably many injective neighborhoods, assigning overlaps disjointly. The real Jacobian there is \(|V'|^2\). At a zero of order \(m\) the nearby regular fibers have \(m\) sheets. For \(V(z)=z^m\) the unweighted disk integral through radius \(s\) is exactly \(m\Theta(s^{2m}/r^2)\), by radial substitution. Even-order real zeros therefore contribute their full order as the image radius shrinks.

**Tier A · Uniform displacement of the sampled fibers.** Take \(H\ge6\), \(A=H+2\), \(0<d\le1/4\). In the preceding explicit smoothing bound replace \(H\) by \(A\). Its bit length \(L\) gives \(\sup_{|z|\le4A}|Y|\le2^L\) and \(K=3L\) bounds the number of zeros through \(3A\). Put
\[
 b=2L+2+K\left\lceil\log_2\!\left(\frac{16A(K+1)}{d}\right)\right\rceil ,
 \qquad r=2^{-b}.
\]
Divide by the Blaschke factors inside a zero-free circle of radius in \((2A,3A)\), using the preceding Harnack argument. At distance at least \(s\le A\) from all those zeros, each factor has modulus at least \(s/(4A)\) on the disk of radius \(A\). Hence \(|Y|\ge2^{-2L}(s/(4A))^K\). Take a generic \(s\) between \(d/(4(K+1))\) and \(d/(2(K+1))\) and form the union of disks centered at these zeros. Its components have diameter at most \(2Ks<d\). Each component meeting \(|z|\le H+d\) lies in the disk of radius \(A\). On its boundary, and outside the union in that disk, \(|Y|\ge4r\). Rouché on these components pairs every zero of \(V-a\) with a zero of \(Y\) in the same component, with full orders, whenever \(|a|\le r\) and \(\sup_{|z|\le A}|V-Y|\le r\). The outside lower bound excludes further preimages there. Choosing the common radius away from tangencies gives piecewise smooth boundaries, including any inner boundary curves.

Integrating those pairings yields
\[
 \sum_{|\Im\zeta|\le\eta-d}w(|\zeta|+2d)
 \ \le\ {\cal A}(V)\ \le\
 \sum_{|\Im\zeta|\le\eta+d}w(|\zeta|). \tag{T2}
\]
The sums run over the zeros of \(Y\) with orders. In the lower estimate each zero of positive weight matches into the clipped region. In the upper estimate each contributing preimage matches inside the enlarged strip, and \(w(|z|+d)\le w(|\zeta|)\). The calculation remains valid if a boundary of the physical window meets a zero.

For a row-zero rescaled Jensen polynomial \(V(z)=J^{D,0}_q(-z^2/D)/F_q(0)\), positivity of Taylor coefficients bounds the error on \(|z|\le A\) by \(F_q(2A^2)/(D F_q(0))\le2^L/D\). In fact the coefficient loss \(1-(D)_k/D^k\) is at most \(k(k-1)/(2D)\le2^k/D\), including omitted terms \(k>D\). Thus **every \(D\ge2^{L+b}\)** uses the same \(r,d,\eta\) and (T2), on a disk growing with \(H\). This is a sufficient degree budget. For an actual finite theta source head the complex-disk error can also be budgeted in advance. With \(c_m=\pi m^2/q\), the previous per-source envelope after insertion of the complex cosine is at most \(2^{14}e^{-c_m/2}e^{-(c_m-A)u}\) for \(u\ge0\), by \(e^{2u}\ge1+2u\). If \(c_{M+1}\ge2A\), integrating the omitted terms costs at most \(2^{15}\sum_{m>M}e^{-c_m/2}/c_m\) before normalization. For \(q\le12\), division by \(F_q(0)>1/4\) gives a safe bound \(2^{21}e^{-c_{M+1}/2}\), using \(\sum m^{-2}<2\). Choose \(M\) so that this is at most \(r\). With the full central normalization, this specifies a growing native head for either side of (T2).

**Tier A · What the missing mass measures.** Set \(T=2^j,\ H=2T,\ d=(j+3)^{-2}\), and let \(\eta\ge d\) tend to zero. One may take \(V=Y\), a source head meeting the preceding budget, or any rescaled polynomial meeting the degree bound. Every real zero loses at most \(4d/T\) through the displacement in (T2), since \(w\) is \(2/T\)-Lipschitz. The number \(N_q(H)\) of frequency zeros through \(H\) is \(O_q(H\log H)\), also bounded explicitly by \(2D_q(H,2H)/w_0\) using the square upper increment (A3), with \(w_0=2\log2\). Write \(\Delta{\cal E}={\cal E}_q(H)-{\cal E}_q(T)\). For this deterministic receiver,
\[
 \lim_{j\to\infty}\frac{2\Delta{\cal E}-{\cal A}(V)}{2\log2}
   =\#\{\zeta:Y(\zeta)=0,\ \Im\zeta\ne0\}
   \quad\text{in } \{0,4,8,\ldots,+\infty\}. \tag{T3}
\]
If there are finitely many nonreal zeros, eventually each lies inside the inner disk and outside the enlarged strip, accounting for precisely \(w_0\) per order. The total remaining loss is between zero and \(4dN_q(H)/T=o(1)\). For an infinite exceptional set the same argument on each fixed finite subset forces the deficit to diverge. Replacing \(B_q\) by \(2\Delta{\cal E}\) changes the deficit by \(O_q(\log T/T)\) from (A3). Thus a liminf below four in the displayed units is equivalent to §5(1) for that family. Formula (T3) and the analytic transport are paper derivations. The checked Lean receiver takes finite eligible credits as hypotheses.

**Tier A · Two lower bounds independent of the full zero-location input.** For a strip as narrow as \(\eta=2d\), Bauer's fixed-character proportion gives \(\liminf {\cal A}(V)/B_q>0.365815\) for each family. Indeed integration of \(2\,dt/t\) on \([T,H]\) converts the count through ordinate \(t\) to this annular weight. On the line ordinate and radius agree. For all zeros the radial count is at most the absolute-ordinate count. Both signs of the ordinate are included for these real characters. The uniform weight loss in (T2) is \(o(1)\). [Bauer, Corollary 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9313.pdf)

One can recover a fraction tending to **one** while the strip continues to shrink. For sufficiently large \(T\), set \(a=\eta-d=(\log\log T)^2/\log T\). Outside the narrower strip, the functional equation bounds the number of zeros by twice the count at real part \(\ge1/2+a\) and absolute ordinate \(\le H\). Montgomery's Theorem 1 with conductor cap 12 gives
\[
 0\le B_q-{\cal A}(V)\ \ll_q\ d\log T+
       T^{\,1-4a/(3-2a)}(\log T)^{13}.
 \tag{T4}
\]
Each excluded zero costs at most \(w_0\). The exponent equals \(3(1-\sigma)/(2-\sigma)\) at \(\sigma=1/2+a\). The right-hand side is \(o(T/(\log T)^B)\) for every fixed \(B>0\), whereas \(B_q\asymp_q T\log T\) by (A3). This is a relative lower estimate at all sufficiently large heights. Its additive error can still pay for a fixed exceptional quartet. [Montgomery, Theorem 1](https://doi.org/10.1007/BF01404638) · [Density formula with the absolute-ordinate convention, Lemma 1](https://numdam.org/item/10.5802/jtnb.1162.pdf)

**Tier B · Additive lower bound and provenance.** Using the externally verified completed-zero theorems, all zeros are real and (T2) gives the explicit full-frequency lower bound
\[
 {\cal A}(V)\ \ge\ 2[\Delta{\cal E}-e_q^-(H)-e_q^+(T)]-4dN_q(H)/T .
 \tag{T5}
\]
This gives \(2\Delta{\cal E}-O_q(1/\log T)\) on every sufficiently large dyad, so it passes the single-quartet threshold. The published verification covers the arithmetic inputs. The independent native estimate still needed is an additive lower bound giving \(\liminf(2\Delta{\cal E}-{\cal A})<8\log2\) for each family. An equivalent sufficient test using the explicit upper \(D_q(T,H)\) is \(2D_q(T,H)-{\cal A}<8\log2-\epsilon\) along an unbounded sequence for some fixed \(\epsilon>0\). For truly matched credits and any finite target, a strict pass excludes a quartet outside the eligible band in the inner disk. The fixed slack here prevents a sequence from approaching the threshold due to analytic enclosure error. [Published verification record](https://math.mit.edu/~drew/shortgrh/) · [Local Lean implication](PhysicalThetaJensen.lean)

The limitation of a purely radial bound is exact. Replacing four roots of an even real polynomial by any conjugation- and sign-invariant four roots of the same modulus preserves every radial Jensen mass. For example \((t^2-1)^2\) and \(t^4-(238/169)t^2+1\) agree in central value and every radial mass. The second has four roots \(\pm12/13\pm5i/13\), within the half-unit strip, and the first has two double real roots. Multiplication by the same \(\cos t\) makes both total masses diverge while leaving an absolute four-unit difference in off-axis orders. This calibration checks why a relative estimate alone cannot discharge the exact criterion. [Exact rational control and physical charts](transverse_area.py)



**Tier A · A native absolute lower bound before shrinking the strip.** There is also a direct lower bound with the strength of (T5) at the wider physical half-width \(h_*=1/2+d\). The Lean strip theorem places every frequency zero at \(|\Im\zeta|\le1/2\) from ordinary Euler nonvanishing and reflection. Substituting \(h_*\) in (T2) therefore gives
\[
 B_q-4dN_q(H)/T\le {\cal A}_{h_*}(V)\le B_q.
\]
This uses the same waveform, derivative, displacement and image radius as the narrow integral. At a desired half-width \(\eta\le h_*\) define the positive collar integral \(C_{\eta,h_*}={\cal A}_{h_*}(V)-{\cal A}_{\eta}(V)\), equivalently integrate the very same density over \(\eta<|\Im z|\le h_*\). At every finite window,
\[
 C_{\eta,h_*}\ \le B_q-{\cal A}_\eta(V)
             \le C_{\eta,h_*}+4dN_q(H)/T . \tag{T6}
\]
In particular a direct **upper** bound on this collar gives the requested **lower** bound on the narrow waveform integral, without any degree-by-degree reconstruction or subtraction of measured large quantities. Fubini and reflection for the real native waveform express the collar as twice the integral over \(y\in(\eta,h_*]\) of its nonnegative horizontal line integral over \(|x+iy|\le H\). For a complex approximation without real symmetry, sum both horizontal lines. The radial debit tends to zero on the chosen schedule. The native proof can therefore target \(\liminf C_{\eta,h_*}<8\log2\) on unbounded dyads. The unit-modulus quartics above show exactly which four orders this estimate must exclude. [Euler strip theorem](FrequencyDiskBisection.lean) · [Explicit native total (A3)](#lower-credits-on-an-annulus-from-the-physical-theta-waveform)


**Finite implementation of (T6).** At a certified complete real census through \(H\), a tiling is unnecessary. Every preimage with \(w(|z|+d)>0\) matches a true zero through \(H\), so \(|\Im z|<d\) by the transport diameter. For \(\eta=d\) the collar integral vanishes exactly. This transfers the earlier independent census to an absolute lower bound with explicitly known \(N_q(H)\).

Alternatively, enclose the raw physical waveform on rectangles directly. On a unit disk about a real center let \(P(u)=\sum c_ju^j\) be the local Taylor approximation with uniform error \(e\). For a rectangle of side lengths \(v_x,v_y\), center \(u_0\), inside that disk, an outward lower bound is
\[
 |Y_{\rm raw}(u)|\ \ge\ \max(|\Re P(u_0)|,|\Im P(u_0)|)-e
              -\tfrac12(v_x+v_y)\sum_j j|c_j|.
\]
Bisect the longer edge of any unresolved rectangle. When all boxes exceed the raw image radius, the collar has zero mass. Reflection and evenness cover the four quadrants. If a few rectangles remain, a quantitative alternative is to add their area upper bounds. On a rectangle with \(|u|\le\rho<1\) the modulus of the raw derivative is at most \(L_Q=\sum j|c_j|+e/(1-\rho)\) by Cauchy. Since \(\max D=4/e_{\rm Euler}\), its contribution is at most \(4w_{\max}v_xv_y L_Q^2/(e_{\rm Euler}\pi r_{\rm raw}^2)\), with both the derivative and the image scale in raw units. Summing unresolved boxes with their reflection factors below a quartet suffices. This last budget has no assumption that every box eventually clears. The finite replay clears the whole rectangle in each reported test. [Direct bisection implementation](transverse_area.py)



### A shrinking-strip lower bound from the native arithmetic coefficients

**Tier A · Physical source estimate.** There is an alternative proof of relative capture using only the actual conductor rows, their completed-zero correspondence, and elementary complex analysis. For \(U\ge16\) dyadic let \(X=32qU\), \(\ell=U+1\). Write \(L(s)\) for the ordinary zeta or primitive \(L(s,\chi)\) underlying the native family and \(\chi(n)=1\) for ξ. On \(1/2\le\sigma\le7/2,\ U-3\le t\le2U+3\),
\[
 L(\sigma+it)=\sum_{n\le X}\chi(n)n^{-\sigma-it}+E(s),
 \qquad |E(s)|\le66q X^{-\sigma}. \tag{S1}
\]
To obtain this finite source cutoff, sum each progression \(n=qj+h\) by Euler summation. Its omitted tail consists of \(X^{1-s}/[q(s-1)]\), an endpoint term of modulus at most \(X^{-\sigma}\), and a signed integral of \(s B_1(\{(x-h)/q\})x^{-s-1}\) on \([X,\infty)\). This representation continues to \(\sigma>0\) away from the pole. The mean-zero periodic sawtooth has Fourier coefficients of modulus \(1/(2\pi|k|)\). For mode \(k\ne0\), the phase \(2\pi kx/q-t\log x\) has monotone derivative of modulus at least \(\pi|k|/q\). Integration by parts bounds each unweighted primitive on \([X,v]\) by \(4q/(\pi|k|)\). Abel summation with \(x^{-\sigma-1}\) then bounds the integrated mode by \(4qX^{-\sigma-1}/(\pi|k|)\). Fejér sums of the sawtooth are uniformly bounded, so the limit under this integrable weight is legitimate. Summing the integrated absolute bounds costs at most \(qX^{-\sigma-1}\), since \(4\zeta(2)/\pi^2<1\). Now \(|s|\le3U\) and \(|s-1|\ge U/2\), so the tail of one residue is bounded by \((64+1+1)X^{-\sigma}\). Restoring the original residue signs proves (S1). The signed progression sum is the Dirichlet series of the same character as the reflected theta transform. The proof uses its physical integers and their residue weights.

For any length-\(\ell\) interval \(J\) in that ordinate range,
\[
 \frac{1}{\ell}\int_J |L(\sigma+it)|^2\,dt \le K_q(U),\qquad
 K_q(U)=12(1+128q)(1+\log X)+2(66q)^2/X. \tag{S2}
\]
For the finite polynomial majorize the integral over \(J\) by \(e\) times the Gaussian integral with weight \(\exp[-(t-\operatorname{mid}J)^2/U^2]\). Each Fourier kernel has absolute value \(U\sqrt\pi\exp[-U^2\log^2(n/m)/4]\). Because \(|\log(n/m)|\ge|n-m|/X\), the sum of the normalized kernel magnitudes in a row is at most \(1+2\sqrt{\pi}X/U\), by comparison with the Gaussian integral. Applying \(2|a_na_m|\le |a_n|^2+|a_m|^2\) and \(\sum_{n\le X}n^{-2\sigma}\le1+\log X\) gives the polynomial contribution. The inequality \(|a+b|^2\le2|a|^2+2|b|^2\), \(e<3,\sqrt\pi<2,\ell\ge U\), and (S1) give the displayed constants.

**Tier A · A positive first moment of transverse displacement.** Use the rectangle \(D_u=(1/2,7/2)\times(u-2,u+2)\) in the physical \(s\)-plane, with center \(c=2+iu\). Let \(G_D\) be the positive Green function, in the normalization \(G_{B(c,R)}(c,z)=\log(R/|z-c|)\). For a zero \(\rho=\beta+i\gamma\) with \(1/2<\beta\le1\) and \(|\gamma-u|\le1/2\), the disk of radius \(3/2\) about \(c'=2+i\gamma\) lies in \(D_u\). Domain monotonicity yields
\[
 G_{D_u}(c',\rho)\ge\log\frac{3/2}{2-\beta}\ge(2/3)(\beta-1/2).
\]
As a function of its first argument this Green function is positive harmonic on the disk of radius \(3/4\) about \(c'\). Harnack comparing \(c\) to \(c'\) costs at most a factor of five, giving \(G_{D_u}(c,\rho)\ge(2/15)(\beta-1/2)\).

The sum of Green weights for zeros inside \(D_u\), with orders, is at most \(\int_{\partial D_u}\log^+|L|\,d\omega_c-\log|L(c)|\). Indeed subtract the harmonic extension of the nonnegative continuous boundary majorant from \(\log|L|\) and cancel interior logarithmic singularities by adding their Green functions; the maximum principle gives the bound, even if a boundary value of \(L\) vanishes. The Euler product gives \(|L(2+iu)|\ge1/\zeta(2)>1/2\). Integrate over \(u\in[U-1/2,2U+1/2]\). The boundary probability measure translates with the rectangle. At each boundary coordinate, (S2) and concavity of \(\log\) give \(\int\log^+|L|\le(\ell/2)\log(1+K_q(U))\). Each positive-ordinate right-side zero with \(U\le\gamma\le2U\) contributes its lower Green weight for a \(u\)-interval of length one. The functional equation and conjugation supply the other three copies. The result is the explicit dyadic displacement budget
\[
 \sum_{U\le|\gamma|\le2U}|\beta-1/2|
 \ \le\ 30(U+1)\left[\log 2+\tfrac12\log(1+K_q(U))\right]. \tag{S3}
\]
Zeros on the critical line contribute zero regardless of multiplicity. For these three families the earlier complete census implies zero displacement for \(|\gamma|\le16\), since the corresponding frequency moduli are at most \(\sqrt{16^2+1/4}\). Alternatively any separate finite initial bound changes the ensuing asymptotic by only a constant.

**Tier A · Lower bound for the integral, with explicit inputs.** Let \(M_q(H)\) be the sum of the right sides of (S3) over \(U=16,32,\ldots,H/2\). For \(a=\eta-d>0\) every zero outside that strip contributes more than \(a\) to the displacement sum. Equation (T2) consequently gives
\[
 {\cal A}_{\eta}(V)\ \ge\ B_q-\frac{4dN_q(H)}T-\frac{w_0}{a}M_q(H). \tag{S4}
\]
The explicit upper on \(N_q(H)\) and the explicit lower on \(B_q\) in (A3) may be substituted directly. As \(H\to\infty\), \(K_q(U)\ll_q1+\log H\), \(\sum(U+1)=H+O(\log H)\), and \(M_q(H)\le(15+o_q(1))H\log\log H\). Since \(B_q\sim(2/\pi)T\log T\) on a doubling window, (S4) implies relative capture whenever \(a\to0\) with \(a\log T/\log\log T\to\infty\). In particular \(a=(\log\log T)^2/\log T\) gives the explicit asymptotic estimate
\[
 \limsup_{T=2^j\to\infty}(\log\log T)
     \frac{B_q-{\cal A}_{\eta}(V)}{B_q}\ \le 30\pi\log2 .
\]
This native derivation uses neither a critical-line proportion nor a zero-density theorem. Montgomery's separate estimate (T4) gives a faster rate. Each of (S3) and (S4) allows a fixed displaced quartet. A cofinal additive bound for the discarded collar remains the stronger arithmetic target. [Explicit finite caps and physical integral](transverse_area.py)


## One lower bound on fourth-power prefixes for all three families

**Tier A · The physical source.** Use \(w(n)=2,1,0,1\) on the four respective classes \(1,5,7,11\bmod12\), and zero elsewhere. For real \(x\ge1\) put
\[
 P(N)=\prod_{p^k\le N}p^{w(p^k)(N-p^k)},\quad
 \Phi(x)=\sum_{p^k\le x}w(p^k)(x-p^k)\log p,\qquad R(x)=\Phi(x)/x .
\]
Thus \(\log P(N)=\Phi(N)\) at integer \(N\). The unique owner and depth of a pulse are \(p,k\); the recorder keeps \(n=420t+r=p\,u+\mathrm{rem}\) at \(n=p^k\). The low owners 2 and 3 have weight zero. For every other prime, each even power has weight two and each odd power keeps its owner's weight. The cutoff at depth \(k\) is \(p^k\le N\), inclusive at onset. Mixed-owner addresses cancel under the divisor identity below.

On units, \(w=1+\chi_{-4}/2+\chi_{+12}/2\). Lift the three characters to modulus 12 so all are zero on nonunits. With primitive functions \(L_1=\zeta,L_4,L_{12}\), their lifts are \(\zeta^{(12)}=\zeta(1-2^{-s})(1-3^{-s})\), \(L_4^{(12)}=L_4(1+3^{-s})\) and \(L_{12}\). The Dirichlet transform of the weighted Mangoldt row satisfies
\[
 D(s)=\sum_n w(n)\Lambda(n)n^{-s}
 =-\tfrac12 G'(s)/G(s),\qquad
 G=(\zeta^{(12)})^2 L_4^{(12)}L_{12}\qquad(\Re s>1). \tag{P12.1}
\]
The same formula continues meromorphically. The deleted Euler factors have zeros only on \(\Re s=0\). In the open right half of the critical strip each zero contributes its order to \(G\), with double order for ξ. Coincident zeros add and thus produce a pole in \(D\). Only a pole at 1 is contributed by the principal function, of residue 1 in \(D\). Lean verifies the addition of orders for the corresponding product of completed physical waveforms and its equivalence with all three Jensen contracts. It also checks that the published Dirichlet nonvanishing statement supplies the ζ input at modulus one. [Lean product, orders and transfer](PrimeRailPrefix.lean) · [Published nonvanishing statement](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/Statements.lean)

**Tier A · Why a lower bound alone suffices.** The Mellin transform of \(R(x)-x/2\), with measure \(x^{-s-1}dx\) on \([1,\infty)\), is
\[
 D(s)/[s(s+1)]-1/[2(s-1)]. \tag{P12.2}
\]
This follows by integrating each individual clipped pulse in absolute convergence. The residue at 1 cancels. There are no other real singularities for real \(s>1/2\). Above 1 use the Euler product. Below 1 the alternating eta series proves \(\zeta(s)\ne0\). The conductor-four series groups in positive blocks \((4j+1)^{-s}-(4j+3)^{-s}\). For conductor twelve compare the decreases of \(u^{-s}\) over \([12j+1,12j+5]\) and \([12j+7,12j+11]\), using strict convexity. At 1 the two character values are positive by these same groupings.

Suppose \(R(x)-x/2\ge -C_\epsilon x^{1/2+\epsilon}\) eventually for every \(\epsilon>0\). Add \(C_\epsilon x^{1/2+\epsilon}\) and a compactly supported correction to obtain a nonnegative function \(g\). Its Mellin transform continues holomorphically at every **real** \(s>1/2+\epsilon\). For a nonnegative function the abscissa of convergence, if finite, must be a real singularity. Indeed, if regular there, expand around a nearby point to its right. The coefficients in the displacement to the left are the nonnegative integrals of \((\log x)^k g(x)/k!\) times the original Mellin measure. An analytic disk reaching strictly left of the abscissa, followed by monotone convergence, would give convergence there. Consequently the integral is holomorphic on the full half-plane \(\Re s>1/2+\epsilon\). By (P12.2) a zero of \(G\) anywhere in that half-plane would give a pole. Varying \(\epsilon\) and using the native completed-function correspondence, reflection, and the real-zero Jensen equivalence yields every degree and shift. This argument applies to precisely the three specified factors. It needs signed cancellation only in the comparison of the positive weighted prime row against its main term. [Native all-degree transfer](PhysicalThetaJensen.lean)

**Tier A · Passing between fourth-power anchors.** Let \(A=420m^4,\ B=420(m+1)^4,\ h=B-A\). Interpolate \(\Phi\) linearly on the endpoints; call the chord \(L_\Phi\). At \(x=A+vh\), \(0\le v\le1\), a source in the cell at \(A+uh\) contributes exactly
\[
 h\min(v(1-u),(1-v)u)\,w(n)\Lambda(n)
\]
to \(L_\Phi-\Phi\). Sources outside the open cell contribute zero. The tent is at most \(hv(1-v)\). Thus \(0\le L_\Phi-\Phi\le h(h+1)\log B/2\), by \(w(n)\Lambda(n)\le2\log B\). The chord of \(x^2/2\) exceeds \(x^2/2\); its exact excess is \(h^2v(1-v)/2\). Since \(h\le15\cdot420\,m^3\), endpoint lower bounds \(\Phi(A)\ge A^2/2-O(A^{3/2})\) imply \(R(x)\ge x/2-O(\sqrt x\log x)\) at all large real \(x\). The logarithmic loss is absorbed by any positive \(\epsilon\) in (P12.2). This interpolation retains every physical pulse crossing a clipped block, even when its depth exceeds one. [Kernel-checked tent and quartic width](PrimeRailPrefix.lean)

**Tier A · An exact integer test.** Write \(N=420m^4,\ k=N^3/2,\ h=N\lfloor\sqrt N\rfloor\). Consider the single inequality
\[
                  P(N)\,4^h N^k\ \ge\ 3^h (N+1)^k . \tag{P12.3}
\]
Its logarithm compares \(\Phi(N)+h\log(4/3)\) against \(k\log(1+1/N)\). The latter lies between \(N^2/2-N/4\) and \(N^2/2\). An eventual lower bound (P12.3) therefore supplies the fourth-power anchor condition above. In particular a proof of this integer inequality for all sufficiently large multipliers implies §5(1) independently. It is also a necessary eventual condition, as the following explicit estimates show.

**Tier A · Native theta moments fix the scale in the converse.** Suppose the three Jensen contracts hold. The completed zeros are then \(\rho=1/2\pm i\gamma\). Write \(b_j=F^{(j)}(0)/(j!F(0))\), \(u_\gamma=1/\gamma^2\) for the positive ordinates with multiplicities. The genus-zero product of the square-coordinate function is \(\prod_{\gamma>0}(1+u_\gamma z)\). Newton's identities give \(\sum u=b_1,\ \sum u^2=b_1^2-2b_2,\ \sum u^3=b_1^3-3b_1b_2+3b_3\). Each absolute Riesz residue at a zero is
\[
 |\rho(\rho+1)|^{-1}
 =[(\gamma^2+1/4)(\gamma^2+9/4)]^{-1/2}
 \le(\gamma^2+3/4)^{-1}
 \le u-\tfrac34u^2+\tfrac9{16}u^3 .
\]
The first inequality follows by squaring; the second follows by multiplying by \(1+3u/4\). The physical moment intervals, with both signs of the ordinate and the respective weights \(1,1/2,1/2\), give
\[
 A=\sum_{q}\lambda_q\sum_{\rho_q}|\rho_q(\rho_q+1)|^{-1}
     <0.285942<\log(4/3).
\]
The analogous weighted sum of \(1/\gamma^2\) is below 0.291. These statements about the spectral sums use the real-zero input. The numerical bounds on the native moments themselves are unconditional enclosures. [Three-moment inequalities](PrimeRailPrefix.lean) · [Directed computation and upstream packet hash](prime_rail_prefix.json)

**Tier A · An explicit all-height lower bound with the zero-location input.** For the primitive functions write \(a=0,1,0\) for their parities and \(b(x)=1-1/x\). The inverse Mellin transform of \(1/[s(s+1)(s-z)]\) is
\[
 h_z(x)=\int_1^x v^{z-1}(1-v/x)\,dv
       =\frac{x^z}{z(z+1)}-\frac{1}{z}+\frac{x^{-1}}{z+1},
\]
with removable values at 0 and \(-1\). In particular \(h_0=\log x-b(x)\) and \(h_1=x/2-1+1/(2x)\). Logarithmically differentiating the completed product gives
\[
 -L_q'/L_q=\mathbf1_{q=1}(1/s+1/(s-1))
 +\tfrac12\log(q/\pi)+\tfrac12\psi((s+a)/2)-\sum_\rho 1/(s-\rho)
\]
with the sum paired across the two ordinates. Inverting after division by \(s(s+1)\) replaces the summands by \(h_\rho\). The combined zero contribution is bounded below by \(-A\sqrt x-1/(2x)\). Indeed the constants \(\sum\Re(1/\rho)\) enter with positive sign and \(\sum_q\lambda_q\sum_\rho\Re(1/(\rho+1))\le(3/2)\sum_q\lambda_q\sum_\rho\gamma^{-2}<1/2\). Paired inverse terms converge absolutely and locally uniformly by the same \(\sum\gamma^{-2}\) bound. Their Mellin transforms may be taken in absolute convergence for \(\Re s>1\).

For the gamma terms use \(\psi(z)=-\gamma_E+\sum_{j\ge0}(1/(j+1)-1/(z+j))\). At \(\lambda>0\) integration gives \(0\le h_{-\lambda}\le b(x)/\lambda\). The difference is \((\lambda x)^{-1}\int_1^x v^{-\lambda}dv\), uniformly \(O(\lambda^{-2})\) for \(\lambda\ge2\). Therefore the inverse gamma sum for even parity is at least \(-\gamma_E b(x)/2-h_0(x)\), by telescoping over \(j\ge1\). For odd parity it is at least \(-(\gamma_E/2+\log2)b(x)\), by summing \(1/(2j+2)-1/(2j+1)\). The convergent inverse series and the paired zero series agree with the primitive Riesz count by uniqueness of the Mellin transform. The ξ pole terms contribute \(h_0+h_1\), canceling the even \(h_0\) loss there. The removed 2 and 3 rows cost at most \(2\log x\). At 2 each depth has primitive weight 1. At 3 the weight is \(1+(-1)^k/2\); its alternating part against the decreasing cut weights \(1-3^k/x\) sums to a nonpositive number. Using \(0\le b\le1,\gamma_E<1,\pi<4,\log2<0.7\) and retaining the half-weight even conductor-twelve loss gives, for **all real \(x\ge1\)**,
\[
            R(x)\ge x/2-0.285942\sqrt x-\tfrac52\log x-4 . \tag{P12.4}
\]
This also gives the converse with a concrete onset. At \(x=2^{30}\), \((\log(4/3)-0.285942)\sqrt x>(5/2)\log x+4+\log(4/3)\); the gap is increasing thereafter by differentiation. Thus (P12.4) implies (P12.3) for \(m\ge40\), accounting for the floor in \(h\). Combining this estimate with the finite independent verification proves, **using the published arithmetic theorem**, that the fixed integer comparison passes for precisely \(m\ge3\) among positive integers. The local formal module accepts the published right-half-plane statement as a hypothesis. The native reverse implication from (P12.3) is available independently on paper. [External kernel verification](https://math.mit.edu/~drew/shortgrh/) · [Integer anchors and analytic onset](prime_rail_prefix.json)

**Tier A · Independent divisor-row evaluation.** The same log product has an exact calculation using all integer source addresses. From \(\Lambda=\mu*\log\),
\[
 \log P(N)=\sum_{m\le N}\mu(m)
       \sum_{j\le\lfloor N/m\rfloor} w(mj)(N-mj)\log j. \tag{P12.5}
\]
At \(n=mj\) all divisor rows are present. The combined log is zero on a mixed-owner composite and is \(\log p\) on every power \(p^k\). Within a block of constant quotient \(\lfloor N/m\rfloor\) group \(m\) by its mod-12 phase and retain both \(\sum\mu(m)\) and \(\sum m\mu(m)\). The inner sums retain \(\log j\) and \(j\log j\) on each physical residue. There are at most \(2\sqrt N\) quotient blocks. This identity supplies a second implementation and leaves the signed terms available for a lower-bound argument. A complete independent closure would have to control their sum at arbitrarily large fourth-power anchors. [Divisor quotient blocks and independent replay](prime_rail_prefix.py)



### Gaps between successful prefixes and unconditional runs

**Tier A · A weaker sufficient input.** Call a multiplier good when (P12.3) holds, and put \(E(x)=R(x)-x/2\). Suppose successive good multipliers \(m,m+k\) exist arbitrarily far out and their gaps satisfy \(k=m^{o(1)}\), meaning \(k\ll_\delta m^\delta\) eventually for every \(\delta>0\) along this successive sequence. Then the three Jensen contracts follow. Indeed the physical gap satisfies \(h\le15\cdot420\,m^3k\) for \(k\le m\). The endpoint lower bound and the physical tent estimate give
\[
 E(x)\ge -O\!\left(\sqrt x + h^2\log x/x\right)
       \ge -O_\delta\!\left(x^{1/2+\delta/2}\log x\right).
\]
The exponent loss can be made arbitrarily small. Apply (P12.2). A fixed bound on the number of failed steps is sufficient, as is a bound growing like any fixed power of \(\log m\). More generally, if enough good anchors are spaced by \(k\ll m^\delta\), \(0\le\delta<1\), this argument excludes all participating zeros to the right of \(1/2+\delta/2\). [Formal gap geometry and sum of clipped tents](PrimeRailPrefix.lean)

**Tier A · What the native analysis already guarantees at unbounded heights.** For **any prescribed** positive integer window length \(\ell(m)=m^{o(1)}\), there are arbitrarily large \(m\) at which all the anchors from \(m\) through \(m+\ell(m)\) are good. This assertion uses no external zero-location input. To prove it, suppose instead every such window eventually contains a failure. The failing multipliers then have successive gaps \(m^{o(1)}\), by starting a window one step beyond each failure. At a failed anchor the logarithmic comparison gives \(E(A)<0\) since \(k_N\log(1+1/N)\le N^2/2\) and the integer allowance is nonnegative. On the interval between two failed anchors, convexity of \(\Phi\) and the quadratic chord excess imply \(E(x)\le h^2/(8x)\). Thus \(E(x)\ll_\delta x^{1/2+\delta/2}\) eventually for every \(\delta>0\). Apply the same nonnegative Mellin argument to \(-E\). This forces real zero locations for all three families. The converse estimate (P12.4), now applicable by this implication, says every sufficiently large anchor passes, a contradiction. In particular there are unbounded passing runs longer than \(\lfloor\exp(\sqrt{\log m})\rfloor\). Each fixed multiplier residue occurs arbitrarily far out among successful anchors.

The two sign arguments also quantify what an exceptional zero would do. If any participating zero has real part \(\beta>1/2\), then for **every** \(0<\delta<2\beta-1\) there must be arbitrarily large runs of all successes, and arbitrarily large runs of all failures, each of length at least \(\lfloor m^\delta\rfloor\) starting at \(m\). Otherwise the opposite endpoints form a sufficiently dense mesh to give one of the preceding one-sided bounds with exponent strictly below \(\beta\). The logarithm in the lower interpolation can be absorbed in the strict exponent gap. Thus proving **a bound on the gaps between successes** remains the independent all-height task. Proving arbitrarily long runs of successes has a different quantifier. The separate published one-sided argument uses a second scale and quadratic twists of prime sums; (P12.1) uses the conductor-12 projection and real-axis positivity of exactly these three primitive factors. [Published one-sided criterion](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/New/Endgame/OneSidedCriterion.lean) · [Suzuki's weighted Mangoldt criteria](https://arxiv.org/abs/2411.07436)

**Tier C · Finite continuous cover for the integer comparison.** Set \(c=\log(4/3)\) and \(g(x)=x^2/2-cx^{3/2}+cx\). On \(x\ge1\) this is convex since \(g''=1-3c/(4\sqrt x)>0\). A lower bound \(\Phi(x)\ge g(x)\) implies the integer comparison at every even \(N=x\), using \(\lfloor\sqrt N\rfloor\ge\sqrt N-1\). On each clipped cell \([A,B]\) the verifier lower-bounds \(\Phi-g\) at the two endpoints, then deducts \((B-A)/4\) times an upper bound for the total intervening prime-power mass. The chord of \(g\) majorizes \(g\) and the tent identity bounds the actual loss of \(\Phi\). The 5,321 covering cells prove \(\Phi\ge g\) throughout \([65536,2^{30}]\), including all real points between sample sites. The integer comparison is directly verified at all smaller positive even inputs, with the last failure at 8,444. Thus the finite arithmetic proves every even \(8,446\le N\le2^{30}\) passes. With the published zero-location theorem, (P12.4) adds **every even \(N>2^{30}\)**. The independently sufficient implication still requires only the sparse fourth-power prefixes described above. [Numeric receipt](prime_rail_prefix.json) · [Direct calculation and replay](prime_rail_prefix.py)


### The last smooth crossing in the verified prefix

Put \(c=\log(4/3)\) and \(S(x)=\Phi(x)-x^2/2+cx^{3/2}\). All breakpoints of the physical prime-power sum \(\Phi\) are integers. On every unit cell in this prefix, \(\Phi\) is affine and \(S''(x)=-1+3c/(4\sqrt x)<0\). Hence passing values at two successive integers give a passing value throughout that physical cell.

The independent quotient calculation checks every integer from 420 through 65,536. It gives \(S(8444)<0\), followed by \(S(n)>0\) at every integer from 8,445 through 65,536. The endpoint signs and strict concavity give exactly one zero on \([8444,8445]\). Each rational bisection uses the same physical slope and first moment throughout this cell. Writing \(d=x^2-2\Phi(x)\), a positive \(d\) is compared with \(2cx^{3/2}\) by squaring both positive sides with outward log bounds. The root lies strictly inside
\[
 \left(\frac{141666838419}{16777216},\frac{141666838420}{16777216}\right).
\]
The passing cell endpoints give positivity through 65,536. The stronger certified inequality \(\Phi(x)\ge x^2/2-cx^{3/2}+cx\) then gives strict positivity through \(2^{30}\). This locates the last real crossing in the verified prefix. It supplies a finite initial condition for the spacing criterion. [Independent sign calculation](audit_rail_sources.py) · [Exact bracket](rail_source_audit.json)
