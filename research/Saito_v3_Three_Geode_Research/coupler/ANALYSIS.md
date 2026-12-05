# Three-Geode matching and the support of the asymmetric collar

## A complete residue calculation, then the actual unit gate

Let \(D\equiv3\pmod4\) be odd and squarefree. The primitive character \(\chi=\chi_{-D}\) is the Jacobi symbol \((\cdot/D)\). Write \(Y=D^2\), \(Z=D^8\), and \(\mathcal C=\{Y<n\le Z:P^-(n)>Y\}\). For each odd prime \(p\mid D\), count solutions of \(v^2=u^2-1\) over \(\mathbb F_p\) in two ways. The count from \(u\) is \(p+\sum_u(u^2-1\mid p)\). The substitution \((u-v)(u+v)=1\) gives exactly \(p-1\) solutions, one for each nonzero first factor. The local sum is therefore \(-1\). Chinese remaindering and the square detector give
\[
 \sum_{u\bmod D}\chi(u^2-1)=\mu(D),\qquad
 \sum_{u\bmod D}\chi(u^2)=\varphi(D).
\]
On the odd lifts in a full period modulo \(2D\), each class modulo \(D\) occurs once. Selecting just the odd numbers between 1 and \(D\) is a different window.

Every \(n\in\mathcal C\) is a unit modulo \(D\). On the complete unit set \(U\), the local factor in the shifted sum changes to \(-1-(-1\mid p)\) after removing the zero residue. Since some \(p\mid D\) is 3 modulo 4, the unit-restricted product vanishes exactly:
\[
 \sum_{u\in U}\chi(u^2-1)=0.
\]
Moreover \(u\mapsto-u\) switches \(\chi(u)=+1\) and \(-1\), because \(\chi(-1)=-1\). It leaves the entire ordered pair \((\chi(u^2),\chi(u^2-1))\) unchanged. Its full joint histogram, including shifted zeros, is identical on the split and inert unit halves. This exact coincidence holds even after restricting the two observables to any prescribed values. The large complete-residue discrepancy identifies a quadratic character law. In isolation it carries no information about whether an input prime splits.

For a physical face \(F\), let \(m_F(u)\ge0\) denote its actual weight in residue \(u\). Any even test function \(f(-u)=f(u)\) satisfies the exact comparison
\[
 \sum_{u\in U}\chi(u)f(u)m_F(u)
   =\sum_{\chi(u)=+1}f(u)\{m_F(u)-m_F(-u)\}.
\]
If \(|f|\le1\), its absolute value is bounded by \(\sum_{\chi(u)=+1}|m_F(u)-m_F(-u)|\). A physical FLog offset can distinguish lifts paired modulo \(D\); the difference it retains is precisely this unbalanced physical mass after conditioning, or an analogous imbalance for the new marked test. Periodicity gives no sign or lower bound for that term on a prime face. The identity is also valid if \(m_F\) first includes all clipping, species labels, and harmonic weights.

## The native index, Euler factors, and the support collision

With \(\mathrm{korial}(a,L)=\prod_{i=0}^{L-1}(a+i)\), the supplied definition \(\mathrm{kFlexp}(X,k)=\mathrm{korial}(X-k,k+1)\) is a falling factorial for \(X\ge k\). At \(X\ge2\),
\[
 \frac{\mathrm{kFlexp}(X,1)}{X^2}=1-\frac1X,
 \qquad
 \frac{\mathrm{kFlexp}(X+1,2)}{X^3}=1-\frac1{X^2}.
\]
The second numerator is centered at \(X\); using \(\mathrm{kFlexp}(X,2)\) shifts the product back one slot. At a finite squarefree head \(W\), the first local factors multiply to \(\varphi(W)/W\). The second multiply to \(\prod_{p\mid W}(1-p^{-2})\); the increasing-prime-head limit is \(1/\zeta(2)\). Equality of scalar Euler factors does not identify two pointwise diagonal measures to subtract. On the left, square Möbius inversion acts on the addresses \(n/d^2\) and its local factors retain their multiplicities.

There is a support obstruction on every odd rough address \(x\). Its shifted product \(x^2-1\) is a multiple of eight, so the two carriers cannot both be fourth-root rough there. All six named conductors are 3 modulo 8 and consequently \(\chi_{-D}(2)=-1\). At every one of them \(r^{PX}(x^2-1)=0\) for every odd \(x>1\), because the local coefficient at every positive power of an inert prime vanishes. For odd \(D\equiv7\pmod8\), the same shifted argument still fails the roughness gate. Treating \(x^2-1\) as a coordinate **label of** \(x\) is valid. Replacing \(x\) by \(x^2-1\) as a new PrimeEX address is a different transport requiring fresh head factors, rank, weight and upper clip. Replacing it by its odd part also changes these data. Further, if the outputs \(x^2\) or \(x^2-1\) themselves must not exceed \(Z\), input size must be clipped to approximately \(\sqrt Z\).

## Three crystals and the exact clipped multiplication

Keep separate left labels for P-A, P-2, SQ-A, squarefree P-3, repeated mixed triprimes, and cubes. Record the splitting signs, since a physical face may have zero PrimeEX weight. Keep separate right labels for the K-orial Euler factors, shift signs and specified FLog offset. A middle record retains the actual \(n\), the matched left/right labels, the shift arguments, and upper-clip membership. The arrows \(G_L\leftarrow G_M\rightarrow G_R\) describe projections from an incidence correspondence. To use a literal fiber product, form the left and right record sets with maps **to** the same address space \(\mathcal C\); then form \(L\times_{\mathcal C} R\) and apply additional compatibility conditions. A fiber product over the middle object itself would require maps in the other direction. If several possible right labels occur at one address, retain their edge weights or an explicit allocation so that projection back recovers the original mass. A Cartesian product of coarse face labels can duplicate a single address.

The operation of excision is exact on this correspondence. For two nonnegative transported weights \(l_n,r_n\), subtract any common weight \(0\le c_n\le\min(l_n,r_n)\) from both within the same edge, preserving their signed difference. Remove square diagonals or repeated triprimes as common mass only after verifying that both weights and multiplicities agree on the same addresses. Right-only addresses remain right residuals. A formal logarithm turns a product of normalized generating functions into a sum within an appropriate formal ring. The clipped arithmetic sum of an arbitrary signed difference has no automatic positive multiplicative inverse.

On \(\mathcal C\) the inverse construction for the actual **left** mass is explicit. Let \(\mathcal P_+\) be the split primes in \((Y,Z]\). Sum over sorted tuples from this set of length 1, 2 or 3. Accept only tuples with product at most \(Z\). Each accepted tuple contributes
\[
   \frac{2^{\#\{p_i\}}}{\prod_i p_i}.
\]
This is exactly \(T_{PX}\). At length three the weights are 8, 4, 2 on three, two, one distinct factors, respectively. Dropping the clip and expanding \([\exp(2h)-1]_{\le3}\) gives a polynomial envelope after **adding** the cube correction \((2/3)\sum_{p\in\mathcal P_+}p^{-3}\). Its cubic monomial coefficient on \(p^3\) before correction is \(4/3\). Every surviving tuple and weight can be checked on the middle address. Multiplication of rough integers is closed without the upper clip (including the unit if needed); the clipped carrier is not multiplicatively closed. On \((Y,Y^2]\) its composite face is empty, including Q3, while shift labels can still occur on primal addresses.

## FLog and the size of immediate shifts

In the retrieved native source the within-wave logarithm decomposes as \(\log(At+r)=\log A+\log(t+r/A)\), and the base-10 conversion is explicit. For positive \(a,b\), a real logarithmic offset in base \(B>1\) can be stored exactly as the rational ratio \(b/a\) when only comparisons or its sign are required. An integer-valued coarsening can give offset zero on unequal inputs in the same band. [Native FLog source](https://drive.google.com/file/d/172GwvwEded7wc5aEa9ginRLTojg2sph7/view)

If the shift argument is the immediate pair \(a=x-1,b=x+1\), there is a strong quantitative restriction for the standard reciprocal measure. Even on **all** positive integers above \(Y\),
\[
 \sum_{x>Y}\frac{|\log_B((x+1)/(x-1))|}{x}
 \le\frac{2}{\log B}\sum_{x>Y}\frac1{x(x-1)}
 =\frac{2}{Y\log B}.
\]
If instead the two inputs are \(x^2-1,x^2\), the bound improves to
\[
 \sum_{x>Y}\frac{|\log_B(x^2/(x^2-1))|}{x}
 \le \frac1{\log B}\sum_{x>Y}\frac1{x(x^2-1)}
 =\frac{1}{2Y(Y+1)\log B}.
\]
Bounded rank weights change only the constant (the rough PrimeEX weight is at most eight). Neither raw adjacent offset can contribute a conductor-independent positive mass with this normalization. An offset between genuinely separated scales, a rescaling by a power of \(x\), or an indicator discarding the size of the offset is a different observable. It needs a proved arithmetic receiver with its new normalization and exact clip.

The factorial anchor index also has a direct support test. Put \(b(n)=k\) on \(k!\le n<(k+1)!\) for the indices beyond the initial repeated factorial. For odd \(x>Y\), \(b(x+1)-b(x-1)\) counts factorials in \((x-1,x+1]\). All such factorials are even, so a nonzero difference requires \(x=m!-1\). Successive values of \(m!-1\) at these indices grow by at least a factor of two. Consequently the reciprocal mass of all such odd offsets above \(Y\) is at most \(2/Y\). The full FLog decomposition retains the within-band remainder and therefore differs from this coarse anchor index.

**LPF/GPF addresses give a different quantitative receiver.** The executable matching test uses \(a=P^-(n), b=P^+(n)\). Put \(H_j=\sum_{p\in\mathcal P_+}p^{-j}\) and let
\[
 J=\sum_{n\in\mathcal C}\frac{r^{PX}(n)}{n}
    \frac{\log(P^+(n)/P^-(n))}{\log Y}.
\]
The ratio of logs is independent of log base. All prime and single-distinct-factor faces have zero offset. At rank two the clip gives \(P^+/P^-<Y^2\), and at rank three it gives \(P^+/P^-<Y\), since all factors exceed \(Y\). Removing the clip only for the upper estimate and keeping the native multiplicities yields
\[
  0\le J\le 4(h^2-H_2)+\tfrac43(h^3-H_3).
\]
Indeed distinct pairs carry total unclipped weight \(2(h^2-H_2)\) before applying the offset bound of 2. For mixed triprimes the ordered cubic expansion has the exact three-distinct and repeated-two-distinct weights; pure cubes have offset zero. Thus the usual positive cube correction disappears on this non-diagonal observable. Any fixed positive lower bound on **this matched, normalized left offset mass** would imply a uniform split harmonic mass. The result gives an explicit target for a long-range FLog transport and remains compatible with the desert at \(J=0\). Adjacent-shift bounds derived above apply to the separate \(x-1,x+1\) marks.

## Matrix contraction and cubic equilibrium

For \(A\) positive definite and \(R\) symmetric define \(\rho(A,R)=\sup_{x\ne0}|x^TRx|/(x^TAx)\). Invertible simultaneous congruence simply changes variables. A bound \(\rho(A,R)\le r\) is exactly the pair of matrix inequalities \(-rA\preccurlyeq R\preccurlyeq rA\). Asymmetric left/right insertions change the question: for arbitrary filters \(U,V\),
\[
 |x^T U^T R V x|\le \rho(A,R)\sqrt{(x^T U^TAU x)(x^TV^TAVx)}.
\]
This Cauchy–Schwarz bound already holds on a completely inert channel. As a falsification example take \(A=1,R=-1,U=1,V=s>0\). With the average of the two diagonal energies as denominator, the measured ratio is \(2s/(1+s^2)\). At \(s=3/4\) it equals \(24/25=0.96\), strictly inside the reported \(0.9546\)–\(0.9763\) range. If the score is the *margin* \(1-\rho\), use \(s=1/50\); the margin is \(2401/2501\), again in that range. The desert benchmark \(R=-A\) holds identically in both examples. Under the geometric normalization the same scalar experiment has ratio one. A numerical run with a different test form, vector space, normalization, or spectral extremum cannot inherit a threshold from this range. This counterexample tests the inference from a score to split supply; it does not identify either scalar filter with the native matrix.

For the positive cubic branch \(F=1+tF^3\), solve for \(t=(F-1)/F^3\). Its derivative is \((3-2F)/F^4\), so the critical point \(F=3/2\) has \(t=4/27\). The analytic series at zero has that radius, and its positive solution reaches \(F=3/2\) at the boundary. Exceeding the absolute series radius on the negative real side does not preclude a positive real solution by continuation there. An arithmetic exclusion needs a map from the *measured* discrepancy to this normalized \(t\), together with a proof of which branch and admissibility condition every physical configuration satisfies. With no split mass, a left-supported coupling has \(h=T_{PX}=0\). The zero parameter and the solution \(F=1\) remain compatible with all the scalar cubic identities. A nonempty right-only residual cannot force a left witness unless a proved transport crosses that gap.

A physical counterexample on a restricted face illustrates the distinction. For \(D=7\), take the three primes \(59,61,83\) on \((49,2401]\). Each is inert, with residues \(3,5,6\) modulo 7. Their square labels are all \(+1\), and their shifted labels are respectively \(+1,-1,0\). All three right labels occur while the PrimeEX mass on this marked prime face is zero. This does not assert a desert on the entire conductor window. In the all-inert Liouville model the left mass on the entire rough carrier is exactly zero; \(\lambda(x^2)=1\) and \(\lambda(x^2-1)\) is a function of the individual lift, with no periodic character identity. The conditional inert unit histogram and the actual three-address face independently explain how a shift discrepancy and zero left mass can coexist.

## Arithmetic obligation for a positive result

A useful remaining statement would lower-bound a normalized nonnegative statistic on compatible middle records by \(c>0\), and upper-bound **that same statistic**, after all right-only residuals and asymmetric costs, by \(CT_{PX}+o(1)\) with fixed \(C\). The existing three-rank receiver would then give \(h\gg1\). The complete-period character identity, Euler-factor equality, asymmetric contraction score, and the algebraic branch threshold establish neither of these two necessary estimates for the physical prime face.
