# Proof results for the finite prefix and row zero

**Current status.** A single Lean 4.36 theorem now transfers the independently checked RH and Dirichlet statements to every degree and shift for the three native families. A second route uses the physical theta signs. Its all-degree criterion is kernel-checked and its unbounded arithmetic estimate remains open. Historical scores below refer to the mechanisms tested in those entries. [Proof, physical tests and replay](#all-degrees-from-the-completed-zero-theorems)

## Results by quantifier

| Claim | Evidence | Verification confidence |
| --- | --- | --- |
| Every positive degree and every shift for the three families, given the two arithmetic zero theorems | Native theta growth, disk zero products, coefficient limits and shifts are composed in one Lean theorem. [Transfer](PhysicalThetaJensen.lean) | 1.00 for the full implication. The external proof objects are separate. |
| All-degree criterion for a prescribed sequence of physical samples | An unbounded additive saving over the residual, \(4\log T-U(T)\), excludes every nonreal conjugate pair. [Proof and finite test](Uniform_disk_proof.md#logarithmic-savings-from-prescribed-physical-samples) | 1.00 for the implication, 0.00 for unbounded savings from the native arithmetic samples. |
| A fixed radius and a single integer bound for every degree and shift | Each frequency cell must supply a center whose unit disk loses at most one unit of analytic multiplicity to its two half-radius children. [Theorem and tests](#multiplicity-counts-in-physical-unit-disks) | 1.00 for the equivalence, 0.98 for the explicit finite chart-selection schedule, 0.00 for a native all-height bound. |
| Whole-polynomial recovery by all sufficiently long reflected eta joins at each measured character row | Finite physical signed heights and an explicit bound from the first omitted factors, including the shifted degree-13 rows. [Bounds](#all-degrees-from-the-completed-zero-theorems) | 1.00 rational checks, 0.98 for application of the analytic error bounds. |
| Whole rows and every shift beyond the individual sector limit in all three families | Joint real or conjugate neighboring factors with a verified maximum height separation of 7, 4 or 4 in the active bands. [Degrees and assumptions](#complete-rows-from-neighboring-zeros-above-the-verified-height) | 1.00 exact arithmetic, 0.97 paper application. |
| All 630 critical signs at \(13\le d\le24\); larger fixed disks at every \(d\ge2^{88}\). | Finite arithmetic theta packets, whole-circle counts and alternating diameter nodes. [Results by family](#signed-arithmetic-packets-at-critical-points-and-on-larger-circles) | 1.00 integer replay, 0.98 analytic application. |
| A single real-line log integral per family detects every nonreal zero, including multiplicity. | Genus-zero Poisson identity, explicit physical transfer and finite verified-height bounds. [Scalar criterion](Uniform_disk_proof.md#a-scalar-green-defect-for-the-arithmetic-reality-condition) | 0.98 for the analytic deduction, 0.00 for proving the defect zero. |
| For every \(d\ge13\), exactly 4, 6 and 7 roots in the respective certified outer disks of the complete \(\xi,\chi_{-4},\chi_{+12}\) rows are real and simple. | A continuous inverse-degree parameter, an explicit infinite-tail bound, rational Bernstein certificates, and a degree-13 root count. The outer radii and coordinates are specified in the [disk proof](Uniform_disk_proof.md). | 1.00 for the rational implications from the coefficient intervals, 0.98 including external quadrature. |
| For each individual character and every shift, the nonreal multiplicity is \(O_Q(\sqrt{d\log d})\). | Paper adaptation of the two-saddle estimate with the project's conductor and parity in the amplitude. [Analytic deduction](Uniform_disk_proof.md#the-large-degree-bulk-for-the-two-individual-characters) | 0.95 for the adaptation; no effective constant was obtained. |
| For each of the three families, arbitrarily large hyperbolic row-zero degrees imply every degree and every shift. | Lean theorem `Family.all_iff_cofinal`. | 1.00 for the checked implication under the project’s Lean foundations. |
| Proving every requested finite prefix for every degree at least five implies the same global result. | Lean theorem `Family.all_iff_finite_prefixes` with the existing eventual-tail theorem. | 1.00 for the checked equivalence. |
| Every row with \(d+n\le13\) is hyperbolic for ξ, χ₋₄ and χ₊₁₂. | The 29 ξ windows, 14 raw physical enclosures and the unconditional local theorem extend the two promoted character results; the general degree descent includes \(d=0\). [ξ theorem](XiDegree13.lean) · [Character results](../../RiemannHypothesis/Research/Chi4AndChi12Degree13TriangleTheorem.lean) | 1.00 for the checked Lean theorems. |
| Every shift is covered through degree \(9{,}230{,}808{,}759{,}835{,}755{,}081{,}505{,}020\) for \(\xi\), \(649{,}958{,}668{,}162{,}401\) for \(\chi_{-4}\), and \(72{,}217{,}629{,}795{,}822\) for \(\chi_{+12}\). | Deduction below from verified height, a logarithmic zero-free region, and a sector theorem. Rational arithmetic encloses and floors each degree. | 0.98 for the analytic deduction with the cited inputs. The sharper angular bound is a paper proof. |
| For all three families, the least sufficient shift at degree \(d\) is \(O_{f,\varepsilon}(d^{1/2+\varepsilon})\). For \(\xi\), the nonreal multiplicity is \(O(\sqrt{d\log d})\) uniformly in the shift. | Kim–Lee applied to the rotated completed functions. The second bound also uses Ono's row-zero theorem and Rolle's theorem. | 0.98 for the deductions from the stated literature. The implicit constants have not been made numerical here. |
| Hyperbolicity of every row-zero degree \(d\ge13\) by independent native certificates | The physical samples must cover arbitrarily large inner radii. | 0.00 for this unrestricted native estimate. |

The confidence scores describe the stated evidence rather than a probability assigned to RH. The finite-prefix equivalence is significant for interpreting the original goal. Even if each prefix has finite length, establishing all of them for all degrees would already imply RH in the ξ case. [Degree descent and prefix equivalence](DegreeDescent.lean) · [Pólya implication to RH](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean)

## A single degree controls a triangle

For \(d\le D\), compose the degree-\(D\) Jensen polynomial at shift \(n\) with \((1+X)^d\) using the degree-\(D\) Szegő composition. Its coefficient at \(k\le d\) is
\[
 {d\choose k}{D\choose k}\gamma_{n+k}/{D\choose k}
 ={d\choose k}\gamma_{n+k}.
\]
Higher coefficients vanish. The symbol has its only possible zero at \(-1\), so the one-sign hypothesis of the project’s Szegő theorem is satisfied for every degree. This handles RH-GUARD-26d directly. Differentiation then transfers \((d+n,0)\) to \((d,n)\). Thus one row \((D,0)\) covers all \(d+n\le D\). For the finite prefix at a prescribed degree it suffices to have **one** hyperbolic degree with \(D+1\ge d+N_f(d)\). If the cutoff is zero the prefix is empty. Conversely any failing row \((d,n)\) precludes every row-zero success at \(D\ge d+n\). A proof of cofinal successes may choose the degrees adaptively. The large-shift GORZ tail takes its limit in a different index. [Lean proofs](DegreeDescent.lean)

## An unconditional degree-13 character certificate

For \(\chi_{-4}\), the research-local degree-13 proof now uses the historical intervals at twelve of the fourteen orders. It replaces order 8 and supplies order 13, integrating on \([0,21/10]\) with 3500 and 1500 Simpson panels, respectively. At scale \(10^{36}\), the resulting lower and upper numerators are

| Raw moment | Lower numerator | Upper numerator |
| --- | ---: | ---: |
| 8 | 31508371955894825769270271488066993 | 31508371984376968264915477518917185 |
| 13 | 216163579102072352534175333501803374 | 216163599129889591990528454179941992 |

The two enclosures include the quadrature remainder and the infinite tail. The proof checks fourteen signs, and degree descent gives **every** row with \(d+n\le13\), including the constant row. This is also a verification of the earlier diagnosis that a single refined historical moment suffices. The two workbench modules built in the pinned Lean 4.36 project with warnings treated as errors. Both objects passed standalone kernel replay. All six public theorem axiom reports use only the permitted axioms. The Python replay regenerates 384 leaf certificates at 10,002 grid positions counted across the two integrations. Confidence is 1.00 for the Lean theorem. [Degree and triangle proof](Chi4Degree13.lean) · [Panel sums](Chi4ScalarPanels.lean) · [Python replay](chi4_scalar_panels.py)

For \(\chi_{+12}\), Simpson's rule with 900 panels on \([0,27/10]\) evaluates the moment with integrand \(u^{26}\Phi_{+12}(u)\). The integer lower and upper sums at the 1,801 positions are replayed in 128 leaves. The existing Lean fourth-derivative and infinite-tail estimates bound the integration error. With outward rounding, the resulting interval lies inside \([1413.2622778660,1413.2634706724]\), which is inside the proved interface \([1413.262,1413.265]\). The fourteen ordered degree-13 signs pass with all thirteen earlier moment intervals at their existing precision. The Lean consumer reads the earlier private proof via `import all`. The public result has no enclosure hypothesis. [Sample-sum proof](Chi12Moment13Panels.lean) · [Moment, row, and triangle proofs](Chi12Degree13.lean)

## Finite heights give full prefixes for many degrees

Let \(q=4\) or \(12\), and \(F_q(z)=\sum_{k\ge0}\gamma_{q,k}z^k/k!\) using the project's coefficients. Write \(w=s-1/2\). The completed-character identity gives \(F_q(w^2)\) as a nowhere-zero exponential factor times the completed Dirichlet \(L\)-function. Both characters are primitive, real and have root number one. The completed functions have their zeros in the critical strip by the Euler product, boundary nonvanishing and the functional equation. The poles of the gamma factor remove the trivial zeros. The project proves \(\gamma_{q,k}>0\) at every order, in particular at zero. [Completed-character identities](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) · [Character moment expansion](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean) · [Positivity](PrefixScaffold.lean)

To check the order hypothesis for the sector theorem, the character theta series on \(u\ge0\) gives \(|\Phi_q(u)|\le C e^{Cu}\exp(-c e^{2u})\) for positive constants. Indeed the individual terms are bounded by a constant times \(e^{3u/2} b\exp(-\pi b^2e^{2u}/q)\), and half the Gaussian exponent bounds the sum over \(b\ge1\) uniformly. The cosine-hyperbolic integral for \(F_q(w^2)\) is therefore majorized by \(C\int_0^\infty e^{(|w|+C)u}\exp(-c e^{2u})du\). Substitution \(v=c e^{2u}\) and Stirling's bound give \(\log M_{F_q}(R)=O(\sqrt R\log(R+2))\), hence order at most \(1/2\). Its Hadamard product has genus zero. The products truncated in conjugate pairs are real polynomials and converge locally uniformly.

Take a certified height \(T>1/2\). For each completed zero with \(|\Im s|\le T\), \(w^2\) lies on the negative real axis. For any higher zero, write \(w=a+ib\). We have \(|a|\le1/2\) and \(|b|>T\). Thus \(w^2\) lies in the left sector around the negative axis with half-angle \(\delta=2\arctan(1/(2T))\). In Cartesian coordinates, \(\Re(w^2)=a^2-b^2<0\) and the squared angular test is \(d(2ab)^2\le(a^2+b^2)^2\) for \(d\le T^2\). The latter statement is a Lean theorem. Equivalently \(1/\sin^2\delta=(T+1/(4T))^2\ge T^2\). [Squared-sector proof](DegreeDescent.lean)

All finite products have roots in this convex closed sector. By Gauss–Lucas, each fixed derivative of sufficiently long products has the same property. Local uniform convergence of those derivatives gives sector-class membership for \(F_q^{(n)}\), which has nonzero constant \(\gamma_{q,n}\). Chasse's Theorem 3.6, applied with the real-rooted test polynomial \((1+X)^d\), gives hyperbolicity for each \(d\le T^2\). The Schur-composition coefficient is \({d\choose k}\gamma_{q,n+k}\), exactly the required shift. This deduction uses Platt’s rigorous height and the general sector theorem separately. The ξ paper states its own numerical corollary only for ξ. [Chasse, Theorems 3.3–3.6](https://people.kth.se/~chasse/LaguerreSector.pdf) · [Griffin et al., Lemmas 5.1–5.2 and Corollary 1.3](https://uva.theopenscholar.com/files/ken-ono/files/jensenadvmathaccepted.pdf)

Platt’s Theorem 7.1 gives \(T\ge10^8/q\) for both conductors. Using only the full critical strip gives the earlier degrees \(625000000000000\) and \(69444444444444\). The following angular estimate improves both. The individual zero ordinates and the authors’ interval-FFT computations were not rerun here. [Platt, Theorem 7.1](https://arxiv.org/pdf/1305.3087)

## An explicit all-shift extension using the zero-free region

For \(\xi\) take \(q=1\), \(T=3{,}000{,}175{,}332{,}800\), and \(R=5.558691\). For the two primitive characters take their conductors \(q=4,12\), \(T=10^8/q\), and \(R=5.60\). With \(t=|\Im s|>T\), the zero-free region and reflection about the critical line give the following inequality at every zero:

\[
 |\Re s-1/2|\le h(t),\qquad h(t)=\frac12-\frac1{R\log(qt)}.
\]

The zeta height is the exact height in Platt–Trudgian's Theorem 1. Kadiri's conductor range \(3\le q\le400000\) includes both characters. [Platt–Trudgian](https://arxiv.org/pdf/2004.09765) · [Mossinghoff–Trudgian–Yang](https://doi.org/10.1007/s40993-023-00498-y) · [Kadiri](https://arxiv.org/abs/math/0510570) · [Platt](https://arxiv.org/pdf/1305.3087)

Write \(L=\log(qt)\). The derivative of \(h(t)/t\) has the sign of \(1/(RL^2)+1/(RL)-1/2\), which is negative here since \(R\ge5\) and \(L>2\). Hence every squared zero \(z=(s-1/2)^2\) is within angle \(\delta=2\arctan(h(T)/T)\) of the negative axis. The verified zeros below and at \(T\) are on that axis. The closed sector is convex. Genus-zero product approximation and Gauss–Lucas put every fixed derivative of the square-variable function in the same sector class, as in the preceding proof. Apply the sector theorem to the degree-\(d\) binomial test. For every shift we obtain every degree through

\[
 D=\left\lfloor\frac1{\sin^2\delta}\right\rfloor
  =\left\lfloor\frac14\left(\frac{T}{h(T)}+\frac{h(T)}{T}\right)^2\right\rfloor .
\]

Thus every \(0\le n<N_f(d)\), including row zero when it is in the prefix, is discharged on paper for \(5\le d\le D\). The exact integer values are in the opening table. For the numerical check, range reduction writes \(x=2^j y\), \(1\le y\le2\); the series for \(2\operatorname{atanh}((y-1)/(y+1))\) has a positive geometric remainder bound. Lower and upper rational evaluations yield the same integer floor for each family. This argument supplies a finite frontier even though its zero-free inequality holds at every height. [Sector theorem](https://doi.org/10.1080/17476933.2011.584250) · [Rational replay](zero_free_sector.py)

## Which shifts can still fail above those degrees

Write \(F_f(z)=\sum_{k\ge0}\gamma_k z^k/k!\) and \(f(w)=F_f(-w^2)\). This even real entire function is transcendental since every coefficient \(\gamma_k\) is positive. Its order is at most one by the theta estimate above (classically one for \(\xi\)). If \(f(w)=0\), then \(s=1/2+iw\) is a completed zero, so \(|\Im w|<1/2\). In the notation of Kim and Lee, \(f_0(z)=F_f(-z)\). Its \(n\)-th derivative has Jensen polynomial \((-1)^n J^{d,n}(-x)\), which preserves the reality of every root. Theorem 1 for even entire functions therefore gives, for each fixed \(\varepsilon>0\), a sufficient shift \(C_{f,\varepsilon}d^{1/2+\varepsilon}\) at all sufficiently large degrees. This concerns the least sufficient shift. The scaffold's noncomputable choice of a tail witness need not itself be minimal. Any indices of its prefix beyond the sharper sufficient shift are already covered by this theorem. [Kim–Lee, Theorem 1](https://arxiv.org/pdf/2105.05386)

For \(\xi\), let \(b(d,n)\) count nonreal zeros with multiplicity. Ono's October 2026 preprint gives at least \(D-C\sqrt{D\log D}\) distinct negative roots of \(J^{D,0}\) for \(D\ge2\). If \(0\le n\le d\), take \(D=d+n\) and differentiate \(n\) times. Rolle gives at least \(d-C\sqrt{(d+n)\log(d+n)}\) distinct negative roots whenever that lower bound is positive. If \(n>d\), use the preceding tail with \(\varepsilon=1/4\) to get \(b(d,n)=0\) for sufficiently large \(d\). Increasing a constant absorbs the remaining finitely many degrees because \(b(d,n)\le d\). This proves

\[
 \sup_{n\ge0}b(d,n)=O(\sqrt{d\log d})\qquad(d\ge2).
\]

In particular the proportion of nonreal zeros tends to zero uniformly across the entire \(\xi\) prefix. The bound permits an outstanding conjugate pair at arbitrarily large degrees. The cited number-field generalization treats a Dedekind zeta-function; its Jensen polynomial differs from that of an individual Dirichlet factor. [Ono, Theorems 1 and 3](https://arxiv.org/html/2610.38870v1)

## Testing a producer of the nodes

For each of the twelve combinations of family and degree 13–16, Python chose the *interior* sites using only the midpoints of the preceding moment bands. It isolated the zeros of the preceding reciprocal polynomial over the rationals and used rational sites inside those isolating intervals. At each site it separately bounded the entire new reciprocal polynomial using all coefficient intervals. The two exterior signs follow from its positive leading and constant coefficients. Only the choices of sites use midpoint coefficients. No assumption about midpoint root locations for the actual coefficients is needed for the final sign test. All twelve tests passed, with relative top-coefficient room from \(1.077\cdot10^{-8}\) to \(5.290\cdot10^{-6}\). This predicts the sites from earlier orders and isolates a potential all-degree producer. It still needs an analytic lower bound on the signed room along an unbounded subsequence. [Python verification](predict_degree_nodes.py) · [Exact rational sites and margins](predicted_degree_nodes.json)

The six existing guard cases remain applicable. The degree-descent proof uses its one-sign symbol. The quadrature proof tests the actual polynomial at all required sites with controlled errors. The finite-height proof places all transformed zeros in a convex sector. Each route supplies evidence beyond a partial Taylor expansion, a sub-Hutchinson ratio, a finite list of minors, or strict positivity of the first Laguerre form. [Guard-by-guard audit](README.md#guard-regressions)

## The exact coefficient interval, including multiple roots

Fix a shift \(n\), a degree \(m\ge2\), and the preceding coefficients. Put \(A_{j,n}(t)=t^jJ^{j,n}(1/t)\), \(P=A_{m-1,n}\), \(B(t)=m\int_0^t P(s)\,ds\), and \(F_c=B+c\). The actual \(A_{m,n}\) is \(F_c\) at \(c=\gamma_{n+m}\). Rolle rules out every extension if \(P\) has a nonreal root. Otherwise all its roots are real, and the *entire* set of admissible real \(c\) is the intersection of the following conditions over its distinct roots \(r\).

| Root of \(P\) | Condition on \(c\) for hyperbolicity of \(F_c\) |
| --- | --- |
| Simple, \(P'(r)<0\) | \(c\ge-B(r)\) |
| Simple, \(P'(r)>0\) | \(c\le-B(r)\) |
| Multiple | \(c=-B(r)\) |

Empty collections of bounds impose no restriction. The intersection can be empty or a single point. With the project's positive coefficients and \(c>0\), every real root is negative.

**Necessity.** If \(F_c\) is real-rooted and \(P(r)=0\) with \(F_c(r)\ne0\), the logarithmic derivative gives \(F_c''(r)/F_c(r)=-\sum_j m_j/(r-\alpha_j)^2<0\), where \(\alpha_j\) and \(m_j\) are its distinct roots and multiplicities. Since \(F_c''=mP'\), such a critical point is simple and has the required sign. Shared roots satisfy the stated conditions directly.

**Sufficiency.** At a shared root of multiplicity \(k\) in \(P\), integration gives multiplicity \(k+1\) in \(F_c\). Every pole of \(F_c/P\) is therefore simple, with residue \(h_r=F_c(r)/P'(r)\le0\). Polynomial division gives \(F_c/P=t+b+\sum_r h_r/(t-r)\) with real \(b\). In the open upper half-plane its imaginary part is \(\Im(t)(1-\sum_r h_r/|t-r|^2)>0\). Thus \(F_c\) has no zeros there. Real coefficients give the same conclusion in the lower half-plane.

If all critical roots are simple, there is also an exact count of the failure:

\[
 b(F_c)=2\,\#\{r:P(r)=0,\ F_c(r)P'(r)>0\}.
\]

The \(m\) monotone intervals between successive critical points, including the two exterior intervals, each contribute a real root when the adjacent extrema have the required signs. A maximum below zero or a minimum above zero eliminates the root in both its adjacent intervals. Such missed extrema cannot be adjacent. A critical point exactly at zero supplies a double root and accounts for both adjacent intervals. This proves the formula with multiplicity. In particular, locating the first missing conjugate pair requires detecting just one wrongly signed extremum. This reasoning uses every critical point of the actual degree.

### Tests on the project coefficients

The exact rational audit brackets each actual critical point in an interval \(I_i=[t_i-h_i,t_i+h_i]\). Opposite signs of \(P\) at both ends hold for every earlier coefficient choice in the recorded bands. The intervals are disjoint, strictly negative, and account for the degree of \(P\). Enclosing \(B(t_i)\) and adding \(m h_i\sup_{I_i}|P|\) bounds the error in \(B(r_i)\). Taking the maximum of the lower cuts and the minimum of the upper cuts yields enclosures for both *optimal* endpoints. Their widths in all twelve row-zero receipts are at most \(10^{-21}\) times the midpoint of the newest coefficient band, after outward display rounding. [Exact-rational verifier](critical_windows.py) · [Endpoints and binding critical indices](critical_windows.json)

At degree 16 the relative rooms below and above the newest coefficient are approximately \(1.077\cdot10^{-8},1.282\cdot10^{-8}\) for \(\xi\), \(1.198\cdot10^{-7},1.365\cdot10^{-7}\) for \(\chi_{-4}\), and \(3.763\cdot10^{-7},3.913\cdot10^{-7}\) for \(\chi_{+12}\). Counting criticals from the most negative, the binding lower cut is number 12 in all three. The binding upper cut is number 11 for \(\xi\) and number 13 for each character. These indices can change even between adjacent degrees. The receipt also tests the same rule at positive shifts \(5\le d,\ 1\le n,\ d+n\le16\). Confidence is 1.00 for the rational implications from the supplied coefficient enclosures. The integration inputs have the external verification status documented in the workbench. [Coefficient inputs and error budget](README.md#external-enclosure-and-reproduction)

There is an independent obstruction to reusing the older marginal bands alone. Take the two alternating corners of the historical thirteen coefficient intervals, appending the tight new intervals at higher orders. At degree 13 the two rational corner polynomials for \(\xi\) each have **9** real roots, and those for \(\chi_{-4}\) each have **11**. Each polynomial is squarefree. A proof that treats the old bounds as independent would have to accept those coefficients. Changing test nodes cannot repair that loss of information. For \(\chi_{+12}\) both degree-13 corners have 13 real roots, consistent with the existing Lean proof; at degree 14 they have only 10 and 8. All 24 corner counts use exact rational real-root isolation. A separate Sturm suite checks the closed criterion at 32 placements, including multiple critical roots, incompatible equalities, and threshold contact. [Replay and corner counts](critical_windows.json)

The degree-13 failures persist with the thirteenth coefficient set to **any value in its new enclosure**, including its unknown exact value. For \(\xi\) the two old corners respectively miss critical indices \(\{8,10\}\) and \(\{7,9\}\). For \(\chi_{-4}\) they miss \(\{8\}\) and \(\{9\}\). This follows by interval-evaluating the entire top band at all twelve critical points of each fixed historical corner. For a Lean certificate built on these marginal bounds, the needed refinement is among earlier moments or their joint constraints. The prior fixed-node audit already supplies a sufficient single earlier refinement at index 8 for \(\chi_{-4}\). [Critical-point receipts](critical_windows.json) · [Earlier-moment refinement audit](reuse_audit.json)

### A family-specific integral for the unresolved sign

At a negative critical address \(t\), put \(b=n+1/2,\ y=u^2/(4|t|)\) and \(Q_j(y)={}_1F_1(-j;b;y)\). The finite Laguerre coefficient formula gives \(A_{j,n}(t)=a_nt^j\int_0^\infty u^{2n}\Phi_f(u)Q_j(y)\,du\). The terminating series satisfies \((m+b-1)Q_m=(m+b-1-y)Q_{m-1}+yQ'_{m-1}\), by coefficient comparison. The \(Q_{m-1}\) integral vanishes at a critical address and \(yQ'_{m-1}=(u/2)\partial_u Q_{m-1}\). Integration by parts yields

\[
 \frac{(m+b-1)A_{m,n}(t)}{a_nt^m}
 =-\int_0^\infty u^{2n}\left(y\Phi_f(u)+\frac u2\Phi_f'(u)\right)Q_{m-1}(y)\,du .
\]

At zero the boundary term contains \(u^{2n+1}\); at infinity the theta kernel and its derivative decay faster than any polynomial. This identity expresses the test at each critical point through one signed integral of the actual kernel. A cofinal proof still requires the prescribed signs, including simultaneous equalities at any repeated critical roots. The numerical tests locate the binding sites on their finite degree range. Establishing the signs uniformly remains open.

## An exact test of extrapolation from earlier rows

There is a positive-moment example in which **every** positive shift is hyperbolic in **every** degree, the first sixteen row-zero degrees pass, and row zero fails at degree 17. This tests whether the project’s finite successes and its tail could suffice on their own. Use the comparison measure \((1/2+1/25)\delta_0+(1/2)\delta_2\) on the closed half-line with \(u^0=1\). Its normalized entire series and its row-zero polynomial are
\[
 F(z)=\cosh^2(\sqrt z)+1/25,\qquad
 J^{d,0}(x)=\tfrac12+\tfrac1{25}
   +\tfrac12\sum_{k=0}^d{d\choose k}\frac{4^k k!}{(2k)!}x^k.
\]
For each positive shift the atom at zero drops out. The remaining polynomial is a positive multiple of \(L_d^{(n-1/2)}(-x)\) by the finite Laguerre coefficient formula, so it has \(d\) distinct negative roots for every \(d\ge1\). For row zero, exact rational Sturm counts give \(d\) negative roots at each degree through 16 and precisely 15 at degree 17. The degree-17 polynomial is squarefree and has positive coefficients, leaving one nonreal conjugate pair. The comparison measure has an atom at zero and differs from all three project kernels. It isolates the need for a family-specific margin even when all positively shifted rows are supplied. [Exact Sturm verification](predict_degree_nodes.py)

## What an absolute bound on the number of missing real roots would prove

For any of the three square-variable entire functions and any fixed shift \(n\), write \(\nu_n\) for the number of nonreal zeros of \(F_f^{(n)}\), with multiplicity and with infinity allowed. Then

\[
 b(d,n)\ \text{is nondecreasing in }d,\qquad
 \sup_{d\ge1}b(d,n)=\nu_n .
\]

For monotonicity differentiate \(A_{d+1,n}\) and use Rolle, retaining multiplicities. For the lower bound on the supremum, \(J^{d,n}(z/d)\) converges locally uniformly to \(F_f^{(n)}(z)\). This follows by dominated convergence on each disk from \({d\choose k}/d^k\le1/k!\). Take disjoint disks around any finite selection of nonreal zeros, away from the real axis, and apply Rouché. This also proves the assertion when \(\nu_n=\infty\).

For the opposite bound when \(\nu_n=K<\infty\), the derivative has order less than one and nonzero constant. Its real zeros are negative by positivity of the coefficients. Its genus-zero product is a nonzero constant times a degree-\(K\) polynomial \(Q\) times factors \(1+\lambda z\) with \(\lambda>0\). In reciprocal coordinates the Jensen polynomial equals \(F_f^{(n)}(D)t^d\), \(D=\partial_t\). The polynomial \(Q(D)t^d\) has at most \(K\) nonreal roots since \(t^{d-K}\) divides it when \(d\ge K\). A factor \(1+\lambda D\) cannot reduce the number of real roots counted with multiplicity. Indeed \(p+\lambda p'\) retains one less copy of every distinct real root, has a root in each intervening gap by Rolle applied to \(e^{t/\lambda}p(t)\), and has one more strictly before the leftmost real root because \(1+\lambda p'/p\) goes from 1 to negative infinity there. When \(p\) has no real zeros the bound is immediate. Apply this to finite products and take coefficientwise limits at fixed degree. Rouché preserves the upper bound on nonreal roots. In particular, finite \(\nu_n\) forces eventual equality \(b(d,n)=\nu_n\).

For a concrete check take \(F(z)=(1+z^2)\cosh(\sqrt z)\). It has positive coefficients, order \(1/2\), and exactly the two nonreal zeros \(i,-i\). Its degree-two Jensen polynomial \(1+x+25x^2/12\) already has a negative discriminant. The preceding proof gives **exactly two nonreal roots in every degree \(d\ge2\)**. The other \(d-2\) roots are even distinct. To see this, remove \(d\) of the real linear factors of the genus-zero product, apply the remaining product to \(t^d\), and then restore those \(d\) factors. The preceding bound for the initial polynomial gives at most two nonreal roots. The final count is two, so there is equality in the Rolle count at every restoration. Each fresh real root in a gap or to the left is therefore simple; any inherited repeated root drops one multiplicity at each step. After \(d\) restorations no multiplicity can remain above one. Exact Sturm counts independently verify degrees 2 through 16. This example tests the implication from a near-full count of distinct roots even when the absolute deficit is at most two. [Sturm and Laguerre recurrence controls](critical_windows.py)

## Reproduction

The two added proof modules and the panel-sum module build against stable Lean 4.36.0 in the independent project described in the [workbench instructions](README.md#external-enclosure-and-reproduction). The height and panel verifier reconstructs every leaf and tests the rational height squares. The predictive verifier independently replays the rational interior signs and the perturbation test.

```sh
python -B verify_height_and_panels.py
python -B predict_degree_nodes.py --check
python -B critical_windows.py --check
python -I -B zero_free_sector.py
```

The 2026-11-27 verification build completed all 7,997 jobs with warnings treated as errors. All three new objects passed standalone kernel replay. Across the five workbench modules, all 35 public theorem axiom reports are contained in the project’s permitted set, each module has fewer than 900 lines and all use `autoImplicit false`. The existing two Python receipts, the twelve predicted-node cases, the perturbation example and the height/panel checks all reproduced.

The subsequent sector and critical-point extension added Python and paper proofs. Its replay checks 3 sector floors, 12 row-zero and 198 positively shifted coefficient windows, 24 historical corner polynomials, 32 boundary cases, 68 terminating-polynomial recurrences and 15 degree rows of the persistent-pair example. The proof of the unrestricted row-zero claim still has verification coverage 0.00. The analytic estimates and exact endpoint criterion in this extension have no new Lean declaration.

The degree-13 conductor-four extension completed all 7,998 build jobs. Standalone Lean replay passed for both new objects. Python reproduced the scalar Simpson panel leaves and all fourteen degree-13 signs. A separate quadrature replay regenerated 49 normalized moment intervals for each of the three families. The rational verifier passed 17 nested-circle tests covering every integer degree from 13 onward and two additional fixed-circle degree-tail tests. It checked the winding count independently at both endpoints of each continuous deformation and used Sturm counts at the degree-13 endpoint. These computations and their error bounds are recorded in the [disk proof](Uniform_disk_proof.md). The unrestricted §5(1) assertion remains open.

## Tier A · An explicit sufficient shift at every degree

Put \(F(z)=\int_0^\infty\Phi(u)\cosh(u\sqrt z)\,du\) in each project's normalization. For \(n\ge 10^6\), set \(U=(3/4)\log n\). The following two inequalities suffice for **all** \(J^{d,n}\) with \(1\le d\le D\) to be hyperbolic:
\[
    \sqrt D\,U^2\le3n,\qquad 4DU^2\le n(n-1).
\]
Both conditions persist at every larger shift, since the logarithmic powers divided by the indicated powers of \(n\) decrease. This gives an effective sufficient shift of order \(O(\sqrt D\log^2(2+D))\), including an executable test of its constants. It applies to the actual completed functions in the scaffold.

**Location and differential kernel.** Completed zeros give the parabolic constraint \(|z|+\Re z\le1/2\) in the squared variable. This region is convex, so finite genus-zero products, Gauss–Lucas, local uniform derivative convergence and Hurwitz put all zeros of \(F^{(n)}\) in the same region. There \(|\Re\sqrt z|\le1/2\) and \(|\Im z|^2\le |z|\). Termwise differentiation of the convergent cosh series gives
\[
  F^{(n)}(z)=\frac{n!}{(2n)!}\int_0^\infty u^{2n}\Phi(u)
        K_n(z,u)\,du,\qquad
  K_n={}_0F_1(;n+1/2;zu^2/4).
\]
The tail and the compact-parameter differentiation follow from the theta-kernel decay. The normalized Poisson representation writes \(K_n\) as an average of \(\exp(vu\sqrt z)\) on \([-1,1]\) with weight proportional to \((1-v^2)^{n-1}\); hence \(|K_n|\le e^{u/2}\) throughout this parabola. [Bessel integral, DLMF §10.9](https://dlmf.nist.gov/10.9) · [Project theta normalization](PrefixScaffold.lean)

**A sign in the full two-dimensional region.** Write \(j_k\) for the positive Bessel zeros of order \(n-1/2\). The normalized Bessel product gives \(K_n=\prod_{k\ge1}(1+zu^2/j_k^2)\) and coefficient comparison gives \(\sum j_k^{-2}=1/(4n+2)\). Also \(j_1>\sqrt{n(n-1)}\). Indeed \(v(x)=\sqrt{x}J_{n-1/2}(x)\) starts positive and increasing and satisfies \(v''=(n(n-1)/x^2-1)v\), which precludes its first zero on that initial interval. For \(|z|\le D,\ u\le U\), each perturbation of 1 has modulus at most \(1/4\). The absolute sum of the factor arguments is at most
\[
    \frac43|\Im z|\,u^2\sum j_k^{-2}\le
    \frac{\sqrt D\,U^2}{3(n+1/2)}<1 .
\]
Thus \(\Re K_n>0\) throughout the head. On \(1\le u\le2\), the lower log-modulus bound is \(-\frac43 D u^2/(4n+2)\ge -n\), using \(D\le n(n-1)/(4U^2)\) and \(U>1\). Hence \(\Re K_n\ge e^{-n}/2\) on this fixed subinterval. [Bessel product, DLMF (10.21.15)](https://dlmf.nist.gov/10.21.E15)

**Uniform signed error budget.** On \(u\ge0\) all three \(\Phi\) are positive, and on \([1,2]\) all exceed \(e^{-220}\). In the zeta kernel \(x=\pi m^2e^{2u}\ge\pi\) makes \(4x^2-6x>0\); on the subinterval its first source has \(x<220\). In the two character kernels write \(r=\pi e^{2u}/12\ge1/4\). Relative to the first term, the absolute character tails are bounded by \(\sum_{m\ge3}m e^{-3(m^2-1)/4}\) for conductor 4 and \(\sum_{m\ge5}e^{-(m^2-1)/4}\) for conductor 12. In each case the first term is below \(1/4\) and successive terms have ratio below \(1/2\). The positive head therefore contributes at least \(e^{-220-n}/2\) before the common normalization. On \(u\ge U\), use \(|\Phi(u)|\le2^{20}e^{2u}\exp(-e^{2u}/8)\). Here \(e^{2u}/8\ge(2n+4)u+3n\): at \(U\) use \(\sqrt n/8\ge3\log n+3\) for \(n\ge10^6\), and the derivative of the left side dominates thereafter. Since \(u^{2n}\le e^{2nu}\), the entire omitted tail has modulus below \(2^{20}e^{-3n}\). This is strictly less than the head lower bound. The real part of the complete integral is consequently positive everywhere in the intersection of the disk and parabola. [Theta tail derivation](README.md#external-enclosure-and-reproduction)

Every zero of the derivative therefore has \(|z|>D\) and \((\Im z)^2/|z|^2<1/D\). The genus-zero product of the derivative, truncated in conjugate pairs, now satisfies the polynomial differential-operator sector theorem. Taking its fixed-degree limit proves the claim, including equality in either displayed sufficient shift condition. The positive coefficient at zero excludes an identically zero limit. [Kim–Lee, Theorem 3](https://arxiv.org/pdf/2105.05386)

## Tier C · Enlarged complete prefixes

Use the matched row-zero ceiling \(D\) and take the first integer \(n_*\ge10^6\) passing the two rationally enclosed conditions above. Large shifts \(n\ge n_*\) work for every degree through \(D\). For \(n<n_*\), degree descent from row zero works when \(d+n\le D\). Together these certify the *whole* prefix, including row zero, for every \(5\le d\le D-n_*+1\).

| Family | Row-zero ceiling \(D\) | \(n_*\) at the ceiling | All-shift degree ceiling |
| --- | ---: | ---: | ---: |
| \(\xi\) | 9,230,808,785,029,417,482,910,304 | 663,525,796,887,077 | 9,230,808,784,365,891,686,023,228 |
| \(\chi_{-4}\) | 649,962,823,439,741 | 2,213,294,266 | 649,960,610,145,476 |
| \(\chi_{+12}\) | 72,218,460,852,352 | 656,813,372 | 72,217,804,038,981 |

The verifier checks both \(n_*\) and \(n_*-1\) against rational logarithm enclosures, using the squared phase test to avoid rounding a square root. The proof uses classical Bessel and zero-counting theorems, together with the earlier sector inputs. No raw high-shift moment or zero-height computation is assumed to have been replayed. Confidence is 0.97 for the analytic deduction and 1.00 for the integer and rational comparisons. For unbounded \(d\) the large-shift theorem continues to apply, and some indices below its explicit cutoff still require proof. [Matched factor proof](Uniform_disk_proof.md#tier-a--matched-real-and-conjugate-factors-in-a-whole-jensen-row) · [Python verification](matched_zero_factors.py)

## Polynomial disk comparison for the remaining prefixes

The normalized falling-weight transform gives one common boundary for every partial restoration at starting degree \(O_f(Y\log^4(2+Y))\) on a physical radius \(Y\). The real factors need no spacing assumption. Joining this bound to the verified-height sector range gives all-degree reality in the three explicit row-zero disks. The following argument extends those disks to all shifts, including the indices below the effective high-shift threshold. Every row still requires control of its outer roots to conclude hyperbolicity. Verification coverage is 0.98 for the analytic comparison, 1.00 for exact rational controls, and 0.00 for the unrestricted claim. [Proof, limitation and replay](Uniform_disk_proof.md#tier-a--polynomial-starting-degrees-for-growing-jensen-disks)

## Tier A · The same disks for every shift

Write \(H_{d,n}(z)=J^{d,n}(z/d)=H_d[F^{(n)}](z)\). For each family the three radii in the [polynomial starting-degree table](Uniform_disk_proof.md#tier-c--three-unconditional-all-degree-disks) have the following stronger conclusion. For **every** \(d\ge1\) and **every** \(n\ge0\), every zero of \(H_{d,n}\) in the stated closed disk is real and negative.

**One growth bound for all shifts.** Degree two is already hyperbolic for every shift by the baseline sector range. Its discriminant gives \(\gamma_{j+1}^2\ge\gamma_j\gamma_{j+2}\). All coefficients are positive. Multiplying the corresponding ratio inequalities at indices \(n+j\) and \(j\) gives \(\gamma_{n+k}/\gamma_n\le\gamma_k/\gamma_0\). Hence
\[
 F^{(n)}(8Y)/F^{(n)}(0)\le F(8Y)/F(0) .
\]
Every derivative has order less than one, positive constant and a genus-zero product. The convex cone \(-\Re z\ge|z|/2\) and convex parabola \(|z|+\Re z\le1/2\) persist under differentiation by Gauss–Lucas on finite products and compact convergence. The same integer \(A(Y)\) therefore works in every shifted comparison.

**Inward movement under differentiation.** For a real genus-zero product \(G\), a nonreal zero of \(G'\) lies in a closed disk \(|z-a|\le|b|\) from some conjugate pair \(a\pm ib\) of \(G\). An inherited multiple zero lies on its own disk. Otherwise take \(y=\Im z>0\) and use the absolutely convergent logarithmic derivative. Each real zero contributes strictly negative imaginary part. A conjugate pair contributes
\[
 -\frac{2y((\Re z-a)^2+y^2-b^2)}{|z-a-ib|^2|z-a+ib|^2}.
\]
Outside all closed disks every contribution is strictly negative, which precludes \(G'(z)=0\). Conjugation covers the lower half-plane. The nonconstant derivatives here have zeros, since an order-less-than-one entire function with no zeros is constant.

For a zero with \(a=-u\), the parabola gives \(b^2\le u+1/4\). Write \(h=\sqrt{u+1/4}\). At a derivative zero in its disk the new height satisfies \((h')^2\ge h^2-h\ge(h-1)^2\) for \(h\ge1\). A nonreal zero of the original completion has \(u=t^2-\alpha^2\) with \(|\alpha|\le1/2\) and \(|t|>T\), giving \(h>T\). Induction therefore keeps every nonreal zero of \(F^{(n)}\) at \(h\ge T-n\) as long as the preceding heights exceed one. This bound follows nonreal zeros through their possible parents. Real zeros can interlace freely.

**Joining the two estimates.** Take \(N=\lfloor T/2\rfloor\). For \(n<N\), the test \((T-N)^2>2Y+1/4\) puts every nonreal derivative zero outside \(|z|<2Y\). For \(n\ge N\), the Bessel estimate above gives zero-freeness of \(F^{(n)}\) throughout that disk when \(N\ge10^6\), \(\sqrt{2Y}\,U^2\le3N\), and \(8YU^2\le N(N-1)\), with \(U=(3/4)\log N\). These conditions persist at larger shifts. Below \(A(Y)\) the known sector range covers all shifts because \(A(Y)\le D_0(T)\). From \(A(Y)\) onward the relative comparison and restoration apply to \(F^{(n)}\). In the high-shift case the comparison alone gives **zero** Jensen roots inside \(|z|\le Y\), since the larger disk contains no generating-function zero. For the smaller shifts the enclosed Jensen roots are simple and negative at these degrees.

There is also an unconditional growing-window consequence. For each family choose \(Y=c_f d/\log^4(2+d)\) with \(c_f>0\) sufficiently small. Then \(d\ge A(Y)\) for all large \(d\). The Bessel input on \(2Y\) requires only \(n\ge C_f\sqrt d\) for a sufficiently large fixed \(C_f\), since \(\sqrt Y\log^2(2+Y)=O(\sqrt d)\). In this range every shifted row is zero-free in that growing disk, without a zero-height hypothesis at growing heights. The row-zero and small-shift cases continue to require information on the remaining physical zeros. The finite table's larger, full-height radius and its associated degree apply to row zero.

**Tier C checks.** The three transition shifts are 1,500,000,000,000, 12,500,000 and 4,166,666 for \(\xi,\chi_{-4},\chi_{+12}\). The replay checks the joining inequalities at the three actual radii and transition shifts. It checks the conjugate-pair imaginary-part identity symbolically and tests a new derivative pair and an inherited pair on the boundary. It uses the rational logarithm enclosure from the sector verifier and the existing analytic Bessel head/tail budget. No new numerical quadrature is used. Confidence is **1.00** for the endpoint comparisons, **0.97** for the analytic all-shift conclusion including the earlier Bessel argument, and **0.00** for unrestricted hyperbolicity. [Bessel proof and explicit error budget](#tier-a--an-explicit-sufficient-shift-at-every-degree) · [Exact replay](growing_disk_controls.py)

## Tier A · Whole rows from concentration of the Bessel phase

For each of the three actual families, let \(n\ge10^6\), \(U=\tfrac12\log(32n\log n)\) and \(r=1-n^{-1/8}\). The single sufficient test
\[
                    D U^2\le r n(n-1)                                      \tag{1}
\]
puts **every** zero of \(F^{(n)}\) outside the closed disk of radius \(D\). Consequently every \(J^{d,n}\) for \(1\le d\le D\) is hyperbolic. The condition persists at larger shifts. In particular for each \(\epsilon>0\), all sufficiently large degrees \(d\) have complete real-rooted rows for **all** \(n\ge (1/4+\epsilon)\sqrt d\log d\). This bounds the size of the finite prefix still requiring a producer at unbounded degrees.

**Source envelopes.** Write \(a=\pi/q\) with \(q=1,4,12\) respectively. For a positive family constant \(c\), set \(H(u)=c\exp(\lambda u-ae^{2u})\) with \(\lambda=9/2,3/2,1/2\) respectively. Then \(1/2\le\Phi(u)/H(u)\le2\) on \(u\ge0\). For \(\xi\) take the leading \(4x^2\) in the unit source at \(x=\pi e^{2u}\), including its prefactor. The correction gives \(1-3/(2x)\ge1/2\), and the remaining positive sources contribute at most \(\sum_{m\ge2} m^4 e^{-3(m^2-1)}<1\). For either character take its entire unit source for \(H\). The absolute relative tails are at most \(\sum_{m\ge3}m e^{-3(m^2-1)/4}\) and \(\sum_{m\ge5}e^{-(m^2-1)/4}\) respectively. Each starts below \(1/4\) and falls by a factor below \(1/2\). These comparisons bound the signed contribution at its original physical address \(m=At+r_{\rm slot}=p u_{\rm cof}+{\rm rem}\). For any anchored disjoint grouping one can first sum the frozen prefix and then sum the tails. Each Gaussian keeps its own \(m^2\), character and parity prefactor in that grouping. [Time-zero kernels](moment_certificates.py) · [Earlier source bounds](#tier-a--an-explicit-sufficient-shift-at-every-degree)

**Curvature at a candidate zero.** Restrict to the inherited parabola, so \(\Re z\le1/2-|z|\) and \(|\Im z|\le\sqrt{|z|}\). On \(|z|\le4n^{1/4}\) the earlier absolute-phase bound already applies. Indeed \(((3/4)\log n)^2\le\sqrt n\) for \(n\ge10^6\), as follows at the initial endpoint and by logarithmic differentiation thereafter. Now assume \(4n^{1/4}<|z|\le D\). For \(u\in[0,U]\) write \(w=z u^2/j_k^2\) for one Bessel-product perturbation and \(v=w/(1+w)\). The bound \(j_1^2>n(n-1)\) gives \(|w|\le r\). With \(\delta=n^{-1/8}\), the lower bound on \(|z|\) gives
\[
 (-\Re z-|\Im z|)/|z|\ \ge\ 1-\delta^2/8-\delta/2\ \ge\ r.
\]
Hence \(\Re w+|w|^2\le-|\Im w|\) and \(\Re v\le-|\Im v|\). The exact curvature formula
\[
  u^2(\log|1+w|)''=2\Re(v-2v^2)\le0
\]
shows that every product factor contributes concave log modulus. Sums of these derivatives converge on the head by \(\sum j_k^{-2}=1/(4n+2)\) and \(|1+w|\ge1-r\). [Bessel product](https://dlmf.nist.gov/10.21.E15)

**Recentering the phase.** Let \(g(u)=u^{2n}H(u)|K_n(z,u)|\) on \((0,U)\). Its negative log has second derivative at least \(2n/U^2\). With \(m=\int ug/\int g\), integration by parts gives
\[
  \frac{2n}{U^2}\operatorname{Var}_g(u)
  \le \mathbb E_g[(u-m)(-\log g)'(u)]
  =1-\frac{[(u-m)g(u)]_0^U}{\int_0^U g}\le1 .
\]
The first inequality uses the curvature and \(\mathbb E_g(u-m)=0\). The endpoint at zero vanishes. Under the physical weight \(u^{2n}\Phi|K_n|\), the second moment about this *same* center is at most four times the model variance by the source envelopes. A continuous phase \(\theta(u)\) of \(K_n\) has derivative
\[
    \theta'(u)=2u\Im z\sum_k\frac{j_k^{-2}}{|1+zu^2/j_k^2|^2},\qquad
    |\theta'|\le \frac{U\sqrt D}{2n(1-r)^2}.
\]
Rotate the integral by \(e^{-i\theta(m)}\). Using \(\cos t\ge1-t^2/2\), the fractional loss of real head mass is at most
\[
       \frac{D U^4}{4 n^3(1-r)^4}\le\frac{U^2}{4\sqrt n}\le\frac14.
\]
Here \(U\le(3/4)\log n\) since \(32\log n\le\sqrt n\) at these shifts. The phase at \(m\) itself can be large. The variance estimate controls the part of its variation that contributes to the integral.

On \([1,2]\) each perturbation has modulus at most \(4/U^2\le1/4\), so the Bessel product has modulus at least \(e^{-n}\) there using the earlier log-modulus estimate. The rotated head is at least \((3/4)e^{-220-n}\). On \(u\ge U\), the original Poisson bound gives \(|K_n|\le e^{u/2}\); also \(e^{2u}/8\ge (2n+4)u+3n\). The latter holds at \(U\) since \(e^{2U}/8=4n\log n\), and persists by the derivative inequality. Thus the absolute tail is at most \(2^{20}e^{-3n}\), strictly below the rotated head. This excludes a derivative zero. At every remaining zero \(\rho\), the parabolic angle obeys \((\Im\rho)^2/|\rho|^2<1/D\). The existing conjugate-factor differential-operator theorem, followed by fixed-degree genus-zero product convergence, gives the whole-row conclusion. Finally \(nU'(n)=(1+1/\log n)/2<U(n)\), so \(U^2/[n(n-1)]\) decreases and the right-hand fraction \(r\) increases. Substitution of \(n\sim(1/4+\epsilon)\sqrt d\log d\) in (1) proves the asserted asymptotic. [Finite-degree sector theorem, Theorem 3](https://arxiv.org/pdf/2105.05386)

## Tier A · Location of the first derivative zero

Let \(r_n=\min\{|\rho|:F^{(n)}(\rho)=0\}\). For each family the zero-exclusion mechanism above has an asymptotically sharp radius:
\[
                       r_n\sim 4n^2/(\log n)^2 .                           \tag{2}
\]
For the lower bound use (1) with \(D= r n(n-1)/U^2\) in its analytic disk statement. For the upper bound, set \(s_n=\gamma_{n+1}/\gamma_n\). The exact moment ratio is \(s_n=M_{n+1}/[(4n+2)M_n]\), with \(M_n=\int u^{2n}\Phi(u)\,du\). The source envelopes imply \(M_{n+1}/M_n\sim(\log n)^2/4\). In detail, for fixed \(0<\eta<1/2\), the mass below \((1/2-\eta)\log n\) is exponentially small relative to the mass on \([b,b+1]\) with \(b=(1/2-\eta/2)\log n\). The former is at most a constant times \(((1/2-\eta)\log n)^{2n+1}\), and the latter is at least \(c b^{2n}\exp(-a e^2 n^{1-\eta})\). The same comparison bounds the low part of the next moment after division by \((\log n)^2M_n\). Above \((1/2+\eta)\log n\) the tail of either moment is \(O(e^{-3n})\) by exponential dominance at that endpoint and thereafter. On the remaining interval \(u^2/(\log n)^2\) is between \((1/2\pm\eta)^2\). Let \(\eta\downarrow0\). In particular \(s_n\sim(\log n)^2/(16n)\).

Put \(R_n=16n^2/(\log n)^2\), \(G_n(w)=F^{(n)}(R_n w)/\gamma_n\). At \(x>0\) the ratio of consecutive positive Taylor terms of \(G_n(x)\) is \(R_n x s_{n+k}/(k+1)\). For \(k/n\to t>0\) this tends to \(x/[t(1+t)]\). The term ratios decrease in \(k\) since all degree-two rows are hyperbolic and hence \(s_j\) decreases. Let \(t_x=(\sqrt{1+4x}-1)/2\). The positive Taylor weights normalized by their sum have mean index \(nt_x+o(n)\). To see this, fix \(0<\epsilon<t_x\). At \(k/n=t_x-\epsilon/2+o(1)\) the ratio exceeds a fixed constant greater than one. At \(t_x+\epsilon/2+o(1)\) it is at most a fixed constant less than one. Monotonicity gives two geometric tails outside \([n(t_x-\epsilon),n(t_x+\epsilon)]\), each exponentially small relative to an interior term. For the upper first moment the convergent geometric first-moment sum introduces only an \(O(n)\) factor. Consequently \(xG'_n(x)/(nG_n(x))\to t_x\).

If \(r_n/R_n\ge a>1/4\) on a subsequence, the analytic logarithmic derivatives \(h_n=G'_n/(nG_n)\) are locally bounded on \(|w|<a\). Indeed the negative cone of the zeros gives \(\sum_{\rho}|\rho|^{-1}\le2s_n\) by the genus-zero product. Thus \(|h_n(w)|\le 2R_n s_n/[n(1-|w|/a)]\). Take a subsequential analytic limit on this disk. Its positive-axis values force \(w h(w)^2+h(w)=1\) by the identity theorem. This would give \((1+2wh(w))^2=1+4w\) across \(-1/4\), where the right-hand side has a simple zero. The contradiction proves \(\limsup r_n/R_n\le1/4\), giving (2).

**Tier B · What the edge tells us.** The least shift from which every later derivative avoids the full closed disk of radius \(d\) is asymptotic to \(\tfrac14\sqrt d\log d\). This follows by bracketing (2) with arbitrarily close constant multiples and using the eventual monotonicity of \(n^2/\log^2 n\). The first zero could be real. Whole-row hyperbolicity at earlier shifts therefore remains possible, and requires information about angles or signed extrema in the occupied part of the disk. In particular (2) gives no sign for the final row-zero critical pair. Verification confidence is **0.97** for these two analytic arguments on paper and **0.00** for unrestricted hyperbolicity at all degrees and shifts. These are verification-coverage scores.

## Tier A · Counting possible nonreal source pairs at the edge

The same argument identifies a limiting count on every physical annulus. Keep \(R_n=16n^2/(\log n)^2\). For fixed \(0<a<b<\infty\), count with multiplicities. Then
\[
 \frac1n\#\{\rho:F^{(n)}(\rho)=0,\quad aR_n\le |\rho|\le bR_n\}
 \ \longrightarrow\ \int_a^b \frac{\sqrt{(4x-1)_+}}{2\pi x}\,dx .       \tag{3}
\]

To see the physical count, put \(y_\rho=-R_n/\rho\) and \(t_\rho=\Re y_\rho\). The positive measure \(\mu_n=n^{-1}\sum_\rho t_\rho\delta_{t_\rho}\) has total mass \(R_n s_n/n\to1\) and support in a fixed compact interval by (2). The inherited parabola gives \(|\Im y_\rho|/|y_\rho|\le 1/\sqrt{r_n}\), uniformly over the entire product. At real \(w>0\) the difference between \(h_n(w)\) and \(\int(1+wt)^{-1}d\mu_n(t)\) tends to zero. Each summand differs by at most \(|y_\rho-t_\rho|/n\), since both factors in its difference denominator have modulus at least one. The sum is bounded by \(2R_ns_n/(n\sqrt{r_n})\). Thus every weak subsequential limit has transform \((\sqrt{1+4w}-1)/(2w)\). On compact support this determines all moments by expansion about zero and hence determines the measure. Its density on \(0<t<4\) is \(\sqrt{(4-t)/t}/(2\pi)\). Substitution \(t=4v\) in the beta integral gives moments \(\binom{2k}{k}/(k+1)\), precisely the Catalan coefficients of the transform at \(-w\). Both endpoint atoms have mass zero. On a compact annulus away from zero, divide the measure by \(t\) to count individual zeros. Since \(t_\rho/|y_\rho|\to1\) uniformly and the limiting measure has no atoms, transforming by \(x=1/|y_\rho|\) gives (3).

For a target Jensen degree \(d_n/R_n\to1/4\), at most **\(o(n)\) conjugate source pairs** can violate the sector test. A violating pair must have \(|\rho|\le d_n\). Equation (2) excludes smaller fixed scaled radii below the edge and (3) makes the normalized count in a shrinking edge interval tend to zero. More generally, at fixed \(d_n/R_n\to1/4+\delta\), \(\delta>0\), the limsup of the violating-pair count divided by \(n\) is at most half the integral of (3) from \(1/4\) to \(1/4+\delta\). As \(\delta\downarrow0\) this upper bound is asymptotic to \(4\delta^{3/2}/(3\pi)\). A failure of a shifted Jensen row also requires an original off-line zero: the derivative-disk parent argument gives an ordinate of absolute value at most \(n+\sqrt{d_n+1/4}\) when tracing such a pair, or already a parent of smaller height if the unit-height induction terminates. More explicitly, a parent height satisfies \(h\le h'+1\) whenever \(h\ge1\), and the bound holds trivially for \(h<1\). The original ordinate is at most its height.

**Tier B scope.** Equation (3) counts source zeros of the actual derivative, including real ones. An upper bound on the number of possible unsafe source pairs can feed the matched-factor test. It still requires eligible real donors at the correct rates for every actual failing pair. The density alone supplies neither those donors nor a count of nonreal zeros of a Jensen polynomial. The coefficient \(4/(3\pi)\) concerns the successive limits at fixed \(\delta\) then \(\delta\downarrow0\). No uniform finite error for shrinking \(\delta\) is claimed. Confidence is **0.97** for the paper derivation.

## Tier C · Updated prefix ceilings and independent checks

| Family | First shift passing (1) at the matched row-zero ceiling | Degrees with every shift covered through | Additional complete degrees |
|---|---:|---:|---:|
| \(\xi\) | 59,256,633,559,123 | 9,230,808,784,970,160,849,351,182 | 604,269,163,327,954 |
| \(\chi_{-4}\) | 348,088,095 | 649,962,475,351,647 | 1,865,206,171 |
| \(\chi_{+12}\) | 111,507,116 | 72,218,349,345,237 | 545,306,256 |

These are joint all-shift ceilings. At the previously obtained row-zero ceiling \(D\), (1) handles \(n\ge n_*\) and the known triangle handles \(d+n\le D\). This covers all shifts through degree \(D-n_*+1\). The verifier brackets the nested logarithms using the rational atanh remainder from the sector verifier, rounds outward on a \(10^{32}\) grid, and tests the nonnegative slack by its eighth power. Bisection checks the passing integer and the preceding failing integer for this sufficient test. No floating quadrature enters these new calculations.

The symbolic controls check the real curvature and phase derivative. A separate single-source Bessel control encloses actual changes of sign of \({}_0F_1(;n+1/2;n^2 w)\) between \(w=-1/4\) and respectively \(-1/2,-1/3,-7/25\) for \(n=16,64,256\). The error on each sign is at most the first omitted decreasing alternating term. Three positive-axis means are enclosed independently using geometric mass and first-moment tails. Twenty rational beta moments are checked against the convolution recurrence and central binomial formula. These controls test the analytic mechanism. The family application uses the physical source envelopes above. Confidence is **1.00** for the exact rational and symbolic checks, **0.97** for the analytic deduction using the cited inputs, and **0.00** for unrestricted closure.

~~~sh
~/VirtualFiles/venv/bin/python3 -B matched_zero_factors.py
~~~

## Tier B · A smooth positive kernel preserving every positive shift

For any prescribed finite degree \(D\) and verified-height cutoff \(T\), there is an **even, strictly positive smooth density** on the real line whose square-variable transform has the following properties. Every \(J^{d,n}\) with \(n\ge1\) is hyperbolic at every degree. Row zero is hyperbolic through \(D\) and has exactly two nonreal roots at every sufficiently large degree. The two nonreal source zeros can be placed above \(T\) in the original spectral height and inside the critical-strip parabola. The density has the same double-exponential tail class used in the phase-concentration proof. This strengthens the preceding comparison with an atom at zero.

Start with \(\Psi(u)=\exp(-\cosh(2u))\) and \(H(z)=\int_0^\infty\Psi(u)\cosh(u\sqrt z)\,du=K_{\sqrt z/2}(1)/2\), using the modified Bessel function in this paragraph. All zeros of \(H\) are negative real. In fact, if \(K_\nu(1)=0\), then \(g(t)=K_\nu(e^t)\) solves \(-g''+e^{2t}g=-\nu^2g\) with \(g(0)=0\). The integral representation and its derivative give rapid decay at infinity, and the decaying solution is nontrivial by the large-positive-argument asymptotic. Integration against \(\bar g\) shows \(-\nu^2>0\). Also \(H(0)>0\). The elementary bound by \(\int\exp(-e^{2u}/2+u\sqrt{|z|})\,du\) gives order at most \(1/2\) by the gamma integral and Stirling. Thus its zero product has genus zero. [Modified Bessel integral](https://dlmf.nist.gov/10.32.E9) · [Differential equation](https://dlmf.nist.gov/10.25.E1) · [Large-argument expansion](https://dlmf.nist.gov/10.40.E2)

Choose \(R>\max(1024,D,T^2+1)\) with \(H(-R)\ne0\). For small \(0<e<1\) let
\[
 Q(z)=\frac{(z+R)^2+e^2}{R^2+e^2}=1+b_1z+b_2z^2,\qquad H_e=QH .
\]
The added pair has arguments within the degree-\(D\) sector around the negative axis, since \(D e^2<R^2+e^2\). Its square roots have imaginary parts of magnitude greater than \(\sqrt R\), and \(|-R+ie|-R=e^2/(\sqrt{R^2+e^2}+R)<1/2\). The sector theorem gives every row-zero degree through \(D\).

Choose a zero-free neighborhood of \(-R\) for \(H\) and bound \(|H'/H|\le M\) on a smaller closed disk. Take \(e\) less than its radius and \(eM<1\). By the [conjugate-disk logarithmic-derivative identity](#tier-a--the-same-disks-for-every-shift), every possible nonreal zero of \(H_e'\) lies in \(|z+R|\le e\). There its zero equation, with \(v=z+R\), is \(2v+(v^2+e^2)H'/H=0\). On \(|v|=e\) the second term has modulus strictly less than \(2e\). Exactly one derivative zero lies inside, so it is real by conjugation. The whole derivative therefore has only real zeros, all negative by coefficient positivity. Its genus-zero product and differentiation give real-rooted Jensen polynomials for all positive shifts. At row zero local Jensen convergence detects both added nonreal zeros for all sufficiently large degrees. The two-zero upper bound follows by applying the real linear factors to the quadratic symbol as in the [nonreal-count identity](#what-an-absolute-bound-on-the-number-of-missing-real-roots-would-prove).

The actual density is \(\Psi_e=\Psi+b_1\Psi''+b_2\Psi''''\). Integration by parts gives exactly \(QH\) since the density is even and every boundary term at infinity vanishes. For \(x=\cosh(2u)\) the two derivative ratios are
\[
 P=4x^2-4x-4,\qquad S=16x^4-96x^3+80x^2+80x-48 .
\]
On \(1\le x\le8\), \(P\ge-4\) and \(S\ge-49200\); above 8 both are positive, as expansion at 8 confirms. Thus \(1+b_1P+b_2S\ge1-8/R-49200/R^2>1/2\). For fixed \(R,e\) the leading positive quartic at infinity makes \(\Psi_e\) comparable above and below on the half-line to a constant times \(\exp(8u-e^{2u}/2)\). The variance proof and the edge law (2) apply asymptotically to this density with its own comparison constants: in the normalized phase loss any fixed envelope ratio multiplies a quantity tending to zero. Both the original and perturbed transforms are admissible for this concentration test. The perturbation changes the physical kernel; it has no claim to the Euler product or exact theta coefficients of the three project functions. This identifies a family-specific distinction that a row-zero sign proof still has to exploit.

The [rational verifier](matched_zero_factors.py) checks the two derivative polynomials, the finite and infinite ranges of the positivity estimate, and a finite product with exactly two nonreal zeros and a real-rooted derivative. Confidence is **1.00** for those arithmetic checks and **0.98** for the analytic construction on paper.

## SmoothFlicker and the all-order reciprocal source

**Tier A.** The last three physical pages of the 27-page PDF (printed pages 48–50) pass from a physical source to a smooth test on that same address. They give a square-dilated identity for the squarefree core and a separate finite prime-by-prime recursion. Here the test is the actual project theta Gaussian. The project already has a stronger arithmetic input. GRH43b proves unique factorization into a \(k\)-free part and a \(k\)th power, and its weighted Dirichlet-series factorization on \(\Re s>1\). G2.49 connects the power horizon and contributor cap to the physical source. [SmoothFlicker, PDF pp. 25–27](../../_a_NOTES/Conversations/SmoothFlicker.pdf#page=25) · [GRH43b](../../RiemannHypothesis/Research/AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean) · [G2.49](../../Goldbach/Research/PairedContinuation/PrimorialPkLimitsAndAllKReciprocityTower.lean)

Write \(m=a d^k\), with each valuation of \(a\) strictly below \(k\). Keep the unit. Write \(\Phi_f^{[k]}\) for the same theta sum restricted to these cores. Set \(\chi=1\) for \(\xi\). For real \(u\), including at every finite physical source clip when both sides retain exactly \(ad^k\le N\), the dilation and its inverse are
\[
 \Phi_f(u)=\sum_{d\ge1}\frac{\chi(d)^k}{d^{k/2}}\,
              \Phi_f^{[k]}(u+k\log d),\qquad
 \Phi_f^{[k]}(u)=\sum_{d\ge1}\frac{\mu(d)\chi(d)^k}{d^{k/2}}\,
              \Phi_f(u+k\log d).                                      \tag{4}
\]
In the clipped expressions each inner sum ends at \(\lfloor N/d^k\rfloor\). An address \(m=At+r\) hit by \(p^k\) has quotient \(m/p^k\) and remainder zero. For \(m\le N\) the last eligible prime satisfies \(p\le\lfloor N^{1/k}\rfloor\), including equality at onset. In a strict window \(m<E\) the bound is \(p<E^{1/k}\). The exponent \(2k\) occurs in the Gaussian argument \(a^2d^{2k}e^{2u}\). The conductor-four source factor \(m\) cancels the extra normalization from its \(e^{3u/2}\). For \(\xi\) the polynomial \(4x^2-6x\), \(x=\pi m^2e^{2u}\), is identical after the translation. These facts give the first identity source by source. The second follows from \(\sum_{d\mid b}\mu(d)=[b=1]\) or from the valuation remainders. Gaussian decay dominates the divisor multiplicities on compact \(u\)-sets, also after any fixed number of derivatives. At odd \(k\) the signed character of \(d\) survives. At even \(k\) it is the coprimality mask. [Project source normalizations](moment_certificates.py)

In particular the first changed source of the \(k\)-free packet is exactly \(2^k,3^k,5^k\) for \(\xi,\chi_{-4},\chi_{+12}\) respectively. Applying modular reflection to each side as a whole gives an even smooth approximation with an explicit error uniform at every spectral height. The error is exponentially small in the **square of the first missing source**, with the constants and the smooth join given in the [disk proof](Uniform_disk_proof.md#reciprocal-power-packets-on-the-whole-spectral-strip).

Two related reciprocal rules serve different purposes here. In the successive least-prime-factor peel of a source with exactly \(r\) prime factors counted with multiplicity, \(p^r\le m\) bounds the first owner even when \(p^r\) does not divide \(m\). Formula (4) uses the actual valuation test \(p^k\mid m\). In the Dirichlet representation the \(k\)-free series continues as \(L(s,\chi)/L(ks,\chi^k)\). For \(k\ge2,\ \Re s>1/2\), its denominator is nonvanishing by absolute Euler-product convergence. Therefore every off-line zero in this half-strip would still occur in the unsymmetrized \(k\)-free series. The new quantitative estimate uses the reflected physical Gaussian and its signed integral. [Reciprocal peel bounds](../../LegendreClosure/KRootReciprocalTower.lean#L323) · [GRH43b Euler reconstitution](../../RiemannHypothesis/Research/AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean)

## A single physical crossing for the three critical multipliers

**Tier A.** Let \(L_f(u)=\log\Phi_f(u)\), \(V_f(x)=-L_f(\sqrt{x})\) for \(x\ge0\), and \(\psi_f(u)=V_f'(u^2)=-L_f'(u)/(2u)\), extended at zero by evenness. We obtain
\[
 -L_f^{(4)}(u)\ge C_f e^{2u}\quad (u\ge0),\qquad
 V_f''(x)\ge h_f=C_f/12,
 \qquad
 (h_\xi,h_4,h_{12})=(2\pi/3,\pi/3,\pi/9).                     \tag{5}
\]
At **every** degree, shift and negative critical address \(t\), the multiplier of the Laguerre polynomial in the signed integral, after dividing by the positive density, is
\[
 \frac{y\Phi_f+(u/2)\Phi'_f}{\Phi_f}
 =u^2\bigl(1/(4|t|)-\psi_f(u)\bigr).
\]
Set \(s_f=1/(4\psi_f(0))\). For \(|t|\ge s_f\) this factor is negative throughout \(u>0\). For \(0<|t|<s_f\) it is positive up to exactly one physical crossing and negative thereafter. The crossing satisfies \(u_*^2\le(1/(4|t|)-\psi_f(0))/h_f\). The cutoff enclosures below have width \(10^{-12}\).

| Family | Lower endpoint for \(s_f\) | Upper endpoint |
|---|---:|---:|
| \(\xi\) | 0.026699553497 | 0.026699553498 |
| \(\chi_{-4}\) | 0.128381769183 | 0.128381769184 |
| \(\chi_{+12}\) | 0.385145307550 | 0.385145307551 |

For the two characters let \(X=e^{2u}\), \(Q=e^{-2\pi X}\), \(\ell=u/2+\log\eta(iX)\). The exact identities in project normalization are
\[
 \Phi_{+12}=4e^\ell,\qquad \Phi_{-4}=4e^{3\ell}=\Phi_{+12}^{\,3}/16.
\]
The conductor-twelve source \(m=6j\pm1\) gives the exponents \((m^2-1)/24\) and signs of Euler's pentagonal series, including the unit once. The odd conductor-four source gives \((m^2-1)/8\) with coefficient \(m\chi_{-4}(m)\), the Jacobi cube series. This is an identity of the physical densities. Their transforms involve integration. [Euler product and pentagonal series](https://dlmf.nist.gov/27.14.E4) · [Jacobi derivative product](https://dlmf.nist.gov/20.4.E2) · [Eta definition and modular reflection](https://dlmf.nist.gov/27.14.iv)

Indeed \(\ell=u/2-\pi X/12-\sum_{j\ge1}\sigma_{-1}(j)Q^j\), where \(\sigma_{-1}(j)=\sum_{d\mid j}1/d\). All fixed-order derivatives converge on compact intervals. With \(v=2\pi jX\), the polynomial in the fourth derivative of \(e^{-v}\), after removing \(16e^{-v}\), is \(v^4-6v^3+7v^2-v>0\) for \(v\ge 2\pi\). Thus \(-\ell^{(4)}\ge4\pi X/3\). For the conductor-twelve value at zero,
\[
 \psi_{12}(0)=\pi/6+2\sum_{j\ge1}\sigma_{-1}(j)((2\pi j)^2-2\pi j)e^{-2\pi j}.
\]
It lies in \([0.649105662457,0.649105662458]\), with \(\psi_4(0)=3\psi_{12}(0)\).

For \(\xi\) put \(x=\pi X\), \(D=x\,d/dx\), and factor out \(8e^{u/2}x^2 e^{-x}\) from its positive density, leaving
\[
 S(x)=1-3/(2x)+\sum_{m\ge2}(m^4-3m^2/(2x))e^{-(m^2-1)x}.
\]
Then \(L_\xi^{(4)}=16(-x+D^4\log S)\). We certify \(D^4\log S<x/2\) on the **entire** half-line \(x\ge3\). For \(3\le x\le12\), 576 rational intervals of width \(1/64\) enclose \(S,D S,\dots,D^4S\), retaining \(m=1,2,3\). The minimum certified lower slack for \(x/2-D^4\log S\) exceeds 4.535. For \(x\ge12\) retain only \(m=1\). Each normalized derivative \(|D^jS/S|<1/5\) for \(1\le j\le4\). The fourth log derivative therefore has absolute value at most \(1/5+7/25+12/125+6/625<1\).

For either enclosure the omitted derivatives of orders 0 to 4 have absolute value bounded by \(256m_0^4 z_0^4(3/8)^{z_0}\), where \(z_0=x_0(m_0^2-1)\) and \((x_0,m_0)=(3,4)\) or \((12,2)\). The polynomials for \((D+j)^i e^{-z}\), \(j=0,-1\), \(i\le4\), after removing \(e^{-z}\), have coefficient absolute sum at most 64. Here \(z^4e^{-z}\) is decreasing. The majorant terms at the lower endpoint have successive ratio at most \(256 e^{-x_0(2m_0+1)}<1/2\), giving the stated geometric tail. The exact rational recurrence is in the replay. For the cutoff alone it uses \((3,5)\) and \(\psi_\xi(0)=2(\pi-D^2\log S(\pi))\).

Evenness gives \(L_f'(0)=L_f'''(0)=0\). Integrating \(-L_f^{(4)}\ge C_f\) twice gives \(\psi_f'(u)\ge C_fu/6\), hence (5), strict growth, and the crossing criterion. At any critical address the original integrand still contains \(Q_{m-1}\), whose alternating lobes can straddle this crossing. A precise way to retain them is to put \(w=u^{2n}\Phi_f(u)\), \(c=1/(4|t|)\), \(Q=Q_{m-1}(u^2/(4|t|))\), and \(D_f=-L_f^{(4)}\). Taylor's integral formula gives the exact signed-area identity
\[
 \int wQ u^2(c-\psi_f(u))\,du
 =(c-\psi_f(0))\int wQ u^2\,du
 -\tfrac14\int_0^\infty D_f(v)
       \int_v^\infty w(u)Q(u)u(u-v)^2\,du\,dv .                    \tag{6}
\]
All unspecified integrals run from zero to infinity. The interchange also follows by applying Tonelli to the majorant with \(|Q|\) and using the same Taylor identity. The true kernels and their first derivatives decay faster than every polynomial.

**An all-shift consequence.** Write \(b=n+1/2\), and take the probability measure \(d\nu=x^b e^{-V_f(x)}dx/\int x^b e^{-V_f(x)}dx\). Then
\[
 1-\frac{\gamma_n\gamma_{n+2}}{\gamma_{n+1}^2}
   =\frac{\operatorname{Cov}_\nu(x,V_f'(x))}{b+1}
   \ge \frac{h_f}{b+1}\operatorname{Var}_\nu(x)>0 .               \tag{7}
\]
For \(Z_b=\int x^{b-1}e^{-V_f(x)}dx\), integration by parts gives \(\mathbb E_\nu V_f'=b Z_b/Z_{b+1}\) and \(\mathbb E_\nu[xV_f']=b+1\). Use \(\gamma_n=\sqrt\pi\,Z_b/(2\cdot4^n\Gamma(b))\). The covariance bound follows by comparing two independent draws and using (5). This gives a quantitative degree-two sign for every shift from the physical density.

**Tier B.** Even the single-crossing property at every address has a smooth counterexample for higher degrees. In the preceding Bessel construction write \(\Psi_e=e^{-x}T_R(x)\), \(x=\cosh(2u)\), \(T_R=1+b_1P+b_2S\) with the polynomials displayed there. For \(x\ge16\) their leading terms give \(T_R\ge1+3b_1 x^2+10b_2 x^4\). Every derivative in \(u\) of \(T_R\) of orders 1 through 4 has absolute value at most a fixed multiple of \(b_1x^2+b_2x^4\), since \(|x^{(j)}|\le2^j x\). Consequently \(|(\log T_R)^{(4)}|\le C\) in that range, uniformly in \(R\ge1024,\ 0<e<1\). On \(x\ge\max(16,C/8)\) we have \(-(\log\Psi_e)^{(4)}\ge8x\). On the complementary compact interval \(T_R\to1\) in four derivatives as \(R\to\infty\), uniformly in \(e\). Taking \(R\) sufficiently large gives the same bound there. This even density thus has one crossing at most and a positive variance bound of the form (7), while its row zero eventually has a nonreal pair. To use (6) for unbounded degree one needs control over the signed Laguerre lobe masses of the actual sources.

**Tier C.** The replay reconstructs and strips every signed source through 4,096 for each conductor at \(k=1,2,3,4,5,6,12,13\), including first onsets and clips below onset. It checks both eta products and their signed divisor recurrences through degree 512. Using the existing moment bands at shifts 0 through 45, the lower bound in (7) accounts for 13.54–19.04% of the actual Turán deficit for \(\xi\), 16.75–34.20% for \(\chi_{-4}\), and 10.26–30.81% for \(\chi_{+12}\) (outward summaries). The cutoff enclosures use Machin's identity and rational Taylor bounds. The conductor-twelve sum omits terms starting at 9 with total error below \(196\cdot9^3/500^9\). Coverage confidence is **1.00** for the rational calculations given their inputs and **0.98** for the paper derivations and their application to the physical kernels. The stored moment enclosures have their original quadrature budgets. Unrestricted §5(1) remains at **0.00**. These scores describe verification coverage. [Replay and error budgets](smooth_flicker_replay.py) · [Original moment bands](disk_moments48.json)

## Height-ordered Walsh donors and a local matching theorem at the Catalan edge

**Tier A · A rank test with multiplicities.** Use the physical positive zero ordinates of the completed function, its even join under reflection, and the square-variable Hadamard factors. Write \(D(t)\) for the logarithmic sector floor above. At target degree \(d=D(T+H)\), list the actually unsafe conjugate pairs in decreasing order of their ordinates in \((T,T+H]\). Assign pair \(j\) to the \(j\)-th verified critical-line factor below or at \(T\), also in decreasing order. Suppose the positive zero count has a main term whose slope lies in \([L,U]\) on \([T-H,T+H]\), with absolute error at most \(e\), up to a constant which cancels in differences. For a slab of relative ordinates \([x,y]\) take
\[
 m_x=\left\lfloor ((H-x)U+2e)/2\right\rfloor,\qquad
 A_x=\left\lceil(m_x+2e)/L\right\rceil .
\]
There are at most \(m_x\) pairs of ordinate at least \(T+x\) in the eligible height range. Use the left limit of the counting function at a tie, and the two distinct positive-height zeros of each off-line pair. There are at least \(m_x\) verified donors in \((T-A_x,T]\) whenever \(A_x\le H\). Thus every pair in this slab receives a distinct donor at least \(T-A_x\). Ranks are global across slabs. Put \(D_x=D(T+x)\), \(s=1/[4(T+x)^2]\), and choose \(h\ge\sqrt{d(d-D_x)/(D_x-1)}\). At the assigned pair, the inverse rate ratio \(c=a/\lambda\) satisfies
\[
 \left(\frac{T-A_x}{T+y}\right)^2\frac{1-s}{(1+s)^2}\le c\le1.
\]
This follows by substituting its actual ordinate and horizontal displacement into the inverse ratio formula. The preceding Walsh cubic criterion applies as soon as \(h<d\) and \(h(1-c+(h+2)/(d-h))<1\) on each slab. All other factors are sector-safe. This proves row zero and degree descent supplies its triangle. The rotated Bessel sufficient shift above gives all shifts through \(d-n_*+1\). [Cubic proof and original inventory](Uniform_disk_proof.md#tier-a--matched-real-and-conjugate-factors-in-a-whole-jensen-row)

**How the gain scales.** Fix the conductor and a logarithmic zero-free region as above, and suppose a verified inventory is available through \(T\). Set \(H=\kappa T^{1/3}\). Use the rank bound at each pair's actual offset \(x\), with \(y=x\). As \(T\) increases, the count errors are \(O(\log T)\) and both slopes are asymptotic to \(\log(qT)/(2\pi)\). Thus \(A_x=(H-x)/2+o(H)\) uniformly, including jumps. The unfloored sector function has derivative \(2T(1+o(1))\) uniformly across the window because its horizontal bound is \(1/2-1/[C\log(qt)]\). Consequently \(h\le\sqrt{2T(H-x)(1+o(1))+O(1)}+1\), and \(1-c\le 2(x+A_x)/T+o(H/T)\). The remaining term \(h(h+2)/(d-h)=O(H/T)\). Maximizing \((1+v)\sqrt{1-v}/2\) on \(0\le v=x/H\le1\) gives \(v=1/3\). The total cubic debit is at most \((8/(3\sqrt3))\kappa^{3/2}+o(1)\). Every **fixed \(0<\kappa<3/4\)** therefore extends a sufficiently large verified height to row degree \(D(T+\kappa T^{1/3})\), a gain asymptotic to \(2\kappa T^{4/3}\). The theorem is conditional on the line inventory through the starting height. Its output is a Jensen row; a new line-height inventory would need its own verification.

**Tier C · Four finite applications.** Each computation uses 32 slabs. The last column rounds the greatest cubic debit up to a multiple of \(10^{-6}\). The two ξ lines show separately the region with constant 5.558691 and the March 2026 preprint with constant 4.896. The positive-height count errors after rounding are 14 for ξ and 5 for each character. The logarithm bounds use exact rational remainders. No zero ordinate beyond the published inventory is assumed verified. [Zeta inventory](https://arxiv.org/abs/2004.09765) · [Character inventories](https://arxiv.org/abs/1305.3087) · [Zeta count](https://arxiv.org/abs/2107.06506) · [Character count](https://arxiv.org/abs/2005.02989) · [Published zeta region](https://doi.org/10.1007/s40993-023-00498-y) · [2026 zeta region](https://arxiv.org/abs/2603.21490) · [Character region](https://arxiv.org/abs/math/0510570)

| Family and region | \(H\) | Row-zero degree \(d\) | Every shift through degree | Maximum debit bound |
|---|---:|---:|---:|---:|
| ξ, 5.558691 | 10,300 | 9,230,808,823,188,958,939,548,894 | 9,230,808,823,129,702,305,864,087 | 0.986620 |
| ξ, 4.896 | 10,300 | 9,262,581,846,249,803,425,513,749 | 9,262,581,846,190,442,229,412,090 | 0.988287 |
| χ₋₄ | 200 | 649,969,056,380,632 | 649,968,708,290,810 | 0.971883 |
| χ₊₁₂ | 137 | 72,220,001,782,308 | 72,219,890,273,959 | 0.973785 |

**Tier A · A conditional theorem for the actual derivative rows.** Let \(d=d_n\) with \(d/R_n\to1/4\), \(R_n=16n^2/(\log n)^2\), and use the least zero modulus \(r_n\sim R_n/4\) proved above. For a nonreal zero \(\rho\) of \(F^{(n)}\), put \(r=|\rho|\), \(a=-\Re\rho/r^2\), \(w=(\Im\rho/\Re\rho)^2\). The inherited parabola gives \(-\Re\rho\ge r-1/2\), hence \(w\le(r-1/4)/(r-1/2)^2\), a decreasing function for \(r>1/2\). Use
\[
 \beta_n=\max\!\left\{d^{-1},(d-1)\frac{r_n-1/4}{(r_n-1/2)^2}-1\right\},\quad
 h_n=\sqrt{d\beta_n},\qquad W_n=d/(8h_n).
\]
Then \(\beta_n\to0\), \(h_n\ge1\), and \(W_n/\sqrt d\to\infty\). An unsafe pair has \(r\le d\) by the sine-sector bound and \(r\ge r_n\sim d\). Its center in the real donor coordinate is \(s_i=1/a_i=r^2/(-\Re\rho)=r+O(1)\), uniformly. For a real zero at \(-u\) with \(|u-s_i|\le W_n\), we have \(h_n|1-u/s_i|\le1/4\) for sufficiently large \(n\), since \(s_i\ge d/2\). Also \(h_n(h_n+2)/(d-h_n)=o(1)\). Thus each such real zero is eligible. Count donors with multiplicity, ordered by their actual radii.

Write \(s_1\le\cdots\le s_m\) for all unsafe centers, where (3) gives \(m=o(n)\). There is a distinct real donor within \(W_n\) of each center **if and only if**
\[
 \#\{u:\ F^{(n)}(-u)=0,\quad s_i-W_n\le u\le s_j+W_n\}
       \ \ge\ j-i+1\qquad(1\le i\le j\le m).                       \tag{8}
\]
Necessity follows by taking any consecutive block of assigned centers. For sufficiency take an arbitrary subset of centers and form the union of their closed intervals. Each connected component is the entire interval between its outside endpoints. Condition (8) supplies at least as many donors there as the selected indices in the component, even if some intermediate indices were skipped. The components are disjoint, so Hall's finite marriage theorem applies. Empty lists pass automatically. Whenever (8) holds, the Walsh product and its limit prove the complete shifted row. This is a necessary and sufficient test for **this radius-restricted assignment** and a sufficient condition for hyperbolicity. It asks for the local number of real derivative zeros relative to the local off-line demand. A weak limiting count on fixed macroscopic annuli is invariant under relocating or relabeling \(o(n)\) points there and leaves this local test undetermined. Here \(n\to\infty\); the argument by itself does not cover the fixed row \(n=0\).

A computable width follows from the earlier Bessel phase estimate. In the formula for \(\beta_n\) replace \(r_n\) by the proved lower bound \(r_0=(1-n^{-1/8})n(n-1)/U^2\), \(U=\frac12\log(32n\log n)\), at sufficiently large \(n\). The decreasing parabolic majorant keeps the width sufficient. For \(d=\lfloor4n^2/\log^2 n\rfloor\), this replacement gives \(\beta_n\sim2\log\log n/\log n\), directly by dividing \(d\) by \(r_0\). Hence a specific admissible \(W_n\) is asymptotic to \(\sqrt d\,\sqrt{\log n/(2\log\log n)}/8\). This states the mesoscopic scale at which one can test (8) using physical real derivative zeros.

**Tier B · A sharp obstruction to repairing a fixed nonreal source.** Write \(B=d[(d-1)w-1]\). Under \(B/d\to\beta>0\), \(c=1+v/\sqrt d+o(d^{-1/2})\), and \(x=\sqrt d\,y\), the exact shifted cubic
\[
 c x^3+d(1-c)x^2+(cB-2d)x+B(d-2-dc)
\]
divided by \(d^{3/2}\) tends to \(y^3-vy^2+(\beta-2)y-v\beta\). Its roots solve \(v=y-2y/(y^2+\beta)\). For \(0<\beta<2\), put \(s^2=\sqrt{1+4\beta}-1-\beta\) and \(v_*=s[2/(s^2+\beta)-1]\). Differentiation gives three distinct real roots for \(|v|<v_*\), one for \(|v|>v_*\). For \(\beta>2\) the function increases strictly and there is one real root. Simplicity transfers each strict regime to all sufficiently large degrees. Equality cases are outside this strict transfer.

The height-matching regime has a different sharp boundary. Take \(h=\sqrt B\to\infty\), \(B/d\to0\), \(h(1-c)\to v>0\). Set \(x=hy\) in the exact cubic and divide by \(dh\). The coefficient limits give \(v y^2-2y+v\). For \(0<v<1\) the two simple real roots persist and the remaining root of the real cubic is also real. For \(v>1\) the simple nonreal pair persists. This identifies the leading one-donor sign threshold in the height calculation, even as the third scaled root escapes. The actual inventory and zero placements may improve the sufficient height constant \(3/4\).

More generally, consider a fixed quadratic factor \(Q\) with an actual nonreal zero \(z_0\), and an arbitrary subset \(S_d\) of genuine negative real Hadamard factors with rates \(\lambda>0\) and \(\sum\lambda=\Lambda<\infty\). The subset may vary with \(d\) and may have unbounded size. Fix a nonreal closed disk about \(z_0\) excluding its conjugate and avoiding the real axis, let \(R=\max|z|\) there, and \(b=\min |\Im z|/R>0\). On its boundary \(G_d(z)=Q(z)\prod_{S_d}(1+\lambda z)\) has modulus at least
\[
 \min_{\partial}|Q|\; e^{-2R\Lambda}\, b^{\lceil2R\Lambda\rceil}>0.
\]
Indeed for \(\lambda R\le1/2\) use \(1-\lambda R\ge e^{-2\lambda R}\); for larger rates minimize \(|1+\lambda z|\) over real \(\lambda\) and count at most \(2R\Lambda\) factors. The normalized Jensen lift differs from \(G_d\) by at most \(e^{2R\Lambda}\sum_j|[z^j]Q|(2R)^j/d\) on this disk. This follows by taking absolute coefficients in the product, the falling-weight bound \(1-(d)_k/d^k\le\binom k2/d\) with weights extended by zero, and \(\binom k2\le2^k\). Rouché gives a nonreal Jensen zero for **every choice of real donors** for all sufficiently large \(d\). Thus a cofinal restoration relying on actual real factors ultimately has to exclude a persistent nonreal source. The moving-edge theorem avoids that fixed-source premise by studying different derivatives. Neither argument locates an off-line zero of a target family.

**Replay and scores.** The verifier checks all 128 slabs, the squared/rounded sector and shift decisions, 9,150 small interval-matching cases against exhaustive assignments, and six fixed-ratio or mesoscopic cubic profiles at three increasing degrees each. Coverage is **1.00** for the resulting rational arithmetic and finite cross-checks, **0.97** for the paper deductions using their stated analytic inputs, and **0.00** for the unproved local occupancy in (8) for every required shift or unrestricted §5(1). [Ranked receipt](ranked_donors.json) · [Verifier](ranked_donors.py)

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B ranked_donors.py | cmp - ranked_donors.json
~~~

For a complementary test at growing radius, the reflected arithmetic-packet construction gives explicit parameters for matching counts and an equivalent shrinking-strip condition that allows nonreal roots in finite approximants. The same bound transfers the final three signed disks to infinite power-free packets. [Uniform disk proof](Uniform_disk_proof.md#quantitative-near-reality-on-growing-disks-for-the-arithmetic-packets)

## Signed arithmetic packets at critical points and on larger circles

### Tier A. The first missing prime-power contribution on a negative ray

Use the actual theta densities on \(u\ge0\) and their cosine transform. The complete density is even by its modular reflection. In this construction each finite packet is reflected from the positive half for integration. Its individual sources need no assumption of modularity or differentiability at the join. The cubic channels first excluded by cubefree source selection are \(M=8,27,125\) for \(\xi,\chi_{-4},\chi_{+12}\). The source address ledger records the wave, residue, first source, cofactor, remainder, cubic owner, and character sign. The unit is counted once. In the even-character frame the normalized coefficients are indexed by \((m^2-1)/24\). Their signed triple convolution through index 91 gives all 92 conductor-four coefficients at indices \((m^2-1)/8\), including the coefficient \(-27\) at 91. This is the coefficient form of \(\Phi_{-4}=\Phi_{+12}^3/16\). It applies to the densities before integration. [Physical packet and integer evaluation](signed_lobe_packet.py) · [Signed coefficient and margin tests](signed_lobe_margins.py)

For \(H_d(-\tau^2)\) the physical oscillating polynomial is
\[
 C_d(\tau u)=\sum_{k=0}^d(-1)^k\frac{(d)_k}{d^k}\frac{(\tau u)^{2k}}{(2k)!},
 \qquad |C_d(y)-1|\le\cosh(y)-1 ,
\]
where \((d)_k\) is falling. Write \(A(u)\) for the absolute amplitude of source \(M\), \(X=\pi M^2/q\), and \(a=A(0)\). On the positive arm its amplitude ratio is \(\exp(\alpha u-X(e^{2u}-1))\), with \(\alpha=9/2,3/2,1/2\) respectively. For \(\xi\) multiply this by \((1-3e^{-2u}/(2X))/(1-3/(2X))\), a factor between 1 and \(b=(1-3/(2X))^{-1}\). For the character families put \(b=1\). When \(X\ge18\) and \(0\le u\le1/X\), one has \(e^{2u}-1\le(9/4)u\) and \(e^{9/4}>8\). Consequently \(X\int A/a>7/18\). Globally \(A/a\le b e^{-(2X-\alpha)u}\).

Let \(s=\tau^2/X^2\) and \(v=2-\alpha/X\). If a mask first omits \(M\), every subsequent omitted source is bounded in absolute value on this arm by a geometric progression times \(A\). The conservative choice
\[
 r=\tfrac43(1+1/M)^4e^{-\pi(2M+1)/q},\qquad \epsilon=r/(1-r)
\]
also bounds the sum when every later source is omitted. Integrating \(\cosh-1\) and \(\cosh\) against the exponential majorant shows that the correction, multiplied by \(X\chi(M)/a\), is at least
\[
 \frac7{18}-\frac{b s}{v(v^2-s)}-\epsilon\frac{bv}{v^2-s},\qquad s<v^2 .
\]
This is a sufficient sign test for physical source corrections at negative nodes, uniformly over degrees and smaller frequencies in its stated range. It applies both to the finite clip ending immediately before \(M\) and to the positive-arm cubefree packet. For the reciprocal critical coordinate \(t<0\), set \(\tau^2=-d/t\). The right endpoint of the rightmost isolated critical interval supplies the largest frequency needed in the entire degree. Across the verified degrees, lower bounds in the displayed dimensionless units are 0.37357972, 0.38796888 and 0.38887721. The signed transform corrections have signs \(+,-,-\). The earlier degree-\(2^{20}\) experiment tests a particular frequency \(6X\). The estimates above have their own frequency hypotheses. [Existing high-source probe](negative_node_sources.py) · [New exact margins](signed_lobe_margins.json)

In particular, at **arbitrary degree**, choose an omitted onset with \(X\ge\max(18,2|\tau|,4\alpha)\) and \(r\le1/16\). These conditions give \(s\le1/4,\ v\ge7/4,\ b\le12/11\), so the dimensionless signed margin is at least \(3329/11550>1/4\). Here \(\tau\) is the frequency multiplying \(u\) in \(C_d(\tau u)\). For \(H_d(z)\), the negative real evaluation address is \(z=-\tau^2\). Thus a frequency band \(|\tau|\le T\) covers exactly \(-T^2\le z\le0\), and \(X\ge2T\) gives \(s=\tau^2/X^2\le1/4\). For a band stated in squared-coordinate units \(-R\le z\le0\), the condition is \(X\ge2\sqrt R\). At a reciprocal critical \(t\), the recorded \(-d/t\) is already the **squared** frequency. This sign transfer is a negative-real-axis estimate. Increasing the prime-power order eventually meets both conditions for any prescribed finite band. This uniform result predicts the direction and a lower magnitude for the omitted correction. The retained packet still determines the total critical sign.

### Tier C. Binding Laguerre values and finite disk transfers

A finite physical packet ending at \(M\) supplies the first 73 moments. All real-node evaluations use integers with unit \(2^{-720}\), Machin's series for \(\pi\), and Taylor bounds with directed integer squarings for the exponential. No external quadrature values or archived moment bands enter. On 1,024 panels of \([0,4]\) the exact 64-node integration weights reproduce all powers through 63. For moment \(2k\), the interpolation debit is at most \(4\,2^{30}5^{2k}(1+\sum|w_j|)64^{-64}/(1-1/64)\) by the complex-radius-\(1/8\) bound on the absolute physical source sum. The real-panel cutoff at \(\pi m^2e^{2u}/12\ge512\) costs at most \(4\,4^{2k}2^{-480}(1+\sum|w_j|)\). Indeed, put \(t=\pi m^2 e^{2u}/12\). For \(0\le u\le4,\ t\ge512\), all three source amplitudes are bounded by \(2^{17}(m+1)e^{-t}\), using \(2e^2(576t^2+72t)e^{-12t}\) for the ξ source. With \(t\ge m^2/4\), summing the discarded terms costs at most \(2^{17}e^{-384}\sum_{m\ge1}(m+1)e^{-m^2/16}<300\cdot2^{17}e^{-384}<2^{-480}\). This covers an entirely inactive node and the omitted suffix of a partially active node. For \(u\ge4\), use \(144\log u\le54u\), \(e^{2u}/8\ge60u+130\), and the envelope \(2^{20}e^{2u-e^{2u}/8}\). The integrated tail is below \(2^{-175}\) for every \(k\le72\). More explicitly, \(u^{2k}|\Phi(u)|\le2^{20}e^{-130-4u}\) there. Integration gives \(2^{18}e^{-146}<2^{-175}\). The estimates on discarded addresses and the outer integration interval use sums of absolute values and therefore apply to the clipped packet as well. Separately, the unsigned moment of all omitted positive-arm sources beyond \(M\) is bounded by
\[
 a_*e^{-X}\frac{r}{1-r}\frac{(2k)!}{(2X-\alpha)^{2k+1}},
\]
where \(a_*=8X^2,4M,4\) respectively. Thus the numerical finite-packet margin is tested against an explicit arithmetic tail. [Rational moment bounds, cutoff and source grid](signed_lobe_packet.json)

Exactly 210 negative critical points per family were isolated across the twelve degrees 13 through 24. Endpoint signs of the true derivative isolate all \(d-1\) criticals by degree counting. Interval integration of the derivative across each isolating interval encloses the full reciprocal primitive at the actual critical. All 630 signs required by the Laguerre identity are strict. At degree 24 the smallest critical margins, divided by the corresponding \(\gamma_{24}\), exceed \(3.19193413\cdot10^{-12}\) for \(\xi\), \(7.205393756\cdot10^{-11}\) for \(\chi_{-4}\), and \(3.0245275412\cdot10^{-10}\) for \(\chi_{+12}\). They occur at critical indices 18, 18 and 19 in left-to-right order. At each binding address the verifier also isolates alternating associated-Laguerre lobes and bounds \(Q(y)(y\Phi+u\Phi'/2)\) directly on physical subintervals of length \(2^{-15}\). It finds both a strictly positive integral and a strictly negative integral in different lobes, including the theta-source derivative and the true critical-address uncertainty. The receipt records the lobe index, interval, sign and lower power of two for its absolute integral. The full signed integral uses the primitive identity. The subinterval witnesses alone do not sum to that full integral. On \(0\le u\le2\) the omitted jet at source argument \(x\ge256\) is bounded by \(e^{-128}\sum_{m\ge1}(m+1)e^{-m^2/16}<2^{-165}\), using \(1000x^3e^{-x/4}<1\) for both jet components.

For \(R>0\), the reference polynomial uses the midpoint coefficients of the finite packet on \(Rw\), rounded to units \(2^{-156}\). Its full-circle debit is the interval coefficient error plus an outer Taylor-tail bound and the falling-weight debit at \(d\ge2^{88}\). The Taylor-tail bound uses the physical Dirichlet coefficients through source 32 at positive integer \(s\), with absolute tail at most \(32^{1-s}/(s-1)\). With \(Y=(s-1/2)^2>R\), its value is \((R/Y)^{73}\bigl(F_{\rm up}(Y)-\sum_{k=0}^{72}c_{k,\rm lo}Y^k\bigr)\). A rational Bernstein test on \(|w|=1\) certifies modulus larger than twice the combined debit. Schur reduction counts the enclosed roots, and alternating real test nodes with the same error budget account for each root. For every integer \(d\ge2^{88}\), the following finite circles therefore contain exactly the stated numbers of simple negative roots of \(H_d\).

| Family | Radius with certified count |
| --- | --- |
| \(\xi\) | 1,190 (5), 1,550 (6) |
| \(\chi_{-4}\) | 575 (7), 740 (8), 820 (9), 920 (10) |
| \(\chi_{+12}\) | 355 (7), 410 (9), 475 (9), 510 (10), 600 (11) |

### Tier B. A measurable limit of this finite packet

At any radius, a uniform absolute-debit test \(\min_{|w|=1}|P(w)|>E\) requires \(|P(-1)|>E\). For \(\xi\) at 1,800 and 2,000 the implemented positive-axis Taylor-tail debit alone exceeds that value of the reference polynomial. Subdividing the circle cannot fix this specific debit. The receipt gives outward integer witnesses. One can increase the arithmetic packet order or establish a more local error on the problematic arc. The finite radius list supplies no exhausting sequence. The first omitted cube controls the sign of a correction. Passing to unbounded degrees would require a lower margin for the retained critical integrals or boundary modulus that dominates the total debit along an unbounded sequence.

Verification coverage is **1.00** for the exact rational and integer operations, **0.98** for applying the paper estimates, modular theta identities and standard analytic transfer to the physical kernels, and **0.00** for unrestricted §5(1). The scores measure verification coverage. Fresh replay of the two receipts uses the following commands in this folder.

~~~sh
~/VirtualFiles/venv/bin/python3 -B signed_lobe_packet.py --check
~/VirtualFiles/venv/bin/python3 -B signed_lobe_margins.py --check
~~~

## Five-moment Simpson certificate for the classical ξ triangle

**The finite mathematical result is \(J^{d,n}_\xi\) hyperbolic for every \(d+n\le13\).** The certificate checks 14 alternating signs for \(J^{13,0}_\xi\). The 13 intervening intervals lie on the negative real axis. They therefore give 13 distinct negative roots, and the verified degree descent gives the entire triangle. This proof uses the arithmetic ξ theta kernel at its physical quadrature nodes. It requires no assumption on the location of zeta zeros. [Exact Simpson checker](xi_degree13_simpson.py) · [Numeric certificate](xi_degree13_simpson.json) · [Promoted degree descent](../../RiemannHypothesis/Research/JensenDegreeDescentAndExhaustingDisksEngine.lean)

### Tier A · Quadrature and algebra

The raw moments are \(M_k=\int_0^\infty u^{2k}\Phi_\xi(u)\,du\). The polynomial coefficient of \(X^k\) is \(\binom{13}{k}k!M_k/(2k)!\). The integer checker reproduces all nine retained raw bands on the historical four-window mesh. It replaces exactly orders 6, 8, 9 and 10 and adds order 13. These five use 25 contiguous windows of width \(3/50\), each with 750 Simpson panels and half-step \(h=1/25000\). The whole integration interval is \([0,3/2]\). Shared window endpoints receive one endpoint weight from each adjacent window. The θ node brackets use the physical terms at square indices 1, 4 and 9 and a positive bound on the remaining source sum. Integer ceilings and floors apply at each operation. [Historical coefficient proof](../../RiemannHypothesis/Research/XiRow0Deg9To12JensenTheorem.lean) · [Public node bound](../../RiemannHypothesis/Research/XiP36WindowNodeAndM4Engine.lean)

With \(S=10^{36}\), the receipt stores each Simpson enclosure \([L_k/S,U_k/S]\), the fourth-derivative supremum bound \(D_{4,k}\), the rounded Simpson error \(e_k/S\ge (3/2)h^4D_{4,k}/180\), and the upper integral tail \(r_k/S\) beyond \(3/2\). The resulting physical interval is \([(L_k-e_k)/S,(U_k+e_k+r_k)/S]\). The receipt scales the stored fourth-derivative bound itself by \(S\). All positive denominators in the tail bound are checked in the calculation. [Fourth-derivative soundness](../../RiemannHypothesis/Research/XiP36NodeAndM4Engine.lean) · [Infinite-tail soundness](../../RiemannHypothesis/Research/XiP36BandCertEngine.lean)

| Order | Simpson error numerator \(e_k\) | Infinite-tail numerator \(r_k\) | Relative width, rounded up |
|---:|---:|---:|---:|
| 6 | 12695585159198138720 | 48028208137602 | \(1.25\times10^{-12}\) |
| 8 | 4628548644308770653 | 248982258139721 | \(2.11\times10^{-12}\) |
| 9 | 3314292265880374076 | 567019004614469 | \(2.82\times10^{-12}\) |
| 10 | 2339711668396777515 | 1291489828558253 | \(3.43\times10^{-12}\) |
| 13 | 1301214736760485849 | 15274685239261500 | \(6.56\times10^{-12}\) |

Two independent arithmetic evaluations check each node, one using rational signed weights and one using integer even and odd terms after clearing \((26)!q^{13}S\). The kernel independently certifies the same Boolean sign calculation. The least lower bound on \((-1)^{13-j}J^{13,0}_\xi(x_j)\) exceeds \(0.00000309867218037\), at \(j=5\) and \(x_j=-70489/850\). [Lean sign and triangle receiver](XiSimpsonSigns.lean)

### Tier B · Formal proof boundary and public imports

The original sign receiver exposes the exact hypothesis `XiSimpson.PhysicalBounds`. Two public adapters now connect fixed-point sums to that hypothesis. `checked_window` applies the arithmetic θ enclosure to the vector at each quadrature point. `join_bounds` concatenates the windows at equal step without dropping either endpoint weight. `moment_seal` applies one fourth-derivative error to the full quadrature and adds the one-sided infinite tail. The fourteen `margins` lemmas check the corresponding integer debits. Lean 4.36.0 verifies all 14 physical enclosures, the unconditional row-zero degree-13 theorem, and the unconditional triangle theorem for every pair of naturals with \(d+n\le13\). [Window and grid bounds](XiSimpsonGridBounds.lean) · [Equal-grid concatenation](XiSimpsonWindowAssembly.lean) · [Physical integral and tail](XiSimpsonMomentSeal.lean) · [Exact error numerators](XiSimpsonErrorRows.lean)

The historical ξ moment vector and its soundness theorem are private. The physical certificate rebuilds the nine retained bands on their original mesh through clean public imports. Each window has 64 balanced leaves, with 26–27 historical nodes or 23–24 refined nodes per leaf. Integral bounds at the five selected new orders use the packed canonical recurrence. Its ten aggregate rounded endpoints coincide exactly with the direct-power checker at those orders. Intermediate packed coordinates at orders 7, 11 and 12 support the recurrence; the final bands for those three orders come from the historical grid. [Historical ξ module](../../RiemannHypothesis/Research/XiRow0Deg9To12JensenTheorem.lean) · [Kernel certificate generator](xi_kernel_windows.py)

On the recorded nodes, restoring just the historical band at order 6 or 8 loses the strict sign at indices 4 and 5. Restoring order 9 or 10 loses indices 3, 4 and 5. This verifies minimality among subsets of those four replacements for this specific choice of bands and nodes. The public theorems are `ExactFlickerTheorem.Research.PrefixGoal.XiSimpson.physicalBounds`, `.row13`, and `.triangle13`. Each reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The finite triangle has verification coverage **1.00**. Unrestricted §5(1) retains **0.00**. [Unconditional ξ degree-13 proof](XiDegree13.lean)

### Tier C · Reproduction and confidence

From this directory, run `python3 -B xi_degree13_simpson.py --check`. The fresh reproduction byte-compared SHA-256 `b04d85ee4c28a7d236e9bffaa9dd9213d4951fadcb3f2a28fb4f814627f2a1db`. The rational receipt checks the historical bands, refined raw intervals, and the two independently evaluated exact signs at each node. All 29 numerical window objects compile with `-D warningAsError=true`. The coverage for exact integer arithmetic, the physical Simpson-to-integral transfer, and the final Lean theorem is **1.00**.

The tested dependency snapshot is `/tmp/prefix-lean-1i4ym_js`, using the pinned stable Lean 4.36.0 and mathlib revision documented in this workbench. A compatible canonical build may supply the same dependencies. Enter the compatible Lake workspace before running the commands so elan selects the pinned executable. The standard project's cached objects on this host previously had an incompatible header.

```sh
cd /tmp/prefix-lean-1i4ym_js
python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/PrefixGoal/xi_degree13_simpson.py --check
lake env python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/PrefixGoal/xi_degree13_simpson.py --lean-check
```

The full verifier rebuilds the two promoted descent dependencies, the physical adapters, 29 balanced numerical windows, both global grids, and the final public theorem inside a temporary PrefixGoal tree. The commissioning run used these same stages serially in `.xi-kernel-staging`. The successful capstone command was `lake env python3 -B /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/PrefixGoal/xi_kernel_windows.py --stage /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/PrefixGoal/.xi-kernel-staging --phase closure` from the pinned workspace. Switching the phase to `replay` checks the resulting modules. It checks every new source against the line and token requirements. It invokes `leanchecker -v` on each of the 37 proof modules and reconstructs the proof manifest in a second interpreter before removing the temporary tree. All 37 standalone replays passed, including `research.PrefixGoal.XiDegree13`. Two fresh manifest generations produced SHA-256 `261ccce039614ba27aa1d151d63e6159429318a9981828faee891e83f7a665bd`. The largest generated module has 270 lines. The checked-in 124-line capstone and the generator reproduce all window dependencies. [Proof manifest](xi_degree13_kernel.json) · [Independent rational certificate](xi_degree13_simpson.json) · [Lean verifier](xi_kernel_windows.py)

## A one-sided prime-sum criterion for every Jensen prefix

**Tier A · Reduction for the actual completions.** In the Cayley coordinate centered at \(s=2\), use the physical weight \(W_k(p)=p^{-2}L_k^{(-1)}(3\log p)\). Subtract the continuum on the same clipped interval for ξ only. Add the common square correction \(2(-1)^k/3\) at positive orders. The complete resulting single-prime coefficient \(A_k\) differs from the negative completed logarithmic-derivative coefficient by a sequence of \(\ell^2\) norm less than 20. The proof uses the prime number theorem for the square channel and absolute convergence for every higher power. It applies simultaneously at every order, independently of any zero-location hypothesis. [Derivation, analytic constants and primary sources](Uniform_disk_proof.md#a-prime-only-test-on-growing-physical-intervals)

One can use entirely finite prime inputs at each order. Set \(X_k=210\lceil23^k/210\rceil\), let \(A_k(X_k)\) denote the clipped coefficient and let \(d_k\) be the explicit clipping debit (P2). Fix the upper sign and form
\[
 Q_n=\sum_{k=1}^n (A_k(X_k)-1-d_k)_+^2 .
\]
For each of ξ, χ₋₄ and χ₊₁₂ the all-degree contract is equivalent to \(Q_{N_j}<400\) along any one cofinal sequence of stages. Under reality the sum is bounded by the squared norm of the error. An interior zero forces exponentially large excursions of each sign in a positive proportion of every sufficiently long terminal block, so \(Q_n\) would diverge. The proof treats distinct nearest poles together and allows arbitrary multiplicities. The same conclusion holds for the lower sign. There is also a counting version using the family threshold \(S=6F'(9/4)/F(9/4)\). The proportion of upper-threshold exceedances must tend to zero on an unbounded sequence of logarithmically long blocks. Reality implies this even at the sharp threshold, through a spacing inequality for the critical-line phases. [Block proof, sharp threshold and monotone test](Uniform_disk_proof.md#a-prime-only-test-on-growing-physical-intervals)

**Finite-height consequence.** The arithmetic threshold 1 also admits a large finite proof independent of any assumption on the higher zeros. The known on-line zeros have coefficient mass at most \(S<1\). The unknown ordinates above \(T\) cost at most \(12(\log(qT)+1)\exp(3(k-1)/(2T^2))/T\) at order \(k\). This gives \(Q_n<400\) through **136,223,572,554,495,020,860,978,276** for ξ, **4,572,497,925,185,788** for χ₋₄ and **360,756,233,800,561** for χ₊₁₂. These are auxiliary coefficient orders. The numerical cutoffs use directed rational bounds and published verified heights. [Derivation of (P5) and height sources](Uniform_disk_proof.md#a-prime-only-test-on-growing-physical-intervals)

**Tier B · Remaining estimate.** The proof has not bounded \(Q_n\) independently of zero location as \(n\) grows. A prime prefix with \(\log X=o(n)\) automatically passes a subexponential test by absolute values. Every fixed prefix even converges to the same alternating square correction, of magnitude \(2/3\), for all three families. The computed arithmetic thresholds below distinguish all three from that fixed-prefix limit. Control of the signed single-prime contribution on growing addresses is the missing input in this route. The earlier finite eta-join falsifications and the conditional local Walsh donor theorem continue to describe their respective routes. [Eta joins](Uniform_disk_proof.md#geometric-eta-joins--exact-update-strip-convergence-and-six-nonreal-zeros) · [Walsh donor conditions](#height-ordered-walsh-donors-and-a-local-matching-theorem-at-the-catalan-edge)

**Tier C · Finite physical and theta checks.** The first column encloses the *infinite* single-prime coefficient at positive order 1, using the physical prefix through 30,030 plus its analytic tail. The thresholds come independently from physical theta moments and are cross-checked by summing the Euler derivative at 2. The final column gives a positive lower bound for the least eigenvalue of the checked Toeplitz matrix of completed coefficients. Every leading pivot was verified with integer arithmetic. Matrix size denotes the size of this coefficient test, independently of the established Jensen degree-13 triangle.

| Family | \(A_1\), outward | \(S\), outward | Matrix size | Lower eigenvalue bound |
|---|---:|---:|---:|---:|
| ξ | [0.0945302421, 0.1225472192] | [0.1381324630, 0.1381324631] | 16 | \(2^{-144}\) |
| χ₋₄ | [−0.2947032230, −0.2689459766] | [0.4561850179, 0.4561850180] | 17 | \(2^{-122}\) |
| χ₊₁₂ | [−0.2229519696, −0.1971947231] | [0.9322678469, 0.9322678470] | 17 | \(2^{-103}\) |

The 73-moment packet gives all 16 scalar comparisons in each family. The largest matrix covered by the common entry-error debit for ξ was 16 in the order-16 run. The 17-by-17 ξ comparison was inconclusive. Two fresh interpreters reproduced the 7,061-byte receipt byte-for-byte, SHA-256 `2271014b45e928ed0be3c1926eabceda3f8da2ad05d5af9cf797f587c50ca61e`. Independent rational logarithm enclosures reproduced the three height-prefix inequalities. The three initial growing-carrier stages gave \(Q_3=0\) with the conservative clipping allowance. The family-independent upper bound on the cube-and-higher channel norm is 2.6081693856. The [full proof and numerical budgets](Uniform_disk_proof.md#a-prime-only-test-on-growing-physical-intervals) specify the discarded source, moment, logarithm, clipping, and matrix errors. Coverage is **1.00** for the finite rational comparisons, **0.98** for the analytic reduction and inherited physical enclosures, and **0.00** for the required uniform bound on the actual \(Q_n\). These scores measure verification coverage. This work adds a paper proof and a Python receipt. The previously kernel-checked ξ triangle remains the Lean milestone. [Verifier](prime_laguerre_blocks.py) · [Numeric receipt](prime_laguerre_blocks.json)

~~~sh
set -o pipefail
python3 -B prime_laguerre_blocks.py | cmp - prime_laguerre_blocks.json
~~~

## Whole Jensen rows from one- and two-donor assignments

**Tier A · Finite-height transfer.** At a prescribed degree \(d\), one conjugate factor can be restored by a packet of distinct real factors. In the scaled reciprocal coordinate, a donor at squared radius \(u\) contributes \(1/[h(u/s-1)]^2\) to the leading discriminant, where \(s\) is the inverse real part of the conjugate factor's rate and \(h^2\) bounds its excess \(B\). Contributions from several donors add even when their signed displacements differ. The exact polynomial recurrence (D1) gives a square-free discriminant test for every finite packet, including repeated donor rates. The uniform bound after (D3) permits growing packets. [Proof, transfer conditions and neutral boundary](Uniform_disk_proof.md#collective-restoration-of-a-jensen-row-by-distinct-real-factors)

For the actual arithmetic application use the same verified ordinate \(T\), zero-free region and sector floor \(D(t)\) as in the earlier height inventory. At \(d=D(T+H)\), every potentially unsafe conjugate pair is represented by two positive-height zeros in \((T,T+H]\). All other factors are individually safe or verified real. Divide this interval into 64 half-open slabs \((T+x,T+y]\) in increasing order, numbered from zero. Give every possible pair in slabs 0–41 one distinct verified real donor, and every pair in slabs 42–63 two. These are allocations with multiplicity. A real factor can be used only once.

For one slab use \(h=\lfloor\sqrt{d(d-D(T+x))/(D(T+x)-1)}\rfloor+1\). For an eligible donor at ordinate in \((T-A,T]\) the rescaled inverse rate \(c\) is positive and at most 1, and
\[
 c\ge \left(\frac{T-A}{T+y}\right)^2
       \frac{1-\epsilon}{(1+\epsilon)^2},\qquad
 \epsilon=\frac{1}{4(T+x)^2}.
\]
This is direct inversion of the actual squared zero \(z=(\alpha+it)^2\) with \(|\alpha|\le1/2\). In a one-donor slab take the largest integer \(0\le A\le3H\) for which \(h(1-c)\), using this lower bound for \(c\), is at most \(1-h(h+2)/(d-h)-10^{-8}\). This supplies the strict cubic sign test. In a two-donor slab use the threshold \(7/5\). If either \(h(1-c_i)\le3/4\), its own cubic passes, and the other real factor preserves reality. Otherwise both values lie in \([3/4,7/5]\). Recurrence (D2) certifies the signs
\[
 f_1(-2)<0,\qquad f_2(-2)>0,\qquad f_2(3/2)<0,\qquad f_2(8)>0 .
\]
The tests are multiaffine in \(B/h^2,\ h(1-c_1),\ h(1-c_2)\), so it suffices to evaluate eight corners on their full rectangular range. At \(-2\) the sign flips twice on adding the donors, placing at least two negative roots to the left by weighted Rolle and parity. The two sign changes to the right place two more, and \(8h<d\) keeps all four roots negative. The remaining \(d-4\) symbol zeros are at zero. The smallest outward sign margin over all four inventories exceeds 0.0299. Each inequality is evaluated with rational arithmetic.

**Counting without double allocation.** Allowed donor intervals are nested by their depths \(A\). Sort the distinct depths by increasing \(A\), and let \(I\) be the set of slabs whose allowed depth is at most \(A\). The count required there is at most \(U(I)+U(I\cap\{42,\ldots,63\})\), where for a union \(J\) of slabs,
\[
 U(J)=\sum_{\text{maximal consecutive runs }[i,j)}
 \left\lfloor\frac{(j-i)(H/64)L_{\rm hi}+2e}{2}\right\rfloor .
\]
Here \(L_{\rm lo},L_{\rm hi}\) bound the slope of the positive-ordinate counting main term over \([T-3H,T+3H]\) and \(e\) bounds its point error up to a constant that cancels. Each conjugate pair uses two positive ordinates counted with multiplicity. Adjacent bins share endpoints by the half-open convention. Available verified donors number at least \(\max(0,\lceil A L_{\rm lo}-2e\rceil)\). If this covers demand at every distinct depth, allocating the nearest unused donors in that order satisfies every request. This proves existence on the physical height intervals even though the exceptional zero locations are unknown. The signed theta check below tests the alternative of producing individual donors from actual physical source data. [Earlier sector floor and count formulas](#height-ordered-walsh-donors-and-a-local-matching-theorem-at-the-catalan-edge) · [Published ξ zero verification](https://arxiv.org/pdf/2004.09765) · [Character zero verification](https://arxiv.org/pdf/1305.3087) · [Character zero-free region](https://arxiv.org/pdf/math/0510570)

| Family and zero-free input | \(H\) | Row-zero degree through | All shifts, degree through | Least certified spare donor count |
|---|---:|---:|---:|---:|
| ξ, published region | 12,500 | 9,230,808,836,720,711,248,073,267 | 9,230,808,836,661,454,614,343,890 | 145 |
| ξ, 2026 preprint region | 12,500 | 9,262,581,859,827,309,502,721,850 | 9,262,581,859,767,948,306,575,546 | 38 |
| χ₋₄ | 245 | 649,971,393,741,164 | 649,971,045,650,694 | 10 |
| χ₊₁₂ | 168 | 72,220,538,514,576 | 72,220,427,005,798 | 6 |

The third column also covers the triangle \(d'+n\le d\) by degree descent. The fourth combines it with the established rotated Bessel high-shift criterion: if that criterion starts at \(n_*\) for the displayed row degree \(d\), then \(d'\le d-n_*+1\) covers every shift by the triangle for \(n<n_*\) and by the high-shift condition for \(n\ge n_*\). With the published inputs the row-zero ceiling increases by 13,531,752,308,524,373 degrees for ξ, 2,337,360,532 for χ₋₄ and 536,732,268 for χ₊₁₂, relative to the earlier 32-slab assignment. The ζ preprint calculation is listed separately. [Published ξ region](https://doi.org/10.1007/s40993-023-00498-y) · [Bellotti–Trudgian–Yang preprint](https://arxiv.org/abs/2603.21490) · [Zeta count](https://arxiv.org/abs/2107.06506) · [Character count](https://arxiv.org/abs/2005.02989)

**Tier B · Scope of the assignment.** On these same 64-slab grids, the conservative supply minus demand for the one-donor-only rule reaches −3,777, −3,840, −42 and −29, respectively. Allocating two to every pair gives −12,782, −12,838, −145 and −102. Those failures concern the inventory bounds. The mixed schedule was chosen after testing candidate allocations and was checked anew against every depth. The resulting allocation is sufficient, and its optimality remains undetermined. For cofinal closure one still needs an arithmetic supply of disjoint real factors at the eligible rate distances at every required stage, or coverage by other safe blocks. A verified supply at a fixed height gives finite progress. The \(\sqrt m\) increase in usable distance describes an actual trade against the \(m\) factors consumed.

**Tier C · Physical source check and replay.** The reflected, square-cutoff theta packet gives the following intervals for real donor radii \(u\), with a strict sign change of \(F(-u)\) on each interval. Their brackets are respectively \(+\) to \(−\) and \(−\) to \(+\).

| Family | First radius interval | Second radius interval | Positive anchor \(s_*\) for the omitted Taylor tail |
|---|---:|---:|---:|
| ξ | [192, 200] | [440, 448] | 64 |
| χ₋₄ | [32, 40] | [104, 112] | 51 |
| χ₊₁₂ | [8, 16] | [40, 48] | 42 |

The verifier reads the same 73 physical coefficient bands, widens them by the missing-source error, and uses their positive lower bounds at \(Y=(s_*-1/2)^2\). The remaining Taylor tail at the largest endpoint \(R\) is bounded by \((R/Y)^{73}(U(Y)-\sum_{k=0}^{72}\underline a_kY^k)\), at most \(10^{-30}\) for each chart. The finite polynomial is evaluated by signed rational Horner intervals. For the model pair from (D1), across both genuine donor intervals in each family the cubic discriminant is negative, while the two-donor quartic has four real roots. No off-line completion zero is placed at the model location. This uses the actual theta-packet addresses and both reflected arms through the existing source receiver. [Physical packet and its quadrature budgets](#signed-arithmetic-packets-at-critical-points-and-on-larger-circles) · [Verifier](collective_donors.py) · [Receipt](collective_donors.json)

The verifier also compares exact Sturm counts with square-free discriminants on 14 strict and 60 neutral parameter cases, verifies the symbolic triple-contact boundary for every admissible even integer, and checks the uniform estimate on packets of 4 through 1,024 donors. The finite rational and symbolic checks have verification coverage **1.00**, the paper reduction with its inherited arithmetic and published analytic inputs **0.97**, and the unrestricted §5(1) claim **0.00**. The new degree bounds are paper results with replayable arithmetic. The kernel-checked triangle remains \(d+n\le13\) in each family.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B collective_donors.py | cmp - collective_donors.json
~~~

## Complete rows from neighboring zeros above the verified height

**Tier A.** The partner of a potentially unsafe conjugate factor can be another conjugate factor from the unverified interval. The joint differential symbol has a quartic whose four signs are controlled by (D4). This allows a second extension using only the total number of zeros in short height intervals above \(T\). [Exact quartic, error bounds and large-degree limit](Uniform_disk_proof.md#pairing-neighboring-completion-factors-of-either-type)

Order all square-variable factors above the verified positive ordinate \(T\) by ordinate with multiplicity, resolving ties in any order. A real factor comes from one on-line positive zero, a conjugate block from a pair of positive off-line zeros with the same ordinate. Pair adjacent factors on this list. For \(D_0=D(T)\) set
\[
 L=\left\lfloor\sqrt{(1+\epsilon)(D_0-1)+1}\right\rfloor,\qquad d=L^2 .
\]
Every conjugate factor on this list has \(w_i\le1/(D_0-1)\). Direct outward evaluation gives \(D(T+T/20)\ge d\), so only pairs containing an ordinate at or below \(T+T/20\) can need repair. For any such pair, the ordinates differ by at most \(g=\lfloor2e/L_{\rm lo}\rfloor+1\). Indeed the positive zero count strictly increases in every interval \((t,t+g]\) with \(T\le t\le T+T/20\), using the existing slope and count-error bounds over \([T-T/10,T+T/10]\) and \(g<T/20\). A new ordinate supplies at least one new factor, even if it represents two off-line zeros. Equal ordinates have zero separation. This proof uses no on-line fraction above \(T\).

For the factor at height \(t\) and displacement \(\alpha\), the inverse real rate is
\[
 s(t,\alpha)=\frac{(t^2+\alpha^2)^2}{t^2-\alpha^2}\in[t^2,t^2+1] .
\]
This holds here since \(|\alpha|\le1/2,\ t\ge T>2\). The real case is \(s=t^2\). Hence \(|c-1|\le 2g/T+(g^2+1)/T^2\) when centering either member. Use \(A=\lceil L[2g/T+(g^2+1)/T^2]\rceil\) in (D4). For one real and one unsafe member use the cubic test with \(h=\lfloor\sqrt{d\epsilon}\rfloor+1\). A pair entirely of safe factors may be left as two individually safe factors. This covers the whole genus-zero product with mutually disjoint assignments.

| Family and region | \(\epsilon\) | \(g\) | \(A\) | Row-zero degree through | Every shift, degree through |
|---|---:|---:|---:|---:|---:|
| ξ, published | 1/400 | 7 | 15 | 9,253,885,781,729,686,477,389,025 | 9,253,885,781,670,353,881,930,777 |
| ξ, 2026 preprint | 1/400 | 7 | 15 | 9,285,738,237,138,572,962,107,664 | 9,285,738,237,079,135,670,273,256 |
| χ₋₄ | 1/160 | 4 | 9 | 654,020,883,164,224 | 654,020,533,952,466 |
| χ₊₁₂ | 1/160 | 4 | 9 | 72,668,975,652,100 | 72,668,863,784,935 |

At each row-zero degree \(d\) the full triangle \(d'+n\le d\) follows. The every-shift column also uses the rotated Bessel estimate as in the preceding assignment. The entries increase the old sector floor by approximately 0.25% for ξ and 0.625% for the characters. Physical prime and theta data furnished the earlier auxiliary coefficient tests. The indices here are actual Jensen degrees. The regions, heights and counting constants are the same published inputs as in the preceding section, with the 2026 ξ preprint shown separately. [Zeta zero inventory](https://arxiv.org/pdf/2004.09765) · [Character zero inventories](https://arxiv.org/pdf/1305.3087) · [Zeta count](https://arxiv.org/abs/2107.06506) · [Character count](https://arxiv.org/abs/2005.02989)

**Tier B.** The finite increase uses an estimate for factors just outside their own sector limit. It provides no certification of the locations of higher completion zeros and therefore cannot be iterated by treating the new Jensen degree as a verified zero height. At the growing derivative edge, pairing unsafe factors with each other leaves at most one unassigned factor per bin of width \(d/(2h_n)\). The outstanding requirement concerns those residual factors on a cofinal sequence.

**Tier C.** The smallest rigorous negative-sign margin at either quartic test point exceeds 0.4541 over all four parameter sets. The cubic sign margin exceeds 0.2865. The choice of \(\epsilon\) and the square degree are sufficient parameters for a reproducible comparison. No optimum is claimed. Confidence is **1.00** for the exact inequalities, **0.97** for the analytic transfer using the cited zero results, and **0.00** for unrestricted §5(1). Two fresh interpreters reproduced the 6,526-byte receipt byte-for-byte, SHA-256 `2c16e90f95c8c92330dc437977775517ba6f4cc247116da64efff1d51e5d888d`. A separate replay with the earlier rational logarithm implementation confirmed the four sector inputs and both sides of all eight reported high-shift cutoffs. The reproduction command is the one in the preceding section. [Numeric receipt](collective_donors.json) · [Verifier](collective_donors.py)

## Zero counts from a positive-axis derivative and reflected theta signs

**Tier A.** At the positive squared coordinate \(A=T^2\), one logarithmic derivative of order \(k\le\sqrt{A-1/4}\) gives a weighted inventory of *all* zeros. Subtract the lower weights of actual sign-bracketed zeros on the negative axis. An upper remainder below one certifies completeness with multiplicity in the closed disk of radius \(A\). At any other radius \(R\), the sufficient thresholds are \((2A/(A+R))^k\) for completeness and \(7/4\) times this quantity for excluding all nonreal pairs. To give a statement about ordinates through \(t\), use \(R=t^2+1/4\), since a squared zero has modulus \(t^2+\alpha^2\) with \(|\alpha|\le1/2\). The criterion applies separately at each height and at unbounded heights. [Derivation, converse with multiplicities, and first omitted prime-power law](Uniform_disk_proof.md#a-positive-count-of-missing-zeros-from-an-euler-derivative-at-moving-height)

**Tier C.** Below, counts refer to simple zeros in the closed disk of radius \(T^2\) for the *actual* three functions. Each tabulated residual is an outward upper bound after subtracting the listed theta brackets, some of which are outside the counted disk. The reference Euler calculation kept all 70 physical prime-power addresses through 256, with the character evaluated at each address. No published zero table enters these counts.

| \(T\) | \(k\) | ξ count | χ₋₄ count | χ₊₁₂ count | Residual upper bounds in the same order |
|---:|---:|---:|---:|---:|---|
| 31.5 | 31 | 4 | 10 | 15 | 0.000117, 0.000237, 0.000206 |
| 55.5 | 55 | 11 | 23 | 32 | 0.000089, 0.000397, 0.000363 |
| 79.5 | 79 | 21 | 37 | 51 | 0.000102, 0.000364, 0.000403 |

Using the rounded residual and the general-radius threshold gives the following stronger ordinate cutoffs. At the third anchor these certify **24 simple zeros through 88.76 for ξ, 42 through 87.47 for χ₋₄, and 57 through 87.37 for χ₊₁₂**. At the first two anchors the corresponding triples of cutoffs are (40.80, 40.06, 40.21) and (64.94, 63.42, 63.51). The receipt gives both the integer hundredths and the counts at each cutoff.

At the last height the full disk has radius \(6320.25\). Taking \(Y=3160.125\), the previous disk-transfer theorem shows that every rescaled Jensen row \(H_d\) has only simple negative zeros within \(|z|\le Y\) for \(d\ge88^{272},88^{424},88^{542}\) respectively. The constants use the physical lower bound for \(F(0)\) and a real gamma upper bound for \(F(8Y)\), rounding its positive \(s\)-coordinate upward to an integer with integral gamma argument. These independently reconstructed disks extend the earlier signed-packet tests. The literature-based height and whole-row bounds elsewhere in this file already go much further.

**How many Euler addresses matter?** Repeating all nine counts with the possible addresses \(2,3,4,5\) gives upper residuals at most **0.352874**. For this prefix the circle bound alone misses the threshold on all nine cases. The monotone integer-tail bound (T6) at 7 brings every case below one. The respective tail bounds at the three heights are 0.207417, 0.120024, and 0.068004. Separating the prime 7 and bounding every integer from 8 proves that the full omitted correction has signs \(-,+,+\) for ξ, χ₋₄ and χ₊₁₂, respectively. At the smaller orders \(7,13,19\), using only the conductor, gamma and pole terms with a rigorous debit for the *entire* Euler sum, all nine counts pass again. The largest such upper residual is 0.559235. The real-zero side always comes from the actual modular theta transform.

Equation (T5) predicts the cutoff before any replay. At \(k/T\to1\) the signed prime-power correction at address 5 has exponential rate in \([0.16811199,0.16811200]\), and at 7 its rate is in \([-0.02848427,-0.02848426]\). At \(k/T\to1/4\) the rate at 2 is in \([-0.14358830,-0.14358829]\). The bounds refer to \(\log|\text{contribution}|/T\). They specify a threshold for computing the tilted moment. Its residual still depends on the positions of the actual real zeros.

**A check using the amplitudes of every adjacent pair.** Equation (T7) also passes at all nine stages. The grid consists of the quarter-ordinate sites and the refined bracket endpoints. The counting function receives these sites and physical amplitude intervals; it does not receive the bracket orientation or a classification of which intervals contain a root. Every adjacent pair contributes its rigorous lower bound, including the negative contribution possible for a same-sign pair. Normalize by the smallest power of two enclosing the absolute amplitude interval at each site. The first successful dyadic \(h\) is 32 at the first height and 64 at both later heights for all three families. At \(T=79.5\), the counts used 399, 435 and 465 sites, with upper remainders **0.000102, 0.000364, 0.000404**. The complete analytic target is a weighted sum of the adjacent products \(y_i y_{i+1}\) and their squares. These finite sites were chosen with the help of theta sign bisection. The experiment shows how to verify that choice directly using amplitudes. It supplies no a priori growing grid that succeeds at every stage.

**Multiplicity repair.** The converse for an unbounded sign-sample test needs to handle an even-multiplicity zero, which can give the same sign on either side. The regularization \(G=(1+\delta\partial_z)^m F\) removes inherited multiplicities from the target band in the real-rooted case, while converging back to the actual family. Its positive-axis count is within an explicit debit of the original count. Equation (T9) proves that success along some unbounded ladder is equivalent to the unrestricted contract even with multiple zeros allowed. On the nine finite charts the rational physical bands give \(F'(0)/F(0)<1\). The verifier uses \(m=4A=3969,12321,25281\) and \(\delta=1/(32m16^{2k})\). It encloses the perturbed amplitudes by widening the raw trapezoid interval by \(256F(0)16^{-2k}\) and the total by \(k64^{-k}\). All nine pass with the same \(h\) and the same displayed upper remainders at six decimal places. On the coarser \(16^{-k}\) amplitude allowance, eight pass; χ₊₁₂ at \(T=31.5\) misses the gate through \(h=128\). This is a loss of sufficient precision. Exact polynomial controls with multiplicities \(2,3,4,6\) independently check the decrease of the repeated-root count under successive positive differential steps. [Multiplicity proof and perturbation budgets](Uniform_disk_proof.md#a-positive-count-of-missing-zeros-from-an-euler-derivative-at-moving-height)

**Arithmetic and precision budgets.**

1. On the positive axis write \(s_0=T+1/2\), \(\alpha=(s_0+\mathrm{parity})/2\). The gamma entries in (T3) are \((\log(q/\pi)+\psi(\alpha))/2\) at \(j=0\) and \(-2^{-j-1}\zeta(j+1,\alpha)\) at \(j\ge1\), including the alternating derivative sign. Shift the argument by 96 and include Euler–Maclaurin terms through \(B_{78}\). For \(\zeta(p,a)\), the error after this truncation is at most twice \(\left|B_{80}\binom{p+78}{79}/(80a^{p+79})\right|\). For \(\psi(a)\) it is at most \(2|B_{80}|/(80a^{80})\). These follow by including the next term, then bounding the periodic Bernoulli function in the integral remainder by \(|B_{80}|\). The digamma formula follows also by taking the finite part at \(p=1\). Use positive rational arithmetic and 560-bit dyadic intervals for evaluation. On \(|v|=1/4\) the omitted Euler budget through 256 is \(k4^k256^{1-\sigma}/(\sigma-1)\) with \(\sigma=\lfloor1/2+T/\sqrt2\rfloor\). It is at most \(2^{-105},2^{-193},2^{-281}\) at the three stages. The final absolute interval width of each reference moment is below \(10^{-12}\) even after the gamma and source debits. A second receiver forms the Taylor logarithm directly from the 73 physical moment intervals at \(s_0=16\) for orders 1, 4 and 8 in each family. If \(\tau\) bounds the missing physical Taylor tail on \(|z|\le3A/2\), the error in its \(v^j\) coefficient at \(A(1-2v)\) is at most \(4^j\tau\). All nine independently obtained intervals intersect the Euler intervals and have width below \(10^{-20}\). [Digamma and polygamma formulas](https://dlmf.nist.gov/5.15) · [Euler–Maclaurin remainder](https://dlmf.nist.gov/25.11#iii) · [Inherited physical interval generation](signed_lobe_packet.py)
2. On the negative axis restore the full reflected modular theta density and use the Fourier trapezoid with step \(1/128\), keeping indices \(-512,\ldots,512\). The script evaluates the positive half with reflection weights and keeps the actual source addresses, signs, square cutoffs and first cube onsets \(8,27,125\) used by the physical packet. For \(|\Im u|=1/4\) and \(x=\Re u\ge0\), put \(y=m^2e^{2x}\). Each source has magnitude at most \(512y^3e^{-y/5}\le 2^{24}e^{-y/10}\), by the three explicit theta formulas and \(\cos(1/2)\ge7/8\). Since \(y\ge m+2x\), integration and modular reflection give strip-boundary \(L^1\) norms below \(2^{32}\). Poisson summation and shifting the Fourier contour give a whole-line integral aliasing error at frequency \(|t|\le110\) of at most \(2^{33}e^{110/4}/(e^{64\pi}-1)\). The script evaluates the sum in units of 128 times the full integral. The aliasing error in those units is below \(2^{-188}\).
3. For \(x\ge4\), \(y\ge2800+(m-1)+200(x-4)\), so summing the same bound over the discarded lattice has error below \(2^{-340}\) in raw sum units. On \([0,4]\), the omitted real sources lie past the three stated onsets. Each is bounded by \(512m^4e^{-\pi m^2/q}\), by \(e^{2x}\ge1+2x\) and the explicit source factors. Their consecutive envelope ratio is below \(1/2\) on each tail. Even the ξ tail starting at 9 is below \(2^{-300}\) per node. Inside the retained source list, point terms with \(\pi m^2 e^{2x}/q\ge512\) have exponential weight at most \(e^{-512}\); all retained polynomial prefactors are below \(2^{62}\). The remaining amplitudes are evaluated with the existing 720-bit outward intervals. The sign routine uses a dyadic cosine step from the degree-128 Taylor polynomial at \(t/128\), with error below \(2^{-690}\). Clamping into \([-1,1]\) cannot increase the error. In the cosine recurrence the perturbation of the step costs at most \(j^2\,2^{-690}\) by \(|T'_j|\le j^2\), and summing the rounding errors costs at most \(j^2\,2^{-720}\) by \(|U_i|\le i+1\). These bounds, the amplitude intervals, and the strip estimates fit within the **\(2^{-170}\) sign threshold in raw sum units**. Bisection uses only strict signs. Each final bracket contributes at most \(2^{-26}\) of rounding width at each of the three reference stages. The receipt encodes a bracket \([b/2^e,(b+w)/2^e]\) by \([b,e,w]\).
4. Withdrawing the last listed interior zero makes the residual exceed one in every reference case. Injecting an off-line pair obtained by squaring \(1/2+i(T-1/4)\) and taking its conjugate increases the residual by at least \(7/4\) in every case. The injected factors are algebraic controls. They do not represent zeros of the actual completions.

**Tier B.** No estimate here furnishes the weighted real inventory at unbounded heights. The short Euler prefix and the first-omitted-source rate control the total against which that inventory can be checked. A proof that the signed-theta lower sum stays within \(7/4\) of the total along an unbounded ladder would close the all-degree and finite-prefix quantifiers. Coverage is **1.00** for the exact interval comparisons, **0.98** for the paper argument with its stated analytic remainder bounds, and **0.00** for that unbounded placement claim. These are verification-coverage scores. [Proof](Uniform_disk_proof.md#a-positive-count-of-missing-zeros-from-an-euler-derivative-at-moving-height) · [Verifier](tilted_zero_count.py) · [Receipt](tilted_zero_count.json)

Two fresh interpreters reproduced the 13,020-byte receipt, SHA-256 `c43a8edf7525b0d44053fc5457abdf0fd8ec931ac98832cb9ce57ce5c38dd5b2`. An independent rational reader checked the nine final radii, their next hundredth, all reported counts, and the regularization schedules.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B tilted_zero_count.py | cmp - tilted_zero_count.json
~~~

## Prescribed-grid tests of the circular count

**Tier A.** The circular count uses the real weight \(1/(1+(t/T)^{2k})\). Its maximum is one, so low zeros can be counted on the same uniform grid as high zeros. The total over *all* zeros comes independently from \(k\) samples of the Euler logarithmic derivative. At the prescribed asymptotic parameters its absolute difference from the elementary zero-count main term tends to zero. With a slowly shrinking symmetric horizontal shift to resolve possible multiple real zeros, the main term less the sampled lower count tends to the total number of actual off-line zeros, with \(+\infty\) allowed. The preassigned grid uses \(O(T\log T(\log\log T)^2)\) frequencies. An unconditional upper bound for this deficit is \(o_q(T/\log^b T)\) for each fixed \(b>0\). These estimates have different force: excluding even one off-line conjugate pair requires a cofinal upper bound strictly below two. [Weight and contour identity, deterministic schedule, limit and density bounds](Uniform_disk_proof.md#a-prescribed-theta-grid-whose-deficit-counts-the-off-line-zeros)

**Tier C.** Each finite chart used \(k=T/4\), with ordinate samples fixed before evaluating any theta signs. The half-unit grid alone passed the full multiplicity test on all eighteen charts. Each amplitude upper bound in the table includes the entire omitted Euler sum. The counts refer to positive ordinates, and each counted zero is simple.

| Target height \(T\) | Sampled through | Half-unit sites | Counts for unshifted ξ, χ₋₄, χ₊₁₂ | Largest upper deficit, over three families and both shifts |
|---:|---:|---:|---|---:|
| 32 | 56 | 113 | 4, 10, 16 | 0.342854 |
| 64 | 88 | 177 | 14, 28, 39 | 0.322758 |
| 96 | 110 | 221 | 28, 47, 64 | 0.412182 |

The three counts at each height also held for the functions shifted by \(\eta=1/8\). These are separate checks. The unshifted columns certify the original completions directly. At height 96 they also give a Jensen disk of squared-coordinate radius \(Y=4608\): all zeros of the rescaled row \(H_d\) there are simple and negative for every integer \(d\) from **992,659,542** for ξ, **2,743,716,780** for χ₋₄, and **4,415,004,470** for χ₊₁₂. To compute these anchors we rounded the positive evaluation radius upward for \(F(8Y)/F(0)\), obtaining binary exponents \(354,540,685\). Then we used the existing polynomial starting-degree theorem with \(K=B(1+8\lceil\log_2(1+4B)\rceil)\) and \(d\ge K(K+1)\). The literature-based verified heights elsewhere in this workbench are larger. The new finite result tests the prescribed physical sampling mechanism. [Polynomial degree transfer](Uniform_disk_proof.md#tier-a--polynomial-starting-degrees-for-growing-jensen-disks)

The finer \(1/8\) grid gives another direct finite-prefix conclusion on these same data. Spending its remaining margin on the sector test gives **all Jensen shifts through degree 10,359 for ξ, 10,192 for χ₋₄, and 10,203 for χ₊₁₂**. Each integer is the last one passing the reported conservative comparison \(U(1+(d/R)^k)<2c_0\). This result uses the newly sampled physical signals, the finite contour error bounds, and the Walsh theorem. It is independent of the previously cited high zero inventories. It is a paper certificate for the full row; the existing kernel-checked triangle is still \(d+n\le13\).

At unbounded degrees the same exceptional-count limit can now be taken directly in the actual Jensen polynomials. Through spectral height \(T\), the component matching has starting-degree order \(O_q(T^2\log^4(2T)/e^2)\) for spectral displacement tolerance \(e\). It gives a multiplicity-preserving match on whole local components, including multiple and tightly spaced zeros. On the prescribed shrinking-strip ladder this yields the unconditional density bound for the Jensen roots *outside* that strip. The verifier checks a frequency cluster containing a double zero and a neighboring simple zero at distance \(1/4096\), together with two separated off-line singletons. A direct exact rectangle count in the Jensen polynomial returns 3, 1, 1 on the three positive-ordinate boxes. [Jensen comparison and degree schedule](Uniform_disk_proof.md#transferring-the-off-line-count-to-the-actual-row-zero-jensen-polynomials)

The interval restoration theorem also controls **exact reality** locally. A band containing \(m\) on-line and \(u\) off-line source zeros yields \(m+u\) Jensen zeros, including at least \(m\) exactly on line. For \(u=0\) all are simple. At the exact test degree 29,200,145,280 the separated polynomial model gained \(0,1,2,3\) real roots on the measured band through successive restorations. Moving the off-line pair to the same ordinate at displacement \(1/4\) gave the same real counts with five final roots in the band. At displacement \(10^{-9}\) these counts became \(2,3,4,5\), all five final roots real. Each real count uses exact rational Sturm calculations and each whole-band count uses rational complex rectangles. For the actual shifted completions the parent-disk argument supplies a density bound for all off-line Jensen roots. The analogous conclusion for the original completion uses its own off-line source multiplicities. [Interval proof](Uniform_disk_proof.md#exact-reality-in-individual-height-intervals)

The actual bracket positions give smaller starting degrees on disks substantially larger than \(Y=4608\). In the table, the second column is a radius in \(z\) valid for reality at **every row-zero degree**. The last three columns describe a larger disk valid from the indicated degree onward. The certificates use just the finite sign charts, the first two theta moments, and the sector and restoration arguments.

| Family | Squared radius real at every degree | Larger squared radius | Starting degree on larger disk | Exact number of simple negative roots there |
|---|---:|---:|---:|---:|
| ξ | \(35721/16\) | \(8100\) | 306,362 | 25 |
| χ₋₄ | \(1024\) | \(522729/64\) | 922,560 | 44 |
| χ₊₁₂ | \(44521/64\) | \(525625/64\) | 2,037,756 | 60 |

The computation selected circles at ordinates on the \(1/8\) mesh. For the all-degree column it took the largest passing ordinate below 96 on that mesh. For the outer disks it minimized the sufficient starting degree among ordinates from 90 through \(95+7/8\). On the all-degree disks, the exact simple-root counts are 8, 10 and 12 from degrees 9,702, 9,312 and 9,506, respectively. Below those thresholds the all-shift sector certificate establishes reality. These are direct theta-based results. The earlier literature-based disks remain larger. [Bracket formula and treatment of the exterior zeros](Uniform_disk_proof.md#spending-a-measured-sign-bracket-on-a-jensen-disk)

The unit-spacing grid passed the full count on **10 of 18** charts and the pair-exclusion test on 12. Its upper deficit reached 8.143599 for shifted χ₊₁₂ at \(T=96\). At spacing \(1/4\) the largest upper deficit over all eighteen was 0.247548; at spacing \(1/8\) it was 0.192484. The general obstruction is that two or any even number of crossings inside one cell can have identical endpoint signs. Refining the gain on those same endpoint values cannot distinguish them. The proof of (C3) addresses this at growing height with a phase-speed bound, a shrinking shift and a grid prescribed as a function of \(T\). The finite charts use deliberately short uniform charts for checking the mechanism; they are distinct from the asymptotic schedule.

**Precision and checks.**

- The finite total uses \(D_k\) from (C1)–(C2). Write \(w=T e^{i\theta_l}\), \(d_{\max}=a+1/2+\eta\). For each horizontal translate, after retaining its constant \(\pm\eta/4\), the gamma error is at most \([d_{\max}^2/(2(1-d_{\max}/T))+d_{\max}+1]/(4T)\). Euler–Maclaurin gives \(|\psi(Z)-\log Z+1/(2Z)|\le1/(4|Z|^2)\) for \(\Re Z>0\): separate \(-1/(12Z^2)\) and use \(\sup|B_2(\{x\})|\le1/6\) and \(\int_0^\infty |Z+x|^{-3}dx\le|Z|^{-2}\). Then expand \(\log(w+a+1/2\pm\eta)\) with its geometric remainder. The additional ξ pole error is at most \((1/2+\eta)/(T-\eta-1/2)\). At each node take \(b=\lfloor1/2+\Re w-\eta\rfloor\), conservatively rounding down. Bounding \(\Lambda(n)\le\log n\le n/2\) bounds \(|L'/L|\) by \(2^{-b}(1+2/(b-2))\). The resulting Euler debit after averaging and multiplying by \(T/2\) is at most **0.093768** on all charts. The finite receiver verifies \(|\Im(\mathcal L'/\mathcal L)|\le1\) on each horizontal segment using \(\pi/4+1/(2T)+1/(2T^2)+2\delta/(T-\eta-1/2)\) and the largest of those \(L'/L\) bounds. The sum of the absolute weights of the two translates is thus at most \(1/(1-\eta^2/2)\). This factor and the \(\eta/4\) shift debit are included. The trigonometric enclosures use alternating Taylor remainders at orders 41 and 40 on \([0,\pi/2]\); logarithms and \(\pi\) use the previous rational receivers. [Digamma source](https://dlmf.nist.gov/5.11) · [Interval implementation](circular_zero_count.py)
- The time lattice is \(1/128\) on both arms through \(|u|=4\), with the exact physical address ledgers through 8, 27 and 125. At \(\eta=1/8\) the source multiplier is \(\cosh(\eta u)\). On the displaced contour \(|\Im u|=1/4\) and \(x=\Re u\ge0\), one has \(|\cosh(\eta u)|\le e^{\eta x}\), so each shifted source is bounded by \(512y^4e^{-y/5}\le2^{31}e^{-y/10}\) with \(y=m^2e^{2x}\). The full strip-boundary integral is below \(2^{38}\). At all tested frequencies the Poisson aliasing debit in units of 128 times the whole-line integral is at most \(128\cdot2^{39}e^{110/4}/(e^{64\pi}-1)<2^{-170}\). The discarded time tail is below \(2^{-330}\) in those units. On the retained interval the real multiplier is below two; use the previous source-tail, cosine-recurrence and rounding bounds, including the 720-bit rational exponential. The resulting total error fits in the raw-sign allowance \(2^{-160}\). Both halves and the unit address are counted with the original reflection weights. [Physical formulas and unshifted budgets](#zero-counts-from-a-positive-axis-derivative-and-reflected-theta-signs)
- The amplitude receiver discards sites with raw magnitude at most seven times the error allowance and evaluates the polynomial \((x^2-x)/2\) over every adjacent retained pair after the amplifier \(S_{32}\). All normalized input intervals have absolute lower bound at least \(1/3\), including outward rounding to 24 fractional bits before amplification. Amplified endpoints are rounded outward to 560 fractional bits. The exact rational sign-change test is replayed alongside the amplitude sum. A quotient-ring calculation independently checks (C1) at twelve orders on a product with both a real double zero and a conjugate pair in the parabola. A fixed-mesh polynomial guard sees one of three real roots as a sign change before shifting, and sees all three after shifting.
- The six time grids were also evaluated by a separately implemented quadratic-phase convolution, covering 881 frequencies for each family and shift. The convolution uses 256-bit dyadic chirps. Starting with \(e^{i/2048}\) and \(e^{i/1024}\), update their linear and quadratic phases by rounded complex multiplication. In Euclidean norm each multiplication incurs less than \(2\cdot2^{-256}\) rounding error. Induction bounds the linear phase error by \((10n+4)2^{-256}\) and the quadratic phase error by \(64(n+1)^2 2^{-256}\) through \(n=880\); all intermediate phase magnitudes are below two. Each raw time grid has absolute coefficient sum below \(2^{18}\). This budget, the dyadic coefficient rounding and the final projection give an absolute Fourier error below \(2^{-195}\) for the *finite clipped sum*. The previous analytic debits still apply to transfer it to the completion. In all 5,286 comparisons the packed integer convolution and the direct cosine recurrence agreed to at least **234 binary fractional bits** in raw units. Additional short signed-convolution controls include zero and constant arrays.
- For each unshifted half-unit chart, inserting \((z+99)^2+8^2\) leaves all real signs unchanged and moves the rigorous lower residual above one. Inserting a much more distant pair at \(-10^8\pm i\) leaves all nine of the tested upper residuals below \(1/2\). Both statements follow from the exact added pair weight, without sampling the modified function. This checks precisely where the independent total can distinguish an off-line pair.

- In the fixed-width regime \(k/T\to1/4\), (C4) gives a persistent prime-power sine series. The absolute sum of its amplitudes is at most **0.028092026661** for ξ, **0.002683743947** for χ₋₄, and **0.000132481950** for χ₊₁₂. The first active addresses, respectively \(2,3,5\), dominate the combined tail by at least 0.022263229906, 0.002415819429 and 0.000101144039. Thus the correction takes both signs along continuous-height subsequences, for instance by setting the first sine alternately to \(+1\) and \(-1\). The verifier uses physical prime powers through 31. Beyond that clip the absolute amplitudes are bounded by \(8n^{-6}\), giving total tail \(8/(5\cdot31^5)\); its square bounds the omitted sum of squares. The receipt also encloses the mean square. This oscillatory omitted-source law differs from the positive-axis tilted weights in (T4). The wider contour schedule in (C3) makes its Euler debit tend to zero.

**Tier B.** The deterministic limit and density estimate leave an absolute gap. The measurements could still diverge slowly, or converge to a positive even integer if the exceptional list were finite. A proof of \(\liminf(D-V_j)<2\) for the three actual signals would discharge the unrestricted Jensen quantifiers. Coverage is **1.00** for the exact comparisons, **0.98** for the paper results including quadrature and density inputs, and **0.00** for that unbounded inequality. [Proof](Uniform_disk_proof.md#a-prescribed-theta-grid-whose-deficit-counts-the-off-line-zeros) · [Verifier](circular_zero_count.py) · [Numeric receipt](circular_zero_count.json)

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B circular_zero_count.py | cmp - circular_zero_count.json
~~~

Two fresh interpreter runs reproduced the 16,688-byte receipt, including all three real-factor restoration controls and all six bracket-based disk certificates. SHA-256 is `d39bb25750301cd955a2d79f189d79381f99773aff838f24e6a6d5531edf9496`.

## Physical dilation tests at dyadic centers

**Tier A.** With \(w=1/2+h+i\tau\), the dyadic covering theorem turns the unrestricted Jensen claim into a fixed capture threshold \(7-4\sqrt3\). A periodic arithmetic source \(A\) and a correction \(C\) satisfy that threshold whenever their bounded backward residual obeys (H5). A separate identity (H6) counts the local zero mass with one Euler sample at \(2+i\tau\). Positive combinations and the fixed secant kernel (H8) reduce the sufficient collar half-width to order \(\log\log T\) at stage height \(T\). Its remaining input is the actual placement of sufficiently many near-line clusters in the collar. [Fixed threshold and exact residual formula](Uniform_disk_proof.md#a-constant-threshold-on-physical-dilations-at-every-height) · [Functional equation and local-count identity](Uniform_disk_proof.md#local-zero-counts-from-one-euler-sample-and-a-logarithmic-collar)

**Tier C · Original zeros and Jensen prefixes.** At every integer center from 0 through 200, subtract the weights of the on-line zeros certified by disjoint sign changes inside the chosen collar. The target half-width is \(1/2\). The original unshifted theta grid sampled through 220 and refined strict sign brackets to width \(1/512\), or retained the larger reliable bracket if a midpoint was indeterminate. The single complex Euler sample at each center retained the source addresses \(n=p^k\le128\). All 603 charts passed completeness at collar half-width 12. The counts through 200.5 include every positive ordinate with multiplicity, and all listed zeros are simple. The final center also excludes pairs farther out by spending its measured residual on the explicit pair cost.

| Family | Complete charts at half-width 8 | Complete charts at half-width 12 | Positive simple zeros through 200.5 | Pair exclusion through | All shifts, degrees up to |
|---|---:|---:|---:|---:|---:|
| ξ | 201 / 201 | 201 / 201 | 79 | \(13117/64\) | 42,005 |
| χ₋₄ | 100 / 201 | 201 / 201 | 123 | \(13059/64\) | 41,635 |
| χ₊₁₂ | 33 / 201 | 201 / 201 | 158 | \(13029/64\) | 41,444 |

The largest half-width-12 upper residuals were 0.982674, 1.312711 and 1.598472 respectively; the completeness threshold is \(\log5\). At half-width 32 the upper residuals on **all** charts were below 0.77. For the last column take the floor of the squared pair-exclusion height. The critical strip then gives the sector bound for every nonreal completion factor, and Walsh convolution and derivative-cone preservation give every Jensen shift through that degree. These are self-contained arithmetic improvements over the preceding physical height-96 tests. The existing ceilings using published zero inventories are larger. [Sector transfer on all shifts](Uniform_disk_proof.md#a-prescribed-theta-grid-whose-deficit-counts-the-off-line-zeros)

**Reducing the physical collar.** The four-sample positive portfolio uses \(c=3,4,5,6\), the same cutoff 128, and the same sign brackets. A half-width of **3** already gave all 603 complete counts. The individual-quadratic phase test in the proof guarantees positive weight even though the four arithmetic coefficients have alternating signs. Finite box debits use the larger of a direct interval sum and the midpoint weight less its analytic Lipschitz allowance. Forty-five separate exact rational evaluations checked the endpoint derivative of the partial-fraction identity for three portfolios, including a growing-order control.

The fixed hyperbolic-secant receiver (H8) gave the following stronger comparisons. Its prime-power cutoff was 16,384. All three used exactly the same measured sign changes as the preceding charts.

| Collar half-width | Complete out of 603 | Upper residual below 1/2 | Largest upper residual |
|---|---:|---:|---:|
| 1 | 569 | 427 | 1.164252 |
| 1.5 | 603 | 602 | 0.526440 |
| 2 | 603 | 603 | 0.292911 |

For the sign-only census, an omitted on-line zero contributes at least \(\operatorname{sech}(\pi/4)\); an omitted off-line pair costs more. The stricter bound of \(1/2\) also works when the previously counted boxes can contain arbitrary species. The arithmetic truncation upper allowance was \(12/128\) at every frequency. The gamma receiver shifts its digamma argument by 16, subtracts the 16 exact rational real reciprocal parts, and bounds the shifted error after \(\log z-1/(2z)\) by \(1/(4|z|^2)\). The recurrence for \(\cos(t\log n)\) starts from an 80-bit dyadic phase at each prime power. The error in the recurrence through \(t=200\) is at most \(4(201)^2 2^{-80}\) per phase by the Chebyshev derivative and rounding bounds; the total absolute prime coefficient sum is below 12 by the same Chebyshev estimate as the tail. Including the rounded amplitudes and the pole evaluation costs less than \(2^{-53}\), in addition to the analytic prime-tail and gamma allowances. [Fixed-function formula and width bound](Uniform_disk_proof.md#one-fixed-hyperbolic-secant-and-the-width-obstruction)

The growing positive-combination schedule was also evaluated at \(T=2^{32},2^{128},2^{512}\), with orders 5, 7, 9 and collar half-widths 90, 126, 162. This evaluated the **total only**; there are no new θ sign measurements at those heights. For example the three weighted totals at \(2^{512}\) lie in \([5330.520351,5330.520352]\), \([5351.451090,5351.451092]\), and \([5368.038309,5368.038310]\) for ξ, χ₋₄, and χ₊₁₂. At this stage all Euler terms together cost at most \(81\cdot10^{-9}\). The elementary logs use the outward \(\pi\) box and a \(2\cdot2^{-80}\) budget per evaluation; the signed coefficients are exact rationals. An asymptotic formula predicts the weighted mass, while the proof requires an absolute residual below one half. [Growing schedule and Gaussian profile](Uniform_disk_proof.md#positive-combinations-reduce-the-collar-to-order-log-log-height)

**Tier C · Frequency tests.** The 50 distinct centers for each family used \(h=1/2,1/4,1/8,1/16\) at ordinates 0, 1, 4, 8, 16, 32 and 64, with every quarter-unit ordinate from 0 through 6 also tested at \(h=1/4\). The table counts strict passes. The corrected column uses the ordinary periodic source or its bounded division at the nearest previously verified boundary zero to reduce the energy in (H4).

| Family | Raw dilations, denominator 1 | Denominator 6 | Denominator 30 | Forward integral alone | Corrected forward integral | Smallest corrected gain, rounded down |
|---|---:|---:|---:|---:|---:|---:|
| ξ | 42 | 45 | 50 | 50 | 50 | 0.168302 |
| χ₋₄ | 36 | 41 | 43 | 50 | 50 | 0.558608 |
| χ₊₁₂ | 35 | 39 | 41 | 50 | 50 | 0.532837 |

The χ₊₁₂ tests at ordinate 64 illustrate the treatment of the tail. An initial upper bound using only the uniform source size and a coarse first-primitive estimate gave corrected gains of 0.066045 and 0.070698 at \(h=1/8,1/4\). Both missed the threshold. Enclosing the actual periodic primitives raised the certified gains to 0.851657 and 0.731414 on the same two charts. For the two ζ masks and the conductor-4 and conductor-12 waveforms, the exact pairs (source mean, mean square of its first mean-zero primitive) were respectively \((1/2,1/48),(1,1/9),(1/2,1/12),(0,20/9)\). In particular the raw χ₊₁₂ tail has leading energy \(20/(27X^3)\) when \((1+|\tau|)/X\to0\). [Tail law and uniform error](Uniform_disk_proof.md#the-omitted-periodic-tail-and-its-first-nonzero-energy-term)

Multiplying all sources by the dilation polynomial \(1+64\,256^{-s}\) inserts actual common zeros at \(3/4+i(2k+1)\pi/\log256\). For \(k=0,50,10000\) the gain of *any* direction of the modified families at the nearest quarter-grid ordinate is at most 0.017405, 0.003342 and 0.004364 respectively. The scale in these three tests is \(h=1/4\). The upper bounds follow directly from the inserted zero and do not depend on numerical optimization.

**Continuous small-scale coverage.** All 139 previously counted positive zeros through 96 were isolated again by strict unshifted signs, to width \(2^{-25}\). For each actual zero \(\rho\) the quotient \(F(s)/(s-\rho)\) had a rigorously positive lower modulus at \(\rho\). The smallest certified lower bounds over each family exceed 0.02087462, 0.02599464 and 0.03109548, respectively. Each record gives a box with a gain of at least one half throughout, including arbitrarily small positive \(h\). All boxes contain the half-width \(1/2048\) about their recorded ordinate midpoint and all contain \(0<h\le 1/524288\). These bounds arise from division at an actual root and a derivative estimate. The wider interpolation proof (H7), together with the local counts, gives a witness above the required \(7-4\sqrt3\) for **every** \(|\tau|\le198.5,\ 0<h\le2^{-20}\). It asserts existence of a strict finite direction by density. Explicit coefficients were computed only for the listed raw dilation tests, with integral correction recipes on the listed forward tests.

**Finite error budgets and replay.**

- The physical input jumps are the two character sequences or \(1-b\mathbf1_{b\mid n}\) for the two ζ channels. The raw dilation columns use \(a=n/D\) and \(A(\lfloor m/n\rfloor)\) at the physical cell \([m/D,(m+1)/D)\). The stored grid recovers \(m=A_0t_{\rm wave}+r_{\rm slot}=n u_{\rm cof}+\mathrm{rem}\). The complete head is \(D\le m<1024D\). Its exact mass \(D/[m(m+1)]\) is rounded upwards to \(2^{-44}\). For each pair of columns with periods \(p_i,p_j\), conditioning on \(m\bmod\gcd(p_i,p_j)\) gives the full-period second moment from the residue means. The primitive of the centered cross term has magnitude at most \(\operatorname{lcm}(p_i,p_j)(M_iM_j+|\mathrm{mean}|)\), with \(M_i\) its column supremum. Partial summation bounds its weighted tail by that number divided by \(1024(1024D+1)\). The code also takes the smaller direct supremum bound on the tail. Sixteen independent shifted full-period traversals check the folded moments. The native square-cutoff prime-power ledger supplies the Euler addresses, and the existing disjoint physical theta source ledger supplies the signs. The linear Hilbert sums retain both chiral contributions with their character weights. No primality conclusion uses the truncation of an analytic sum.
- For \(\widehat A(w)\) the physical jump prefix ends before 3,072, a whole period of every source. Integrating the mean separately leaves a rational boundary expansion using the first 20 mean-zero periodic primitives. For primitive \(P_j\), the implementation bounds \(M_j=\sup|P_j|\) by the maximum sum of absolute polynomial coefficients on each unit cell in its local coordinate. The integral remainder is bounded by \(M_{20}\prod_{j=1}^{20}(|\tau|+\sigma+j)/(3072^{20}\lfloor\sqrt{3072}\rfloor(\sigma+20))\), \(\sigma=\Re w\ge1/2\). MPFR's correctly rounded elementary operations use 160 bits. For \(1\le x\le3072,|\tau|\le128\) and the sampled dyadic exponents, the argument error in \(\tau\log x\) is below \(2^{-143}\), and absolute error before rounding each component of \(x^{-w}\) is below \(2^{-140}\). Conversion via the exact integer ratio then takes its floor at 80 fractional bits. The per-component budget is \(2\cdot2^{-80}\); all exponent weights, final integral tails and prefix amplification are enclosed in rational arithmetic. Raw dilation coefficients are proposed by deterministic rounded coordinate descent, then assessed using their own certified overlaps and energies.
- The corrected energy uses \(1\le x<512\). On each unit interval, \(b_w(x)=(S_j(w)/w-F(w))x^w-A_j/w\). Its approximate coefficients are rounded to 64 fractional bits and have component magnitudes at most \(2^{12}\). Their effect and the transform errors are carried as a uniform error on the head. Products of the constant function, \(x^w\), and \(x^{1/2+i\gamma_*}\) integrate by endpoint differences of \(x^z/z\), or \(\log x\) when \(z=0\). Here \(-1\le\Re z\le1\), \(|\Im z|\le128\), and every nonzero \(|z|\ge1/16\). At \(x\le512\) the 160-bit power and division errors are below \(2^{-125}\) before the 80-bit floor. The endpoint difference error is below \(2^{-76}\) in each component. Summing up to four products per Gram entry over 511 cells costs less than \(2^{-37}\) in the squared norm for unit coefficient sum. The code multiplies this allowance by \((1+|c|)^2\) for each correction, and adds the function approximation errors in norm. Replacing the true boundary ordinate by a midpoint costs at most \(4M2^{-26}\) pointwise. For \(x\ge512\) the code uses the best of the absolute, nonstationary Fourier and twelve integrated periodic bounds, with the constant mean included. The primitive-square constants above are exact rationals.
- For (H6) the omitted Euler terms cost \(2/128\) uniformly. The 160-bit log/cosine evaluations for positive rational log arguments and \(|\tau|\le200, n\le128\) incur errors below \(2^{-140}\) before an 80-bit floor. Each log weight uses a \(2\cdot2^{-80}\) debit and the Euler total adds \(16\cdot2^{-80}\), plus the outward rational interval for \(\pi\). The unshifted theta receiver uses the existing \(1/128\) time lattice and the same physical cutoff, with zero coefficients interleaved to evaluate frequencies up to 220 via the old half-frequency cosine step. On \(|\Im u|=1/2\), \(\cos1>1/2\) bounds each source by \(512y^3e^{-y/8}\le 2^{24}e^{-y/16}\), where \(y=m^2e^{2|\Re u|}\) after reflection. The absolute contour integral is below \(2^{40}\). The raw Poisson aliasing debit is at most \(128\,2^{41}e^{110}/(e^{128\pi}-1)<2^{-365}\). The previous real time and source bounds still apply: the omitted head sources cost below \(2^{-300}\) per physical time node, and the earlier cosine step error is below \(2^{-690}\) before the at-most-1,024-index recurrence. All debits fit the conservative \(2^{-285}\) raw sign allowance. The table uses only strict, disjoint sign brackets. [Earlier source and recurrence bounds](#zero-counts-from-a-positive-axis-derivative-and-reflected-theta-signs)

**Tier B.** The fixed threshold and logarithmic collar control which data would suffice at an arbitrary height. A uniform production of the interior witnesses or the correction energy is outstanding. Verification coverage is **1.00** for the exact algebra, rational comparisons and physical period checks, **0.98** for the analytic and MPFR-enclosed results on paper, and **0.00** for unrestricted §5(1). These scores measure verification coverage. [Verifier](dilation_distance.py) · [Receipt](dilation_distance.json)

~~~sh
set -o pipefail
OPENBLAS_NUM_THREADS=1 ~/VirtualFiles/venv/bin/python3 -B dilation_distance.py | cmp - dilation_distance.json
~~~

Two fresh interpreters reproduced the 19,424-byte receipt, SHA-256 `87d6f3aca37477cc2ae829531b227f6202ab1a8514eaba15e3e550501586f8f9`. A separate reader checked the chart pass totals, all 150 strict corrected thresholds, the three boundary-box counts and each all-shift degree against the squared pair-exclusion height.

## All degrees from the completed zero theorems

**Tier A · Full mathematical quantifier.** For every degree \(d\ge1\) and shift \(n\ge0\), Lean proves hyperbolicity of each native Jensen row from the two arithmetic zero-location statements. This includes each prefix \(0\le n<N_0(d)\). Positivity of the coefficients places real roots on the negative axis. The additional quantitative estimate for strict critical signs in (6) is a paper result. [Transfer and signed estimates](Uniform_disk_proof.md#transfer-from-all-completed-zeros-to-all-jensen-rows) · [Independent arithmetic verification](https://math.mit.edu/~drew/grh/)

The checked construction removes each disk zero with its multiplicity. A bound at radius \(2R\) controls the logarithm of the quotient on the disk of radius \(R\), even when zeros coincide or lie on the inner circle. The reflected theta integral gives the required circle bound for all three families. Schur composition then takes the polynomial limit on the unit disk to each row. [Disk products](SquareDiskZeroProducts.lean) · [Coefficient transfer](RealZeroJensenTransfer.lean) · [Composition for the native sequences](PhysicalThetaJensen.lean)

**Tier B · Local formalization and independent path.** The original external archive builds with Lean 4.33.1. Both shorter editions build with Lean 4.35.0. Lean 4.36 verified the original proof export and its statement comparison. I found no import supplying the two theorem constants in this checkout. For the independent route, a prescribed physical inventory with residual upper bound \(U(T)\) now has a checked target. Even \(U(T)=4\log T-h(T)\) suffices along samples where \(h(T)\) is unbounded above. The finite budgets below do not establish this growth. The six earlier nonreal-zero witnesses for finite eta joins still preclude a general stepwise preservation rule. [Original verification](https://math.mit.edu/~drew/grh/) · [Shorter editions](https://math.mit.edu/~drew/shortgrh/) · [Saving criterion](Uniform_disk_proof.md#logarithmic-savings-from-prescribed-physical-samples) · [Finite join witnesses](Uniform_disk_proof.md#geometric-eta-joins--exact-update-strip-convergence-and-six-nonreal-zeros)

**Tier C · Independent finite checks.** The grid \(d=5,8,13\) and \(n=0,1,7\) gives 27 physical rows. The verifier isolates every root of the reciprocal row and its derivative by opposite endpoint signs for the *entire* moment box. SymPy proposes rational centers. Polynomial range and sign verification use rational arithmetic. In the weakest tested row, ξ at \((13,7)\), the root separation is at least 0.000796564184 and the smallest signed critical height divided by \(\gamma_7\) is at least \(2^{-105}\). The all-degree formula using height \(401/2\) guarantees at least \(2^{-927}\) there under its zero-location input. Another 27 finite checks test mesh preservation after adding positive derivative factors.

| Physical test | ξ | χ₋₄ | χ₊₁₂ |
| --- | ---: | ---: | ---: |
| Certified positive ordinates through 200.5, prior complete census | 79 | 123 | 158 |
| Certified ordinates through 192 used in the radial sum | 74 | 116 | 150 |
| Measured \(I(192)-\mathcal E(192)\), outward | [−0.001989, −0.001766] | [0.001788, 0.002223] | [−0.000451, 0.000186] |
| Upper bound on unseen log mass at 192 using (R1) and just the sign brackets | 0.088549 | 0.104552 | 0.115418 |
| Inner height \(S\) from the linear debit at 192, certifying \(|z|\le S^2\) | 187 | 186 | 186 |
| Inner height \(S\) from the exact logarithmic debit at 192 | 187 | 187 | 186 |
| Lower bound on \(4\log(192)-U(192)\) | 20.941432 | 20.925429 | 20.914563 |
| All rows \(d+n\le D\) with a native quantitative mesh and signed-critical-height bound, giving \(D\) | 75 | 117 | 151 |
| Conservative lower bound on normalized signed height throughout that triangle, \(d\ge2\) | \(2^{-41236}\) | \(2^{-108558}\) | \(2^{-188847}\) |
| One sufficient join length for every row in that triangle and every later join | — | 2,756,234,257 | 24,764,777,130 |
| Sufficient \(K\) for the whole eta row \((13,0)\), all subsequent joins | — | 3,697 | 10,583 |
| Sufficient \(K\) for the whole eta row \((13,7)\), all subsequent joins | — | 8,106 | 21,122 |

The 18 eta cutoffs rely directly on the finite physical critical margins. Their integer certificates apply the reflected two-arm product tail on the unit circle, Cauchy's inequality, and Viète's root bound. They certify every root of the chosen polynomial for an infinite tail of join lengths. Choosing a separate length for each row reconciles this result with the failure of all-step preservation. For arbitrary \((d,n)\) the paper construction supplies such a length using the completed-zero theorem. [Whole-row bounds and proof](Uniform_disk_proof.md#a-whole-row-cutoff-for-the-geometric-eta-joins)

The 15 radial comparisons use \(T=24,48,96,144,192\). Mesh spacing is \(1/8\), with bisection toward \(1/8192\) when the midpoint sign clears its allowance. The receiver charges \(2^{-285}\) per raw theta sign, including reflected quadrature, source tail, and phase recurrence. Only disjoint strict sign brackets are credited. The earlier complete census through 200.5 has exactly the recovered number of brackets. The actual mass uses the two ordinate endpoints inside the log, outward-rounded \(\pi\), the stored \(2^{-480}\)-scaled central moment interval and the existing directed fixed-point log evaluator. Receipt endpoints are rounded outward to units of \(10^{-6}\). The analytic asymptotic has a conductor-dependent implicit constant. No small-height error bound was inferred from that constant. [Full theta error budget](#physical-dilation-tests-at-dyadic-centers) · [Verifier](zero_product_margins.py) · [Receipt](zero_product_margins.json)

The explicit one-sided bound (R1) gives a second check on the same 15 windows using only the certified sign brackets as lower inputs. It bounds all unseen mass, including contributions from zeros the receiver could miss. At height 192 its bounds imply pair exclusion through the square radii in the table. The prior local census reached farther (200.5). This computation establishes a route that needs neither a complete initial census nor an unspecified analytic error constant. The six fields of each radial row are height, credited ordinates, mass enclosure in millionths, measured difference in millionths, upper residual in millionths, and integer \(S\). A missing conjugate pair inside \(|z|\le S^2\) would exceed the residual. [Finite upper bound and proof](Uniform_disk_proof.md#a-finite-upper-bound-for-the-unseen-mass)

The triangle result reserves distinct real factors for spacing. The other factors may include conjugate pairs. Beyond the measured disk their sectors allow the promoted Walsh operators to preserve the acquired spacing throughout the triangle. Its eta cutoffs are analytic certificates for the indicated integers and all larger lengths. Direct evaluation of billions of factors is unnecessary. Under external all-zero reality the same construction gives one join length of order \(D^4\log^2(D+2)\) for every row with \(d+n\le D\). The finite results in the table use only the project's physical data and the proved finite sector test. [Triangle proof, donor ownership and rate](Uniform_disk_proof.md#one-arithmetic-certificate-for-a-triangle-of-rows)

**Tier C · Exact logarithmic replay.** Each of the 15 upper debits was rounded upward to \(10^{-6}\) before comparison. The new receiver checks both the last passing integer height and its successor against that same debit. For χ₋₄ it adds one inner height at \(T=24\) and at \(T=192\). The other 13 integers agree with the linear test. The comparison encloses logs on a \(2^{-560}\) mesh using 185 terms of the reduced atanh series and an added upper unit for its remainder. The reported savings are rounded down to \(10^{-6}\). The 525-byte receipt has SHA-256 <code>37cf54c092fafb822b7580be6a73f658a07e6e94a852482dfcd550b9aa3ef12e</code>. [Receipt](radial_saving.json)

**Verification coverage.** **1.00** for the audited local Lean declarations and the rational calculations from the supplied intervals. Each module was replayed in a separate kernel process against the prebuilt imports after an earlier combined invocation crashed. **0.98** for the physical enclosures including the paper bound (R1), theta error budgets and external numerical inputs. **0.00** for a hypothesis-free all-degree declaration in this checkout and for an independent proof of unbounded physical savings. The reported scores measure verification coverage.

From this directory, reproduce the 2,475-byte input receipt with SHA-256 `e3f02ed465b653f9e76981e81658df1300ce0bcb69e4f684bc4de720e3b0bd87`, then its 525-byte logarithmic comparison. The final command rebuilds the prerequisite and four research modules in order, audits all 31 named declarations and runs a separate kernel process for each research module. Its argument is the prebuilt EFT project root. This run used the stable Lean 4.36 cache below with Mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055`.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B zero_product_margins.py | cmp - zero_product_margins.json
~/VirtualFiles/venv/bin/python3 -B zero_product_margins.py --radial-saving | cmp - radial_saving.json
~/VirtualFiles/venv/bin/python3 -B replay_real_zero_transfer.py --lake-project /tmp/prefix-lean-1i4ym_js
~~~

## Multiplicity counts in physical unit disks

**Tier A.** For the native physical frequency functions \(Z_f(t)=F_f(-t^2)\), every Jensen degree and shift is equivalent to finding one center in every open interval where a unit disk loses at most one unit of analytic multiplicity to its two half-radius children. The ordinary Euler nonvanishing region supplies the strip \(|\Im t|\le1/2\). Any nonreal zero and its conjugate force loss at least two on an open interval of centers. A double real zero may be counted in full. These statements and the per-address measure of a loss are kernel-checked. The logarithmic radial method now also accepts whole clusters inside shrinking angular bands. [Count theorem](FrequencyDiskBisection.lean) · [Cluster credit](PhysicalThetaJensen.lean) · [Proof and finite center selection](Uniform_disk_proof.md#unit-frequency-disks-multiplicities-and-a-finite-arithmetic-test-in-every-cell)

**Tier C · Physical sources.** The verifier uses only the reflected 73-moment arithmetic packet, its source and quadrature errors, and the positive-axis Dirichlet tail for the complete function. It recovers counts by enclosing the function on a *complex circle*, including both signs and all root multiplicities. It uses no real-axis sign changes, precomputed list of limit zeros or assumed simplicity. A unit disk in the frequency variable and a disk in the square coordinate are distinct carriers in this experiment.

| Quantity | ξ | χ₋₄ | χ₊₁₂ |
| --- | ---: | ---: | ---: |
| Diameter of initial square-coordinate disk | [−1024, 0] | [−512, 0] | [−384, 0] |
| Total roots there, preserved over 14 bisections | 4 | 6 | 8 |
| Maximum \(|\Im z|/|z|\) bound over final cluster disks | 1/6392 | 1/2320 | 1/1234 |
| Unit frequency centers independently checked at mesh 1/8 | 225 | 161 | 129 |
| Centers containing zero / one / two frequency roots | 177 / 48 / 0 | 81 / 80 / 0 | 36 / 88 / 5 |
| Entire real center interval with zero loss, giving the half-width | 30 | 21 | 18 |
| Positive offset in the \(F^2+\epsilon\) control | \(2^{-28}\) | \(2^{-16}\) | \(2^{-16}\) |
| First subdivision losing both control roots | 1 | 1 | 5 |

The square coordinate subdivisions permit a parent count to be carried entirely by one certified child. Otherwise both children are counted. Distinct open child disks are disjoint. All 18 nonempty final leaves have exactly one zero; conjugation then gives one simple real zero per leaf. In each family the squared arithmetic function, sampled as a square with its error propagated, kept a count of two for 12 subdivisions about the same zero. Adding the positive constant left a strict positive value everywhere on the real axis. The child counts then detected a deficit of two at the physical coordinates stored in the receipt.

The 515 frequency samples each use three separately certified circle counts. They imply \((\Im t)^2\le15/256\) throughout the respective mesh ranges. The stronger continuum conclusion in the table uses the complete initial square-disk census and a separate count of zero in \(|z|<2\). If \(t=x+iy\) is a frequency zero then \(|y|\le1/2\). For \(|x|\le1\) its square address lies in the zero-free origin disk. For \(1\le|x|\le H+1\), the address \(-t^2\) lies inside the square disk with diameter \([-L,0]\) whenever \((x^2+1/4)^2<L(x^2-1/4)\). This follows at both endpoints of the interval in \(x^2\) for each tabulated \(H\), hence throughout by convexity. All such square zeros are negative real, forcing \(y=0\). This proves zero loss for every center in \([-H,H]\), including real zeros on the split. Earlier height certificates reach farther. This test exercises the count mechanism with no sign receiver.

**The same six disks before and after eta recovery.** Each early interval witness places its zero strictly inside the parent and outside both children. Conjugation supplies a second missed zero. Bigger radii are needed for some early approximants, whose zeros can lie beyond the half-unit strip of the limiting arithmetic family. The three entries in the count column are the parent, left child and right child at the limit and at every indicated later join.

| Family | Early join | Frequency center | Parent radius | Count at limit and later joins | Sufficient for every join from |
| --- | ---: | ---: | ---: | --- | ---: |
| χ₊₁₂ | 1 | 881/64 | 1 | 1, 1, 0 | 416 |
| χ₊₁₂ | 2 | 895/64 | 2 | 2, 1, 1 | 560 |
| χ₊₁₂ | 3 | 349/32 | 2 | 1, 0, 1 | 416 |
| χ₋₄ | 1 | 367/32 | 2 | 2, 1, 1 | 117 |
| χ₋₄ | 2 | 17 | 4 | 2, 1, 1 | 256 |
| χ₋₄ | 3 | 1399/64 | 7 | 6, 3, 3 | 577 |

For an early enclosure with rational midpoint \(x+iy\) and radius \(e=2^{-124}\), write \(d=|x-c|+e\). The replay checks \(d^2+(|y|+e)^2<r^2\) and \(rd<(|y|-e)^2\). For the limiting function it verifies strict raw boundary moduli exceeding \(2^{-16},2^{-20},2^{-16}\) in the three conductor-twelve charts and \(2^{-16},2^{-24},2^{-32}\) in the conductor-four charts. These include the physical coefficient and analytic tail error. The full two-arm eta tail on \(|\Re w|\le r\) uses \(L=\max(1,\lceil r/2\rceil)\). With its explicit constant \(C\), choose an integer \(m\) with \(C<2^{m-b}\) when the measured modulus is \(2^{-b}\). Every \(J\ge\lceil2m^2/(3p)\rceil-1\) then has the same three counts. The restored conservation applies to these particular disks. Small nonreal pairs elsewhere, or inside a child with count two or more, are compatible with it. [Early enclosures and error model](Uniform_disk_proof.md#geometric-eta-joins--exact-update-strip-convergence-and-six-nonreal-zeros) · [Late strip tail](Uniform_disk_proof.md#a-whole-row-cutoff-for-the-geometric-eta-joins)

**Finite arithmetic and error budget.** Write \([a_k-e_k,b_k+e_k]/(2^{600}k!)\) for the input coefficient interval in the square variable. It includes the physical source tail in \(e_k\) and the signed packet's 64th-order quadrature and truncation bounds in \([a_k,b_k]\). For maximum square modulus \(Y\), the full error is the sum of interval half-widths times \(Y^k\), the degree-72 Taylor tail from the independently bounded positive-axis value, and the exact coefficient-rounding debit on the shifted disk. Translation uses integers before rounding to the \(2^{-240}\) mesh. The power map substitutes \(-t^2\) into the polynomial exactly for frequency charts. Each Graeffe step maps \(P\) to \(P(w)P(-w)\) in \(w^2\), preserving the disk count. An error \(e\) becomes at most \(e(2\|P\|_1+e)\), plus the full coefficient-rounding debit. Strict coefficient dominance gives the count by Rouché. The alternative Bernstein boundary check and Schur count use the same input error. Inflating that error by \(s\) also proves a true boundary modulus exceeding \(s\): otherwise a constant perturbation within the inflated allowance would put a zero on the tested circle. The early eta input keeps its original 320-bit interval budget and per-component analytic error \(2^{-300}\). [Moment bounds and source addresses](signed_lobe_packet.py) · [Early eta verifier](eta_geometric_zeros.py) · [Analytic disk root counting](https://www.texmacs.org/joris/rootcount/rootcount.html)

A degree-eight rational control with a double real zero and two conjugate pairs, one of multiplicity two, gave an integrated deficit of exactly \(5/9\) over six split intervals. Schur reduction computed all chamber counts independently of the position formula. A pair halfway between adjacent \(1/8\)-mesh centers can pass every center on that mesh even though its imaginary part is nonzero. Testing squared displacement on either side of the sharp threshold \(15/256\) by \(2^{-20}\) gave aggregate chart losses of zero and eight. The latter counts repeated detections across centers.

**Tier B · What remains.** For each dyadic frequency cell the arithmetic bound gives a finite list containing a certified three-circle comparison. It leaves the integer outcome open at unbounded heights and resolution. At midpoint 1024 and width \(1/128\), for example, the conservative formula gives 49,232 candidate centers, Taylor degree 169,184 and full source caps 474, 948 and 1,641 for ξ, χ₋₄ and χ₊₁₂. These are calculated sufficient budgets. The receiver did not evaluate those large contours or infer their counts. Verification coverage is **1.00** for the 31 named Lean declarations and exact rational comparisons, **0.98** for the physical counts and analytic schedule including the stated upstream estimates, and **0.00** for the independent unrestricted inequality. [Center selection and source calculation](Uniform_disk_proof.md#unit-frequency-disks-multiplicities-and-a-finite-arithmetic-test-in-every-cell)

From this directory the input verifiers check their stored bytes. The new receipt is 4,094 bytes, SHA-256 <code>5c77c5ef62a4222236737ebbbe7b68133989c8108782bd099759539810b31030</code>. Its physical packet and eta input hashes are included.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B signed_lobe_packet.py --check
~/VirtualFiles/venv/bin/python3 -B eta_geometric_zeros.py
~/VirtualFiles/venv/bin/python3 -B angular_cluster_count.py | cmp - angular_cluster_count.json
~/VirtualFiles/venv/bin/python3 -B replay_real_zero_transfer.py --lake-project /tmp/prefix-lean-1i4ym_js
~~~

## Annular lower bounds and smooth sign correlations

**Tier A · Formal transfer.** A finite physical catalog earns a constant \(2\log(H/T)\) per unit already inside the squared disk of radius \(T^2\). A pair of uncredited conjugate zeros there costs twice that amount on \([T,H]\). Lean 4.36 verifies finite exclusion and the all-degree implication from passing annuli with arbitrarily large inner radii. The angular versions permit full multiplicity in prescribed bands that narrow to zero. These four statements take the comparison of the physical credits against the total as a hypothesis. [Declarations](PhysicalThetaJensen.lean) · [Exact integer lower bound (A1)](Uniform_disk_proof.md#lower-credits-on-an-annulus-from-the-physical-theta-waveform)

**Tier A · Independent arithmetic bounds on paper.** A reflected Euler estimate at the inner radius and (R1) at the outer radius enclose the total annular mass. Retaining each Euler angle gives an explicit two-sided radial error of order \(O_q(\log T/T)\). On the real-credit side, integrating the weighted opposite-sign correlation over all starting addresses gives a lower bound at every height. Smooth regularization admits a prescribed additive loss using (A4), even with multiple zeros or close conjugate pairs. The sign-cell computation bounds the integral while allowing extra unseen zeros. At fixed aperture the strip automatically supplies eligibility above the reciprocal aperture for the multiplicity-aware version. The all-degree consequence still requires a lower value of the physical correlation or sufficient band credits on unbounded inner radii. The comparison of physical sign changes to independent arithmetic counts also occurs in Turing's method for completed L-functions. The receiver here uses the radial Jensen weight. [Two-sided arithmetic estimates and smooth bounds](Uniform_disk_proof.md#lower-credits-on-an-annulus-from-the-physical-theta-waveform) · [Booker's Turing method](https://arxiv.org/abs/math/0507502)

**Tier C · Native physical results.** The verifier calls the reflected source generator directly. It reads no destination zero table. The source parameters, lattice and original twice-interleaved cosine recurrence are the same as the earlier sign test. Each strict raw sign includes the established \(2^{-285}\) allowance for source truncation, quadrature and arithmetic. The bracket test uses a frequency mesh of \(1/8\) through 220. The actual measured endpoint signs justify rounding a missing-count upper bound down to an even integer.

| Finite result | ξ | χ₋₄ | χ₊₁₂ |
|---|---:|---:|---:|
| Passing annuli out of ten tested | 9 | 8 | 8 |
| Largest tested inner parameter with a complete count, outer parameter 220 | 212 | 208 | 208 |
| Certified simple positive critical-line ordinates in that inner disk | 86 | 129 | 165 |
| Additional disjoint strict brackets through 220 | 4 | 9 | 12 |
| Previous quantitative triangle, degree plus shift | 75 | 117 | 151 |
| New quantitative triangle, degree plus shift | 91 | 139 | 178 |
| New lower bound on the normalized signed critical height, for degree at least two | \(2^{-62879}\) | \(2^{-157861}\) | \(2^{-269756}\) |

The complete count concerns the closed **square disk**. For a statement about all original ordinates through \(t\), use \(t^2+1/4\le T^2\). The additional brackets establish distinct real roots through 220 without asserting completeness at 220. The triangle follows from the earlier finite mesh/critical-height proof using these brackets for spacing and the certified inner disk for the sector bound. The character whole-row join cutoffs are 5,783,142,755 and 50,229,840,066. At \([192,220]\) the coarse unpaired, worst-angle calculation gave a conductor-twelve margin of \(-0.028017\). The reflected, angle-resolved bound gives a lower margin of \(0.332063\). On the narrower \([216,220]\), all three lower margins are negative. [Directed receipt](annular_lower_bound.json) · [Triangle derivation](Uniform_disk_proof.md#one-arithmetic-certificate-for-a-triangle-of-rows)

**Tier C · Integration without a complete census.** On \([48,96]\) and \([96,192]\), the independent outer total on \([H,H+8]\) bounds all zeros through \(H\). At \(H=192\) these upper counts are 78, 121, 155. The \(1/32\) sign mesh detects 74, 116, 150, respectively. The receiver explicitly allows as many as two unlocated cells in each family. It refines flipped cells toward width \(1/32768\) while strict signs permit, uses the *actual* retained widths, and integrates the reference signs using the closed primitive and an independent midpoint/trapezoid enclosure. Each number below is a lower margin for the **smooth** integral above the sufficient pair-exclusion threshold. It includes the extra cells, the unresolved positions and \(1/16\) log-mass unit for regularization. No completed finite census is passed to this calculation.

| Smooth shift \(h\) on \([96,192]\) | ξ | χ₋₄ | χ₊₁₂ |
|---|---:|---:|---:|
| \(1/8\) | 1.046355 | 0.930404 | 0.854065 |
| \(1/2\) | 1.979551 | 1.276544 | 0.936391 |
| \(1\) | 1.405150 | −2.372057 | −12.864606 |

Shifts \(1/8\) and \(1/2\) pass in all six family-window combinations. On \([96,192]\), even the *upper* enclosures for the unsmoothed shift-one margins are negative for the two characters, at \(-1.953167\) and \(-12.442840\). Across the two windows and five shifts, 16 of 30 smooth lower bounds pass. For the half-unit shift at outer height 192 the normalized regularization may be taken as \(2^{-271468}, 2^{-307434}, 2^{-345164}\). Those are conservative analytic choices. The finite code evaluates the sharp sign integral by enclosure and transfers it to that regularization. It uses exact rational close-pair controls and checks the range of every elementary integral before rounding. [Verifier](annular_lower_bound.py) · [Explicit regularization and source schedule](Uniform_disk_proof.md#explicit-smoothing-loss-at-every-height)

**Tier B · Independent closure.** For doubling windows of growing height the integrated receiver requires a shift at most \((2\pi+o(1))/\log(qT/(2\pi))\). A fixed finite reflected head also eventually has constant frequency sign, by its first omitted derivative at the symmetry point. Both the adaptive shift and a sufficient growing physical cutoff are specified. Establishing enough integrated sign changes or angular cluster mass on an unbounded sequence remains the arithmetic input. Verification coverage is **1.00** for the checked Lean implications and exact rational comparisons, **0.98** for the physical and analytic enclosures using the stated upstream bounds, and **0.00** for cofinal independent placement. The scores measure verification coverage.

Two fresh interpreters produced the same 19,048 bytes, SHA-256 `26dae46b40ea094f7088eba29e529f8ca6c58a4466cf5dd04e1e0bd00cd6a6ee`. A separate reader checked the integer count cutoffs, directed integration intervals and triangle counts against the receipt. The formal replay audited 35 declarations and kernel-replayed four modules. Each of the four new declarations uses only `propext`, `Classical.choice` and `Quot.sound`. From this directory the following commands replay the numeric receipt and the local formal modules against the existing Lean 4.36 build.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B annular_lower_bound.py | cmp - annular_lower_bound.json
~/VirtualFiles/venv/bin/python3 -B replay_real_zero_transfer.py --lake-project /tmp/prefix-lean-1i4ym_js
~~~


## Direct lower bounds from the transverse theta integral

**Tier A · All heights and degrees.** The positive area integral (T1) weights the physical derivative by a smooth function of the physical value at the same address. Fiber transport counts all orders, including a double zero. On a doubling window, the full strip of half-width \(1/2+d\) gives a native absolute lower bound within \(4dN_q(H)/T\) of the total. The positive integral on the discarded outer strip measures the entire extra loss to that accuracy. Under \(T=2^j,\ d=(j+3)^{-2}\), that debit tends to zero. For strips shrinking to the real axis, the normalized missing mass converges to the total off-axis multiplicity. Each exceptional quartet costs exactly \(8\log2\) in full frequency units. Paper estimates specify the source cutoff, image radius and sufficient starting Jensen degree on each growing disk. Lean checks the square-coordinate strip, the finite eligible-credit inequality and its all-degree/all-shift implication. [Derivation, bounds (T1)–(T6) and source schedule](Uniform_disk_proof.md#a-multiplicity-sensitive-lower-bound-from-the-physical-waveform) · [Finite support and cofinal Lean implications](PhysicalThetaJensen.lean) · [Physical coordinate and displacement inequality](FrequencyDiskBisection.lean)

**Tier C · Direct physical collar tests without a zero list.** Each rectangle covers \(0\le\Re t\le H,\ \eta\le\Im t\le1/2+\eta\). The physical 72nd-moment enclosure supplies a Taylor polynomial and a remainder on each unit disk. The verifier evaluates the polynomial at exact complex dyadic centers, subtracts both the Taylor remainder and the derivative variation across each rectangle, and bisects the longer edge until its modulus lower bound exceeds \(2^{-64}\) in raw waveform units. The sum of the disjoint leaf areas is checked against the full rectangle. The last column reports a downward-rounded lower bound for the *entire* narrower-width test. Reflection and evenness supply the other quadrants. For raw image radii at most \(2^{-64}\), the corresponding collar integral is exactly zero on these clipped disks.

| Family | Outer height \(H\) | Rectangles at \(\eta=1/64\) | Rectangles at \(\eta=1/4096\) | Raw modulus lower bound at \(1/4096\) |
|---|---:|---:|---:|---:|
| ξ | 31 | 895 | 1,952 | \(6.32\,10^{-15}\) |
| χ₋₄ | 21 | 1,119 | 2,454 | \(7.11\,10^{-14}\) |
| χ₊₁₂ | 18 | 2,389 | 5,422 | \(1.39\,10^{-11}\) |

**Tier C · Finite absolute lower bounds from the earlier complete census.** On each window below, take \(\eta=d=1/81\) and the (T2) image budget. Every preimage of positive weight is within \(d\) of a real zero certified through \(H\), hence the physical collar has zero mass. The two-sided arithmetic estimate (A3) supplies a directed numerical lower bound for the integral itself. The loss column bounds its gap from the actual total \(2[I_q(H)-I_q(T)]\). These are transferred census results. The six direct rectangle tests above use the output heights and the native moment packet without individual zero samples or the census.

| Family | \([T,H]\) | Full frequency order through \(H\) | Integral lower bound | Loss from true total, at most |
|---|---:|---:|---:|---:|
| ξ | [106,212] | 172 | 151.317512 | 0.080131 |
| χ₋₄ | [104,208] | 258 | 236.802776 | 0.122508 |
| χ₊₁₂ | [104,208] | 330 | 308.776436 | 0.156696 |

**Tier C · Direct integration on local disks.** Disjoint disks around candidate addresses use independently enclosed Taylor coefficients. The older square-coordinate leaves propose their centers. On \(|u|\le1/2\) in each scaled disk, write \(L(u)=a_0+a_1u\). Subtract the sum of all higher terms and the physical analytic error to bound \(|Y-L|\). For derivatives the extra analytic debit is twice the disk error by Cauchy. Choose one raw image radius \(r\) per family, small enough that \(|a_0|+r\le|a_1|/2\), and verify the strict affine boundary comparison on the full disk. This proves every translated fiber through the image disk has one order in each chart. Real symmetry gives a real unshifted zero. The lower integral comes directly from pointwise bounds on the physical pulse and its derivative. To check \(Y^m\) for \(m=1,2\), the verifier partitions \(|L|/r\in[0,1]\) into 256 rings \([l,u]\). With \(\delta\ge|Y-L|/r,\ s\le|Y'|/|a_1|\), its contribution is at least
\[
 m^2s^2(u^2-l^2)(l-\delta)_+^{2m-2}
 \inf_{(l-\delta)_+^{2m}\le v\le (u+\delta)^{2m}}D(v).
\]
At \(m=1\) the factor with exponent zero equals one. The minimum of the radial density is attained at an endpoint, since it increases up to \(1/2\) and then decreases. Exponential enclosures use 720-bit directed arithmetic. The program drops the density conservatively above \(15/16\), rounds the amplitude and slope errors outward to \(2^{-24}\), each area summand down to \(2^{-56}\), and the final lower bounds down to millionths. The same change of variables on a positively lifted square gives zero preimages in the small disk and two in the larger disk at each family's first chart. The tests retain source profiles and check their stored arithmetic addresses.

| Family | Disjoint disks | Raw image radius | Smallest integral at \(m=1\) | Smallest at \(m=2\) | Weighted square-coordinate exclusion margin |
|---|---:|---:|---:|---:|---:|
| ξ | 4 | \(2^{-37}\) | 0.981617 | 1.913355 | 3.956177 |
| χ₋₄ | 6 | \(2^{-33}\) | 0.974005 | 1.873992 | 1.536504 |
| χ₊₁₂ | 8 | \(2^{-31}\) | 0.972405 | 1.868035 | 0.459764 |

The weighted columns use inner height 8 and outer heights 31, 21, 18. Only 4, 5 and 7 disks respectively lie fully inside the weighted clips. The separate transfer of the earlier bracket lower bounds to (T2), allowing up to \(8d/T\) total weight loss per positive bracket and its reflected copy, gives a strict pass in 9, 8 and 7 of ten windows per family. The ξ lower margin on \([212,220]\) is only 0.000197. A negative lower margin is inconclusive. The transport budgets for \(H=64,1024,16384\) record sufficient image precision; only the budget integers were computed at the latter heights. At \(H=64\) the ξ budget is 65,620 image bits for displacement \(1/64\).

**Tier A · Shrinking-strip capture from the signed arithmetic rows.** Euler summation with the actual residue signs gives a Dirichlet head through \(32qU\) and an explicit tail on each dyadic ordinate range. Its Gaussian mean-square bound controls the sum of distances to the critical line via the Green function of a rectangle. In a strip of half-width \(d+(\log\log T)^2/\log T\), the integral captures a fraction tending to one on all sufficiently large doubling windows. Formula (S4) gives the finite lower bound. The limsup of the missing fraction times \(\log\log T\) is at most \(30\pi\log2\). The argument uses the three signed Dirichlet rows and their correspondence with the native theta functions. The receipt computes nine mean-square and displacement budgets at \(U=16,256,65536\). At \(U=65536\) the integer displacement caps are 11,281,055, 12,722,015 and 13,862,490. These bound sums of distances. [Native derivation (S1)–(S4)](Uniform_disk_proof.md#a-shrinking-strip-lower-bound-from-the-native-arithmetic-coefficients)

**Tier B · Arithmetic reach.** Bauer's proportion supplies a narrow-strip lower bound above 36.5815% asymptotically. Montgomery's density estimate supplies a lower bound with ratio tending to one when \(\eta=d+(\log\log T)^2/\log T\). Both apply to the actual integral and explicitly use published arithmetic estimates. The relative bound permits an additive four-order loss. A pair of equal-radius quartics in the receipt has precisely this behavior after multiplication by the same cosine. The full published zero-location inputs imply the absolute lower (T5) at all large heights. Independent native closure requires an upper bound strictly below one quartet for the positive outer-strip integral on an unbounded sequence. The finite rectangle verifier tests this quantity directly. [Bauer](https://matwbn.icm.edu.pl/ksiazki/aa/aa93/aa9313.pdf) · [Montgomery](https://doi.org/10.1007/BF01404638) · [Verification of the published zero-location inputs](https://math.mit.edu/~drew/shortgrh/)

Verification coverage is **1.00** for the new kernel-checked declarations and exact rational algebra, **0.98** for the analytic derivations and finite enclosures with the stated upstream physical and analytic tail budgets, and **0.00** for an independent native cofinal additive lower bound. The area and density arguments are paper results. The formal audit checked 39 named declarations and replayed four modules through the Lean kernel. The four new declarations have only the standard three audited axioms. A separate reader checked the clipping, rounded chart credits, 30 transferred margins, three census-based absolute lower bounds and dyadic image budgets. The numeric receipt is 7,763 bytes, SHA-256 `6d4be3022d0f3f7c3be658f5fc36d7a4402ae74978c389b2a7e0d13828755708`. From this folder the fresh-interpreter numeric and isolated Lean replays are

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B transverse_area.py | cmp - transverse_area.json
~/VirtualFiles/venv/bin/python3 -B replay_real_zero_transfer.py --lake-project /tmp/prefix-lean-1i4ym_js
~~~


## A single lower bound for the three Jensen families

**Tier A · The new arithmetic target.** At an integer \(N\), form \(P(N)=\prod_{p^j\le N}p^{w(p^j)(N-p^j)}\), where the physical weights are \(2,1,0,1\) on the unit rails \(1,5,7,11\bmod12\) and zero elsewhere. Put \(h=N\lfloor\sqrt N\rfloor,\ k=N^3/2\). On even addresses compare \(P(N)4^hN^k\) to \(3^h(N+1)^k\). A lower bound on the left at all sufficiently large \(N=420m^4\) suffices for every degree and shift in the ξ, χ₋₄ and χ₊₁₂ rows. The same conclusion follows from successful multipliers whose successive gaps grow more slowly than every positive power of the multiplier. The proof uses the one-sided Mellin transform of the integrated prime-power count. At a common zero of two or three families, their multiplicities add. A separate native argument proves arbitrarily long passing runs for any prescribed subpower window length, with no external zero-location hypothesis. [One-sided derivation and exact integer comparison](Uniform_disk_proof.md#one-lower-bound-on-fourth-power-prefixes-for-all-three-families) · [Unbounded runs and the remaining spacing condition](Uniform_disk_proof.md#gaps-between-successful-prefixes-and-unconditional-runs)

**Tier A · Explicit lower bound from verified zero locations.** With \(R(x)=x^{-1}\sum w(n)\Lambda(n)(x-n)_+\), the first three nonconstant Taylor coefficients of each native family give \(R(x)\ge x/2-0.285942\sqrt x-(5/2)\log x-4\) for every \(x\ge1\) under the published arithmetic input. The fixed coefficient is smaller than \(\log(4/3)\) by more than 0.001740. The analytic implication makes the integer test pass for every even \(N\ge2^{30}\). Its proof uses the positive physical moments, the pole at 1, both parities of the gamma factor, and the precise removed rows at 2 and 3. The moment computation gives individual upper bounds 0.046155, 0.154662 and 0.324913 for the absolute sums of Riesz residues. The two character families each enter the combined value with weight one half. [Directed arithmetic and first-moment packet hash](prime_rail_prefix.json) · [Digamma expansion](https://dlmf.nist.gov/5.7.E6) · [External verification](https://math.mit.edu/~drew/shortgrh/)

**Tier C · Results without the external input.**

| Physical test | Independent result |
|---|---|
| Exact integer comparison at every positive even \(N\le65,536\) | 3,055 failures. The last is \(8,444\). At \(8,444\) and \(8,446\) the normalized log margins are respectively \([-0.000070,-0.000069]\) and \([0.000076,0.000077]\). |
| Full real interval from \(65,536\) to \(1,073,741,824\) | All 5,321 cells pass after the chord debit. The tightest certified normalized margin is at least 0.136964 on \([28,617,206,28,666,114]\). This proves the integer comparison for every even input in range. |
| Fourth-power anchors \(N=420m^4,\ 1\le m\le39\) | Only \(m=1,2\) fail. At \(m=3\), \(N=34,020\), the normalized integer log margin is at least 0.126859. |
| Source inventory through \(2^{30}\) | 54,400,028 primes and 3,807 further prime powers before weighting. The two totals agree with independent prime-counting and exact integer-root calculations. |
| Independent divisor-quotient calculation | It recovers the directed deficits at \(N=420,6,720,34,020,107,520,262,500\) using respectively 40, 162, 367, 654 and 1,023 quotient blocks. It obtains each Möbius sign from the exact depths at the divisor address and combines residue weights with logarithms of integer addresses. |
| Analytic onset check | \(420\cdot39^4=971,645,220<2^{30}\le420\cdot40^4\). Direct rational bounds verify the explicit comparison and its derivative at the transition. |

The narrower source-by-source audit through 8,709,120 checks 438,598 active or anchor sites, of which 550 fail the smooth comparison \(\Phi(x)\ge x^2/2-\log(4/3)x^{3/2}\). The last failing sampled site is 8,429. Checking the intervening physical copies gives 8,444 as the last failing integer for the smooth comparison as well. The exact integer gate also fails at 8,444. Its next admissible input is 8,446. The recorded coordinates include physical address, wave quotient, residue, owner, cofactor, remainder, depth and weight. For each high prime, even depths fall on rail 1. The mixed-owner composite count is recorded before the conductor weights are applied. [Finite receipt](prime_rail_prefix.json)

**Numerical error budget.** The direct inventory uses correctly rounded 128-bit MPFR logarithms, encloses each by its adjacent representables, then rounds outward to \(2^{-52}\). The segmented inventory through \(2^{30}\) bins integer significands into \(2^{16}\) intervals per octave. At endpoints \(\log p\) is enclosed by the lower bin log and the next upper bin log, with both bin logs rounded out to \(2^{-19}\). The common octave part uses the directed interval for \(\log2\). The lower and upper arrays are summed with integer arithmetic; each segment checks an int64 upper bound for its offset sums before reduction to Python integers. In both inventories the event coefficient \(N-p^j\) is nonnegative. Between endpoints the exact nonnegative tent is debited as in the proof. For the integer gate itself, the order-seven alternating expansion for \(\log(1+1/N)\) has remainder at most \(1/(8N^8)\); the fast small-even test uses its degree-two and degree-three bounds. Log margins are divided by \(N\sqrt N\) using outward 48-bit square-root brackets. Each tested interval resolves its sign. Small exact integer powers at 4, 12, 20 and 24 check both sides of the comparison directly. [Verifier](prime_rail_prefix.py)

**Tier B · Local proof status.** Above \(2^{30}\) the all-even lower bound uses the published theorem. The independent native statement presently available at unbounded height is the existence of arbitrarily long successful runs. A bound on the gaps between those runs strong enough for the interpolation criterion has yet to be proved. The new Lean module checks the product and its orders, the single published input sufficient for all three rows, the residue inequalities, the physical tent, and the gap geometry. The Mellin and explicit-formula arguments are paper derivations. In the upstream compact proof the theorem is named `LFunction_ne_zero_of_half_lt_re`; its type matches the new local consumer after unfolding the upstream proposition. I checked that the local 4.36 Mathlib supplies the modulus-one identity, and that the public community toolchain history goes from 4.35.0 to 4.37.0-rc1. The local library search found no compiled upstream `New.Main` or top-level `Main` provider. This run did not port the external proof to the local library. [Upstream declaration](https://github.com/lsernau/grh-lean/blob/72fead10/grh-compact/src/Main.lean) · [Community toolchain history](https://github.com/leanprover-community/riemann-hypothesis/commits/main/lean-toolchain) · [Local kernel consumer](PrimeRailPrefix.lean)

Verification coverage is **1.00** for the audited Lean implications and exact algebra, **0.98** for the finite enclosures and the analytic derivation with the stated budgets, and **0.00** for a native proof of the requisite all-height spacing. These scores describe verification coverage. The formal replay checks 53 named declarations and replays five research modules. The finite receipt is 8,264 bytes, SHA-256 `0f2344083e0e94ca0415f123f938f6e438d0c20a6129b65fc70c3c5e24987a5b`. From this folder run

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B prime_rail_prefix.py | cmp - prime_rail_prefix.json
~/VirtualFiles/venv/bin/python3 -B replay_real_zero_transfer.py --lake-project /tmp/prefix-lean-1i4ym_js
~~~

### EFT source audit of the failing prefix

The original small-prefix producer crossed out prime multiples in a byte array. Its short depth check read the prime list from that same producer. The large-prefix producer also marked multiples in each destination segment. Both producers now read the physical prime projection at \(n=420t+r\). The wave-zero head for 2, 3, 5 and 7 replays at each copy. The tail tests each active source \(p^2\le n\) for a physical cofactor \(u\) with \(pu=n\). Repeated powers are lifted at the same source to \(p^j\) and receive the weight of their own physical rail. The divisor-block control computes Möbius signs from exact local depths. The earlier SmoothFlicker power-strip and cubic-overlap tests now read those depths at each address too. [Square-onset projection](rail_square_pulse.cpp) · [Canonical prime source](../../PrimePulseGenerator/FTDMPrimeSourceGenerator.lean) · [Physical source reader](rail_physical_sources.py)

A second reader factors every physical address from 2 through 65,536 using integer quotients. It reconstructs each address from all its source depths. It checks all 6,542 single primes, 93 higher pure powers and 58,900 mixed composites against the emitted rail. An independent calculation uses 48-digit decimal logarithms enlarged to neighboring representables and outward integer endpoints at scale \(10^{32}\). It evaluates the integer gate using \(\log(N+1)-\log N\). The decimal and MPFR readers agree on the full list of 3,055 failed addresses among the 32,768 even inputs. The decimal reader separately recovers all 550 failures on the historical smooth sampling grid. It also compares the prime projection with physical factorization on four clips at \(420^2,3^{18},32749^2,2^{30}\). The original rail receipt reproduces byte-for-byte through \(2^{30}\).

At wave 20 the prime 8,443 occupies slot 43 and has conductor weight zero on rail 7. The next three slots have mixed source profiles. Thus no new weighted prime-power pulse enters between the two even margins. The terms already present in \(\Phi\) continue with their physical slope while the threshold moves. In units of \(10^{-6}\), the normalized integer margin is in \([-70,-69]\) at 8,444 and \([76,77]\) at 8,446. Checking every physical integer also corrects the scope of the old smooth checkpoint result. Its last smooth zero through \(2^{30}\) lies between 8,444.0015804 and 8,444.0015805. [Boundary sources and normalized margins](rail_source_audit.json) · [Exact crossing and interpolation](Uniform_disk_proof.md#the-last-smooth-crossing-in-the-verified-prefix)

Finite replay coverage is **1.00** for comparison with the archived receipt and the stated independent address checks. Coverage for a native all-height spacing proof from this audit is **0.00**. The C++17 helper builds in a temporary directory inside this workbench. From this directory each command compares independently generated bytes with its recorded result.

~~~sh
set -o pipefail
~/VirtualFiles/venv/bin/python3 -B prime_rail_prefix.py | cmp - prime_rail_prefix.json
~/VirtualFiles/venv/bin/python3 -B audit_rail_sources.py | cmp - rail_source_audit.json
python3 -B smooth_flicker_replay.py | cmp - smooth_flicker_receipt.json
~~~
