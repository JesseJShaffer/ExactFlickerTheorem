# Divisor hyperbolas, conjugate zeros, and the real-character strip

Research log and proof record, 2026-11-29. Work is isolated in `research/SGCounter`. The projective construction supplies an exact pointwise cancellation for the ordinary Epstein coefficient. The separate analytic use of conjugation widens the native off-axis C3 strip to \(1/4300\). On the real axis a single endpoint sign now tests a closed interval for any nonprincipal real character. The closing sections give reproducible arithmetic certificates and the status of C1 and C2.

## Which geometry survives on the physical lattice

For \(n>0\), the map \([s:t]\mapsto[ns^2:t^2:st]\) parametrizes \(du=nZ^2\). Its real projective locus is one copy of \(\mathbb{RP}^1\). The two points at infinity are distinct. Removing both leaves the positive and negative real affine branches. The conics for \(+n\) and \(-n\) are distinct and a quarter-turn in midpoint coordinates interchanges them. Each physical pair \(du=n\) has \(z=(d+u)/2+i(u-d)/2\). Half-integers occur when the factors have different parity. The kernel's `squareGap n` belongs to the particular divisor closest to the square cutoff. An arbitrary pair has gap \(u-d\). [Factor carrier and selected divisor](../../Topologies/GeometricTopologies.lean#L27)

Writing \(F=\Re z^2=x^2-y^2\), \(G=\Im z^2=2xy\) and \(H=|z|^2\) gives \(\nabla F\cdot\nabla G=0\) and \(\nabla F\cdot\nabla H=4F\). The norm circle \(H=n\) touches \(F=n\) at \(z=\pm\sqrt n\). A positive physical divisor row reaches this contact precisely at \(d=u\). For \(F=-n\) the contacts are \(\pm i\sqrt n\), fixed by \(J(z)=-n/z\). The square map works independently of the integer exponent count \(\Omega\). On \(F=n\), \(v=1/z^2\) satisfies \(|v-1/(2n)|^2=1/(4n^2)\). Under the project's reciprocal \(w=-n/z\), the two signed levels give \(|w|^4=\pm n\Re(w^2)\). Their quartic closures acquire the origin as a limit. A complex Gamma anchor \(A(h)=\Gamma(1+h)\) locates the coordinate chart wherever it is finite. In translated coordinates these equations use the physical coordinate \(A(h)+u\). [Reciprocal definition](../../Operations/ReciprocityRules/ComplexReciprocalRules.lean#L263) · [Complex Gamma anchor](complex_gamma_anchor.md)

For \(\alpha\beta=\gamma\ne0\) in \(\mathbb Z[i]\), the positive-norm smaller-factor condition is \(|\alpha|\le N(\gamma)^{1/4}\). The exact cofactor is \(\gamma/\alpha\). The signed reciprocal returns its negative. At \(\gamma=3+9i\), the prime \(1+i\) has composite cofactor \(6+3i=3(2+i)\). In one dimension \(30/2=15\) gives the same distinction between a cofactor and the greatest prime factor. The ordered positive factor rows count \(\tau(n)\). The signed, ordered Gaussian points of norm \(n\) count \(r_2(n)=4\sum_{d\mid n}\chi_{-4}(d)\). Removing the four units' multiplicity gives the divisor sum. General imaginary quadratic fields use ideals for this Euler product. [Gaussian arithmetic and conventions](gaussian_species_owner_bridge.md) · [Exact rational geometry replay](check_projective_hyperbola.py)

## The arithmetic use of the fold

For any quadratic character in the kernel's integer representation, if \(\chi(n)=-1\), every actual row \(du=n\) satisfies \(\chi(d)\chi(u)=-1\). Thus the endpoints have opposite signs and \(d\ne u\). For an arbitrary integer weight the sum of weights on the two arms over all ordered rows equals twice the ordinary divisor sum, including the diagonal twice when present. Combining these facts gives \(r_D(n)=\sum_{d\mid n}\chi(d)=0\) on every target with \(\chi(n)=-1\). This deletes an entire target class from the ordinary Epstein receiver with its physical cancellation witness. The converse fails, for instance at \(n=21\) for \(\chi_{-4}\), where two distinct inert primes each occur once. The positive inputs that remain still need a bound in a signed analytic sum. [Three checked declarations](HyperbolaCharacterFold.lean#L16) · [Existing prime-power extinction](../../RiemannHypothesis/Research/ExactFlickerEpsteinSiegelPositivityBridge.lean#L168)

## C3 on the nonreal half-planes

Let \(\chi\ne1,\ \chi^2=1\) modulo \(q\), and write \(s=\beta+it\), \(t\ne0\). For every such character, including imprimitive characters, the isolated module proves
\[
 \beta\ge1-\frac1{4300\log(q(|t|+3))}\quad\Longrightarrow\quad L(s,\chi)\ne0.
\]
This also holds for every finite Euler tail in the project's normalization, since the removed factors are nonzero on \(\Re s>0\). The strip is \(150/43\) times as wide as the previous local statement. The intermediate \(1/7500\) proof uses a different height split and is reproducible. [Conjugate-pair strip](C3PairedOffAxisWidening.lean#L98) · [Finite-tail corollary](C3PairedOffAxisWidening.lean#L240) · [Intermediate proof](C3RealOffAxisWidening.lean#L30)

Put \(L=\log(q(|t|+3))>5/3\), \(\delta=1/(1000L)\), \(\sigma=1+\delta\), \(a=\sigma-\beta\). A putative zero with \(\beta<1\) in this strip has \(\delta\le a\le (53/43)\delta\), and \(1/a\ge (43000/53)L\). In the nonnegative logarithmic-derivative combination with weights \((3,4,1)\), write \(A_0,A_1,A_2\) for the real parts of the negative logarithmic derivatives of the principal character at \(\sigma\), of \(\chi\) at \(\sigma+it\), and of the principal character at \(\sigma+2it\). For \(0<|t|\le1/10\), the centered disk contains both \(s\) and \(\bar s\), giving
\[
 A_0\le(1000+12/5)L,\quad A_1\le42L-1/a-a/(a^2+4t^2),\quad
 A_2\le70L+\delta/(\delta^2+4t^2).
\]
The conjugate term pays the pole because \(4a/(a^2+v^2)\ge\delta/(\delta^2+v^2)\) whenever \(\delta\le a\le4\delta\). For \(1/10<|t|<1/2\) the pole is at most \(25\delta\le(9/1000)L\). For \(|t|\ge1/2\) the full last term is at most \(43L\). The respective upper bounds for \((3A_0+4A_1+A_2)/L\) are \(-22/265,-3923/53000,-7177/265\). Every regime contradicts nonnegativity. At \(t=0\) conjugation fixes the candidate and the two contributions require an independent multiplicity argument. [Reciprocal comparison and paired zeros](C3PairedOffAxisWidening.lean#L27)

## C3 on the real axis

For fixed \(q,\chi\) as above let \(b_q=1-1/(1100\log(3q))\). At most one real zero with multiplicity can lie in \([b_q,\infty)\). Testing two distinct zeros, or a single zero of order at least two, gives the same lower contribution in the local log-derivative bound. The coefficient advantage is \(2(11000/21)-(1000+12/5+42)=338/105>0\). Moreover, for **every** \(b_q\le b\le1\),
\[
 \bigl(\forall x\in[b,1],\ L(x,\chi)\ne0\bigr)\quad\Longleftrightarrow\quad \Re L(b,\chi)>0.
\]
The real function has positive value at 1. If both endpoints are positive and there is a negative interior value, the intermediate value theorem yields two distinct zeros. If an interior zero is a local minimum its derivative vanishes, contradicting simplicity. This is a way of using a true crossing argument with a known sign and multiplicity. [Uniqueness and simplicity](C3RealCandidates.lean#L31) · [Exact endpoint test](C3RealCandidates.lean#L156)

## A constructive tail sign for every fundamental discriminant

Let \(d\ne1\) be a fundamental discriminant, \(q=|d|\) and \(\chi(n)=(d/n)\). Keep every physical residue, including zero weights at ramified addresses. Write \(A(x)=\sum_{1\le n\le x}\chi(n)\). Its period is \(q\). Abel summation gives, for real \(s>0\),
\[
 L(s,\chi)/s=\int_1^T A(x)x^{-s-1}\,dx + \int_T^\infty A(x)x^{-s-1}\,dx .
\]
**For every such discriminant the second integral is nonnegative simultaneously for all \(0<s\le1\) at an explicit period boundary.** One may take \(T=2q^3\) for negative \(d\), or \(T=8q^4\) for positive \(d\). The smaller data-dependent cutoffs in the proof are preferable for computation. This paper deduction uses the functional equation for primitive quadratic characters and its root number \(+1\). [Dirichlet functional equation](https://dlmf.nist.gov/25.15.E5) · [Rohrlich, Theorem 1.1 on the quadratic root number](https://math.bu.edu/people/rohrlich/pcmi.pdf)

For negative \(d\) let \(\mu=q^{-1}\int_0^q A=-q^{-1}\sum_{a=1}^q a\chi(a)=L(0,\chi)=\sqrt q\,L(1,\chi)/\pi>0\). The last standard special value follows from the completed functional equation, and the elementary finite value at zero follows from the period polynomial or the Hurwitz zeta value. Let \(H(x)=\int_0^x(A(u)-\mu)\,du\) and \(B=-\min_{[0,q]}H\). This continuous piecewise linear function is periodic. At any period boundary \(T>0\), integration by parts gives
\[
 \int_T^\infty A(x)x^{-s-1}\,dx\ \ge\ T^{-s}\bigl(\mu/s-B/T\bigr).
\]
Thus \(T\mu\ge B\) suffices for the entire interval. The primitive can be checked at integer endpoints. Since \(q\mu\) is a positive integer and \(|A-\mu|\le2q\), one has \(B\le2q^2\) and the stated universal cutoff follows. [Project real-character value at one](../../RiemannHypothesis/Research/EstermannSplitAbelEngine.lean) · [Hurwitz special values](https://dlmf.nist.gov/25.11.E14)

For positive \(d\), reflection gives \(\sum a\chi(a)=0\) and \(\mu=0\). Now \(H(x)=\int_0^x A\) is periodic. Its mean is
\[
 \nu=\frac1{2q}\sum_{a=1}^q(q-a)^2\chi(a)=-L(-1,\chi)
      =\frac{q^{3/2}}{2\pi^2}L(2,\chi)>0.
\]
The last sign follows from the ordinary absolutely convergent Euler product. Put \(J(x)=\int_0^x(H(u)-\nu)\,du\), \(B'=-\min_{[0,q]}J\). A second integration by parts at a period boundary yields a lower bound \(T^{-s-1}(\nu-(s+1)B'/T)\) for the tail. Thus \(T\nu\ge2B'\) suffices. The estimates \(2q\nu\ge1\), \(|H|,|\nu|\le q^2\) and \(B'\le2q^3\) give \(T=8q^4\). The mean has a definite sign for both parities after the appropriate number of integrations. A uniform sign for the remaining signed finite prefix at \(b_q\), or a lower bound that includes enough of the positive tail to compensate it, would discharge the endpoint theorem. This deduction treats the usual real quadratic Dirichlet characters, including both conductor parities. [Hurwitz special values](https://dlmf.nist.gov/25.11.E14) · [Gamma normalization](https://dlmf.nist.gov/5.5)

## Finite certificates and their verification

Both of the following calculations use the complete character period as source. For \(P(x)=\sum_{a=1}^q\chi(a)x^{a-1}\), its Mellin integral is
\[
 \Gamma(s)L(s,\chi)=\int_0^\infty u^{s-1}\frac{e^{-u}P(e^{-u})}{1-e^{-qu}}\,du.
\]
The integrand apart from \(u^{s-1}\) stays bounded at zero since \(P(1)=0\), and decays exponentially at infinity. Hence the identity extends from \(\Re s>1\) to \(\Re s>0\). Divide \(P\) exactly by its full power of \(1-x\), leaving \(Q\) of degree \(m\). If \((1+t)^mQ(t/(1+t))\) has nonnegative integer coefficients, its constant term 1 certifies a strictly positive integral for every real \(s>0\). This is the classical Fekete polynomial criterion with an explicit polynomial certificate. It covers 69 negative and 73 positive fundamental discriminants in the chosen range. [Fekete polynomial criterion](https://www.numdam.org/item/10.5802/aif.1776.pdf) · [Integer coefficient generator](check_real_period_mellin.py)

For each remaining character, subdivide \(s\in[1/2,1]\). On \([a,b]\), the cell integral \(\int_n^{n+1} x^{-s-1}dx\) decreases with \(s\). Use its value at \(b\) on positive \(A(n)\) and at \(a\) on negative \(A(n)\). This bounds the entire interval. Use the first-primitive tail bound when its sign passes, otherwise \(-B_0 T^{-a}/a\), where \(B_0=-\min A\) over the period. For dyadic \(s\), the generator encloses every \(2^{48} n^{-s}\) by integer square roots of the products from its two parent exponents. The verifier computes the same powers independently by integer division and repeated square roots, with outward endpoints. Strict lower bounds for \(L(s)/s\) hold on all 35 closed cells for the 14 remaining discriminants. Each used \(T=16q\). The smallest certified cell floor was \(311860873531/70368744177664\) at \(d=237\). For \(-163\), nine cells suffice. The functional equation of the primitive real character reflects the zero-free half interval to \((0,1/2)\). The ordinary Euler product handles \(s>1\). **All 156 nontrivial fundamental discriminants with \(|d|\le256\) therefore have zero-free positive real axes by this computation-backed proof.** This is a bounded-conductor result. The proofs for the individual characters use exact arithmetic and the analytic identities above. [Complete per-character receipts](real_period_certificates.csv) · [Independent verifier](verify_real_period_certificates.py)

There is also a short direct rational bound on the whole near-one interval \([b_q,1]\), independent of the polynomial and the second Mellin calculation. Put \(T=16q\le(3q)^2\). Then \(T^{1-s}\le e^{1/550}\le550/549\). Bound each positive summand through \(T\) below by \(1/n\) and each negative summand below by \(-550/(549n)\). The omitted Dirichlet sum is bounded below by \(-550 B_0/(549T)\) since \(A(T)=0\). All \(156/156\) lower bounds are positive. The smallest was \(15113214380105/64057289736192>0.2359\) at \(d=-163\). These local arithmetic certificates are separate from the existing 35 Lean certificates reported by the tracker and overlap some of those cases. [Numerical receipts](real_period_certificates.csv) · [Existing tracker](../../Tracking/Closures.MD#L87)

## C1, C2, and the external result

**C1.** The contract quantifies over every sequence supported on single-source prime powers. The underlying Gaussian test also takes a finite index cutoff. The receiver asks both for equality of the two actual functionals and for positivity. It is possible to instantiate its two free arguments by zero. To obtain the intended result the prime-side functional must be fixed and the spectral multiplicities must be the actual ones. The contour module still requests a residue identity with the archimedean and pole terms. The dynamic Schur lemma takes both Rayleigh estimates as inputs. The projective loop supplies neither estimate. [Contract](../../RiemannHypothesis/Research/UnitCircleLiLaguerreAndFlickerBridge.lean#L52) · [Contour identity input](../../RiemannHypothesis/Research/GuinandWeilContourMellinExplicitBridge.lean#L807) · [Rayleigh inputs](../../RiemannHypothesis/Research/WeilDynamicAnchorGuard42AndSchurBridge.lean#L59)

**C2.** There is a sign-sensitive check on circle radii for the three physical families already normalized by \(F((s-1/2)^2)\), with \(F(0)>0\) and genus zero. Count each zero \(w\) of \(F\) with its multiplicity. Define \(I(R)=\sum_w\log^+(R/|w|)\). The genus-zero product, Tonelli, and \(\int_a^\infty\log(R/a)\,dR/R^2=1/a\) give
\[
 \int_0^\infty I(R)\frac{dR}{R^2}-\frac{F'(0)}{F(0)}
 =\sum_w\left(\frac{1}{|w|}+\Re\frac{1}{w}\right)
 =\sum_{w=(\alpha+i\gamma)^2}\frac{2\alpha^2}{(\alpha^2+\gamma^2)^2}.
\]
Each summand is nonnegative and vanishes exactly on the negative real ray of the square variable. The first two native moments fix the derivative ratio. The missing input in the independent argument is an upper bound for the whole integral by that ratio. Reflection of a pair leaves its nonnegative defect intact. This pinpoints where the angular information has to enter. The local all-degree transfer already accepts the completed zero-location statements for the three families. [Physical moment and genus-zero bound](../PrefixGoal/Uniform_disk_proof.md#spending-a-measured-sign-bracket-on-a-jensen-disk) · [All-degree transfer](../PrefixGoal/Prefix_proof_results.md#all-degrees-from-the-completed-zero-theorems)

**External status.** On 27 November 2026 Andrew Sutherland's verification record reported completed independent kernel and statement-comparison checks for the short external proof, commit `72fead10`. Its Dirichlet theorem covers every nonprincipal character on \(\Re s>1/2\), including real \(s\). It therefore excludes the exceptional zero at every conductor as an external consequence. The native estimates above have an independent proof and their own hypotheses. The external project uses another Lean/Mathlib revision, and this run did not import or recheck its proof export locally. The local Jensen transfer applies mathematically to the matching external result. [External verification record](https://math.mit.edu/~drew/shortgrh/) · [Exact theorem types](https://raw.githubusercontent.com/lsernau/grh-lean/72fead10/grh/src/Statements.lean)

For C3 the project's full Euler-tail contract asks for convergence to 1, in addition to nonvanishing of each finite tail. The external zero theorem, together with the classical Dirichlet explicit formula, gives \(\psi(x,\chi)=O_\chi(\sqrt{x}\log^2(qx))\) for fixed nonprincipal \(\chi\). Partial summation of \(\Lambda(n)\chi(n)n^{-s}/\log n\) beyond \(B\) gives \(O_{\chi,K}(B^{1/2-\sigma_0}\log B)\) on compact \(K\) with \(\sigma_0=\inf_K\Re s>1/2\). Switching from a prime-power cutoff to a prime cutoff adds absolutely convergent higher powers. For \(p\le\sqrt B\) this costs \(O_K(\sqrt B B^{-\sigma_0})\) by a geometric tail for each prime. For \(p>\sqrt B\), the sum of the higher powers is \(O_K(\sum_{n>\sqrt B}n^{-2\sigma_0})\). Exponentiate the resulting log series, first on \(\Re s>1\) and then by analytic continuation. This yields the full pointwise tail contract on paper using the external theorem. The independent local \(1/4300\) theorem proves finite-cutoff nonvanishing. [Local contract](../../RiemannHypothesis/Research/DirichletEulerTailGRHBridge.lean#L59) · [Dirichlet explicit estimates](https://arxiv.org/abs/2301.13457)

## Reproduction

From this directory run the commands below. The project pins stable Lean 4.36.0. The configured dependency objects have 4.36.0-rc1 headers. The replayer selects the matching compiler, compiles each of four isolated modules with warnings as errors, kernel-replays each new object, and checks all nine public declarations for extra axioms. Stable Lean rejected an existing import at the object header. The resulting verification applies to rc1. The numerical proofs above are paper identities with independently checked integer certificates. The native all-conductor tail-sign deduction is a paper result.

```sh
python3 -B replay_hyperbola_countercase.py
python3 -B check_projective_hyperbola.py
python3 -B check_real_period_mellin.py
python3 -B check_real_period_mellin.py --receipts | cmp - real_period_certificates.csv
~/VirtualFiles/venv/bin/python3 -B verify_real_period_certificates.py
```

Two fresh interpreters reproduced the 9,709-byte CSV, SHA-256 `bf8279cc26c0395f75596ab8c517044cdc6ce7f7e22c1a7ce965864d2d1cd06b`. A second character implementation verified 19,832 residues. The geometric replay recovered 741 unordered positive factor rows through 256, including 365 half-integral midpoints and 16 diagonal contacts. It also checked 1,040 Gaussian divisor rows. Its 498-byte output had SHA-256 `beab84def438a05d274a744d8b5f00c7bb2c92d788ef3f1daa3cf6051f6cc57a`.
