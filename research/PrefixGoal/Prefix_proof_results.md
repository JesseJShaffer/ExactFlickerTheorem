# Proof results for the finite prefix and row zero

## Results by quantifier

| Claim | Evidence | Verification confidence |
| --- | --- | --- |
| For each of the three families, arbitrarily large hyperbolic row-zero degrees imply every degree and every shift. | Lean theorem `Family.all_iff_cofinal`. | 1.00 for the checked implication under the project’s Lean foundations. |
| Proving every requested finite prefix for every degree at least five implies the same global result. | Lean theorem `Family.all_iff_finite_prefixes` with the existing eventual-tail theorem. | 1.00 for the checked equivalence. |
| Every character row \(J_{+12}^{d,n}\) with \(d\ge1\) and \(d+n\le13\) is hyperbolic. | Unconditional Lean theorem `chi12_triangle13`, including the actual thirteenth moment. | 1.00 for the checked theorem. |
| For \(\xi\), every shift is covered for degrees through \(9\cdot10^{24}\). For the two characters, the finite-height argument below gives every shift through \(625000000000000\) and \(69444444444444\), respectively. | Published ξ corollary. Character bounds are a deduction here from Platt and Chasse with the normalization and sector argument below. | 0.98 for the character deduction on paper. Python checks the integer bounds. Lean checks the sector inequality. |
| Hyperbolicity of every row-zero degree \(d\ge13\) for the actual three families. | The scaffold still needs to produce hyperbolic rows on an unbounded sequence of degrees. | 0.00 verified for this unrestricted claim. This score describes proof coverage. |

The confidence scores describe the stated evidence rather than a probability assigned to RH. The finite-prefix equivalence is significant for interpreting the original goal. Even if each prefix has finite length, establishing all of them for all degrees would already imply RH in the ξ case. [Degree descent and prefix equivalence](DegreeDescent.lean) · [Pólya implication to RH](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean)

## A single degree controls a triangle

For \(d\le D\), compose the degree-\(D\) Jensen polynomial at shift \(n\) with \((1+X)^d\) using the degree-\(D\) Szegő composition. Its coefficient at \(k\le d\) is
\[
 {d\choose k}{D\choose k}\gamma_{n+k}/{D\choose k}
 ={d\choose k}\gamma_{n+k}.
\]
Higher coefficients vanish. The symbol has its only possible zero at \(-1\), so the one-sign hypothesis of the project’s Szegő theorem is satisfied for every degree. This handles RH-GUARD-26d directly. Differentiation then transfers \((d+n,0)\) to \((d,n)\). Thus one row \((D,0)\) covers all \(d+n\le D\). For the finite prefix at a prescribed degree it suffices to have **one** hyperbolic degree with \(D+1\ge d+N_f(d)\). If the cutoff is zero the prefix is empty. Conversely any failing row \((d,n)\) precludes every row-zero success at \(D\ge d+n\). A proof of cofinal successes may choose the degrees adaptively. The large-shift GORZ tail takes its limit in a different index. [Lean proofs](DegreeDescent.lean)

## An unconditional degree-13 character certificate

For \(\chi_{+12}\), Simpson's rule with 900 panels on \([0,27/10]\) evaluates the moment with integrand \(u^{26}\Phi_{+12}(u)\). The integer lower and upper sums at the 1,801 positions are replayed in 128 leaves. The existing Lean fourth-derivative and infinite-tail estimates bound the integration error. With outward rounding, the resulting interval lies inside \([1413.2622778660,1413.2634706724]\), which is inside the proved interface \([1413.262,1413.265]\). The fourteen ordered degree-13 signs pass with all thirteen earlier moment intervals at their existing precision. The Lean consumer reads the earlier private proof via `import all`. The public result has no enclosure hypothesis. [Sample-sum proof](Chi12Moment13Panels.lean) · [Moment, row, and triangle proofs](Chi12Degree13.lean)

## Finite heights give full prefixes for many degrees

Let \(q=4\) or \(12\), and \(F_q(z)=\sum_{k\ge0}\gamma_{q,k}z^k/k!\) using the project's coefficients. Write \(w=s-1/2\). The completed-character identity gives \(F_q(w^2)\) as a nowhere-zero exponential factor times the completed Dirichlet \(L\)-function. Both characters are primitive, real and have root number one. The completed functions have their zeros in the critical strip by the Euler product, boundary nonvanishing and the functional equation. The poles of the gamma factor remove the trivial zeros. The project proves \(\gamma_{q,k}>0\) at every order, in particular at zero. [Completed-character identities](../../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean) · [Character moment expansion](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean) · [Positivity](PrefixScaffold.lean)

To check the order hypothesis for the sector theorem, the character theta series on \(u\ge0\) gives \(|\Phi_q(u)|\le C e^{Cu}\exp(-c e^{2u})\) for positive constants. Indeed the individual terms are bounded by a constant times \(e^{3u/2} b\exp(-\pi b^2e^{2u}/q)\), and half the Gaussian exponent bounds the sum over \(b\ge1\) uniformly. The cosine-hyperbolic integral for \(F_q(w^2)\) is therefore majorized by \(C\int_0^\infty e^{(|w|+C)u}\exp(-c e^{2u})du\). Substitution \(v=c e^{2u}\) and Stirling's bound give \(\log M_{F_q}(R)=O(\sqrt R\log(R+2))\), hence order at most \(1/2\). Its Hadamard product has genus zero. The products truncated in conjugate pairs are real polynomials and converge locally uniformly.

Take a certified height \(T>1/2\). For each completed zero with \(|\Im s|\le T\), \(w^2\) lies on the negative real axis. For any higher zero, write \(w=a+ib\). We have \(|a|\le1/2\) and \(|b|>T\). Thus \(w^2\) lies in the left sector around the negative axis with half-angle \(\delta=2\arctan(1/(2T))\). In Cartesian coordinates, \(\Re(w^2)=a^2-b^2<0\) and the squared angular test is \(d(2ab)^2\le(a^2+b^2)^2\) for \(d\le T^2\). The latter statement is a Lean theorem. Equivalently \(1/\sin^2\delta=(T+1/(4T))^2\ge T^2\). [Squared-sector proof](DegreeDescent.lean)

All finite products have roots in this convex closed sector. By Gauss–Lucas, each fixed derivative of sufficiently long products has the same property. Local uniform convergence of those derivatives gives sector-class membership for \(F_q^{(n)}\), which has nonzero constant \(\gamma_{q,n}\). Chasse's Theorem 3.6, applied with the real-rooted test polynomial \((1+X)^d\), gives hyperbolicity for each \(d\le T^2\). The Schur-composition coefficient is \({d\choose k}\gamma_{q,n+k}\), exactly the required shift. This deduction uses Platt’s rigorous height and the general sector theorem separately. The ξ paper states its own numerical corollary only for ξ. [Chasse, Theorems 3.3–3.6](https://people.kth.se/~chasse/LaguerreSector.pdf) · [Griffin et al., Lemmas 5.1–5.2 and Corollary 1.3](https://uva.theopenscholar.com/files/ken-ono/files/jensenadvmathaccepted.pdf)

Platt’s Theorem 7.1 gives \(T\ge10^8/q\) for both conductors. Taking \(\lfloor(10^8/q)^2\rfloor\) gives the two integer bounds in the table. They apply to **all** shifts and therefore to every shift in the requested prefix throughout those degree ranges. No individual zero ordinates or interval-FFT computations from that paper were rerun here. Extending this argument just by increasing the height to an unbounded sequence would itself require proving that every relevant zero is on the line. [Platt, Theorem 7.1](https://arxiv.org/pdf/1305.3087)

## Testing a producer of the nodes

For each of the twelve combinations of family and degree 13–16, Python chose the *interior* sites using only the midpoints of the preceding moment bands. It isolated the zeros of the preceding reciprocal polynomial over the rationals and used rational sites inside those isolating intervals. At each site it separately bounded the entire new reciprocal polynomial using all coefficient intervals. The two exterior signs follow from its positive leading and constant coefficients. Only the choices of sites use midpoint coefficients. No assumption about midpoint root locations for the actual coefficients is needed for the final sign test. All twelve tests passed, with relative top-coefficient room from \(1.077\cdot10^{-8}\) to \(5.290\cdot10^{-6}\). This predicts the sites from earlier orders and isolates a potential all-degree producer. It still needs an analytic lower bound on the signed room along an unbounded subsequence. [Python verification](predict_degree_nodes.py) · [Exact rational sites and margins](predicted_degree_nodes.json)

The six existing guard cases remain applicable. The degree-descent proof uses its one-sign symbol. The quadrature proof tests the actual polynomial at all required sites with controlled errors. The finite-height proof places all transformed zeros in a convex sector. Each route supplies evidence beyond a partial Taylor expansion, a sub-Hutchinson ratio, a finite list of minors, or strict positivity of the first Laguerre form. [Guard-by-guard audit](README.md#guard-regressions)

## An exact test of extrapolation from earlier rows

There is a positive-moment example in which **every** positive shift is hyperbolic in **every** degree, the first sixteen row-zero degrees pass, and row zero fails at degree 17. This tests whether the project’s finite successes and its tail could suffice on their own. Use the comparison measure \((1/2+1/25)\delta_0+(1/2)\delta_2\) on the closed half-line with \(u^0=1\). Its normalized entire series and its row-zero polynomial are
\[
 F(z)=\cosh^2(\sqrt z)+1/25,\qquad
 J^{d,0}(x)=\tfrac12+\tfrac1{25}
   +\tfrac12\sum_{k=0}^d{d\choose k}\frac{4^k k!}{(2k)!}x^k.
\]
For each positive shift the atom at zero drops out. The remaining polynomial is a positive multiple of \(L_d^{(n-1/2)}(-x)\) by the finite Laguerre coefficient formula, so it has \(d\) distinct negative roots for every \(d\ge1\). For row zero, exact rational Sturm counts give \(d\) negative roots at each degree through 16 and precisely 15 at degree 17. The degree-17 polynomial is squarefree and has positive coefficients, leaving one nonreal conjugate pair. The comparison measure has an atom at zero and differs from all three project kernels. It isolates the need for a family-specific margin even when all positively shifted rows are supplied. [Exact Sturm verification](predict_degree_nodes.py)

## Reproduction

The two added proof modules and the panel-sum module build against stable Lean 4.36.0 in the independent project described in the [workbench instructions](README.md#external-enclosure-and-reproduction). The height and panel verifier reconstructs every leaf and tests the rational height squares. The predictive verifier independently replays the rational interior signs and the perturbation test.

```sh
python -B verify_height_and_panels.py
python -B predict_degree_nodes.py --check
```

The 2026-11-27 verification build completed all 7,997 jobs with warnings treated as errors. All three new objects passed standalone kernel replay. Across the five workbench modules, all 35 public theorem axiom reports are contained in the project’s permitted set, each module has fewer than 900 lines and all use `autoImplicit false`. The existing two Python receipts, the twelve predicted-node cases, the perturbation example and the height/panel checks all reproduced.
