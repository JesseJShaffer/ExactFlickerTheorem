# Finite Jensen prefixes and all-degree row zero

Lean proves degree 13 unconditionally for \(\chi_{+12}\) and every shifted row on its diagonal. A separate theorem proves that any unbounded sequence of hyperbolic row-zero degrees would cover all remaining degrees and shifts. The results report gives the proof of the character moment, a finite-height deduction covering whole prefixes for both characters, the six guard conditions, and verification confidence. The all-degree production of hyperbolic rows remains open. [Proof results and evidence](Prefix_proof_results.md)

## Which prefix the scaffold proves

Write \(f\in\{\xi,\chi_{-4},\chi_{+12}\}\), let \(\Phi_f\) be the project's time-zero Pólya kernel, and put

\[
 M_f(k)=\int_0^\infty u^{2k}\Phi_f(u)\,du,\qquad
 a_k=\frac{k!}{(2k)!},\qquad \gamma_k=a_kM_f(k),\qquad
 J^{d,n}(x)=\sum_{k=0}^d {d\choose k}\gamma_{n+k}x^k .
\]

Here hyperbolicity means every complex zero is real. For each fixed family and degree \(d\ge5\), the kernel supplies a tail starting at a cutoff \(N_f(d)\). The scaffold chooses the cutoff together with its proof. Equality belongs to the tail. This choice establishes finiteness, but supplies no executable cutoff. A numeric enumeration would require a separately effective tail threshold.

| Input | Consequence checked in Lean |
| --- | --- |
| Existing row-zero proofs through 12 | Every \(J^{d,n}\) with \(d\ge1\) and \(d+n\le12\) is hyperbolic. |
| One hyperbolic row-zero degree \(D\) with \(D+1\ge d+N_f(d)\) | Every shift in the prescribed finite prefix. See [DegreeDescent.lean](DegreeDescent.lean). |
| A row-zero node certificate for each integer \(\max(d,13)\le m<d+N_f(d)\) | Every shift \(0\le n<N_f(d)\) at the prescribed degree is hyperbolic. An empty certificate interval is allowed. The existing tail then gives all shifts. |
| Actual row-zero hyperbolicity for every \(m\ge13\) | Every degree \(d\ge1\) and every shift \(n\ge0\) are covered. |
| Signed core and tail bounds at ordered nodes for every \(m\ge13\) | The same all-degree conclusion, with the production of the bounds stated explicitly. |

Differentiation gives \((J^{d+1,n})'=(d+1)J^{d,n+1}\). Iterating carries row \((d+n,0)\) to \((d,n)\) with a positive scalar, including when zeros have multiplicity. Thus one row-zero proof can be reused across its whole diagonal. In particular the uniform row-zero input supplies every finite prefix without computing the GORZ cutoff. See `shifted_of_diagonal`, `Family.prefix_from_nodes`, `Family.from_prefix`, and `Family.global_from_high_rows`. [PrefixScaffold.lean](PrefixScaffold.lean)

For classical ξ, Griffin, Ono, Rolen, Thorner, Tripp and Wagner give an effective exponential-in-degree tail in Theorem 1.1. Their Corollary 1.3 already covers all shifts through degree \(9\cdot10^{24}\). The published coefficients are those in \(\xi(1/2+z)=\sum_k\gamma_k z^{2k}/k!\). The project's absorber equals ξ at \(s(1-s)\), and its Pólya expansion gives the same series at \(s=1/2+z\). The high finite degree range therefore has independent literature coverage for ξ. The Lean proofs here use the project kernel, including separate inputs for each character. [Article, Theorems 1.1–1.2 and Corollary 1.3](https://uva.theopenscholar.com/files/ken-ono/files/jensenadvmathaccepted.pdf) · [Absorber normalization](../../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) · [Moment expansion](../../RiemannHypothesis/Research/PolyaKernelAndXiMomentsBridge.lean)

## A placement inequality determined by the preceding coefficients

For a nonzero node define

\[
 C_{d,n}(x)=-\frac{\sum_{k<d}{d\choose k}\gamma_{n+k}x^k}{x^d}.
\]

The exact identity is \(J^{d,n}(x)=x^d(\gamma_{n+d}-C_{d,n}(x))\). Choose ordered negative nodes \(x_0<\cdots<x_d<0\). A sufficient interval for the **same** newest coefficient at every node is

\[
 \max_{j\text{ even}} C_{d,n}(x_j)<\gamma_{n+d}
 <\min_{j\text{ odd}} C_{d,n}(x_j).
\]

The sign changes force a distinct real root between each pair of successive nodes. Both the threshold identity and its implication for all degrees are Lean theorems. The rational certificate allows independent intervals for every preceding moment. Strict signs prove simplicity. For a limiting family with repeated roots, `row0_of_approximating_nodes` accepts coefficientwise convergence of certified rows of the same degree and a nonzero limiting leading coefficient. [PrefixScaffold.lean](PrefixScaffold.lean)

A way to choose the nodes *before* finding the newest moment is to use reciprocal polynomials. Write \(A_m(t)=t^m J^{m,0}(1/t)=B_m(t)+\gamma_m\). Then \(B_m(0)=0\) and \(A'_m=mA_{m-1}\). Suppose \(A_{m-1}\) has simple negative zeros \(t_1<\cdots<t_{m-1}\). The new polynomial has \(m\) simple negative zeros exactly when

\[
 (-1)^{m-i}\bigl(B_m(t_i)+\gamma_m\bigr)>0\quad(1\le i<m).
\]

Indeed the derivative has no other zeros, and the leading and constant coefficients give the two exterior signs at negative infinity and zero. Each critical location and each \(B_m(t_i)\) uses only earlier coefficients. The open inductive step is to put the *actual* new integral inside those thresholds at each degree. This critical-point proposal is a paper derivation. The original finite certificates used rational separators located from midpoint polynomials with all coefficients present. A second experiment now obtains every interior site using only earlier coefficients and verifies all twelve sign patterns. [Predictive site receipts](predicted_degree_nodes.json)

## Bisection of the actual signed kernel

`Family.eval_as_integral` identifies the polynomial value at every node \(x\) by integrating the following signed function of the physical coordinate \(u\)

\[
 F_{d,n,x}(u)=\Phi_f(u)\sum_{k=0}^d {d\choose k}\, a_{n+k}x^k u^{2(n+k)} .
\]

`Family.eval_split` proves \(J^{d,n}(x)=\int_{(0,T]}F+\int_{(T,\infty)}F\) for every \(T\ge0\), including the zero split. `Family.all_from_split_margins` accepts a different \(T_j\) and error allowance \(\varepsilon_j\) at every node of every degree. It asks for \(|\int_{(T_j,\infty)}F|\le\varepsilon_j\) and a signed integral on \((0,T_j]\) exceeding that allowance in the required direction. The theorem uses all \(m+1\) signs for the actual degree-\(m\) polynomial. A single lower margin independent of \(m\) is unnecessary. Establishing these inequalities for unbounded \(m\) remains the analytic problem. [PrefixScaffold.lean](PrefixScaffold.lean)

For designing the physical splits, put \(x=-r<0\). Since \(a_k=1/[4^k(1/2)_k]\), the polynomial multiplying \(u^{2n}\Phi_f(u)\) is

\[
 a_n\,\frac{d!}{(n+1/2)_d}\,L_d^{(n-1/2)}(ru^2/4).
\]

This follows coefficient by coefficient from the finite expansion of the associated Laguerre polynomial. If \(\rho_i\) are its positive zeros, \(2\sqrt{\rho_i/r}\) are candidate subdivision points for bounded interval integration. A proposed producer can sum lower bounds on favorable intervals, upper bounds on unfavorable ones, and a bound on the remaining tail. The finite-sum integral and the split theorem already accept the resulting estimates. This Laguerre proposal adds a way to locate sign changes in the integrand. Kernel positivity by itself is insufficient. For example masses \(9/10,1/10\) at \(u=1,4\) yield \(J^{2,0}=1+(5/2)x+(53/24)x^2\), with discriminant \(-31/12\).

### Where the FTDM carrier can enter

The signed theta source in the project retains the original integer \(b\), phase \(\theta\), character weight \(\chi(b)\), and square \(b^2\). For the odd character the theta moment also carries \(b\). A finite signed source sum can be grouped by a primorial frame using \(b=Wq+r\), retaining \((q,r,b)\), each primary and pseudoprime timing label, and its own signed weight. If an integer carries multiple labels, an ownership partition or an exact overlap correction is required when summing it. The tails from excluded source indices and from the integration boundary have different units before integration and need their own bounds. A square-root cutoff can certify compositeness at a bounded integer address. It does not truncate the convergent infinite theta series. The missing bridge for such a grouping is a signed lower bound after weighting and clipping at each Jensen node. No FTDM-to-Jensen sign estimate is assumed in the scaffold. [Signed theta and parity kernel](../../RiemannHypothesis/ComplexBridge/ClockToThetaMellinAbsorber.lean) · [Native Omega V4 and Weil anchors](../../RiemannHypothesis/Research/NativeOmegaV4WeilAndAnchorBridge.lean)

The Goldbach analogy can be checked against the generalized formula itself. Its prime-species coefficient retains the monomials \(z^p\) for odd prime lower addresses \(3\le p\le E/2\) with prime complement. At \(z=1\) this counts wins. For example, at \(E=10\) the selected polynomial is \(z^3+z^5\), giving count 2 from \(3+7\) and \(5+5\). The Boolean is the test that this count is positive. The Lean wrapper builds both quotient/shear endpoint samples. Its selector theorem takes a proved prefix and a strict bound on the sum of reflected composite buckets. A second theorem takes `MidpointWaveActivationAbove 30030` as its input. Thus the constructive question on that route is which continuation produces activation on every residual midpoint. For Jensen the analogous question is which signed source estimates produce the margins for every degree. [IdeasConvoContinued, pp. 9–12](../../_a_NOTES/Conversations/IdeasConvoContinued.pdf) · [Generalized Goldbach theorem and producer signatures](../../Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean)

## Finite experiment and proof boundary

The stored experiment covers the twelve combinations of three families and degrees 13, 14, 15 and 16. It stores the normalized moment intervals, rational negative nodes, integer signed lower bounds, and exact top-coefficient thresholds. Lean checks all rational node tests by reduction and derives the corresponding hyperbolicity statements conditional on the raw integral enclosures. The unconditional project triangle through total degree 12 uses existing Lean proofs. [FiniteRows.lean](FiniteRows.lean) · [Exact finite certificates](finite_prefix_nodes.json)

| Family | Minimum old intervals requiring refinement at degrees 13 / 14 / 15 / 16 | Relative top-coefficient room at 13 / 16 with the new intervals |
| --- | --- | --- |
| ξ | 4 / 7 / 7 / 8 | \(2.56\cdot10^{-7}\) / \(1.08\cdot10^{-8}\) |
| \(\chi_{-4}\) | 1 / 5 / 6 / 7 | \(2.01\cdot10^{-6}\) / \(1.19\cdot10^{-7}\) |
| \(\chi_{+12}\) | 0 / 4 / 6 / 6 | \(5.28\cdot10^{-6}\) / \(3.74\cdot10^{-7}\) |

These minima are for the recorded nodes, using the new bands for orders above 12. At degree 13 the first working refinement subset for ξ is \(\{6,8,9,10\}\), and for \(\chi_{-4}\) it is \(\{8\}\). For \(\chi_{+12}\), using all thirteen old bands gives an open interval for raw \(M(13)\) with endpoints approximately 1413.261305640 and 1413.265624983. The audit checks the stated three-decimal closed band against the exact rational endpoints. The independent Lean proof now accesses the existing private enclosure directly and proves the new raw moment interval with Simpson quadrature. [Unconditional degree-13 proof](Chi12Degree13.lean) [Reuse audit and exact endpoints](reuse_audit.json) · [Existing character producer](../../RiemannHypothesis/Research/Chi12Row0Deg9To12JensenTheorem.lean)

### External enclosure and reproduction

The finite calculation uses directed interval arithmetic at 350 bits. It integrates on 256 panels of \([0,4]\) using 64 equally spaced nodes per panel and exact rational interpolation weights. The verifier checks exactness on monomials through degree 63. Root isolation proposes the sample nodes. Integer inequalities computed using the full interval endpoints verify every sign.

The numerical error budget is for \(0\le k\le16\). On the complex disks of radius \(1/8\) about panel centers, \(|u|<5\), and \(y=\pi b^2 e^{2u}/D\) satisfies \(\Re y\ge b^2/8\) and \(|y|\le2\Re y\) for \(D=1,4,12\). For ξ the factor \((4y^2-6y)e^{-y}\) is bounded using \((16t^2+12t)e^{-t/2}<64\) at \(t=\Re y\); the character terms carry at most a further factor \(b\). Summing the resulting Gaussian bounds gives a common kernel bound \(2^{30}\). The panel halfwidth/radius ratio is \(1/16\). Integrating the Cauchy remainder and bounding the quadrature remainder gives a total error at most

\[
 4\cdot2^{30}5^{2k}(1+\textstyle\sum |w_j|)\,16^{-64}(16/15).
\]

On the real panels the implementation caps sources at 80 and skips the rest when \(\pi b^2e^{2u}/12\ge512\). For the first omitted set, retaining Gaussian decay gives \(2^{30}e^{-80^2/32}\); for the latter, half of the exponential gives \(2^{30}e^{-256}\). Their sum is below \(2^{-240}\). The weighted panel budget multiplies this by \(4\cdot4^{2k}(1+\sum|w_j|)\). On \(u\ge4\), the same Gaussian estimates give \(|\Phi_f(u)|\le2^{20}e^{2u}\exp(-e^{2u}/8)\). Using \(e^{2u}/8\ge35u+180\) and \(u^{32}\le e^{32u}\) bounds the integrated remaining moment by \(2^{-200}\). The script applies the normalization and rounds outward to a dyadic grid of mesh \(2^{-260}\), then generates the project-scale raw integer bands. These analytic estimates are documented on paper. Lean currently checks the sign computation and its implication given the bands. Larger degrees require a fresh error budget. [Quadrature and sign code](moment_certificates.py)

From this directory with mpmath and SymPy installed, reproduce the receipts with

```sh
python -B moment_certificates.py --check
python -B reuse_audit.py --check
python -B predict_degree_nodes.py --check
python -B verify_height_and_panels.py
```

The Lean modules are opt-in. In an isolated copy of the pinned project with its normal Lake configuration, append the following library to the copy's `lakefile.toml`, then run the commands from the project root.

```toml
[[lean_lib]]
name = "PrefixGoal"
roots = [
  "research.PrefixGoal.PrefixScaffold", "research.PrefixGoal.FiniteRows",
  "research.PrefixGoal.Chi12Moment13Panels", "research.PrefixGoal.Chi12Degree13",
  "research.PrefixGoal.DegreeDescent"
]
```

```sh
lake --old --no-cache --fail-fast --wfail build +research.PrefixGoal.Chi12Degree13:olean +research.PrefixGoal.DegreeDescent:olean
lake env leanchecker -v research.PrefixGoal.PrefixScaffold
lake env leanchecker -v research.PrefixGoal.FiniteRows
lake env leanchecker -v research.PrefixGoal.Chi12Moment13Panels
lake env leanchecker -v research.PrefixGoal.Chi12Degree13
lake env leanchecker -v research.PrefixGoal.DegreeDescent
```

### Verification record, 2026-11-27

The original two modules built with warnings treated as errors in an isolated Lean 4.36.0 project using mathlib revision `8f0b06a5e55dda386538d4d631fca67d6a523055`. Standalone kernel replay completed for both objects. All 24 public theorems reported axioms contained in `{propext, Classical.choice, Quot.sound}`. Both sources passed the project forbidden-token and line-count checks and use `autoImplicit false`. Both Python receipts reproduced, including the 12 sign certificates and all 39 comparisons with the old moment intervals. The conditional twelve-row table continues to use external raw bands. The new Simpson proof for the conductor-12 row uses its own kernel-certified bands. [Updated verification and proof scope](Prefix_proof_results.md)

## Guard regressions

| Guard | What the counterexample rules out | What the scaffold requires |
| --- | --- | --- |
| RH-GUARD-21a | A sequence with every Turán ratio at least 5/4 fails at degree 3. This witness tests that particular lower bound. | An inequality at every ordered node for the actual coefficients. |
| RH-GUARD-21b | Partial Taylor multipliers and a below-threshold Euler step can create nonreal zeros. | Equality with the true integral, or a controlled error at each node. |
| RH-GUARD-26a | The degree-13 probe with roots including \(-30\pm18i\) passes the tested Hankel orders through 7 and Grommer orders through 5, with positive strict \(L_1\). | A full degree-13 root count from fourteen signed nodes. |
| RH-GUARD-26b | The formal quartic \(((x+10)^2-1)((x+10)^2+4)\) has \(L_1\ge24\) and roots \(-10\pm2i\). | Strict signs of the polynomial itself. |
| RH-GUARD-26c | The negative-time ξ and character probes retain favorable low-order tests while failing at \(H_8\). | The original time-zero kernel, or coefficientwise convergence of hyperbolic approximants at the target. |
| RH-GUARD-26d | Two mixed-sign quadratics defeat the three tested composition operations. | Differentiation with a nonzero leading coefficient, an exact split, or the stated Hurwitz limit. |

The tracker identifies 26a and 26c as numerical probes and the other four as explicit Lean guard theorems. For ξ, proving every missing row would give RH via the project's Pólya bridge. For a character, the cited GRH bridge also takes its `CertifiedNoSiegelZero` package. The present finite calculations and conditional reductions leave those all-degree claims open. [Guard ledger](../../Tracking/Closures.MD) · [RH and character bridge](../../RiemannHypothesis/Research/PolyaHurwitzJensenRHAndGRHBridge.lean)
