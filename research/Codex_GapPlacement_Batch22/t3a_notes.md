# Batch 22 physical Siegel packets

## Tier A · Identities and verification convention

Write \(x=2\pi/\sqrt D\), \(L=\pi h/\sqrt D\) and \(f_k=2^{-k}F_k\).
Each ordinary or square-filtered operator has nonnegative arithmetic coefficients \(a(n)\le\tau(n)\) and pole multiplier \(P(s)\). For the complete PrimeEX operator \(P(s)=1/\zeta(s)\), for a finite wheel it is \(\prod_{p\mid W}(1-p^{-s})\), and the ordinary multiplier is 1. Set

\[
 B_{A,j}=\frac{\sqrt{\pi x}}{2LP(2)}
             \sum_{n\ge1}\frac{a(n)}{\sqrt n}f_j(nx),\qquad
 T_{A,k}(\alpha)=2\sum_{m\ge0}(2\alpha)^m B_{A,k+1+m}.
\]

The one-sided signed collar in the Batch 21 convention, normalized by \(2^k2hP(2)\), is

\[
 \frac{P(2\sigma)-P(2)}{(1-\sigma)P(2)}
 -\frac{P(2\sigma)}{P(2)}T_{o,k}(\sigma-1/2)
 +T_{A,k}(\sigma-1/2).
\]

Indeed, expanding the exponential in \(I(y)=\int_0^\infty e^{\alpha t} f_k(ye^t)\,dt\) and integrating the recurrence gives \(I(y)=2\sum_{m\ge0}(2\alpha)^m f_{k+1+m}(y)\). The clipped integral equals \(I(y)-b^{2\alpha}I(b^2y)\). In the second summand the weight becomes \(\mu(b)b^{-2\sigma}b^{2\alpha}=\mu(b)/b\). Reindex \(n b^2\) to recover the square-filtered coefficients. Absolute reindexing holds here since \(f_j(y)\le (2^{j+1}y)^{-1}\), \(\sum_n\tau(n)n^{-3/2}=\zeta(3/2)^2\), and \(2\sigma>1\). The pole integrates exactly. The raw positive adaptive Tonelli mass equals \(L T_{A,k}(1/2)\).

For a tower ending at \(J\), let \(K=\sqrt\pi\zeta(3/2)^2/(4\sqrt{x}LP(2))\). Bound the missing sum by \(2K(2\alpha)^{J-k}/[2^{J+1}(1-\alpha)]\). The error at each quadrature cell has a separate enclosure. On \(t=\log y\), \(f_0(e^t)=\operatorname{erfc}(e^{t/2})\), \((f_{j+1}(e^t))'=-f_j(e^t)/2\). For mesh \(1/H\) the half-integral trapezoid error is bounded by \(\sup|f_j''|/(24H^3)\) and the linear-interpolation error by \(\sup|f_j''|/(8H^2)\). The bounds use 2 for the first derivative-pair order, 1 at order one and the preceding order-two value divided by 4 thereafter. The raw tail uses \(\tau(n)/\sqrt n\le2\) and \((1-e^{-x})^{-1}\le1+1/x\). Beyond \(t=5\) the upper boundary is one integer unit of \(2^{-164}\). All interval endpoints in the JSON use outward rounding.

For physical square factors the verifier retains the character anchor \(A=\operatorname{lcm}(D,W)\), its immutable prefix and sample tail copies, with quotients and remainders for both \(p\) and \(p^2\). The disputed conductor also has a hash over its contributing physical addresses and an exact coefficient ledger by disjoint proper LPF, prime self-header, unit, and even/positive/negative lane. A proper owner obeys \(p^2\le n\). Character periodicity applies to the source signatures. The multiplicative coefficient at a translated physical address is evaluated from that address.

## Tier C · Physical receipts

Each local champion maximizes the first non-inert prime in its prescribed 500,000-conductor window, restricted initially to fundamental \(-D\) with \(D=3\pmod 8\) and inert odd primes through 29. Every conductor rejected by this preliminary condition has an earlier non-inert prime (including 2 for other fundamental residue classes). Ties use least \(h^2/D\), then least \(D\). The integer receiver computes \(h\) from reduced forms and outward scalar rectangles on the \(\sqrt y\) grid of step \(1/32768\). Each of the 12 endpoint inequalities uses an independent upper-debit rectangle with mesh \(1/8192\) and cutoff \(nx\ge40\).

| Window start | Chosen \(D\) | \(h(-D)\) | First non-inert | First certified order |
|---:|---:|---:|---:|---:|
| 420,000,000 | 420,128,083 | 1,478 | 67 | 4 |
| 100,000,000,000 | 100,000,197,763 | 25,220 | 53 | 4 |
| 2,000,000,000,000 | 2,000,000,321,587 | 105,129 | 43 | 6 |

Each conductor has four physical endpoint inequalities, at orders 0, 2, 4, and 6. A positive scalar rectangle for \(4F_k-F_{k+2}\) enables the order-\(k\) propagation receiver together with its inherited analytic hypotheses. The fine-grid sign change in \(4F_4-F_6\) lies between \(D=491{,}962{,}803{,}360\) and \(491{,}973{,}507{,}857\). The sign change in \(4F_6-F_8\) lies between \(1{,}433{,}093{,}324{,}571{,}844\) and \(1{,}433{,}141{,}293{,}946{,}685\). Each lower bracket endpoint has a strictly positive lower enclosure and each upper endpoint a strictly negative upper enclosure. The scalar monotonicity law propagates these decisions on their respective sides. Integer residuals and floor/remainder pairs appear in [the receipt](siegel22.json).

All 180 finite-wheel and PrimeEX collars are strictly negative. The 60 ordinary collars are zero by the identity. At each of the four values of \(\sigma\) there are five physical conductors, three target depths and four operators. The new fine-grid PrimeEX enclosures for the former straddler are listed below. All four intersect the 128-bit, mesh-512 result and the independent physical-coefficient grouping. The nine adaptive ordinary Tonelli and debit enclosures on the three new champions have strictly positive lower endpoints; the selected orders range from 11 to 22.

| \(\sigma\) | \(D=1{,}000{,}003\), \(k=8\), PrimeEX signed collar (192-bit, mesh 2048) |
|---:|---:|
| 0.55 | [−1.872439699321, −1.872439260876] |
| 0.65 | [−1.658029488421, −1.658028915776] |
| 0.75 | [−1.477992708361, −1.477991987750] |
| 0.85 | [−1.325543444851, −1.325542554049] |

## Local correction to historical edge selection

Batch 20 used `int(mpfr_edge)` in its physical coefficient histogram. In the installed gmpy2 configuration, `int(gmpy2.mpfr("1.55"))` returns 2. At \(D=1{,}000{,}003\) the actual edge at log index \(-5901\) on mesh 1024 is about 0.500166. Casting advances the first included address 1 before its physical location. This explains why the old ordinary order-zero debit interval \([0.328206581,0.328366997]\) misses the new physical enclosure \([0.324644987972,0.324645490809]\). Batch 22 reconstructs ordinary, wheel-30, wheel-210 and PrimeEX coefficients for every conductor in its collar table. Its integer bins are fixed by physical endpoints and its sub-cell weights use explicit rational floor and ceiling.

## Tier B · Scope

The search establishes the named finite packets. General conductor selection, character-to-tower identification and zero-free conclusions remain subject to the kernel receivers' hypotheses. The scalar crossover brackets concern the continuous kernel parameter. They provide neither new fundamental discriminants at every integer in their interior nor an all-conductor result.

The exact one-sided identity uses the sign convention of [Batch 21](../Codex_GapPlacement_Batch21/ARITHMETIC_IDENTITIES_Batch21.md) and the hypotheses in [GRH46](../../RiemannHypothesis/Research/CompletePrimeExIteratedCollarAndAdaptiveDepthEngine.lean). See the [producer](siegel22.py) and [stdlib integer checker](verify_siegel22.py).
