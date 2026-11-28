# Batch 23 · Siegel transition and physical collar audit

## Tier A · Identities and integer bounds

Put \(x=2\pi/\sqrt D\) and \(f_j(y)=F_j(y)/2^j\). The sign of \(4F_j(x)-F_{j+2}(x)\) is the sign of \(f_j(x)-f_{j+2}(x)\). On the \(z=\sqrt y\) coordinate,
\[
 f_0(z^2)=\tfrac2{\sqrt\pi}\int_z^\infty e^{-v^2}\,dv,\qquad
 f_{j+1}(z^2)=\int_z^\infty f_j(v^2)\,dv/v.
\]
The integer receiver splits each dyadic octave from \(2^{-16}\) to 8 into 8,192 cells. It encloses \(e^{-z^2/256}\) between its degree-17 and degree-18 Taylor polynomials with outward fixed-point rounding, then squares the interval eight times. A cell of width \(\delta\) has Gaussian trapezoid error at most \(\delta^3/6\) by \(|(e^{-z^2})''|\le2\). Each succeeding recurrence has lower rectangle \(\delta f_j(v_R^2)/v_R\) and upper rectangle \(\delta f_j(v_L^2)/v_L\). At \(z=8\), every upper boundary fits one integer unit \(2^{-84}\), since \(f_j(y)\le e^{-y}\) for \(y\ge64\). The kernel index for a physical bin uses an integer square root and an explicit rational lower bound for \(x\). Every reported endpoint stores its lower quotient and remainder. [Integer verifier](verify_siegel23.py)

The conductor sieve marks multiples of all prime squares through \(\sqrt{D_{\max}}\). Reduced forms use \(b=1+2j\), \(1\le b\le\sqrt{D/3}\) and \(ac=(b^2+D)/4\). The congruence roots locate the factors of this product on the physical \(j\) progression, after which each divisor satisfying \(b\le a\le c\) contributes once for \(b=a\) or \(a=c\), twice otherwise. The separate coefficient sieve visits a segment through its square cutoff. It applies the ordinary and square-filtered local factors, with the remaining prime cofactor retaining its quadratic character. The physical ordinary weight on the bin has upper bound \(\sum r(n)\lceil2^{30}/\sqrt n\rceil/2^{30}\).

Every contributing address enters its chart before accumulation. Wave 0 of \(A=210\) ends before 210, the remaining wave indices are retained, and \(A'=\operatorname{lcm}(210,D)\) supplies the joint character coordinates. At the diagnostic fold \(F=N+420\), the reflected quotient is recomputed from \(F-n\) and compared with \(\lfloor F/A\rfloor-\lfloor n/A\rfloor-\mathbf1_{(n\bmod A)>(F\bmod A)}\). The ledger distinguishes the unit, prime self-headers, the source 2 and proper disjoint odd owners. It separates \(1\bmod4\), \(3\bmod4\) and even rows. Source, cofactor, remainder and square-pulse coordinates enter the digest. For all four collar conductors, a separate Python physical-factor computation checks every retained bin through 5,000 and independently exercises both the 210 and joint folds. [Native arithmetic](siegel23_native.cpp) · [Physical collar producer](siegel23.py)

The collar calculation uses the one-sided signed transfer. Put \(\alpha=\sigma-1/2\), let \(B_{A,j}\) be the operator's normalized debit and set \(T_{A,k}=2\sum_{m\ge0}(2\alpha)^mB_{A,k+m+1}\). For operator pole factor \(P\),
\[
 C_{A,k}=
 \frac{P(2\sigma)-P(2)}{(1-\sigma)P(2)}
 -\frac{P(2\sigma)}{P(2)}T_{o,k}+T_{A,k}.
\]
The producer uses 192-bit directed MPFR at the physical quadrature nodes, mesh 2048, 208-bit interval arithmetic for the enclosing sums, terms through \(j=56\), and the analytic geometric remainder. The physical cut at \(nx\ge40\) also has an outward tail bound. Increasing margin means \(C_{A,k}-C_{A,k+4}>0\). Both signs use intervals for the underlying real quantities. [Transfer identity and error bounds](../Codex_GapPlacement_Batch22/t3a_notes.md)

There is also an explicit infinite-depth sign test. For any fixed admissible conductor and any \(1/2<\sigma<1\), write \(c_\sigma\) for the pole term above. The finite nonempty wheels and complete PrimeEX have strictly increasing \(P(s)\) on \(s>1\), giving \(c_\sigma<0\). The elementary tail bound \(F_0(y)\le 1/(2y)\) is the first-moment bound for the gamma distribution of shape \(1/2\). The recurrence preserves it at all orders. For \(K_A=\sqrt\pi\,\zeta(3/2)^2/(4\sqrt x\,L(1)\,P(2))\), coefficient domination by \(\tau\) gives \(B_{A,j}\le K_A 2^{-j}\). Positivity of the ordinary debit and summation of the geometric series therefore yield
\[
 C_{A,k}\le c_\sigma+\frac{K_A}{(1-\alpha)2^k}.
\]
Once this upper bound is negative at \(k_0\), it stays negative at **every** integer \(k\ge k_0\). The receipt computes \(k_0\) separately for every conductor, sigma and operator, then directly encloses every remaining integer depth from 4 to \(k_0-1\).

## Tier B · Scope of the receivers

Scalar monotonicity carries the certified comparison from the physical \(x\) to its outward ray under the existing kernel hypotheses. Conductor identification, primitive odd character and analytic transfer retain their usual hypotheses. The margin checks range over the four specified physical conductors, five values of \(\sigma\), three nonordinary operators and depths 4, 8, 12 and 16. The general eventual sign test has a conductor- and sigma-dependent cutoff. Global monotonicity in depth, a uniform onset over conductors and a zero-free theorem require separate arguments. [Scalar propagation](../../RiemannHypothesis/Research/ScalarKernelPointToRayPropagationAndJKRecurrence.lean) · [One-sided identity](../../RiemannHypothesis/Research/CompletePrimeExIteratedCollarAndAdaptiveDepthEngine.lean)

## Tier C · Finite results

The explicitly authorized local search covers \([1.5\times10^{15},1.5\times10^{15}+10^6]\), including both endpoints. Eighty fundamental candidates satisfy the inert prefix through 29. The maximal first non-inert prime is 53. Two conductors reach it, with \((D,h)=(1{,}500{,}000{,}000{,}350{,}923,3{,}095{,}040)\) and \((1{,}500{,}000{,}000{,}922{,}987,2{,}953{,}640)\). The inherited least-\(h^2/D\) tie-break selects the second. The search makes no claim about the first qualifying conductor between the preceding Batch 22 bracket and the start of this window.

| Scalar difference at the chosen conductor | Outward enclosure, shortened for display |
|---|---:|
| \(f_2-f_4\) | [−79.469, −79.401] |
| \(f_4-f_6\) | [−83.754, −83.501] |
| \(f_6-f_8\) | [−0.779, −0.300] |
| \(f_8-f_{10}\) | [67.053, 67.598] |

The Order2K packet certifies all five physical endpoints \(k=0,2,4,6,8\) through \(N=246{,}562{,}002\). Relative to each pole budget \(2h\,2^k\), the lower margins exceed 0.00012225, 0.00558787, 0.05188546, 0.20601970 and 0.46618552, respectively. Of the 20,009,762 coefficient-positive physical addresses, 4,744,869 required a reflected wave borrow at 210. [Endpoint packet](siegel23_order8.json)

All 240 nonordinary collars enclose strictly negative values. On the same 60 conductor/sigma/operator series, the rigorous tail cutoffs range from 7 to 15 and all 449 intervening integer-depth enclosures below the cutoffs lie strictly below zero. Together these certify a negative collar at **every integer depth \(k\ge4\)** on all 60 series. All 180 adjacent four-order margin gains enclose strictly positive values. The 80 ordinary controls equal zero. The closest upper endpoint to zero on the requested four depths is −0.136797252907 for wheel 30 at \(D=2{,}000{,}000{,}321{,}587\), \(\sigma=0.95\), \(k=4\). The smallest certified gain is [0.000008261816, 0.000008296405] for wheel 30 at \(D=1{,}000{,}003\), \(\sigma=0.95\), from order 12 to 16. [Collar and adjacent-depth receipts](siegel23_collars.json)

Generate or check each receipt from this folder with `python3 -B verify_siegel23.py` and `~/VirtualFiles/venv/bin/python3 -B siegel23.py`. Appending `--replay` computes a fresh payload and compares every byte. The endpoint checker accepts isolated mode `python3 -B -I verify_siegel23.py --replay`.
