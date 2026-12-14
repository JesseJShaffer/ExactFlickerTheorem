# The square anchor on the character and PrimeEX carriers

Write \(Y=D^2,\ A=Y^2=D^4,\ Z=A^2=D^8\). Let \(h_1,h_2\) denote split-prime reciprocal mass on \((Y,A]\) and \((A,Z]\). A PrimeEX address is a rough integer \(n\). The address for a twisted log-prime term is \(jp\). Both constructions can be bisected at \(A\); bisecting the prime \(p\) alone would give different twisted sums.

## Unconditional square cutoff and transfer

Every \(Y\)-rough integer above 1 and at most \(A\) is prime. Rough semiprimes start strictly above \(A\), rough triprimes strictly above \(D^6\), and rank four cannot occur up to \(Z\). Every factor of a rough triprime below \(Z\) is less than \(A\), because the product of its other two factors exceeds \(Y^2=A\). The base of a square is at most \(A\). The only prime above \(A\) appearing in any rough composite up to \(Z\) is the GPF \(b\) of a distinct semiprime \(ab\) with \(Y<a<A<b<Z/Y=D^6\). In particular upper primes at or beyond \(D^6\) cannot be reached by composite factor incidence on this carrier.

Write \(X\) for the reciprocal mass of split–split pairs with \(Y<a\le A<b\) and \(ab\le Z\), without the shifted gate. Write \(R_3\) for the clipped rank-three PrimeEX mass. The exact decomposition is
\[
 T_{PX}^{(1)}=2h_1,\qquad T_{PX}^{(2)}=2h_2+2h_1^2+4X+R_3.
\]
Every pair of lower primes meets the upper product clip. The term \(2h_1^2\) counts prime squares with coefficient two and distinct semiprimes with coefficient four. Also \(X\le h_1 h_{(D^4,D^6)}\le h_1h_2\). Extending rank three to the full lower cube gives
\[
 0\le R_3\le \frac43h_1^3+\frac23\sum_{Y<p\le A,\,\chi(p)=1}p^{-3}\le 2h_1^3.
\]
The last diagonal sum is also at most \(h_1/Y^2\). The unit term is included exactly once in \(1+2h_1+T_{PX}^{(2)}\).

For an independently supplied upper-tail mass this gives the transfer
\[
 h_2\ge \frac{(T_{PX}^{(2)}-2h_1^2-2h_1^3)_+}{2+4h_1}.
\]
Along a hypothetical sequence with \(\eta_z\to\infty\), Matomäki–Merikoski gives \(h_i\ll \eta_z^{-1}+D^{-2}\). Nonlinear contamination on the upper side is then \(O((\eta_z^{-1}+D^{-2})^2)\); the lower identity is exactly linear.

The shifted LPF condition \(\chi(a^2-1)>-1\) can be imposed on the cross pairs. Let \(X_s,I_s\) be their split–split and inert–inert reciprocal masses after this cut. Then \(C_\times=X_s+I_s,\ T_\times=X_s-I_s\), and the matched cross mass is \(2(C_\times+T_\times)=4X_s\). A positive lower bound \(w\) for the latter on true incidences implies \(h_{(D^4,D^6)}\ge w/(4h_1)\). A uniform positive lower-prime mass already helps the original target \(h_1+h_2\) directly. It does not supply the cross incidence or force an upper witness by itself.

## Twisted bisection and the main terms

For either product interval \((l,u]\), the inner prime window is \(\max(V,l/j)<p\le u/j\) at \(j\ge2\). Both halves telescope, including integer endpoints, with exactly the original bank. Set \(V=D^{11/8}\). The v3 error budgets on the harmonic factorial projection apply to subintervals with \(l\ge Y,\ u\le Z\). Burgess removes cofactors above \(D^{1/4+\kappa}\) at \(o(1)\) on each half under the original bank budget. Thus
\[
  2\sum_{\substack{l<p\le u\\\chi(p)=1}}\frac{\log p}{p}
     =\log(u/l)-T_\chi(l,u)+O(1)+o(1).
\]
The logarithms here are \(2\log D\) and \(4\log D\). The Liouville benchmark for the fixed harmonic bank is \(T_\lambda^{(1)}=2\log D+O(1)\), \(T_\lambda^{(2)}=4\log D+O(1)\). For short cofactors the unsigned inner log-prime sum is \(\log(u/l)+O(1/\log D)\). The harmonic Liouville head excluding 1 tends to −1 with error \(O(1/\log D)\). Above the short power cutoff the harmonic Liouville bound in Ramaré Lemma 2.4 costs \(O(1)\) on each half by prime-first reversal. Fixed normalized divisor banks have the same leading terms by summing the scaled tails divisor by divisor. The displayed main terms are asymptotic. Each receipt below encloses the actual finite sum and uses no asymptotic remainder as a finite inequality.

## Eight physical comparisons

The intervals for 7 and 11 below come from complete physical prime and species enumeration. At the six larger conductors \(h_1,h_2,1+T_{PX}\) have whole-window theorem-based enclosing intervals. In every row the Liouville PrimeEX result is exactly 1. In every row the unweighted character and Liouville full signed sums have disjoint certified intervals separately on each side of the anchor.

| D | Lower prime mass \(h_1\) | Upper prime mass \(h_2\) | Whole \(1+T_{PX}\) |
|---:|---:|---:|---:|
| 7 | [0.318640, 0.318642] | [0.344077, 0.344079] | [2.685434, 2.685436] |
| 11 | [0.322327, 0.322329] | [0.345501, 0.345503] | [2.700757, 2.700759] |
| 163 | [0.133, 0.559] | [0.344, 0.349] | [2.0046, 4.4478] |
| 427 | [0.194, 0.499] | [0.342, 0.351] | [2.1653, 4.0616] |
| 907 | [0.186, 0.508] | [0.335, 0.358] | [2.1226, 4.1419] |
| 1483 | [0.192, 0.501] | [0.329, 0.364] | [2.1281, 4.1212] |
| 2683 | [0.196, 0.497] | [0.318, 0.375] | [2.1165, 4.1395] |
| 5923 | [0.186, 0.507] | [0.291, 0.403] | [2.0308, 4.3194] |

At 7 the lower signed sums are approximately 0.044997 for the character and 3.034737 for Liouville. The upper values are in [−0.004950, −0.004752] and [7.6027, 7.6037]. At 11 the lower values are approximately 0.063697 and 4.076316, and the upper values lie in [0.00896, 0.00905] and [9.5009, 9.5017]. The literal short band at \(J=\lfloor D^{5/16}\rfloor\) is empty for 7. Its value cannot exhibit parity separation there. The full cofactor range is what separates these finite controls.

Below are downward-rounded lower certificates for the fully pinned margin \(6-T_\chi/\log D\), using the same two alternative prime bounds in both columns. Splitting the carrier permits a different estimator to be chosen on each half. Each of the six improves as a bound on the full sum. On these six the pinned full character and Liouville sums also separate on both halves. With full pins the short-only sum vanishes identically in both models.

| D | Unsplit margin floor | Bisected margin floor |
|---:|---:|---:|
| 163 | 3.0527 | 4.5758 |
| 427 | 4.0611 | 5.0381 |
| 907 | 4.0456 | 4.9494 |
| 1483 | 4.4490 | 4.9847 |
| 2683 | 3.6430 | 4.4915 |
| 5923 | 4.1199 | 4.6303 |

## Reproduction and scope

At 7 and 11, exact cofactor floor breakpoints and outward geometric log-prime bins cover every prime up to the physical endpoint. Signed cofactor prefixes use integer ticks; all allowed PrimeEX ranks and repeated factors are retained. At the larger moduli, true prime prefixes and the explicit progression estimates of Bennett–Martin–O'Bryant–Rechnitzer bound both split-prime halves. The guaranteed oriented cross rectangle is \(Y<a\le2Y,\ A<b\le Z/(2Y)\), with the shifted gate retained at the prime \(a\).

For the finite twisted tests, every cofactor through \(K=\max(2D,3310)\) enters its exact clipped prime window. The rest is included by Abel summation, using the character span or Ramaré's explicit Liouville harmonic bound. On the cofactor head we compare two bounds for the same integral: Rosser–Schoenfeld applied to the absolute joint coefficient, and the signed progression estimate for \(\theta_\chi\). For the latter, summation by parts against \(d\theta_\chi(p)\) costs \(|\Delta f(x)|E(x)/x\) at the endpoints and \(|f|\int_l^u E(t)/t^2\,dt\) on each constant-coefficient segment. Per reduced class \(E(t)=2.072\sqrt t\) is available up to \(10^{12}\), and \(E(t)=t/(840\log t)\) from \(8\cdot10^9\). Liouville has a known negative sign on every prime and uses a signed prime staircase. The program checks the exact head event identity at the anchor. Bounds on finite intervals and conditional transfers remain separate from a uniform all-conductor proof.

[Matomäki–Merikoski, Lemma 2.2](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content#page=12) · [Bennett–Martin–O'Bryant–Rechnitzer, Theorems 1.2 and 1.9](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf) · [Ramaré, Lemma 2.4](https://doi.org/10.4064/aa165-1-1) · [Rosser–Schoenfeld, Theorems 5 and 6](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)
