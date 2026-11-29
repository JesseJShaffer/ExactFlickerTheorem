# T3-B — native Gram, inverse-Sobolev and fixed-step continuance

## A. Reusable identities and integer certificates

Write $b_\phi$ for the bump mean square, $c=2\cosh(w/2)$, $\rho=1/4$ and $f_s(\theta)=|1-\rho e^{i\theta}|^{-2s}$. The native Gram diagonal is $g_0=w b_\phi(2+c^2)$. Batch 22's denominator is $D=g_0 T_M(f_s)/\widehat f_s(0)$. In particular
\[
 D/w \succeq 6b_\phi(3/5)^{2s} I,\qquad
 \kappa(D/w)=\kappa(D)\le(5/3)^{2s},\qquad
 \lambda_{\min}(W,D/w)=w\,\lambda_{\min}(W,D).
\]
These follow by comparing the Toeplitz symbol with its minimum and maximum. The last equality holds for every signed numerator. With $w$ bounded above, $D/w$ also has a uniform upper bound. For fixed $H>1$ and $w=\log H/(M+2)$, the least eigenvalues of the three denominators have respective orders $w^5,w,1$. At fixed positive $w$, all three denominator floors are independent of dimension. GRH52b.1 gives $b_\phi w^5/16$ for the native Gram.

Fix $w$ and take $H_M=\exp(w(M+2))$. For $j<M$ the translated correlation vanishes above $\log n=w(j+3)$. Terms added above the old support therefore contribute exactly zero to every old column lag. All four matrices $W,G,D,D/w$ are genuine leading sections of their larger counterparts. Padding a coefficient vector by zeros proves that each generalized minimum is nonincreasing in $M$. Toeplitz translation of a positive section of size $m$ also proves that any negative witness in a higher section must have index diameter at least $m$.

The integer enclosure uses a rational Rayleigh upper witness and a lower triangular integer preconditioner for the Toeplitz interval midpoint after subtracting its maximum error row sum. Exact integer convolution evaluates the entries of the triangular product used in the Gershgorin pivot bound. The lower pivot denominator in both spectral receipts is $2^{96}10^{45}$. A positive ordinary lower bound can be transferred through an exact metric row upper bound. Each of the $D/w$ quotients also uses the intersection with the independently scaled $D$ enclosure. All printed units are attached to each receipt.

Two literal-width controls use square-cutoff prime generation and exact integer moments. Split the physical log coordinate at $j w/128$ so that no bin crosses a quarter-knot. On short integer cells evaluate prime atoms directly. On each remaining integer interval $[L,U]$, with $(U-L)/L\le1/1000$, form all signed moments $\sum_p\chi(p)(p-L)^k$ through degree 16. These integers give exact weights for interpolation at the 17 equally spaced rational nodes. Higher powers $p^e$ are inserted directly with $\chi(p)^e/e$ and $\log(p^e)$.

For each bump branch and its reflected argument, the scalar function being interpolated includes $2w\log x/\sqrt{x}$. On the complex disk $|z-x|\le x/8$ about any real point in the cell, $|\log(z/x)|\le\log(8/7)$, hence the perturbation of $\log(x)/w$ is below 1.67 for $0.08\le w\le0.12$. The spline polynomials and the sine and cosine terms in the Hann branch then have absolute value below $10^9$ after including the bounded $2w$ prefactor and the factor from the square root. For example the exponent in the trigonometric bound is at most $2\pi(1.67)$. Each truncated-power branch in B3 is a polynomial of degree seven with arguments of modulus at most 14 and coefficient sum at most 93 before its division by 20160. The analytic continuation here is taken for each active branch separately. Cauchy's derivative estimate and the real interpolation remainder give an error per signed sum bounded by
\[
 \#\{p\in[L,U]\}\frac{10^9(1+\log(U+1))}{\sqrt L}
     \left(\frac{8(U-L)}{L}\right)^{17}.
\]
All quadrature, interpolation-node evaluations and remainder arithmetic in these two controls use 160-bit directed MPFR. Every primary and reflected coordinate, reflected wave borrow, signed chiral count, and depth count is audited. The physical reflection uses $F=\lceil H_M\rceil-1$. The spectral correlation separately uses the two translations by the Toeplitz lag.

## B. What the certified sections determine

The fixed-width support grows exponentially. Coercivity supplies the denominator hypothesis of RH-GUARD-30. The increasing arithmetic horizons do not supply that theorem's fixed-atom rank and vanishing remainder hypotheses. The observed decreases are compatible with a positive limit, a zero limit or an eventual negative value.

For the remaining five literal-width dimension pairs, a zero-padded integer witness gives a rigorous upper endpoint and a column bound gives a lower endpoint. If $B$ is twice the absolute first-column sum bound on the measured head and $h=\lceil H_M\rceil$, the full signed row absolute sum is at most
\[
 B+6M+952 w^2(M+2)\lceil\sqrt h\rceil .
\]
Indeed the tap absolute sum is below 17, each atom contributes to at most seven nonzero lag windows, and $\sum_{n<h}\log n/\sqrt n\le 2\log(h)\sqrt h$. One may use the sharper $\log H_M=w(M+2)$ here, since only $n<H_M$ contributes and $\sum_{n<H_M}1/\sqrt n\le2\sqrt{H_M}$. For far lags the archimedean kernel has denominator at least $1/2$, interval length six and magnitude at most $204 w^2<3$. Doubling it for the two sides gives the $6M$ term. Dividing the negative row bound by the coercivity floor gives the recorded lower endpoint. Every such interval contains zero. A signed witness of negative Rayleigh value would have to span at least 256 coefficient indices of displacement at width 0.08, or 160 at width 0.12. The literal high-dimensional entries listed under analytic_tail have no direct prime sum or positive-pivot certificate.

## C. Finite measurements

| Constant width | Physical support ceiling at M=128 | At 256 | At 384 | At 512 |
|---|---:|---:|---:|---:|
| $\log(2310)/258$ | 50 | 2,310 | 107,741 | 5,025,155 |
| $\log(27720)/386$ | 32 | 933 | 27,720 | 824,236 |
| $\log(12252240)/514$ | 63 | 3,614 | 210,406 | 12,252,240 |

Every one of the 108 adjacent dimension comparisons on these three ladders gives a strictly lower $D/w$ interval by disjoint endpoints. The three ladders, the fixed-$H=27720$ suite and the literal-width controls certify 240 of 240 measured signed pencils positive for all three denominators and for the ordinary signed matrix.

The literal 0.08 section reaches $M=256$ with 46,988,311 prime-power atoms below 920,106,517. The literal 0.12 section reaches $M=160$ with 15,080,682 prime-power atoms below 277,130,758. Their first 128 lags match the independent direct algorithm in 4,096 interval intersections. The prime-power grid program independently checks a further 1,024 Gram and signed lags after splitting the physical atom sums by anchored copy and physical chirality. At 0.08 and dimension 256, the Hann/zeta coercive quotient is enclosed by $[6.735,6.771]\times10^{-15}$. This small upper bound applies to every larger section on the same ladder.

Staged reproduction uses the project virtual environment and the four scripts in this order.

    python3 -B weil23.py --replay
    python3 -B weil23_grid.py --replay
    python3 -B weil23_large.py --replay
    python3 -B weil23_frontier.py --replay

The fixed-support controls and the third anchor's common $M=512$ endpoints read the prior verified immutable column files. The two other full anchor families generate new largest sections. All later clipping uses principal sections with the exact same width. [Full grid](weil23.json) · [Physical grid and independent Fourier checks](weil23_grid.json) · [Literal-width sections and outer bounds](weil23_frontier.json)
