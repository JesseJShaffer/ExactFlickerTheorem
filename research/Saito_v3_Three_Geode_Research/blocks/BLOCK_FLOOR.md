# Fixed-ratio square-shell blocks and the asymptotic floor

## Result and quantifiers

An admissible sparse squarefree factorial bank certifies positive direct prime mass at square-index ratio **1.00101** and positive full native species surplus at **1.00190**. The two statements hold for every sufficiently large block at the indicated fixed ratio. The old four-component 53# certificates at 1.0042 and 1.0092 still describe that particular bank and receiver. This calculation uses the same Möbius head pins, exact factorial projection, elementary physical density-two capacity and native species debit. It changes the choice of coefficients beyond the pins and the method of bounding the physical residual. In particular it does not determine the limit of the specific variance-minimizing Schur and conditional-CRT procedure.

Let \(x=X^2,\ \lambda=c^2\). All numbers below use the physical normalization \(x\), without division by \(A_{30}\). If the block mass \((\psi(\lambda x)-\psi(x))/x\) has asymptotic bounds \(L,U\), the existing native receiver gives a lower bound \(L-\eta U\) for \((\log x/x)\sum_{X\le N<\lfloor cX\rfloor}(P_N-R_N-2F_N-Q_N)\), with \(\eta=1227/4000\). At the scale of a fixed block prime powers and the endpoint convention cost \(o(1)\) in this normalization. Thus each strict certificate implies at least one qualifying shell per sufficiently large block. The debit includes repeated and squarefree Exact Species with the native multiplicities.

## An exact physical norm

Take rational weights on the divisors of a fixed squarefree period, with \(b_1=1\) and \(\sum b_d/d=0\). Put \(w(j)=\sum b_d\lfloor j/d\rfloor\), \(r(j)=1-w(j)\) for \(j\ge1\) and \(r(0)=0\). Define
\[
 e_b=\int_0^1|r(\lfloor1/t\rfloor)|\,dt
     =\sum_{j\ge1}\frac{|1-w(j)|}{j(j+1)}.
\]
This weights exactly the physical length of each quotient cell. The integral of the signed height on the same cells is \(A_b=-\sum (b_d/d)\log d\). Indeed, integration over \([u,1]\) contributes \(H_{\lfloor1/(du)\rfloor}/d-u\lfloor1/(du)\rfloor\) for the \(d\)-term. The divergent and constant parts vanish after summing by centering and letting \(u\downarrow0\).

Define the physical measure \(\mu_x=x^{-1}\sum_{m\le x}\Lambda(m)\delta_{m/x}\). Every subsequential weak limit on \([0,1]\) has a density \(f\) between 0 and 2. The elementary density-two capacity on each fixed interval gives the upper domination by twice length. The Chebyshev upper bound excludes an atom at zero. For completeness, on an interval of length \(h\) use the Selberg square on squarefree divisors up to \(z=\sqrt h/\log^3 h\). Minimizing \(\sum_{d,e}\lambda_d\lambda_e/[d,e]\) with \(\lambda_1=1\) gives \(1/G\), \(G=\sum_{d\le z}\mu^2(d)/\varphi(d)\ge H_{\lfloor z\rfloor}\). This follows by grouping \(1/n\) by its radical. In the minimizer, inversion from \(y_m=\mu(m)/(G\varphi(m))\) gives \(|\lambda_d|\le d/\varphi(d)\). The remainder from floor counts is at most \((\sum_{d\le z}|\lambda_d|)^2=O(z^2\log^2 z)\). Primes below \(z\) cost at most \(z\). For \(h\) a fixed multiple of \(x\), weighting the resulting prime bound by \(\log x\) and adding the \(o(x)\) prime-power contribution gives density at most two. This proof uses no PNT.

The physical factorial identity and Stirling's formula give
\[
 \int w(\lfloor1/t\rfloor)\,d\mu_x(t)
 =x^{-1}\sum_d b_d\log(\lfloor x/d\rfloor!)\longrightarrow A_b .
\]
The bounded height can be passed to each weak limit by truncating the cells near zero and approximating the remaining finite step function. Thus any accumulation value of \(\psi(x)/x-1\) is
\[
 \int_0^1 r(\lfloor1/t\rfloor)(f(t)-1)\,dt .
\]
In particular its absolute value is at most \(e_b\). The density-two constant is important here because it gives \(|f-1|\le1\). At the two endpoints we obtain the unconditional receivers
\[
 L=(\lambda-1)-(\lambda+1)e_b,\qquad
 U=(\lambda-1)+(\lambda+1)e_b.
\]
They hold with any certified upper bound in place of \(e_b\). In particular the relative errors sufficient for the direct and native conclusions are, respectively,
\[
 e_b<\frac{\lambda-1}{\lambda+1},\qquad
 e_b<\frac{1-\eta}{1+\eta}\frac{\lambda-1}{\lambda+1}.
\]
The debit alone therefore cannot force a positive limiting distance above 1. Its effect here is a fixed multiplier in the error tolerance.

## A squarefree bank with the original head pins

Let \(p\) be the largest head prime and \(q\) the next prime. Use \(W=p\#\). Choose an even squarefree \(s\in(q,2p]\) dividing \(W\), for example the first such integer. The endpoint \(2p\) guarantees existence for \(p>2\). Use \(b_d=\mu(d)\) for \(d<q\), \(b_s=-s\sum_{d<q}\mu(d)/d\), and zero on other supported divisors. All nonzero indices divide \(W\). The bank is centered and all pins agree with the full Schur input. The height is exactly 1 throughout \(1\le j<q\) by Möbius inversion. The jump at \(q\) equals 1. Only one unpinned coefficient is needed. This is a block bank. No assertion about the distributed-reset drift for individual shells is used.

The verifier builds the coefficients from the specified head. For \(q\le j<J\), the numerator of the height is the exact integer step from divisors \(d<q\) plus \(b_s\lfloor j/s\rfloor\). Directed integer intervals enclose \(b_s\). Small geometric bins bound the reciprocal physical weights from above by the left-end weight. For the entire unswept tail, centering each residue \(\{j/d\}\) on \((1-1/d)/2\) gives
\[
 |1-w(j)|\le \left|1+\tfrac12\sum_d b_d\right|+\tfrac12\sum_d|b_d|.
\]
Its total physical length is exactly \(1/J\). The integer calculation covers every address. No prime table through \(W\), no floating-point comparison, and no iteration over the primorial are needed. The largest test uses \(p=49999,q=50021,s=50026,J=50021000\). The upper norm is exactly \(501626770109/500000000000000\). Substitution in the two previous inequalities gives the indicated positive margins. The denominator in a reported norm is the rounding denominator for an upper bound. It is not the exact value of the infinite norm.

| Largest head prime | First missing prime | Balance divisor | Directed upper bound on the physical norm |
|---:|---:|---:|---:|
| 13 | 17 | 22 | 0.069357086691910 |
| 997 | 1009 | 1010 | 0.005122228575201 |
| 9973 | 10007 | 10010 | 0.001833116733252 |
| 49999 | 50021 | 50026 | 0.001003253540218 |

## A positive fraction of shells in every sufficiently large block

The same elementary Selberg square applies to an interval of length $2N$ beginning at $N^2$. It gives an upper bound $(4+o(1))N/\log N$ for the prime count, hence $(8+o(1))N$ for its log-prime mass. This uses the length in the sieve cutoff and the larger endpoint in the log weight. Let $g_X$ count shells with log-prime mass at least $\kappa N$ in the given block. The total shell-index weight is $(\lambda-1)X^2/2+O_c(X)$. Bounding all shells by $\kappa N$ and adding at most $(8-\kappa+o(1))cX$ for each qualifying shell gives
\[
 \liminf_{X\to\infty}\frac{g_X}{(c-1)X}
 \ge \frac{L-\kappa(\lambda-1)/2}{(8-\kappa)c(c-1)}
 \qquad (0<\kappa<8).
\]
For the strict native surplus the same upper count applies because $P_N-R_N-2F_N-Q_N\le P_N$. Nonpositive shells contribute at most zero. Its limiting fraction is at least $(L-\eta U)/(8c(c-1))$ when the numerator is positive. These are signed mass-to-count deductions with no independence assumption.

At $c=1.00190$ the exact rational lower bounds exceed **0.05900** for shells with $\vartheta(N^2+2N)-\vartheta(N^2)\ge N/2$, and **0.00064764** for strict native surplus. Consequently every sufficiently large such block exceeds 5.9% and 0.064764% respectively. These fractions concern separate properties and may be attained on different shells. At $c=1.00101$ the fraction with log mass at least $N/200$ exceeds 0.00091955 eventually. The receipts include the rational limits. This gives a quantitative zero-PNT frequency statement. The location of any individual qualifying shell is unspecified.

## How far this can go

Write \(M(t)=\sum_{d\le t}\mu(d)\) and \(A(q)=\max_{t<q}|M(t)|\). There is an unconditional, effective finite estimate
\[
 e_b \ll \sqrt{A(q)/q}.
\]
To see it, for \(y\ge q-1\) split \(F(y)=\sum_{d<q}\mu(d)\{y/d\}\) at \(u=\lceil\sqrt{yA(q)}\rceil\). The first part is bounded by \(u\). Past \(u\) the variation of \(\{y/t\}\) is at most \(2y/u+1\), by monotonicity between its jumps. Partial summation bounds that part by \(2A(q)(2+2y/u)\). If \(u\ge q-1\) the trivial bound suffices. Hence \(|F(y)|\ll\sqrt{yA(q)}\). At \(y=q-1\), Möbius inversion gives \((q-1)\sum_{d<q}\mu(d)/d=1+F(q-1)\). Since \(s<2q\), the balance coefficient is \(O(\sqrt{q A(q)})\). For \(y\ge q\), centering gives \(w(\lfloor y\rfloor)=-F(y)-b_s\{y/s\}\). Integrating \(|1-w|\,dy/y^2\) from \(q\) to infinity proves the claim.

This provides an explicit conditional asymptotic path for the admissible sparse banks. If \(A(q)/q\to0\), their error tends to zero and every fixed \(c>1\) eventually passes both tests. Conversely, norm convergence even along an unbounded subsequence implies the prime number theorem by the prefix bound above. The classical \(M(t)=o(t)\) supplies \(A(q)/q\to0\), and is itself PNT-equivalent. Thus convergence of this **particular sufficient norm** for the constructed family is PNT-equivalent. This equivalence imposes no logical equivalence between the weaker all-ratio block-existence target and PNT. Diamond and Erdős use a related truncated Möbius correction. They explicitly distinguish finite numerical verification from the PNT-equivalent input to their asymptotic lemma. Our placement of the balancing divisor retains every required squarefree head pin. [Diamond and Erdős, §§1–2](https://combinatorica.hu/~p_erdos/1981-11.pdf)

There is also a precise order-of-limits effect. For a fixed nonzero periodic jump bank consider the coupled residual norm \(\int_0^\lambda|r(\lfloor\lambda/t\rfloor)-r(\lfloor1/t\rfloor)|\,dt\). For any finite group of indices \(j\ge2\) and \(\lambda\) sufficiently close to 1, their transition intervals \((1/j,\lambda/j]\) are disjoint and see jumps of magnitudes \(|a_j|\) away from endpoints. Dividing by \(\lambda-1\) gives a lower bound \(\sum |a_j|/j\) on this finite group. The infinite sum diverges because \(a_j=1\) for \(j\equiv1\pmod W\). The coupled norm divided by \(\lambda-1\) therefore diverges as \(\lambda\downarrow1\) for each fixed bank. This places a limitation on the single fixed bank's density-only absolute-norm certificate. Its failing ratios may shrink as the bank changes.

The old finite primal obstruction concerns five fixed banks with independent projections. The Schur variance minimizes an unweighted complete-period quadratic error. The physical norm uses reciprocal quotient lengths starting immediately after the head. A proof relating those objectives uniformly, with the unresolved CRT tail and chosen quotient resolution, remains open. Neither the starting prefix enclosure nor the native debit alone establishes a common strict floor. A claim of an exact floor also needs a fixed rule for allowed joins, resolution growth, and admissible banks or multipliers. The zero-PNT all-ratio result for the specified Schur/CRT engine is unresolved.

## Replay

Run `python -B blocks/block_floor.py` from the package root. A C++17 accelerator is used when available and the exact input bounds fit its integer types. Python supplies an independent arbitrary-integer fallback. The small case is checked by both backends when the accelerator is available. The C++ code uses the GCC/Clang 128-bit integer extension. Custom prime heads can be tested with `--head Q --multiple M`, where Q is the first prime excluded by the head and M fixes the quotient cutoff as a multiple of Q. The default run checks the recorded outward bounds and digests.
