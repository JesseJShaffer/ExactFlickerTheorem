# Distributed primorial resets with a uniform medium remainder

This construction preserves silence on every address from 2 through the largest head prime, reduces the largest negative jump to a subpower of the conductor, and has positive drift tending to infinity. Applying it to prime mass needs a separate uniform late-discrepancy bound. The results here are mathematical derivations, without Lean certification.

## Exact single-state comparisons

Let \(W\) be squarefree, \(\rho_1=\varphi(W)/W\), and let \(c_g\) be the desired jump on the class \(\gcd(j,W)=g\), for every \(g\mid W\). The divisor transform and its inverse are
\[
 c_g=\sum_{d\mid g}b_d,\qquad b_d=\sum_{e\mid d}\mu(d/e)c_e .
\]
Indeed differencing \(\lfloor j/d\rfloor\) gives \({\bf1}_{d\mid j}\). The density of class \(g\) in a period is \(\rho_g=\varphi(W/g)/W=\rho_1/\varphi(g)\). Thus the period mean of the jumps is both \(\sum_g\rho_g c_g\) and \(\sum_d b_d/d\).

For \(g>1\) dividing \(W\), use the comparison \(c_1=1,c_g=-\varphi(g)\), with zero on every other class. Its period mean vanishes. Its divisor coefficients are
\[
 b^{(g)}_d=\mu(d)-\varphi(g){\bf1}_{g\mid d}\mu(d/g),
\]
where the last product is taken as zero when \(g\nmid d\). Define \(h(g)=\sum_{p\mid g} p\log p/(p-1)\) and \(h(1)=0\). For any centered bank,
\[
 A=-\sum_{g\mid W}\rho_g c_g h(g).
\]
To see this, let \(J\) be uniform modulo \(W\). For \(p\mid W\), expanding the jump gives
\[
 \mathbb E[a_J{\bf1}_{p\mid J}]
 =\sum_d b_d/\mathrm{lcm}(d,p)
 =(1-1/p)\sum_{p\mid d} b_d/d.
\]
The last equality uses centering. Multiplication by \(-p\log p/(p-1)\) and summation over \(p\mid W\) give the formula. The single-state comparison has \(b_1=1\), rational weights, and drift \(\rho_1h(g)>0\).

Every convex combination of these comparisons keeps its jumps nonpositive outside the clear class and has \(\mathbb E|a_J|=2\rho_1\). This is the minimum among all centered banks with \(b_1=1\), since \(\mathbb E|a_J|=2\mathbb E(a_J)_+\ge 2\rho_1\). The minimum concerns unweighted full-period jumps.

## A deterministic balanced partition

For the first \(k\ge2\) primes \(p_1=2<\cdots<p_k=z\), set \(W=\prod_{i\le k}p_i\), and
\[
 K=\max(1,\lfloor\sqrt{\log k}\rfloor).
\]
Start with \(K\) empty groups. In increasing order assign each prime to a group having the smallest current product, breaking ties by smallest group index. Let \(g_i\) be the final group products. Since \(1\le K\le k\), the first \(K\) primes enter distinct groups. Each \(g_i>1\), the \(g_i\) are pairwise coprime, and \(\prod_i g_i=W\).

At any step let \(m\) be the minimum log product before inserting the next prime. If all products currently have logarithms in \([m,m+\log z]\), the changed entry is \(m+\log p\le m+\log z\), and none becomes smaller than \(m\). Induction from the empty assignment proves a final range of at most \(\log z\). The mean final log product equals \((\log W)/K\), so both endpoints obey
\[
 W^{1/K}/z\le \min_i g_i\le\max_i g_i\le zW^{1/K}.
\]
Give every comparison for a block \(g_i\) weight \(1/K\). Equivalently
\[
 c_1=1,\quad c_{g_i}=-\varphi(g_i)/K,\quad
 b_d=\mu(d)-K^{-1}\sum_{\{i:g_i\mid d\}}\varphi(g_i)\mu(d/g_i).
\]
The remaining \(c_g\) vanish. These weights are rational, satisfy \(b_1=1\), are centered, and enjoy
\[
 A=\frac{\rho_1 h(W)}{K},\qquad
 \mathbb E|a_J|=2\rho_1,\qquad
 \max_j(-a_j)_+\le zW^{1/K}/K .
\]
The drift follows because \(h\) is additive across pairwise coprime factors.

## Divergence, silence, and coefficient size

Since \(p_i\ge i+1\), we have \(\rho_1\ge\prod_{i\le k}i/(i+1)=1/(k+1)\) and \(W\ge(k+1)!\). Thus \(\log W\gg k\log k\), by using just the upper half of the factors of the factorial. Since \(h(W)\ge\log W\),
\[
 A\gg \frac{\log k}{K}\gg \sqrt{\log k}\ \longrightarrow\ \infty .
\]
Bertrand's postulate gives \(z=p_k\le2^k\). Hence \(\log z/\log W=O(1/\log k)\) and \(\log z=o((\log W)/K)\). The block spread is controlled on both sides by
\[
 \log g_i=(1+o(1))\,\frac{\log W}{K}
 \quad\text{uniformly in }i,\qquad \min_i g_i/z\longrightarrow\infty .
\]
For all sufficiently large \(k\) and \(2\le j\le z\), some prime factor of \(j\) divides \(W\) and \(1<\gcd(j,W)\le z<\min_i g_i\). Therefore every such jump is exactly zero. Meanwhile \(\max_j(-a_j)_+\le W^{o(1)}\). The original sharp reset at \(g=W\) alone has magnitude \(\varphi(W)\ge W/(k+1)=W^{1-o(1)}\).

For \(B_1=\sum_{d\mid W}|b_d|\), the inversion formula and triangle inequality give
\[
 B_1\le 2^k+\frac1K\sum_i\varphi(g_i)2^{k-\omega(g_i)}
 \le 2^k(1+\max_i g_i)=W^{o(1)} .
\]
Here \(k\log2/\log W=O(1/\log k)\), \(\omega(g)\) counts distinct prime factors, and \(K\to\infty\).

## Uniform medium-prime remainder throughout the stated cutoff range

For large \(N\) choose the largest primorial \(W\le N^{1/500}\) and take the balanced bank above. Its prime count \(k\) tends to infinity. The bound \(B_1=W^{o(1)}\) therefore implies \(B_1=N^{o(1)}\). A single growing bank works at every fixed cutoff \(9/8\le\beta<8/7\). For \(L=N^2,U=N^2+2N\), the coefficient-uniform endpoint estimate derived in the companion medium-prime note gives
\[
 \Delta\vartheta=2NA-S_W(N)+O_\epsilon\!\left(B_1 N^{(4+7\beta)/12+\epsilon}\right)
 =2NA-S_W(N)+o_\beta(N).
\]
Indeed \(\gamma=(8-7\beta)/12>0\). Take \(\epsilon=\gamma/4\) and, for all sufficiently large \(N\), \(B_1\le N^{\gamma/4}\). This yields an error \(O_\beta(N^{1-\gamma/2})\). The saving is uniform over any compact subinterval below \(8/7\) by using the gap at its right endpoint. No power saving follows here at \(8/7\) or when \(\beta\) approaches it arbitrarily fast with \(N\). The analytic input applies at both \(L/d\) and \(U/d\) for the actual divisor endpoints. [Liu, Wu and Yang, Proposition 4.1, equation (4.3)](https://arxiv.org/pdf/2105.10844)

Finally let \(J_j=(\max(N^\beta,L/j),U/j]\) for \(j\ge2\), understood empty if its upper endpoint does not exceed its lower one. With \(\vartheta(J_j)=\sum_{q\in J_j,\ q\ {\rm prime}}\log q\), set \(D=\sum_{j\ge2}a_j(\vartheta(J_j)-|J_j|)\). The harmonic divisor identity \(\sum_{j\le m}a_j/j=\sum_{d\mid W}(b_d/d)H_{\lfloor m/d\rfloor}\) tends to \(A\) as \(m\to\infty\) for each bank. Since balancing gives \(|w(m)|\le B_1\), partial summation bounds the tail by \(O(B_1/m)\) with an absolute constant. Integrating the truncated harmonic sum over \(L<t\le U\), taking \(m\) equal to the greatest integer strictly below \(t/N^\beta\) away from measure-zero endpoints, gives
\[
 S_W=2N(A-1)+D+O(B_1N^{\beta-1}).
\]
Thus a strict order-\(N\) upper bound \(D\le(2-\eta)N\), some fixed \(\eta>0\), would finish GAP-L1 for the smoothed bank. The estimates above control the bank and the reduction error. They give no positive lower bound for the true prime mass of an individual square shell.
