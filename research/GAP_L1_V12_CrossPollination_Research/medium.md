# A coefficient-uniform proof of the medium-prime reduction

The late sum in the brief has the following pointwise reduction. This is a mathematical derivation using a published analytic theorem. It has not been replayed in Lean. It supplies the background identity and leaves one pointwise lower bound for prime mass open.

Let \(L=N^2, U=N^2+2N, T=N^\beta\), and let \(B_1=\sum_{d\mid W}|b_d|\). Assume \(W\le N^{1/500}\), \(b_1=1\), and \(\sum_{d\mid W}b_d/d=0\). Take any fixed \(9/8\le\beta<8/7\). For every \(\epsilon>0\),
\[
\boxed{\quad
\vartheta(U)-\vartheta(L)=2N A_W-S_W(N)
+O_\epsilon\!\left(B_1N^{(4+7\beta)/12+\epsilon}\right).
\quad}
\]
All constants can be chosen independently of the divisor coefficients and of \(W\) in this range. The error is \(o(N)\) for every fixed admissible bank, and for every schedule with \(B_1\ll N^{(8-7\beta)/12-\eta}\) for some fixed \(\eta>0\). The conductor bound alone does not impose the displayed norm condition.

## 1. The exact factorial projection

For real \(x\ge1\), define \(F(x)=\sum_{d\mid W} b_d\log(\lfloor x/d\rfloor!)\). In the present ranges \(d\le W<L\) for large \(N\). Stirling's formula at the actual integer input, followed by replacing \(\lfloor x/d\rfloor\) with \(x/d\) in the main term, gives an error \(O(\log(2U))\) per divisor whenever \(L\le x\le U\). The balanced sum cancels both \(x\log x\) and \(x\). Thus \(F(x)=x A_W+O(B_1\log(2U))\).

Legendre's formula for factorial valuations gives exactly
\[
 F(U)-F(L)=\sum_{p^e\le U}\log p\; D_{p^e},
 \qquad D_v=w(\lfloor U/v\rfloor)-w(\lfloor L/v\rfloor).
\]
For \(p>T\) only \(e=1\) occurs for all large \(N\). Expanding \(D_p\) as its exact finite sum of jumps, its \(j=1\) terms give \(\Delta\vartheta=\vartheta(U)-\vartheta(L)\), and its \(j\ge2\) terms give precisely \(S_W(N)\), with the strict lower and inclusive upper bounds in the brief.

## 2. Higher prime powers

Balancing the floor weights gives \(w(k)=-\sum_d b_d\{k/d\}\), hence \( |D_v|\le B_1\). For \(e\ge3\), the sum of the underlying \(\log p\) is \(O(N^{2/3}\log^2(2N))\), by counting at most \(U^{1/3}\) possible primes and \(O(\log(2N))\) exponents. If \(e=2\) and \(p\le N^{2/3}\), the same bound suffices. If \(p>N^{2/3}\) and \(D_{p^2}\ne0\), then some \(mp^2\in\bigl(L,U\bigr]\) with \(m\le U/N^{4/3}\ll N^{2/3}\). For each such \(m\), the eligible \(p\) lie in an interval of length
\[
 (\sqrt U-\sqrt L)/\sqrt m<1/\sqrt m\le1.
\]
It contains at most one integer. Together these give a total \(O(B_1N^{2/3}\log^2(2N))\).

## 3. Medium primes at both true endpoints

Use the sawtooth \(s(x)=\{x\}-1/2\), including its exact value at integer arguments. The identity \(\lfloor\lfloor x/p\rfloor/d\rfloor=\lfloor x/(pd)\rfloor\) and balancing give
\[
 w(\lfloor x/p\rfloor)=-\sum_{d\mid W} b_d\,s((x/d)/p)-\tfrac12\sum_{d\mid W}b_d .
\]
The last term cancels **before summing over primes** when the endpoint difference is taken. It suffices to bound \(P(Z,T)=\sum_{p\le T}\log p\,s(Z/p)\) at \(Z=L/d,U/d\). Replacing the prime sum by \(\sum_{m\le T}\Lambda(m)s(Z/m)\) costs \(O(\sqrt T\log^2(2T))\) uniformly in \(Z\), since the discrepancy is supported on prime powers of exponent at least two.

Liu, Wu and Yang, Proposition 4.1, equation (4.3), at shift zero gives
\[
 \left|\sum_{D<m\le2D}\Lambda(m)s(Z/m)\right|
 \ll_\nu Z^{1/6+\nu}D^{7/12},
 \qquad Z^{6/13}\le D\le Z^{2/3}.
\]
Their full dyadic block suffices for the moving cutoff. For \(i=0,1,\dots\) take \(D_i=T/2^{i+1}\), including every block with \(D_i\ge Z^{6/13}\). These intervals are consecutive, have top endpoint exactly \(T\), and leave only \(m\le 2 Z^{6/13}\), even if there was no qualifying block. The leftover contributes \(O(Z^{6/13}\log(2Z))\). Every full block satisfies the upper size condition, since \(Z\ge N^{2-1/500}\) and \(T\le N^{8/7}< (N^{2-1/500})^{2/3}\) for \(N>1\). Summing \(D_i^{7/12}\) is a convergent geometric sum after division by \(T^{7/12}\). Thus
\[
 |P(Z,T)|\ll_\nu
 Z^{1/6+\nu}T^{7/12}+Z^{6/13}\log(2Z)+\sqrt T\log^2(2T).
\]
With \(Z\le U\ll N^2\), the last two powers are at most \(N^{12/13}\) and \(N^{\beta/2}\), apart from logarithms. Both exponents are smaller than \((4+7\beta)/12\) throughout the stated range. Choosing \(\nu\) sufficiently small relative to \(\epsilon\) yields the asserted medium estimate after multiplication by \(B_1\) and treating both endpoints. Combining the three steps proves the pointwise formula.

The published full-dyadic estimate directly supports the entire medium range used here. Li's partial-dyadic Lemma 2.1 lists sharper piecewise estimates only through \(D<Z^{488/923}\) in its statement. Its proof invokes the broader four-term bound. The full-dyadic argument above avoids extrapolating any line of that piecewise statement. [Liu, Wu and Yang, Prop. 4.1, (4.3)](https://arxiv.org/pdf/2105.10844) · [Li, Lemma 2.1 and proof](https://arxiv.org/pdf/2308.16301)

## 4. The specific growing primorial in the operator brief

Let \(W\) be the largest primorial at most \(N^{1/500}\), with \(k\) prime factors, and set \(b_d=\mu(d)-\varphi(W)\mathbf 1_{d=W}\). For all large \(N\), \(W\ge6\) and
\[
 B_1\le 2^k+\varphi(W)\le 2W\le 2N^{1/500}.
\]
Divisor inversion gives \(a_j=\mathbf1_{(j,W)=1}-\varphi(W)\mathbf1_{W\mid j}\), and its mean over one period vanishes. Differentiating the finite product \(\prod_{p\mid W}(1-p^{-s})\) at \(s=1\) gives
\[
 A_W=\frac{\varphi(W)}{W}\left(\log W+
                  \sum_{p\mid W}\frac{\log p}{p-1}\right)>0 .
\]
The \(i\)-th prime is at least \(i+1\), so \(\varphi(W)/W\ge1/(k+1)\) by a telescoping product and \(W\ge(k+1)!\). This proves divergence of the drift as the primorial grows. At \(\beta=9/8\), the medium error exponent before multiplying by \(B_1\) is \(95/96\). After multiplying, the power saving available before \(\epsilon\) is exactly
\[
 1-95/96-1/500=101/12000.
\]
Consequently this specific growing bank has an unconditional \(o(N)\) remainder at \(9/8\). The same coarse norm argument works for \(\beta<(8-12/500)/7\). For fixed banks the entire range \(\beta<8/7\) remains valid. For the named growing bank, \(A_W\to\infty\) does not itself improve the drift-adjusted slack, which by this identity is \(\Delta\vartheta/N+o(1)\).

## 5. What this yields for blocks of consecutive shells

For the published Baker–Harman–Pintz lower bound, take \(K=\lceil X^{1/20}/2\rceil\) and shells \(X\le n<X+K\), with \(X\) an integer. Their union contains every prime in \(\bigl(X^2,X^2+(X^2)^{0.525}\bigr]\) for large \(X\), since interior omitted squares are composite. The published estimate with constant \(0.09\) on page 562 gives total log-prime mass at least \(0.09 X^{1.05}\). As \(\sum_{X\le n<X+K}n=(1/2+o(1))X^{1.05}\), some shell has \(\Delta\vartheta/n\ge0.18-o(1)\). The reduction just proved supplies the GAP-L1 inequality with any fixed \(0<\delta<0.18\) in at least one shell of every such block, for either a fixed bank or the named primorial schedule at \(\beta=9/8\). Individual shells elsewhere in the block can still be exceptional. [Baker, Harman and Pintz, final inequality of the paper](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)
