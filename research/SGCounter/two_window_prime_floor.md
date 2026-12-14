# How much of the squarefree owner tail can be discharged

The [factorial cutoff calculation](factorial_owner_balance.md) locates an interior divisor cutoff at the target main term, proves the sign and size of a group of species corrections, and identifies the remaining signed cofactor strip.

At a sharp endpoint \(X\), a growing band of least-prime owners next to \(\sqrt X\) costs at most \(8\sqrt X\) in the original signed sum. The factorial and primorial stages determine its width. At a smoothed endpoint there is also a local test for full ordinary RH using only the pure \(P_A\) addresses between \(A\) and \(4A\). Both results below are paper derivations. The first estimate is unconditional. The local test is an equivalence whose eventual integer inequality still needs an independent EFT proof.

## 1. A square-root budget for the moving LPF cutoff

Take \(Y=\sqrt X,\ L=\lfloor X^{1/4}\rfloor\). Choose the largest integer \(N\) with \(N!\le L\), write \(W=N\#\), \(v=\varphi(W)\), and choose the **integer** width \(H=\lfloor LW/v\rfloor\). For all sufficiently large \(X\),
\[
  0\ \le -\sum_{Y-H<p\le Y}B_p^{(1)}(X)
          \ \le 8L^2\ \le 8\sqrt X .                                      \tag{1}
\]
The target's sharp signed expression therefore changes by at most \(8\sqrt X\) when its LPF sum stops at \(Y-H\). This estimate compares actual physical addresses at a prescribed endpoint.

Indeed \(W\le N!\le L\le H\), and \(W/v\le\prod_{j=2}^N j/(j-1)=N\le1+\log_2 L\). Thus \(H=o(Y)\), \(Y-H>N\), and \((Y-H)^3>X\) eventually. A squarefree product in one of these rows is exactly \(pr\), with primes \(Y-H<p<r\le X/p\le Y+2H\). The last inequality uses \(H\le Y/2\). Each pair contributes \(+1\), once at its LPF. Both primes occupy unit lanes of the same primorial. Every interval of \(J\) consecutive integers has at most \((J/W+1)v\) such addresses by counting complete copies and the clipped remainder. The \(p\) interval contains \(H\) integers, yielding at most \(2Hv/W\) eligible addresses. The \(r\) interval contains \(3H\), yielding at most \(4Hv/W\). Multiplication proves (1). Furthermore \(W/v=\prod_{p\le N}(1-1/p)^{-1}\ge\sum_{n\le N}1/n\to\infty\), so this gains an unbounded factor in width over \(X^{1/4}\).

**Power optimality for discarding whole positive rows.** Fix \(0<\delta<1/4\). For arbitrarily large \(X\), the analogous band of width \(X^{1/4+\delta}\) contributes \(\gg_\delta X^{1/2+2\delta}/\log^2 X\). To see this, partition \((Z,2Z]\) into blocks of length at most \(D=\lfloor Z^{1/2+2\delta}/10\rfloor\). The prime number theorem and the number of blocks give a block with \(\gg D/\log Z\) primes. Take \(Y\) at its right endpoint and \(X=Y^2\). Every distinct pair in that block lies below \(X\) with its LPF in the enlarged band. Counting pairs gives the result. One can also choose \(X=420m^4\) by rounding \(Y\) up to the next \(\sqrt{420}\,m^2\). That moves \(Y\) by \(O(\sqrt Z)=o(D)\), within the spare width. Thus one cannot charge a fixed larger power of width to \(O_\epsilon(X^{1/2+\epsilon})\) for every \(\epsilon>0\) using the band alone.

## 2. An integer comparison on two adjacent windows

For \(A=420m^4\), set \(\tau_A(n)=\max(0,\min(2(n-A),4A-n))\) and
\[
 P(A)=\prod_{A<p<4A,\ p\ {\rm prime}}p^{\tau_A(p)},\qquad
 J(A)=3A^3-2A^2\lfloor\sqrt A\rfloor .
\]
Then ordinary RH is equivalent to this single eventually valid comparison between integers:
\[
 \boxed{\qquad P(A)\,A^{J(A)}\ \ge\ (A+1)^{J(A)}
           \quad\text{for all sufficiently large }m.\qquad}                 \tag{2}
\]
The prime weight increases as \(2(p-A)\) from \(A\) to \(2A\), then decreases as \(4A-p\) to zero at \(4A\). All addresses at or below \(A\) drop out. The logarithm of the benchmark is
\(J(A)\log(1+1/A)=3A^2-2A^{3/2}+O(A)\), including the effect of the integer square root. The constant \(2\) has enough room for both the squared-prime mass and the oscillating zero terms.

**Sufficiency.** Write \(\Phi(x)=\sum_{n\le x}(x-n)\Lambda(n)\) and \(T(x)=\Phi(4x)-3\Phi(2x)+2\Phi(x)\). Every term of \(T\) is nonnegative and \(T(A)\ge\log P(A)\). A lower bound \(T(A)\ge3A^2-O_\epsilon(A^{3/2+\epsilon})\) for every \(\epsilon>0\) already suffices. To interpolate to the next quartic anchor \(B\), put \(h=B-A=O(A^{3/4})\). Each scaled function \(\Phi(kx)\) differs from its endpoint chord by at most \(kh(kh+1)\log(kB)\). Only the at most \(kh+1\) crossing integer addresses contribute and each ramp deviates by at most \(kh\). Apply this for \(k=1,2,4\). The chord of \(3x^2\) lies above its graph. The endpoint lower bound extends to every \(x\) with an extra \(O(x^{3/2}\log x)\).

For \(\Re s>1\), the Mellin transform of \(T(x)/x\) on \(0<x<\infty\), with measure \(x^{-s-1}dx\), is
\[
    \frac{(2^{s+1}-1)(2^{s+1}-2)}{s(s+1)}
      \frac{-\zeta'(s)}{\zeta(s)} .                                        \tag{3}
\]
This follows by integrating one clipped ramp and rescaling its three copies. Removing \(0<x<1\) changes the transform by an entire function since the support starts at \(1/2\). The prefactor is 3 at 1. Its numerator only vanishes on \(\Re s=-1,0\), so no zero of \(\zeta\) in the open right half of the critical strip is suppressed. Subtracting \(3x\) removes the pole at 1. Add \(C_\epsilon x^{1/2+\epsilon}\) to \(T(x)/x-3x\) to make it nonnegative on \([1,\infty)\). Its transform is regular near every real \(s>1/2+\epsilon\), using the real nonvanishing of \(\zeta\) there away from its pole. Landau's theorem places the abscissa of convergence at most at \(1/2+\epsilon\). The transform then has no pole in that half-plane. Vary \(\epsilon\) and use reflection. This proves RH and hence the sharp Mertens estimate for the original LPF sum. [Landau's theorem](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/arXiv.Lay.pdf) · [Sharp Mertens estimate](https://arxiv.org/pdf/0705.0723)

**Converse and the fixed margin.** Under RH the integrated explicit formula has zero terms \(-x^{\rho+1}/[\rho(\rho+1)]\), main term \(x^2/2\), linear term \(-x\log(2\pi)\), and bounded remainder for large \(x\). Absolute local uniform convergence extends it to integer endpoints. The three-scale difference cancels the linear term. Since \(\Re\rho=1/2\), its total oscillating contribution in absolute value is at most \(c_0 x^{3/2}\), where
\[
 c_0=(2^{3/2}+1)(2^{3/2}+2)\,[2+\gamma-\log(4\pi)]<0.855 .
\]
Here \(|\rho(\rho+1)|\ge|\rho|^2\) and the sum of \(1/|\rho|^2\) over all nontrivial zeros with multiplicity is \(2+\gamma-\log(4\pi)\) under RH. [Dudek, Lemma 3.11 and its proof](https://arxiv.org/pdf/1611.07251#page=59)

The prime squares cost \((c_2+o(1))x^{3/2}\) unconditionally. Partial summation using the prime number theorem for \(\theta(t)=\sum_{p\le t}\log p\), or rescaling its measure on \([\sqrt x,2\sqrt x]\), gives
\[
 c_2=\int_1^{\sqrt2}2(u^2-1)\,du+\int_{\sqrt2}^{2}(4-u^2)\,du
       =20/3-4\sqrt2<1.010 .
\]
At higher depths \(p^e\le4x,\ e\ge3\) requires \(p\le(4x)^{1/3}\); each base contributes at most \(\log(4x)\) before multiplying by a tent bounded by \(2x\). The total is \(O(x^{4/3}\log x)\). Thus \(\log P(A)\ge3A^2-(c_0+c_2+o(1))A^{3/2}\) under RH, with \(c_0+c_2<1.865<2\). This proves eventual (2). The onset of this asymptotic comparison is unspecified.

## 3. Evaluation from the factorial and primorial source prefix

Put \(y=\lfloor\sqrt{4A}\rfloor,\ W=y\#\) and take \(A\ge4\). The following product uses only the squarefree divisors generated by the known prime alphabet and ordinary integer addresses:
\[
 P(A)=\prod_{\substack{d\mid W\\d<4A}}
       \left(\prod_{A<dk<4A}(dk)^{\tau_A(dk)}\right)^{\mu(d)}.             \tag{4}
\]
At address \(n\) the net multiplicity before applying the tent is \(\sum_{d\mid(n,W)}\mu(d)\), equal to 1 for a surviving prime and 0 for every composite. At a factorial anchor \(V=N!\) the physical sample satisfies \(Vt_{\rm wave}+r_{\rm slot}=dk\); its quotient at the source \(d\) is exactly \(k\). Successively adjoining a prime gives the two divisor copies \(d,pd\) with opposite signs. Formula (4) retains their actual multiplicative placements. All negative exponents cancel in the resulting integer. [Kernel square-frontier theorem](../../FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean#L131)

Each inner logarithm can also be evaluated on factorial prefixes. Set \(j=\lfloor z/d\rfloor\) and
\[
 L_d(z)=\left(jz-\frac{dj(j+1)}2\right)\log d
           +z\log(j!)-d\sum_{k=1}^j k\log k .
\]
Then the inner logarithm in (4) is \(L_d(4A)-3L_d(2A)+2L_d(A)\). This gives a direct inequality on the clipped source rows with the same Möbius signs that enter the original question.

**Allowance at the top of the smoothed frontier.** Let \(Y=\sqrt{4A}\), \(h=\lfloor A^{1/3}\rfloor\), and consider the intermediate product in (4) using only source primes \(\le Y-h\). Its extra surviving addresses are products \(pr\), including squares, with \(Y-h<p\le Y\) and \(p\le r\le Y+2h\) for large \(A\). There are at most \(3h^2\) pairs. Each has \(\tau_A(pr)\le4A-pr<2Yh\). Therefore the excess in its logarithm is between zero and \(6Yh^3\log(4A)\le12A^{3/2}\log(4A)\). This error is small enough for the sufficiency proof. In particular, proving the **same fixed integer comparison** for this larger intermediate product at all sufficiently large quartic anchors also implies RH. The comparison for the full product implies it for the intermediate one by positivity. The square cutoff remains the exact classifier in (4).

## 4. Arithmetic source of an external all-scale route

The readable external Lean proof has an upstream arithmetic estimate, proved before its terminal zero-location theorem. For modulus \(q_0\) a multiple of 18,480 and each prime \(d\equiv q_0/2-1\bmod q_0\), its theorem eventually bounds a normalized weighted prime-power remainder from above by \(x^{-1/2+\epsilon}\) at every real scale. The proof uses a determinant and a comparison at a larger scale. Its zero-free criterion and the preceding converse then imply (2) with that external input. This identifies where a global bound enters that proof. Formula (4) gives an alternative local arithmetic quantity on which to seek an independent inequality. [External arithmetic producer](https://github.com/lsernau/grh-lean/blob/72fead10/grh/src/New/Reduction/OneSidedBound.lean#L185) · [Proof guide and determinant inputs](https://raw.githubusercontent.com/lsernau/grh-lean/72fead10/grh/GUIDE.md) · [External kernel verification](https://math.mit.edu/~drew/shortgrh/)

There is a pure \(P_A\) version of the input itself. Fix \(M=18480=44\cdot420\), \(\varphi(M)=3840\), and a prime \(d\equiv9239\bmod M\). At address \(p^k\equiv1\bmod M\) the source weight is \((1-(p/d)^k)\log p\), with \((p/d)\) the Legendre symbol. Write \(R\) for the external remainder with taper \((1/n-1/x)_+\) and centering \(\log x/3840+c\). The depth-one sum is exactly \(S_1(x)=2\sum_{p\equiv1\bmod M,\ (p/d)=-1}\log p\,(1/p-1/x)_+\). The ramified prime \(d\) itself misses this residue, while its even powers enter since \(9239^2\equiv1\bmod M\).

Let \(b(n)\) be the weight at depths \(k\ge2\), zero elsewhere, and \(C_{\rm pow}=\sum b(n)/n\). Inert primes contribute only at odd depths \(k\ge3\). Split primes give zero. The ramified prime contributes \(\log d\) at each even depth. Consequently \(B(t)=\sum_{n\le t} b(n)\le(2t^{1/3}+1/2)\log t\) for \(t\ge1\): each possible inert base through \(t^{1/3}\) contributes at most \(2\log t\), and all even ramified depths together contribute at most \((\log t)/2\). In particular \(C_{\rm pow}\) converges. With the constant adjusted once, define \(R_1(x)=S_1(x)-\log x/3840-(c-C_{\rm pow})\). Then
\[
 0\le R_1(x)-R(x)=\int_x^\infty B(t)\frac{dt}{t^2}
 \le 3x^{-2/3}(\log x+3/2)+\frac{\log x+1}{2x}.
\]
This finite-depth estimate uses positive address counts and is uniform in \(d\). It puts the centered powered contribution strictly below the \(x^{-1/2}\) scale. The external arithmetic theorem applied with a smaller \(\epsilon\) therefore **already gives the one-sided estimate for pure inert primes**. Conversely any native upper bound of that order for \(R_1\), for each such fixed \(d\) and every positive \(\epsilon\), supplies the input for \(R\) by the sign of the displayed difference. Choosing the principal character in the zero-free conclusion for modulus \(18480\) gives ordinary RH. Each \(d\) may have its own onset. [Prime remainder definition](https://raw.githubusercontent.com/lsernau/grh-lean/72fead10/grh-compact/src/New/Endgame/PrimeError.lean) · [One-sided zero-free criterion](https://raw.githubusercontent.com/lsernau/grh-lean/72fead10/grh-compact/src/New/Endgame/OneSidedCriterion.lean)

## 5. Replay

Run the linked script with Python 3 and the \(-B\) flag. It replays the net multiplicity in (4) at every address in 96 windows, including \(A=420,6720,34020\). It compares literal integer powers with rational log enclosures on 29 smaller windows. At five quartic anchors it certifies (2) by enclosing each logarithm with a positive Taylor series in fixed-point integer arithmetic, enumerates the discarded LPF pairs in (1), and compares the smoothed tail catalog against physical composite addresses. The finite experiments check the formulas and illustrate the margin. An independent proof of (2) for every sufficiently large anchor remains open here. [Reproduction script](check_two_window_prime_floor.py)

| \(A\) | Sharp width \(H\) | Sharp tail pairs | Smoothed tail composite addresses | Enclosure of \(\log P(A)-J(A)\log(1+1/A)\) |
| ---: | ---: | ---: | ---: | ---: |
| 420 | 8 | 7 | 3 | [7,743, 7,744] |
| 6,720 | 27 | 38 | 16 | [521,418, 521,419] |
| 34,020 | 39 | 56 | 40 | [4,292,284, 4,292,285] |
| 107,520 | 54 | 72 | 65 | [30,892,979, 30,892,980] |
| 262,500 | 66 | 101 | 101 | [135,221,986, 135,221,987] |
