# Squarefree prime steps on a reciprocal-square waveform

For the full least-owner population, the signed prime and composite counts in the question add to \(M(X)\). The [sharp count and its square-shell average](squarefree_owner_cancellation.md) identify this quantity in the original address variable. A smooth transform gives two additional conclusions. At each new prime the signed correction is determined by the preceding population. A bound of RH strength **uniform over every intermediate primorial and every independent observation scale is false**, even for the smoothed population. The surviving question couples the prime frontier to the physical clip.

## The exact prime update

For an initial primorial \(W\), a physical cut \(T\ge0\), and integer order \(k\ge0\), put
\[
 C_{W,T}(k)=\sum_{\substack{d\mid W\\d\le T}}
       \frac{\mu(d)}{d^2}(1-d^{-2})^k .
\]
Use \(0^0=1\). Write \(C_W\) for the unrestricted finite divisor sum. For a new prime \(p\nmid W\), put \(u=p^{-2}\). Then
\[
 \boxed{C_{Wp,T}(k)=C_{W,T}(k)-
 u\sum_{j=0}^{k}{k\choose j}u^j(1-u)^{k-j}
 C_{W,\lfloor T/p\rfloor}(j).}                                    \tag{1}
\]
The new physical addresses are \(pd\), each with the opposite sign from \(d\). The address \(d=1\) supplies the prime itself; the other \(d\)'s supply its composite descendants. For each \(d\), the binomial sum evaluated on \((1-d^{-2})^j\) equals \((1-u/d^2)^k\). Multiplying by \(u/d^2\) proves (1), with the same cut \(pd\le T\) on each side. The formula reads a greatest-prime update of the same population catalogued by least prime factor in the sharp count. On an \(A=N!\) frame the product retains \(A t_{\rm wave}+r_{\rm slot}=pd+0\); the bound on \(d\) reads the actual quotient \(\lfloor T/p\rfloor\). A Dirichlet twist multiplies the subtracted term by \(\chi(p)\) and keeps \(u=p^{-2}\) in the binomial weights.

When every prime through \(T\) has entered, write \(C_T(k)\). Its direct evaluation only needs a trial-division prime alphabet through \(\lfloor\sqrt T\rfloor\) to classify squarefree addresses. As \(T\to\infty\), it gives
\[
 c_k=\sum_{d\ge1}\frac{\mu(d)}{d^2}(1-d^{-2})^k
     =\sum_{j=0}^{k}(-1)^j{k\choose j}\frac1{\zeta(2j+2)},\qquad
 |c_k-C_T(k)|\le1/T\quad(T\ge1).
\]
Absolute convergence permits the finite binomial expansion. The kernel supplies the reciprocal-zeta series for every real exponent above 1. Báez-Duarte's criterion gives RH precisely when \(c_k=O_\epsilon(k^{-3/4+\epsilon})\) for every \(\epsilon>0\). This is a different sequence from the shifted Li–Laguerre coefficients. [Kernel reciprocal series](../../RiemannHypothesis/Research/CompletePrimeExIteratedTowerAndCollarEngine.lean#L277) · [Báez-Duarte, Theorem 1.1](https://arxiv.org/pdf/math/0307215) · [Sharp Mertens criterion](https://arxiv.org/abs/1406.7326)

## A finite physical criterion on the \(420m^4\) track

Fix \(k_m=420m^4,\ T_m=8m^3\) for \(m\ge1\). Then
\[
 \boxed{\quad \mathrm{RH}
 \quad\Longleftrightarrow\quad
  \forall\eta>0,\quad |C_{T_m}(k_m)|\ll_\eta m^{-3+\eta} .\quad}       \tag{2}
\]
The multipliers 420 and 8 are choices. Any fixed positive integer multipliers in these positions give the same equivalence.

To prove interpolation between successive orders, the first difference has magnitude at most \(\sum_{d\ge1}d^{-4}(1-d^{-2})^k\ll k^{-3/2}\), uniformly also for any finite subset of addresses with weights of modulus at most 1. For \(k\ge1\) bound the summands by \(g(t)=t^{-4}e^{-k/t^2}\). This function has a single maximum, \(\max g=4e^{-2}k^{-2}\), and \(\int_0^\infty g(t)\,dt=\sqrt\pi/(4k^{3/2})\); its sum over integers is at most the integral plus twice the maximum. Since \(k_{m+1}-k_m=O(m^3)\), the possible drift between samples is \(O(m^{-3})\). The discarded physical tail is at most \(1/(8m^3)\). These two errors give both directions of (2), with \(\eta=4\epsilon\) when passing between the exponents. No distributional assumption about gaps between prime anchors enters this interpolation.

The unsigned squarefree mass has a known comparison at precisely the needed absolute accuracy. For \(f_k(t)=t^{-2}(1-t^{-2})^k\), \(t\ge1\), one has
\[
 \sum_{n\ge1}\mu(n)^2 f_k(n)
   =\frac{1}{2\zeta(2)}\,\mathrm B(1/2,k+1)+O(k^{-3/4}).
\]
Indeed \(Q(t)=\sum_{n\le t}\mu(n)^2=t/\zeta(2)+O(\sqrt t)\) follows by summing \(\sum_{d^2\mid n}\mu(d)\). Integration by parts bounds the error by a constant times \(\int_1^\infty \sqrt t\,|f'_k(t)|dt\), which is at most \(\mathrm B(3/4,k+1)+k\,\mathrm B(7/4,k)=O(k^{-3/4})\) for \(k\ge1\). The main integral is \(\frac12\mathrm B(1/2,k+1)\). Consequently (2) is equivalent to the odd squarefree species, including the primes, having weighted mass \(\mathrm B(1/2,k_m+1)/(4\zeta(2))+O_\eta(m^{-3+\eta})\) on this same finite clip. The total mass has order \(m^{-2}\). The needed parity cancellation saves one further power of \(m\), up to \(m^\eta\).

## A whole range of new prime steps has a forced sign

If \(2\sqrt k\le p\le T\), then for **every** preceding alphabet \(W\) with \(p\nmid W\), the contribution of \(p\) together with **all** its admitted descendants satisfies
\[
 -\frac{61}{36p^2}\ \le\ C_{Wp,T}(k)-C_{W,T}(k)\
       \le-\frac{1}{18p^2}.                                      \tag{3a}
\]
Multiply the decrement by \(p^2\). Its \(d=1\) term is \((1-p^{-2})^k\ge1-k/p^2\ge3/4\). The entire absolute mass available to the other cofactors is at most
\(\sum_{d\ge2} d^{-2}\le1/4+1/9+\int_3^\infty t^{-2}dt=25/36\).
Thus the prime forces both the sign and a definite residual in its row. Clipping can remove any subset of the other cofactors without invalidating these bounds. This sign statement is for the ordinary Möbius weight.

This locates a particular drifting stage. For \(P=\lceil2\sqrt k\rceil\), sum (3a) over all subsequent primes in the unrestricted finite-divisor sums and pass to the limit by absolute convergence:
\[
 \frac1{18}\sum_{p>P}p^{-2}\ \le\ C_W(k)-c_k\
       \le\frac{61}{36}\sum_{p>P}p^{-2},\qquad W=\prod_{p\le P}p.
\]
The prime number theorem and partial summation give \(\sum_{p>P}p^{-2}\sim1/(P\log P)\). The completed \(c_k\) is already \(O_A(k^{-1/2}/\log^A k)\) for every fixed \(A>0\) unconditionally. For this last bound use \(|M(t)|\ll_A t/(\log t)^A\) in summation by parts with \(f_k\): addresses below \(k^{1/4}\) and the boundary term there are exponentially small in \(\sqrt k\), while above that cut \(\log t\ge(\log k)/4\) and \(\int_1^\infty t|f_k'(t)|dt\le\mathrm B(1/2,k+1)+k\,\mathrm B(3/2,k)=O(k^{-1/2})\). Hence \(C_W(k)\) is eventually positive and of order \(1/(\sqrt k\log k)\) at this specific moving frontier. Its clipped version at \(T=8m^3,\ k=420m^4\) differs by only \(O(m^{-3})\). Thus this particular intermediate stage provably exceeds the target scale for every fixed \(0<\eta<1\) on the quartic track. The missing negative prime rows have exactly the size and sign needed to remove that larger bias. [Unconditional Mertens input](https://arxiv.org/abs/2208.06141) · [Prime counting estimates](https://math.colgate.edu/~integers/q22/q22.pdf)

## Completing all the later prime steps at the RH error scale

For integer \(P\ge1\), write \(W=\prod_{p\le P}p\) and \(E_P(s)=\prod_{p\le P}(1-p^{-s})\). For an integer \(1\le h\le k+1\), define the computable correction
\[
 D_{P,h}(k)=\sum_{j=0}^{h-1}(-1)^j{k\choose j}
                 [1/\zeta(2j+2)-E_P(2j+2)].
\]
Each bracket accounts exactly for the signed reciprocal-power mass of squarefree addresses with at least one source beyond \(P\). The positive even zeta values can also be evaluated from Euler's formula using Bernoulli numbers. The first bracket equals the sum of the changes in the order-zero finite Euler product from \(P\) to infinity. For arbitrary \(k,P,h\) as above,
\[
 \boxed{|c_k-C_W(k)-D_{P,h}(k)|
 \le {k\choose h}\frac{\zeta(2h+2)}{(2h+1)P^{2h+1}}.}              \tag{4}
\]
Indeed, on each missing address the Taylor remainder after degree \(h-1\) for \((1-u)^k\), \(0\le u\le1\), is at most \({k\choose h}u^h\) in absolute value. For \(h=k+1\) it vanishes identically. Take \(u=n^{-2}\) and sum with the external factor \(n^{-2}\). Bounding the absolute sum by the sum over all multiples of primes beyond \(P\) costs at most \(\zeta(2h+2)\sum_{p>P}p^{-2h-2}\le\zeta(2h+2)P^{-2h-1}/(2h+1)\). Multiple counting occurs only in the upper bound on missing Taylor remainders; (1) counts each physical squarefree address once.

In particular take \(k=420m^4,\ P=\lceil2\sqrt k\rceil,\ T=8m^3,\ h=1+\lceil\log_2 m\rceil\). These cutoffs give
\[
 \left|c_{420m^4}-[C_{W,T}(420m^4)+D_{P,h}(420m^4)]\right|
 \le \frac{1}{8m^3}+\frac{2}{P h!}
 \le \left(\frac18+\frac1{\sqrt{420}}\right)m^{-3}.               \tag{5}
\]
Use \(k/P^2\le1\), \(\zeta(2h+2)<2\), \(h!\ge2^{h-1}\ge m\), and the uniform clipping error \(1/T\). This proves at the target absolute accuracy the correction for **all later prime sources** using an initial alphabet through \(O(m^2)\) and \(O(\log m)\) reciprocal moments. The remaining all-\(m\) task is cancellation between the explicitly clipped earlier signed sum and the correction \(D_{P,h}\). A bound for their sum by \(O_\eta(m^{-3+\eta})\) for every \(\eta>0\) would finish (2). Estimating the tail error in (5) does not establish smallness of the quantity inside the brackets.

### A shorter physical window with a corrected boundary

The same calculation absorbs the clipping error itself. Use the **complete physical prefix** \(n\le V=\lceil2\sqrt{k}\rceil\), and form
\[
 A_{V,h}(k)=C_V(k)+
  \sum_{j=0}^{h-1}(-1)^j{k\choose j}
       \left[\frac1{\zeta(2j+2)}
                    -\sum_{n\le V}\frac{\mu(n)}{n^{2j+2}}\right].
\]
Only terms with \(n>V\) remain in the Taylor remainder. Direct summation gives
\[
   |c_k-A_{V,h}(k)|\le
   \frac{\binom{k}{h}}{(2h+1)V^{2h+1}}
   \le \frac{1}{(2h+1)V\,4^h h!}.
\]
At \(k=420m^4\), choose \(h=1+\lceil\log_4 m\rceil\). Then \(4^h\ge4m\) and
\[
 |c_{420m^4}-A_{V,h}(420m^4)|
 \le (8\sqrt{420}\,m^3)^{-1}.
\]
This version needs \(O(m^2)\) physical addresses, whose squarefree species can be identified with sources only through \(\lfloor\sqrt V\rfloor=O(m)\). The remaining input beyond that prefix consists of \(h\) reciprocal values at positive even integers. The \(O_\eta(m^{-3+\eta})\) estimate for the explicitly given finite expression \(A_{V,h}\) is equivalent to (2).

One can further discard the earliest addresses from the *waveform term* \(C_V(k)\). For \(k\ge2\) and \(n\le\sqrt{k/\log k}\), \((1-n^{-2})^k\le\exp(-k/n^2)\le1/k\); their combined mass in absolute value is at most \(\zeta(2)/k\). Thus only the moving band \(\sqrt{k/\log k}<n\le\lceil2\sqrt{k}\rceil\) in that term needs a signed estimate against the explicit reciprocal-moment correction. The low addresses in the unweighted reciprocal moment sums must still be retained.

## Why a uniform estimate at every intermediate prime is impossible

**Theorem.** For every \(\alpha>1/2\),
\[
 \sup_{\substack{W\text{ initial primorial}\\ k\ge1}}
          k^\alpha |C_W(k)|=\infty .                               \tag{3}
\]
This also prevents a uniform \(O(m^{-2-\delta})\) estimate, for any \(\delta>0\), over **all** intermediate primorials at the exact clipped observations \(C_{W,8m^3}(420m^4)\). In contrast (2) concerns the completed population alone.

For a proof it suffices to take \(1/2<\alpha<1\). Let \(P_0(s)=1\) and \(P_k(s)=\prod_{j=1}^k(1-s/(2j))\). The binomial generating function at each *finite* divisor gives the entire-function identity
\[
 \prod_{p\mid W}(1-p^{-s})=\sum_{k\ge0}P_k(s) C_W(k).
\]
For fixed \(W\) each base \(1-d^{-2}\) is strictly smaller than 1, so the series on the right converges locally uniformly. On compact \(s\)-sets, \(|P_k(s)|\le C(1+k)^{-\Re(s)/2}\): for large \(j\), \(\log|1-s/(2j)|\le-\Re(s)/(2j)+O(j^{-2})\) uniformly, and the finitely many initial factors are bounded. Now suppose (3) fails. For each fixed \(k\), \(C_W(k)\to c_k\) as the alphabet grows by domination by \(d^{-2}\). The supposed bound on \(C_W(k)\) makes the transformed series converge uniformly on compact subsets of \(\Re(s)>2(1-\alpha)\), independently of \(W\). The finite Euler products therefore converge there to a holomorphic function. For each real \(2(1-\alpha)<s<1\) the products tend to zero, since \(\sum_p p^{-s}\) diverges. At \(s=2\) they tend to \(1/\zeta(2)>0\). This contradicts the identity theorem on the connected half-plane.

For the assertion about quartic samples, the uniform physical clipping error is at most \(1/(8m^3)\) for every \(W\). The first-difference bound used in (2) is likewise uniform in \(W\). A saving of \(m^{-\delta}\) relative to \(m^{-2}\) at all clipped samples would therefore give an unrestricted-order exponent \(\min((2+\delta)/4,3/4)>1/2\) uniformly in \(W\), contradicting (3). This does not identify which intermediate prime will fail at a particular \(m\); the conclusion is about a single constant across all stages and observations.

## Verification

The script checks 468 instances of (1) in exact rational arithmetic, including the quotient cut, empty rows, prime onsets and order zero. It checks 231 forced-sign cases, 176 finite two-frontier Taylor estimates and nine Euler binomial differences. On the quartic track it classifies physical addresses by quotient pulses and uses outward-rounded integer intervals to evaluate the powers. The first three intervals enclose \(10^6m^3\) times the **clipped** signed, unsigned, and intermediate-stage masses. The final two columns enclose the **infinite** coefficient \(c_k\), first at scale \(10^6m^3\) using \(h\) terms, then at scale \(10^9m^3\) using five extra terms. Those enclosures use the analytic remainder just proved, Euler's even-zeta formula and rational bounds for \(\pi\) from the alternating Machin arctangent series. The uniform estimate in (2) remains open in this argument. The intermediate-stage obstruction (3) has the analytic proof above. The new identities and deductions have not been formalized in Lean. [Verifier](check_reciprocal_prime_step.py) · [Finite receipt](reciprocal_prime_step_receipt.txt)

~~~sh
set -o pipefail
python3 -B check_reciprocal_prime_step.py | cmp - reciprocal_prime_step_receipt.txt
~~~
