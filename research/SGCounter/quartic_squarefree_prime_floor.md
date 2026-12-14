# A one-sided prime and odd-species floor on quartic anchors

The [two-window prime comparison](two_window_prime_floor.md) uses only primes in \((A,4A)\), gives an explicit integer threshold, and establishes a square-root allowance for a growing band of the original sharp LPF owners.

For ordinary RH, it suffices to prove a lower bound for **one positive population** on the anchors \(A=420m^4\). Count each prime and each squarefree product of an odd number of distinct primes with weight \(A-n\) at physical address \(n\le A\). Compare twice this count with the same weighted count for all squarefree addresses. The next-prime rule gives an exact expression for the difference using the known primorial divisors and the physical primes above the square frontier. The uniform lower bound in (1) is the independent EFT input still sought.

## The exact size of the lower bound

For real \(x\ge1\) let \(w_x(n)=(x-n)_+\), where \(u_+=\max(0,u)\). Set
\[
 O(x)=\sum_{\mu(n)=-1}w_x(n),\qquad Q(x)=\sum_{n\ge1}\mu(n)^2w_x(n),\qquad
 F(x)=Q(x)-2O(x)=\sum_{n\ge1}\mu(n)w_x(n)=\int_1^x M(t)\,dt .
\]
The unit contributes \(x-1\) to \(Q\). The count \(O\) includes the primes and the squarefree \(P\)-3, \(P\)-5 and subsequent odd species. Each repeated prime anywhere in the address contributes zero to all three sums. The width of the clip and every summand of \(O(A),Q(A),F(A)\) are integers at an anchor. The ordinary Mertens criterion is equivalent to the following condition.
\[
 \boxed{\quad\forall\epsilon>0\quad\exists K_\epsilon,\ m_0\quad
  2O(420m^4)\ \ge\ Q(420m^4)- K_\epsilon(420m^4)^{3/2+\epsilon}
  \quad(m\ge m_0).\quad}                                            \tag{1}
\]
One can calculate the reference count independently from the square-absorber identity \(\mu(n)^2=\sum_{d^2\mid n}\mu(d)\). For integer \(A\),
\[
 Q(A)=\sum_{d\le\sqrt A}\mu(d)
       \left(Aj_d-\frac{d^2j_d(j_d+1)}2\right),\qquad j_d=\lfloor A/d^2\rfloor .
\]
The total equals \(A^2/(2\zeta(2))+O(A^{3/2})\), by integrating the elementary squarefree count. Keeping \(Q(A)\) itself makes (1) directly testable without approximating that density. For comparison, the all-\(k\) Lean theorem uses the squarefree continuation \(\zeta(s)/\zeta(2s)\) at \(k=2\). Its ordinary series on \(\Re s>1\) has coefficients \(\mu^2\). The signed series used below has coefficients \(\mu\). [All-\(k\) continuation](../../RiemannHypothesis/Research/AllKAbsorberStripContinuationAndRoughTowerBridge.lean#L295)

## Prime rows and the physical waveform

Fix an integer endpoint \(A\), put \(y=\lfloor\sqrt A\rfloor\) and \(W=\prod_{p\le y}p\). For any squarefree source product \(V\), start from \(K_{1,A}(c)=w_A(c)\) and adjoin sources by
\[
 K_{V,A}(c)=\sum_{d\mid V}\mu(d)w_A(dc),\qquad
 K_{Vp,A}(c)=K_{V,A}(c)-K_{V,A}(pc)\quad(p\nmid V).
\]
At any factorial anchor \(H=N!\) the sample is the same integer \(Ht_{\rm wave}+r_{\rm slot}=dc\), with source quotient \(c\) and remainder zero upon division by \(d\). Terms outside the physical clip have zero weight. At the end of the source prefix each contributing address has a unique factorization into its \(W\)-divisor and the remaining factors. Two remaining primes would have product greater than \(A\). Therefore
\[
 F(A)=K_{W,A}(1)-\sum_{y<q\le A,\ q\ {\rm prime}}K_{W,A}(q).          \tag{2}
\]
At \(q\) the divisor \(d=1\) gives the physical prime term \(-(A-q)\). Every other divisor in the same row gives its signed species at address \(dq\). If read in LPF order, the same sum is
\[
 F(A)= (A-1)-\sum_{p\le A}(A-p)
       -\sum_{p\le y}\sum_{\substack{p<c\le A/p\\ P^-(c)>p}}
                         \mu(c)(A-pc),
\]
with both outer sums over primes. Thus the specific native estimate sufficient for (1) is a **lower bound** on \(\sum_{q>y}K_{W,A}(q)\) by \(K_{W,A}(1)-K_\epsilon A^{3/2+\epsilon}\). Here and in (2) only \(q\le A\) contribute. Both sides are computable from source placement, with no Mertens values at the target scale as inputs. This is an untwisted identity. Twisting requires a factor \(\chi(p)\) in each source update and \(\chi(q)\) on each last-prime row.

The first source gives \(K_{2,A}(c)=\min(c,A-c)_+\). The next gives \(K_{6,A}(c)=K_{2,A}(c)-K_{2,A}(3c)\). For \(A>25\), every prime \(q>A/5\) is above the square frontier. Only \(d=1,2,3,4\) can enter there and \(\mu(4)=0\).

| Physical prime interval | \(K_{W,A}(q)\) |
| --- | ---: |
| \(A/2<q\le A\) | \(A-q\) |
| \(A/3<q\le A/2\) | \(q\) |
| \(A/5<q\le A/3\) | \(4q-A\) |

The lower-bound side of (2) receives nonnegative contributions from every prime \(q\ge A/4\), and negative contributions just below \(A/4\). The prime number theorem gives the respective leading coefficients \(5/24\) on \(A/4<q\le A\) and \(-1/200\) on \(A/5<q\le A/4\), in units of \(A^2/\log A\). These opposite contributions both exceed the error permitted by (1) for fixed \(0<\epsilon<1/2\).

More generally, for fixed real \(C>1\) and \(A\to\infty\),
\[
 \frac{\log A}{A^2}\sum_{A/C<q\le A,\ q\ {\rm prime}} K_{W,A}(q)
 \longrightarrow b(C)
 =\frac12\sum_{d\le C}\frac{\mu(d)}d(1-d/C)^2,\qquad
 b'(C)=\frac{F(C)}{C^3}.                                               \tag{3}
\]
For \(A>C^2\) every squarefree \(d\le C\) divides \(W\). Exchange the finite divisor sum with the prime sum and integrate \((1-du)_+\) over \(1/C\le u\le1\) by the prime number theorem. Differentiation gives the second identity, including integer \(C\) because each term starts with a double zero. In particular the variation of the limiting prime contribution recovers the signed signal at the smaller scale. Formula (3) takes its limit with \(C\) fixed. Extending it to \(C=\sqrt A\) at the precision of (1) requires control of the remainder.

## Why one side at these anchors suffices

Let \(B=420(m+1)^4\), \(h=B-A\), and \(x=A+vh\) with \(0\le v\le1\). The chord of \(F\) between the two endpoints exceeds its value at \(x\) by the signed sum of the tents \(\mu(n)\min((1-v)(n-A),v(B-n))\) for \(A<n<B\). Replacing all signs by \(+1\) bounds the absolute deviation. Writing \(\{x\}\) for the fractional part gives its exact unsigned envelope
\[
 \frac{(x-A)(B-x)-\{x\}(1-\{x\})}{2}\ \le\ \frac{h^2}{8}.
\]
Indeed the unsigned ramp sum is \(x(x-1)/2+\{x\}(1-\{x\})/2\). Subtract it from its chord at integer endpoints. As \(h=O(A^{3/4})\), (1) implies \(F(x)\le C_\epsilon x^{3/2+\epsilon}\) for all sufficiently large real \(x\).

Write \(U(x)=F(x)/x\). For \(\Re s>1\), integrating each ramp yields
\[
  \int_1^\infty U(x)x^{-s-1}\,dx=\frac{1}{s(s+1)\zeta(s)} .
\]
Fix \(0<\epsilon<1/2\) and put \(\alpha=1/2+\epsilon\). The interpolated bound makes \(g(x)=C_\epsilon x^\alpha-U(x)\) nonnegative after increasing \(C_\epsilon\) to cover the finite prefix. Its transform is initially \(C_\epsilon/(s-\alpha)-1/[s(s+1)\zeta(s)]\). This expression is holomorphic near each **real** \(s>\alpha\). The reciprocal of \(\zeta\) vanishes at 1. For \(0<s<1\), the positive alternating eta series and \(1-2^{1-s}<0\) give \(\zeta(s)<0\). Above 1 use the Euler product. Landau's theorem for the transform of a nonnegative function therefore gives an abscissa of convergence at most \(\alpha\). The integral is holomorphic throughout \(\Re s>\alpha\), where a zero of \(\zeta\) would give a pole. Letting \(\epsilon\downarrow0\) and applying the functional equation gives RH. Conversely the classical Mertens bound under RH gives \(|F(x)|\ll_\epsilon x^{3/2+\epsilon}\) by integration, hence (1). This establishes the equivalence on paper. The exterior theorem supplying ordinary RH also yields the sharp unsmoothed owner bound through Soundararajan's Theorem 1. The independent proof from EFT requires (1) or the equivalent lower estimate in (2). [Landau's theorem, Theorem 3](https://personal.math.ubc.ca/~gerg/teaching/592-Fall2018/papers/arXiv.Lay.pdf) · [Soundararajan, Theorem 1](https://arxiv.org/pdf/0705.0723) · [External Lean verification](https://math.mit.edu/~drew/shortgrh/)

## An unsmoothed check at individual addresses

Mark one of the distinct prime sources of \(n\), giving \(\omega(n)\) marks. For any squarefree alphabet product \(V\) and \(n\ge1\),
\[
 H_V(n)=\sum_{d\mid\gcd(n,V)}\mu(d)\omega(n/d)
       =\#\{q\mid n:q\ {\rm prime},\ (n/q,V)=1\}.
\]
For each mark \(q\), toggle the least prime of \(\gcd(V,n/q)\) in the divisor \(d\). When this gcd is 1 the unit divisor alone remains. Thus \(H_{Vp}(n)=H_V(n)-{\bf1}_{p\mid n}H_V(n/p)\) for \(p\nmid V\), taking the subtracted term as zero when \(p\nmid n\). At \(V=W\) and \(1\le n\le A\), the surviving addresses are exactly the primes and products \(ar\le A\) with \(a\le y<r\) both prime. For the latter, only the mark \(a\) survives. Indeed the remaining cofactor \(n/q\) is either 1 or a prime greater than \(y\). With all primes through \(n\) in the alphabet this gives \((\mu*\omega)(n)={\bf1}_{\mathbb P}(n)\), including repeated-power addresses. It verifies a direct local connection to the ordinary prime indicator.

## Replay and status

The script compares (2) evaluated from the primorial divisors with a separate squarefree sign at every physical address and with the area under the sharp Mertens counts. It checks the source-mark classification on 150 complete prefixes, the interpolation envelope at 3,240 rational points, and the coefficient derivative at 150 cuts. All figures below are exact integers. At \(m=3\) the signed area changes sign, so the test concerns a quantitative margin.

| \(A\) | \(Q(A)\) | \(O(A)\) | \(K_{W,A}(1)\) | \(\sum_qK_{W,A}(q)\) | \(F(A)\) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 420 | 53,957 | 27,345 | 685 | 1,418 | −733 |
| 6,720 | 13,731,980 | 6,873,739 | −216,301 | −200,803 | −15,498 |
| 34,020 | 351,831,784 | 175,910,997 | −5,616,439 | −5,626,229 | 9,790 |
| 107,520 | 3,514,075,244 | 1,757,388,000 | −51,674,805 | −50,974,049 | −700,756 |
| 262,500 | 20,945,104,593 | 10,473,421,796 | −276,736,609 | −274,997,610 | −1,738,999 |

Run the linked script with Python 3 and the \(-B\) flag. The proof of the criterion and its interpolation is written here. The computation checks the finite identities and contains no Lean declaration. [Exact replay](check_quartic_squarefree_prime_floor.py) · [Related prime-power lower bound for the three-character problem](../PrefixGoal/Uniform_disk_proof.md#one-lower-bound-on-fourth-power-prefixes-for-all-three-families)
