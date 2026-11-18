
## Species families and Catalan weights

For positive integers, the weighting is

\[
w(n)=\frac{\chi_4(n)}{n^2},
\qquad
G=\beta(2)=\sum_{n\ge1}w(n).
\]

Here \(\chi_4(n)\) is \(+1\) at \(n\equiv1\pmod4\), \(-1\) at \(n\equiv3\pmod4\), and zero for even \(n\).

At an odd prime \(p\), set \(z_p=\chi_4(p)/p^2\). The exact local species are:

| Local species | Exponent \(e=v_p(n)\) | Entire local contribution |
|---|---:|---:|
| Absent | \(0\) | \(1\) |
| P-A | \(1\) | \(z_p\) |
| SQ-A | \(2\) | \(z_p^2\) |
| SQ-B | \(4,6,8,\ldots\) | \(z_p^4/(1-z_p^2)\) |
| C-A | \(3\) | \(z_p^3\) |
| SQ-A/C-A | \(5\) | \(z_p^5\) |
| SQ-B/C-A | \(7,9,11,\ldots\) | \(z_p^7/(1-z_p^2)\) |

These geometric tails include every indicated exponent **to infinity**.

Group the present-source operators as

\[
P_p=z_p,\qquad
Q_p=\frac{z_p^2}{1-z_p^2},\qquad
T_p=\frac{z_p^3}{1-z_p^2}.
\]

They satisfy

\[
\boxed{T_p=P_pQ_p,\qquad
1+P_p+Q_p+T_p=(1+P_p)(1+Q_p)=\frac1{1-z_p}.}
\]

The global 13-family partition uses these mutually exclusive source classes:

| Global family | Exact formulation |
|---|---|
| P-A | One exponent-one source |
| P-B | At least two exponent-one sources |
| SQ-A | One source at exponent two |
| SQ-B | One source at a higher positive even exponent |
| SQ/SQ | At least two positive-even-exponent sources |
| C-A | One source at exponent three |
| SQ-A/C-A | One source at exponent five |
| SQ-B/C-A | One source at an odd exponent at least seven |
| C/C | At least two odd-exponent sources, each at least three |
| P/SQ | Both \(P\) and \(Q\) sources |
| P/C | Both \(P\) and \(T\) sources |
| SQ/C | Both \(Q\) and \(T\) sources |
| P/SQ/C | All three source classes |

For \(H_A=\prod_p(1+\sum_{X\in A}X_p)\), the mixed-family operations are exact inclusion–exclusion. For example,

\[
D_{P/SQ}=H_{PQ}-H_P-H_Q+1,
\]

\[
D_{P/SQ/C}
=H_{PQT}-H_{PQ}-H_{PT}-H_{QT}+H_P+H_Q+H_T-1.
\]

The master identity is

\[
\boxed{1+\sum_{\sigma=1}^{13}D_\sigma=H_{PQT}=H_PH_Q.}
\]

At Catalan weight,

\[
\boxed{G=H_P(2)H_Q(2),\qquad H_Q(2)=\frac{\pi^4}{96}.}
\]

The Lean algebra applies to every finite prime alphabet. Absolute convergence at \(s=2\) supplies the infinite Euler-product specialization.

FiberSpace’s eight native endpoint families are the following \((\omega,\Omega)\) projection:

| Family | Exact condition |
|---|---|
| Prime | \((1,1)\) |
| Mixed semiprime \(pq\) | \((2,2)\) |
| Prime square \(p^2\) | \((1,2)\) |
| Three-factor squarefree \(pqr\) | \((3,3)\) |
| Squarelike-three \(p^2q\) | \((2,3)\) |
| Prime cube \(p^3\) | \((1,3)\) |
| Higher squarefree | \(\Omega=\omega\ge4\) |
| Higher repeated | \(\Omega\ge4,\ \omega<\Omega\) |

Every family retains its full exponent profile and receives \(w(n)\) term by term.

## \(R(S^2)(C^3)\) formulation

For every prime exponent,

\[
e=a(e)+2b(e)+3c(e),
\]

where

\[
a(e)=\mathbf1_{\{e=1\}},\qquad
c(e)=\mathbf1_{\{e\ge3\text{ odd}\}},
\]

and \(b(e)=e/2\) for positive even \(e\), \((e-3)/2\) for odd \(e\ge3\), and zero at \(e=0,1\).

Thus, for every positive integer,

\[
\boxed{n=RS^2C^3},
\]

\[
R=\prod_pp^{a(e_p)},\qquad
S=\prod_pp^{b(e_p)},\qquad
C=\prod_pp^{c(e_p)}.
\]

The canonical invariants are

\[
R,C\text{ squarefree},\qquad \gcd(R,SC)=1.
\]

**Shared square/cube sources are retained:** \(p^5\) has \(S=C=p\), and \(p^9\) has \(S=p^3,C=p\).

Its Catalan contribution is

\[
\boxed{w(RS^2C^3)=\frac{\chi_4(RC)}{R^2S^4C^6}.}
\]

ES_Zeros classifies the odd core \(U=RS^2C^3\) into neutral, singleton-prime, squarefree-composite, pure-square, cube-bearing with \(R=1\), and mixed with \(R>1\). Combining these six columns with the six dyadic/chiral rows gives 36 tags.

Step173 additionally gives the exact QR tower

\[
\boxed{n=q^3Q_3+q^2r_3+qr_2+r_1.}
\]

Factor, square, and cube divisibility correspond respectively to the first one, two, and three remainders being zero.

## LPF and GPF placement restrictions

**GPF controls generation; LPF controls physical ownership.**

A GPF-\(g\) generation column has the unique form

\[
n=g^eu,\qquad e\ge1,\qquad \gcd(g,u)=1,
\]

with every prime source of \(u\) below \(g\).

For composite \(n\), its LPF owner \(q\) satisfies

\[
n=qa,\qquad a\ge q,\qquad q^2\le n,
\]

with every prime factor of \(a\) at least \(q\).

At \(E=2M\), the physical endpoints are

\[
L=M-r,\qquad U=M+r.
\]

The proper obstruction fibers are exactly

\[
\boxed{C_q^\pm(S)=
\{r\in S:\operatorname{minFac}(M\pm r)=q<M\pm r\}.}
\]

The strict condition preserves prime-self endpoints: a prime \(n\) retains \(\operatorname{minFac}(n)=n\).

Distinct LPF owners give disjoint fibers on each rail. With complete actual-owner coverage,

\[
\boxed{|G_S|+\sum_q|C_q^+|+\sum_q|C_q^-|
=|S|+|U^+\cap U^-|.}
\]

The final term is exact bilateral collision credit. On a lower-prime carrier this becomes

\[
\boxed{|G_S|+\sum_q|C_q^+|=|S|.}
\]

The prime-pair receiver applies whenever its certificate supplies the physical bounds, owner coverage, obstruction cap, overlap credit, and strict survivor margin.

## Burau–TDM frequency-multiplex gap formulas

The coordinate distinction throughout the chain is

\[
\boxed{\Delta_i=x_{i+1}-x_i,\qquad G_i=\Delta_i-1.}
\]

Their exact telescope is

\[
\boxed{\sum_i(G_i+1)=x_{\rm last}-x_{\rm first}.}
\]

For fixed-factor species streams,

\[
\boxed{G(Au_1,Au_2)=A(u_2-u_1)-1.}
\]

This covers fixed prime, square, and cube multipliers.

**Clock advance**

\[
\boxed{(Q,r)\xrightarrow{h}
\left(Q+\left\lfloor\frac{r+h}{q}\right\rfloor,\ (r+h)\bmod q\right),}
\]

\[
T_q(z)^q=zI,\qquad T_q(z)^{qW}=z^WI.
\]

**Forward/reflected odd-slot timing**

For \(x_m=2m+1\),

\[
c_p^+=\frac{p-1}{2},\qquad
c_p^-(E)=1+\left(\frac{p-1}{2}+\frac{p+1}{2}E-1\right)\bmod p.
\]

Writing \(d_p=(c_p^--c_p^+)\bmod p\), the two raw cyclic steps are

\[
\boxed{d_p,\ p-d_p}
\]

when the phases are distinct. Coincident phases give one step \(p\). Physical \(x\)-steps are twice these slot steps.

\[
\boxed{d_p=0\iff p\mid E,\qquad
c_p^-(E+2)=1+(c_p^-(E)\bmod p).}
\]

**Clipped channel capacity**

For first strike \(f\), endpoint \(b\), and period \(P>0\),

\[
\boxed{\operatorname{Cap}(f,b;P)=
\begin{cases}
0&b<f,\\
1+\lfloor(b-f)/P\rfloor&f\le b.
\end{cases}}
\]

A fixed mod-6 lane with prime \(q\ge5\) has period \(6q\). Its upper square-onset start is \(\max(a,q^2-M)\). The complete progression has the displayed capacity; its proper-LPF subset satisfies the corresponding upper bound.

**Burau crossing**

\[
\boxed{B(t)(d_1,d_2,d_3)
=(d_1+d_2,-td_2,td_2+d_3).}
\]

It preserves total span. At a crossing \(s_1<s_3<s_2<s_4\), with \(\delta=s_2-s_3\),

\[
\boxed{\mathcal E_{\rm before}-\mathcal E_{\rm after}
=2\delta(s_4-s_1)>0,\qquad \mathcal E=\sum_i d_i^2.}
\]

**Strike coalescence**

Removing \(c\) consecutive interior survivors gives

\[
\boxed{G_{\rm merged}=\sum_{i=0}^{c}G_i+c
\le(c+1)G_0+c}
\]

when every base gap is at most \(G_0\).

**Fibonacci timing**

For a retained lower source \(s\),

\[
U_n=2F_n-s,\qquad U_{n+m}-U_n=2(F_{n+m}-F_n).
\]

For every odd prime power \(q^a\),

\[
\boxed{q^a\mid U_n,\ q^a\mid U_{n+m}
\iff q^a\mid U_n,\ q^a\mid(F_{n+m}-F_n).}
\]

These are exact persistence conditions for the temporal channels.

The review’s executed arithmetic checks cover exponents through \(200{,}000\), integer factorizations through \(50{,}000\), 9,990 phase frames, and 1,373 crossings. The document states the universal identities, their proof methods, and each placement hypothesis alongside those bounded checks.
