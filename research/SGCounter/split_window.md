# A uniform split-prime lower bound on the physical window

A companion result gives an explicit lower bound on the number of distinct split prime addresses and a separate square contribution to the ordinary ratio. [Signed-count theorem](signed_margin.md)

Let \(-D\) be a negative fundamental discriminant and \(\chi=\chi_{-D}\) its primitive quadratic character. For an odd prime \(p\nmid D\), the test \(\chi(p)=1\) is equivalent to the existence of a nonzero square root of \(-D\) modulo \(p\). Every odd prime dividing \(D\) occurs to the first power. These are the only discriminant facts used below. [Quadratic characters and fundamental discriminants, §3.1](https://www.cambridge.org/core/journals/journal-of-the-institute-of-mathematics-of-jussieu/article/covering-integers-by-x2-dy2/D767FC91FA688562345709324C5FD592)

**Theorem.** For every such \(D\),
\[
 H_D=\sum_{D^2<p<D^6,\ p\ \mathrm{prime},\ \chi(p)=1}\frac1p
 >\frac1{18720D^3}.                                      \tag{1}
\]
The proof below is on paper, with an independently checkable integer certificate for the finite initial range.

## Consequences for the two carriers

1. On the full \(D^2\)-rough part of \((D^2,D^6)\), let \(P\) be the prime addresses and \(Q\) the products of two distinct primes. Define \(A=\sum_P\chi(p)\), \(B=\sum_Q\chi(n)\). All these addresses are units. Thus
   \[
   |P|+A+|Q|-B=2\#\{p\in P:\chi(p)=1\}
                    +2\#\{n\in Q:\chi(n)=-1\}\ \ge 2.
   \]
   The last inequality follows from (1). This excludes the specified pair of extreme values simultaneously for all conductors. The prime witness also works for any clip containing all split primes in this window. For an arbitrary subset the assertion can fail even with both species present. At \(D=7\) take \(R=\{59,59\cdot61\}\). Both primes are inert, both exceed 49, and the two signs are exactly \((-1,+1)\). Squares form a distinct species. If kept on the even side they have sign \(+1\) and contribute zero to the deficit.
2. The Lean split-prime window with \(L=M=D^2\), \(U=D^8\), \(Y=D^{10}\) contains the whole window in (1). For \(0<\beta\le1\) the quotient-zone theorem and positivity of the base prefix give
   \[
   \frac{S_\beta(D^{10})}{S_\beta(D^2)}>1+\frac1{9360D^3}.
   \]
   A contour contract with \(\varepsilon\le 1/(9360D^3)\) is therefore impossible, including equality by strictness of (1). One may apply the kernel receiver with the actual harmonic sum as \(c_0\). An implication from an exceptional zero to a contour contract with this precision requires a separate proof. In particular (1) supplies a conductor-dependent harmonic floor, and does not establish the existence of a conductor-independent positive floor, a count of eligible flips, or ordinary tower positivity. [Kernel quotient and harmonic tests](../../RiemannHypothesis/Research/SiegelQuotientZoneRatioAndShiftParityBridge.lean)

## Large conductors

Set \(y=D^2\), \(Z=D^6\), and \(H=\lfloor(D^3-2)/2\rfloor\). For \(D\ge8192\) we have \(D^3/3\le H\le Z\). For \(1\le i\le H\) take \(n_i=2i\) if \(D\) is odd and \(n_i=2i-1\) otherwise. Every \(b_i=n_i^2+D\) is odd, lies strictly below \(Z\), and exceeds \(i^2\). Put \(V=\prod_{i=1}^H b_i\). By integrating \(\log t\) from 1 to \(H\),
\[
 \frac{\log V}{2H}>\log H-1\ \ge 3\log D-\log3-1.                 \tag{2}
\]

For each odd prime \(p\) and exponent \(e\ge1\) the sequence \(b_i\equiv0\pmod{p^e}\) occupies at most two classes of \(i\). If \(p\nmid D\), there are at most two roots modulo \(p\). Each nonzero root \(x\) lifts uniquely at each next power since the linear coefficient \(2x\) is invertible modulo \(p\). The map from \(i\) to \(n_i\) is invertible modulo every odd prime power. If \(p\mid D\), the single root modulo \(p\) cannot lift to \(p^2\) since \(p^2\nmid D\). Consequently, with \(k_p=\lfloor\log Z/\log p\rfloor\),
\[
 v_p(V)\le2\sum_{1\le e\le k_p}(H/p^e+1)
        \le2H/(p-1)+2k_p.                                      \tag{3}
\]
This counts all depths in the product with multiplicity. The endpoint rounding has been charged separately for each depth.

For \(m=16y\) and \(p\le y\), put \(s=\lfloor\log_p m\rfloor\). The factorial valuation satisfies
\[
 m/(p-1)-v_p(m!)\le s+2.
\]
Indeed the floor losses at powers up to \(p^s\) are less than \(s\), and the geometric tail is \(m/[p^s(p-1)]<p/(p-1)\le2\). Sum after multiplication by \(\log p\). Using \(\log(m!)\le m\log m\) and at most \(y\) primes gives
\[
 \sum_{p\le y}\frac{\log p}{p-1}
 \le \log m+\frac{y}{m}(\log m+2\log y)
 =\tfrac{19}{8}\log D+\tfrac{17}{16}\log16.                    \tag{4}
\]
In (3) the contribution of the depth-count rounding, divided by \(2H\) and summed over \(p\le y\) with weight \(\log p\), is at most \(y\log Z/H\le18\log D/D\). Subtract this and (4) from (2). For \(V_{>y}=\prod_{p>y}p^{v_p(V)}\) the result is
\[
 \frac{\log V_{>y}}{2H}>
 (5/8-18/D)\log D-\log3-1-(17/16)\log16
 \ \ge\ \tfrac1{260}\log D.                                    \tag{5}
\]
For the stated range the first coefficient is at least \(3/5\). The three subtracted constants total less than \((31/4)\log2\) because \(\log3<2\log2\) and \(1<(3/2)\log2\). The latter follows from the strictly positive higher terms in \(\log 2=2\sum_{j\ge0}(1/3)^{2j+1}/(2j+1)\). Finally \(\log D\ge13\log2\) and \(3/5-31/52=1/260\).

Every prime contributing to (5) is odd, lies strictly between \(y\) and \(Z\), and is split by the physical root \(n_i\) for some \(i\). For \(p>y\) there are at most two depths because \(p^3>Z\). Equation (3) now gives
\[
 v_p(V)\log p\le(4H+4Z)\log Z/p .
\]
Here \(2H/(p-1)\le4H/p\) and \(4\le4Z/p\). Summing and comparing with (5) yields
\[
 H_D>\frac{H}{3120(H+Z)}\ \ge\ \frac1{18720D^3},
\]
as required.

## Finite base and verification

For every integer \(3\le D<8192\), the receipt gives an odd prime \(D^2<p\le2D^2\) and an integer \(0<r<p\) satisfying \(p\mid r^2+D\). This includes every negative fundamental discriminant magnitude in that range. The checker enumerates the full interval of \(D\), tests every odd divisor through \(\lfloor\sqrt p\rfloor\) and verifies the root equation directly. Its strict endpoint bound and single summand \(1/p\ge1/(2D^2)\) imply (1). The generator uses division pulses for candidate primes. Its modular square-root algorithm is used only to produce witnesses. [Witness rows](split_window_base.csv) · [Generator and independent integer checker](check_split_window.py)

~~~sh
python3 -B check_split_window.py
set -o pipefail
python3 -B check_split_window.py --generate | cmp - split_window_base.csv
~~~
