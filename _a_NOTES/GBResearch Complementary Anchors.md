GBResearch — Complementary modular reciprocity
Your observation identifies an exact relationship worth making central to the next research checkpoint.

For a midpoint \(M\), even target \(E=2M\), and Goldbach pair
\[
P_1=M+r,\qquad P_2=M-r,
\]

take any prime modulus \(q\). Write
\[
m=M\bmod q,\qquad a=P_1\bmod q,\qquad b=P_2\bmod q.
\]

Then
\[
\boxed{a\equiv m+r\pmod q,\qquad b\equiv m-r\pmod q}
\]

and therefore
\[
\boxed{a+b\equiv 2m\equiv E\pmod q.}
\]

The complementary relationship is exact for every prime modulus and every Goldbach pair.

There is one important precision concerning the residual of \(M\) versus \(E\):
\[
\boxed{E\bmod q=(2(M\bmod q))\bmod q.}
\]

Thus \(M\) and \(E\) have the same zero-residue status for every odd prime, while their numerical remainders are related by doubling. For example, \(M=5000\) and \(E=10000\) have remainders 2 and 1 modulo 3, respectively.

When \(q\mid M\), your complementary relationship specializes to
\[
\boxed{a+b\equiv0\pmod q,\qquad b\equiv-a\pmod q.}
\]

For \(q\nmid M\), the complementary center is \(2m\).

This distinction is particularly useful for our in-phase/out-of-phase classifications.

The complete quotient–remainder identities also follow directly. Writing \(M=qQ_M+R_M\), we have
\[
Q_E=2Q_M+\left\lfloor\frac{2R_M}{q}\right\rfloor,
\qquad R_E=2R_M\bmod q.
\]

For the two prime endpoints, writing \(P_i=qQ_i+R_i\), we obtain
\[
\boxed{
Q_E=Q_1+Q_2+\left\lfloor\frac{R_1+R_2}{q}\right\rfloor,
\quad
R_E=(R_1+R_2)\bmod q.
}
\]

This includes the carry between the two modular fields. It is the exact arithmetic structure underlying the complementary addition you describe.
