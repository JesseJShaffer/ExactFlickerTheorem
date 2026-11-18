# Mathematical Boundary Specification

## B0. Universe and orientation

Fix an even target `E = 2M`.

The proof-facing physical radius domain is

\[
0\le R\le M-2,
\]

so that

\[
L=M-R\ge2,\qquad U=M+R\ge2.
\]

Define

\[
C_R=LU=M^2-R^2,\qquad G=U-L=2R.
\]

The oriented state `(E,R,L,U,C)` is authoritative.  LPF/GPF, Ω/ω, owner spectra,
and residue masks are derived views and must not replace it.

## B1. Lossless pair/product map

On `R >= 0` for fixed `M`, `R -> C_R` is injective because `M^2-R^2` is strictly
decreasing in `R`.

Equivalently,

\[
R^2=M^2-C_R,
\qquad
E^2-4C_R=G^2.
\]

No candidate multiplicity is lost by using `C_R` **provided E is fixed and R remains in the
oriented lower-half domain**.

## B2. Semiprime Goldbach identity

If `L,U >= 2`, then

\[
\Omega(LU)=\Omega(L)+\Omega(U).
\]

Hence

\[
\Omega(C_R)=2
\iff
\Omega(L)=\Omega(U)=1
\iff
L,U \text{ are prime}.
\]

Therefore, on the physical pair domain,

\[
\boxed{\operatorname{GoldbachRadius}(E,R)
\iff \operatorname{TwoPrimeProduct}(C_R)}.
\]

Squares are included: `p+p=2p` corresponds to `C=p^2`.

For a semiprime `C=pq`, `p<=q`, the Unit coordinates are exactly

\[
Y(C)=p=\operatorname{LPF}(C),
\qquad
Z(C)=q=C/Y(C),
\]

and a fixed-target Goldbach witness obeys

\[
Y(C)+Z(C)=E.
\]

### Required guardrail

If an endpoint is allowed to be `1`, the equivalence fails: `1 * 9 = 9` is semiprime
but `(1,9)` is not a prime pair.

## B3. One-sided prime-source reduction

For `a` prime and `2<=a<=M`,

\[
a(E-a)\text{ is semiprime}
\iff
E-a\text{ is prime}.
\]

The prime-source assumption is essential for this one-sided simplification.  Without it,
a composite `a` can coexist with a prime complement and produce Ω >= 3.

## B4. Goldbach Shear / product divisor bridge

For prime `q`,

\[
q\mid L
\iff
R\equiv M\pmod q,
\]

\[
q\mid U
\iff
R\equiv -M\pmod q.
\]

Since `C=LU` and `q` is prime,

\[
\boxed{
q\mid C
\iff
R\equiv M\pmod q
\ \lor\
R\equiv -M\pmod q.
}
\]

This is the exact bridge between the parabolic endpoint-product trajectory and the Goldbach
Shear shadows.

## B5. Terminal self-zero versus physical obstruction

`q | endpoint` is only a zero-residual event.

A proper composite obstruction requires

\[
q\mid x,\qquad q<x.
\]

The event `q=x` is terminal self-zero and is compatible with primality.

The stronger square condition

\[
q^2\le x
\]

must not be substituted for `q<x` for an arbitrary divisor.  It is exact in the canonical
least-prime-factor/first-owner setting: if `q=LPF(x)` and `x` is composite, then `q^2<=x`.

## B6. PrefixFilter/product bridge

For any positive modulus core `W`,

\[
\gcd(L,W)=1\land\gcd(U,W)=1
\iff
\gcd(LU,W)=1.
\]

Thus the paired PrefixFilter can be evaluated losslessly on `C_R`.

But coprimality with a finite `W` is not primality.

## B7. Exact complete-period Shear count

For a finite prime set `P` with period

\[
W=\prod_{q\in P}q,
\]

the forbidden radius classes for `q` are `+M,-M mod q`.
Let

\[
\nu_q(E)=
\begin{cases}
1,&q\mid E,\\
2,&q\nmid E.
\end{cases}
\]

Then CRT gives exactly

\[
\#\{\text{safe classes mod }W\}
=
\prod_{q\in P}(q-\nu_q(E)).
\]

This is a complete-period structural count, not a local primality theorem.

## B8. Cube cutoff

Assume

\[
x\le E<(N+1)^3
\]

and `x` has no prime factor `<=N`.

If `x` were to have at least three prime factors with multiplicity, each would exceed `N`,
so

\[
x\ge(N+1)^3,
\]

contradiction. Hence

\[
\Omega(x)\le2.
\]

Thus every such endpoint is prime or semiprime.

The strict inequality matters.  At `N=2`, `x=27=(N+1)^3` is 2-rough and has Ω=3.

## B9. Paired shell dictionary

Under B8 for both endpoints,

\[
PP\leftrightarrow\Omega(C)=2,
\]

\[
PS/SP\leftrightarrow\Omega(C)=3,
\]

\[
SS\leftrightarrow\Omega(C)=4.
\]

This uses Ω with multiplicity.  Repeated prime factors do not invalidate the dictionary.

## B10. Fresh semiprime rail

For a lower prime source `a`, set `y=E-a`.
Assume:

- `a` prime;
- `2<=a<=M`;
- `y` composite;
- no prime `<=N` divides `y`;
- `E<(N+1)^3`.

Then

\[
y=qr
\]

for primes

\[
N<q\le r,
\]

with

\[
q=\operatorname{LPF}(y),\qquad r=\operatorname{GPF}(y),
\]

and

\[
E=a+qr.
\]

This is the exact finite GPF/LPF rail used by the fresh-tail geometry.

## B11. What these tests do not prove

A finite PASS does not establish Strong Goldbach.
The audit certifies the finite implementation and the exact local reductions above.

The unbounded proof obligation remains a universal non-saturation / capacity theorem.
