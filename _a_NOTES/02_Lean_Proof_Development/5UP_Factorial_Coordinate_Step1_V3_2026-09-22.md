# 5UP / MUR / 5iBER — Step 1 V3
## Factorial Pillars, Factoradic Waves, Factorial Divisor Depth, Vertical Multiplier Depth, and Modular Transport

**Date:** 2026-09-22  
**Version:** V3  
**Status:** Revised Step 1 definition freeze / research architecture  
**Role:** Prime-free arithmetic coordinate layer upstream of the existing primorial / CRT / FiberSpace machinery  
**Proof status:** Definitions, exact identities, and later theorem targets are separated explicitly.

---

# 0. V3 Executive Change

V3 separates three distinct factorial coordinate systems that were previously being discussed under the single word “anchor”:

1. **Factorial magnitude pillar**  
   Locates an integer between consecutive factorials and resolves it by smaller factorial steps.

2. **Factorial divisor pillar**  
   Finds the largest factorial that divides the integer exactly.

3. **Vertical multiplier depth**  
   After removing the factorial divisor pillar, resolves powers/exponent depth in the remaining multiplier.

All three coordinate systems map into the same primitive 5UP state:

\[
\boxed{
C(N,d)
=
\left(
\left\lfloor \frac Nd\right\rfloor,
N\bmod d
\right).
}
\]

This gives two exact arithmetic transport mechanisms:

- **factorial addition** → quotient/residual by modular addition with carry;
- **factorial/multiplier product** → quotient/residual by modular multiplication with carry.

The existing prime/primorial/CRT/FiberSpace chain remains downstream.

---

# 1. Primitive Quotient/Residual State

For integer \(N\) and modulus \(d\ge1\),

\[
\boxed{
C(N,d)=\left(Q_d(N),R_d(N)\right)
}
\]

with

\[
Q_d(N)=\left\lfloor\frac Nd\right\rfloor,
\qquad
R_d(N)=N\bmod d.
\]

For the full modular signature of \(N\),

\[
D(N)=\{d:2\le d\le N\},
\]

and

\[
S_N(d)=C(N,d).
\]

The modulus index \(d\) remains explicit.

No redefinition of modulo 1 is made.

---

# 2. Outer Quotient-1 Shell

For every \(N\ge2\),

\[
\frac N2<d<N
\]

implies

\[
1<\frac Nd<2.
\]

Therefore

\[
\boxed{
Q_d(N)=1
}
\]

and

\[
\boxed{
R_d(N)=N-d>0.
}
\]

Hence no modulus strictly between \(N/2\) and \(N\) can divide \(N\).

So:

\[
\boxed{
\frac N2<d<N
\Longrightarrow
C(N,d)=(1,N-d)
}
\]

and the quotient-1 outer shell is factor-free except for the terminal point

\[
C(N,N)=(1,0).
\]

If \(N\) is even, the boundary \(d=N/2\) gives

\[
C(N,N/2)=(2,0).
\]

This is the exact shell boundary that V3 will preserve.

---

# 3. Factorial Magnitude Pillar

Define the **factorial magnitude index**

\[
\boxed{
K_{\mathrm{mag}}(N)
=
\max\{k:k!\le N\}.
}
\]

Equivalently,

\[
K_{\mathrm{mag}}(N)!
\le N
<
(K_{\mathrm{mag}}(N)+1)!.
\]

The factorial

\[
\boxed{
P_{\mathrm{mag}}(N)
=
K_{\mathrm{mag}}(N)!
}
\]

is the large factorial **pillar** locating the scale of \(N\).

This pillar is about magnitude, not divisibility.

Lean candidate names:

```text
factorialMagnitudeIndex
factorialMagnitudePillar
```

---

# 4. Factorial Wave / Factoradic Resolution

Because

\[
k!=k(k-1)!,
\]

the interval of length \(k!\) decomposes into exactly \(k\) cells of width \((k-1)!\).

For example,

\[
100!=100\cdot99!,
\]

so the interval

\[
[100!,2\cdot100!]
\]

contains exactly 100 additive \(99!\)-steps:

\[
100!+j\,99!,
\qquad
0\le j\le100.
\]

Each \(99!\)-cell then decomposes into 99 \(98!\)-steps, and so on.

This gives the exact factorial positional expansion:

\[
\boxed{
N=\sum_{k=1}^{K} a_k k!,
\qquad
0\le a_k\le k.
}
\]

The coefficients \(a_k\) are the **factorial-wave coordinates** / factoradic digits.

Lean research names:

```text
factorialDigit
factorialWaveAddress
factoradicValue
```

Interpretation:

> Large factorials supply the pillars. Successively smaller factorials supply the nested additive wave used to hone in exactly on the integer.

---

# 5. Factorial Divisor Pillar

Magnitude and divisibility are separate.

Define the **factorial divisor depth**

\[
\boxed{
K_{\mathrm{div}}(N)
=
\max\{k:k!\mid N\}.
}
\]

Then define the divisor pillar

\[
\boxed{
P_{\mathrm{div}}(N)
=
K_{\mathrm{div}}(N)!.
}
\]

The associated factorial multiplier is

\[
\boxed{
M_F(N)
=
\frac{N}{K_{\mathrm{div}}(N)!}.
}
\]

By maximality,

\[
(K_{\mathrm{div}}(N)+1)!\nmid N.
\]

Since

\[
(K_{\mathrm{div}}+1)!
=
(K_{\mathrm{div}}+1)K_{\mathrm{div}}!,
\]

this means

\[
\boxed{
K_{\mathrm{div}}(N)+1
\nmid
M_F(N).
}
\]

Lean candidate names:

```text
factorialDivisorDepth
factorialDivisorPillar
factorialMultiplier
```

This decomposition requires no prime list.

---

# 6. Worked V3 Example

Let

\[
\boxed{
N=36{,}288{,}000{,}000.
}
\]

## 6.1 Magnitude pillar

\[
13!
=
6{,}227{,}020{,}800
<
N
<
87{,}178{,}291{,}200
=
14!.
\]

Therefore

\[
\boxed{
K_{\mathrm{mag}}(N)=13.
}
\]

## 6.2 Factorial-wave address

Exact factoradic expansion:

\[
\boxed{
N
=
5(13!)
+
10(12!)
+
9(11!)
+
1(10!).
}
\]

Thus its nonzero factorial-wave digits are

\[
\boxed{
(a_{13},a_{12},a_{11},a_{10})
=
(5,10,9,1).
}
\]

## 6.3 Divisor pillar

\[
10!=3{,}628{,}800
\]

and

\[
\frac{N}{10!}=10{,}000.
\]

So

\[
\boxed{
N=10!\cdot10{,}000=10!\cdot10^4.
}
\]

Furthermore,

\[
11!\nmid N
\]

because

\[
11\nmid10{,}000.
\]

Therefore

\[
\boxed{
K_{\mathrm{div}}(N)=10.
}
\]

The same integer therefore has two distinct factorial coordinates:

\[
\boxed{
K_{\mathrm{mag}}=13,
\qquad
K_{\mathrm{div}}=10.
}
\]

That distinction is foundational in V3.

---

# 7. General Factorial Reset Class

Retain the V2 generalized reset predicate.

For \(A>0\),

\[
\boxed{
\operatorname{FactorialReset}(A,n)
\iff
n!\mid A.
}
\]

Every anchor

\[
A=c\,n!,
\qquad c\ge1,
\]

has zero residual for every modulus \(d\le n\).

The exact factorial \(n!\) is the canonical minimal positive representative of this reset class.

Candidate Lean definitions:

```text
factorialAnchor
factorialMultipleAnchor
FactorialReset
```

---

# 8. Factorial Bracket Around a Target

For an arbitrary target \(P\), define a factorial bracket by

\[
\boxed{
n!<P<(n+1)!.
}
\]

Set

\[
L=n!,
\qquad
U=(n+1)!,
\]

\[
\Delta=P-L,
\qquad
R=U-P.
\]

Then

\[
\boxed{
P=L+\Delta=U-R.
}
\]

The lower anchor supports forward reconstruction; the upper anchor supports reverse reconstruction.

This bracket is distinct from both `factorialMagnitudeIndex` and `factorialDivisorDepth`, although for nonfactorial \(P\) the bracket index is naturally related to the magnitude index.

---

# 9. Modular Addition Transport

Suppose

\[
A=q_A d+r_A
\]

and

\[
B=q_B d+r_B.
\]

Then

\[
A+B
=
(q_A+q_B)d+(r_A+r_B).
\]

Define the carry

\[
c_+=
\left\lfloor
\frac{r_A+r_B}{d}
\right\rfloor.
\]

Then

\[
\boxed{
R_d(A+B)
=
(r_A+r_B)\bmod d
}
\]

and

\[
\boxed{
Q_d(A+B)
=
q_A+q_B+c_+.
}
\]

Therefore every factoradic sum

\[
N=\sum a_k k!
\]

can transport its factorial-wave coordinates into the exact modular signature one additive term at a time.

This is the formal version of:

> use factorial addition to hone in on the number, then use modular addition to resolve its modular signature.

---

# 10. Modular Multiplication Transport

Suppose

\[
A=q_A d+r_A,
\qquad
B=q_B d+r_B.
\]

Then

\[
AB
=
q_Aq_Bd^2
+
(q_Ar_B+q_Br_A)d
+
r_Ar_B.
\]

Define

\[
c_\times
=
\left\lfloor
\frac{r_Ar_B}{d}
\right\rfloor.
\]

Then

\[
\boxed{
R_d(AB)
=
(r_Ar_B)\bmod d
}
\]

and

\[
\boxed{
Q_d(AB)
=
q_Aq_Bd
+
q_Ar_B
+
q_Br_A
+
c_\times.
}
\]

Therefore the factorial divisor decomposition

\[
N=K_{\mathrm{div}}!\cdot M_F
\]

provides a second exact route into the same quotient/residual signature.

---

# 11. Dual Signature Reconstruction

For a number with both descriptions

\[
N=\sum a_k k!
\]

and

\[
N=J!\cdot M,
\]

the full modular signature can be reconstructed in two independent ways:

\[
\boxed{
\text{factorial-wave addition}
\longrightarrow
S(N)
}
\]

and

\[
\boxed{
\text{factorial divisor pillar}
\times
\text{multiplier}
\longrightarrow
S(N).
}
\]

V3 therefore introduces the future verification identity

\[
\boxed{
S_{\mathrm{add}}(N)=S_{\mathrm{mul}}(N)=S(N).
}
\]

This is potentially useful both mathematically and computationally.

---

# 12. Recursive Quotient Procession

For base \(b\), define

\[
Q_b^{(0)}(N)=N
\]

and

\[
\boxed{
Q_b^{(j+1)}(N)
=
\left\lfloor
\frac{Q_b^{(j)}(N)}b
\right\rfloor.
}
\]

Then

\[
\boxed{
R_b^{(j)}(N)
=
Q_b^{(j)}(N)\bmod b.
}
\]

This exposes exponent depth using only repeated quotient/residual operations.

Candidate Lean names:

```text
quotientIter
residualAtDepth
```

---

# 13. Vertical Shield

For \(N>0\) and \(b\ge2\), define

\[
\boxed{
\operatorname{VerticalShieldDepth}(N,b,e)
}
\]

by

\[
b^e\mid N
\]

and

\[
b^{e+1}\nmid N.
\]

Equivalently, the first \(e\) quotient-tower residuals are zero and the next residual is nonzero.

For prime \(p\),

\[
e=v_p(N).
\]

For composite \(b\), \(e\) is the largest whole power of \(b\) dividing \(N\).

The exponent is therefore **derived from the quotient/residual procession**, not an independent primitive.

---

# 14. Apply Vertical Shield After the Divisor Pillar

For the worked example,

\[
N=10!\cdot10{,}000.
\]

Remove the factorial divisor pillar first:

\[
M_F=10{,}000.
\]

Then under base \(10\),

\[
10{,}000
\to
1000
\to
100
\to
10
\to
1.
\]

There are four consecutive zero-residual quotient steps, so

\[
\boxed{
\operatorname{VerticalShieldDepth}(10{,}000,10)=4.
}
\]

Thus

\[
\boxed{
M_F=10^4.
}
\]

Important distinction:

The whole integer \(N\) has a larger base-10 depth because \(10!\) itself contains factors of 10.

Therefore the V3 decomposition order is:

\[
\boxed{
N
\to
\text{factorial divisor pillar}
\to
\text{factorial multiplier}
\to
\text{vertical multiplier depth}.
}
\]

---

# 15. Historical “Modulo-1 Field”

The historical 5UP “modulo-1 field” may continue to be used as a representation slot for exponent / vertical-depth metadata.

It does **not** redefine modulo 1.

Literal arithmetic remains

\[
N\bmod1=0.
\]

Preferred semantic names:

```text
verticalExponent
verticalShieldDepth
exponentField
```

The representation slot can hold this derived value while quotient/residual remains the mathematical primitive.

---

# 16. V3 5iBER Relations

V3 recommends the following typed relations.

## Magnitude relation

\[
R_{\rm mag}(N,k)
\iff
k!\le N<(k+1)!.
\]

## Factoradic relation

\[
R_{\rm factadic}(N,(a_k))
\iff
N=\sum a_k k!
\land
0\le a_k\le k.
\]

## Divisor-pillar relation

\[
R_{\rm divpillar}(N,j)
\iff
j!\mid N
\land
(j+1)!\nmid N.
\]

## Multiplier relation

\[
R_{\rm factmult}(N,j,M)
\iff
N=j!\,M.
\]

## Reset relation

\[
R_{\rm reset}(A,n)
\iff
0<A
\land
n!\mid A.
\]

## Vertical relation

\[
R_{\rm vertical}(M,b,e)
\iff
b^e\mid M
\land
b^{e+1}\nmid M.
\]

## Modular-coordinate relation

\[
R_{\rm coordinate}(N,d,q,r)
\iff
q=\lfloor N/d\rfloor
\land
r=N\bmod d.
\]

## Transport relations

\[
R_{\rm addTransport}
\]

encodes modular addition with carry.

\[
R_{\rm mulTransport}
\]

encodes modular multiplication with carry.

These typed relations are suitable for 5iBER because they connect distinct procession states without collapsing them into one variable.

---

# 17. Revised V3 Definition Inventory

Step 1 V3 should eventually expose:

```text
factorialAnchor
factorialMultipleAnchor
FactorialReset

factorialMagnitudeIndex
factorialMagnitudePillar

factorialDigit
factorialWaveAddress
factoradicValue

factorialDivisorDepth
factorialDivisorPillar
factorialMultiplier

FactorialBracket
lowerGap
upperGap

fullModularDomain
modularCoordinate
fullModularSignature
zeroResidualSupport
singularTerminalZero

modularAddCoordinate
modularMulCoordinate

reverseCosetPoint

quotientIter
residualAtDepth
VerticalShieldDepth
strippedCore
```

The exact computational forms of `factorialMagnitudeIndex`,
`factorialDivisorDepth`, and the factoradic address should be chosen only after checking the most convenient Lean finite-search representation.

---

# 18. Step 1 V3 Mathematical Status

## Exact / definition-ready

- quotient/residual coordinate;
- quotient-1 outer-shell exclusion;
- factorial magnitude bracketing;
- factorial positional/factoradic expansion;
- factorial divisor depth;
- generalized factorial reset class;
- factorial bracket;
- modular addition transport;
- modular multiplication transport;
- quotient tower;
- vertical-depth divisibility definition.

## Later proof obligations

- existence and uniqueness of `factorialMagnitudeIndex`;
- existence and uniqueness of factoradic digits;
- existence/maximality of `factorialDivisorDepth`;
- equality of additive and multiplicative signature reconstruction;
- quotient-tower characterization of vertical depth;
- singular-terminal-zero equivalence with `Nat.Prime`;
- bridge from derived prime state into existing `primeGenerators`;
- bridge into existing `crtOrbitPeriod`;
- whether any of these coordinates yield a useful proof-critical bound in FiberSpace/MUR.

---

# 19. Lean Development Order After V3 Freeze

Recommended implementation sequence:

1. `FactorialResetDefinitions.lean`
   - primitive coordinate/reset/bracket definitions

2. `FactorialMagnitude.lean`
   - factorial magnitude index/pillar

3. `FactoradicWave.lean`
   - digits, evaluation, existence/uniqueness

4. `FactorialDivisorDepth.lean`
   - maximal factorial divisor and multiplier

5. `ModularTransport.lean`
   - addition and multiplication coordinate formulas

6. `VerticalShield.lean`
   - quotient iteration and exact depth

7. `DualFactorialSignature.lean`
   - additive route = multiplicative route = ordinary signature

8. `FactorialPrimorialAdapter.lean`
   - connect to existing prime/CRT machinery without rewriting it

---

# 20. V3 Working Example Summary

For

\[
N=36{,}288{,}000{,}000,
\]

V3 records:

\[
\boxed{
K_{\mathrm{mag}}=13
}
\]

because

\[
13!<N<14!.
\]

Factorial-wave address:

\[
\boxed{
N=5(13!)+10(12!)+9(11!)+10!.
}
\]

Divisor pillar:

\[
\boxed{
K_{\mathrm{div}}=10.
}
\]

Multiplier:

\[
\boxed{
M_F=10{,}000.
}
\]

Multiplicative representation:

\[
\boxed{
N=10!\cdot10^4.
}
\]

Vertical multiplier depth:

\[
\boxed{
e_{10}(M_F)=4.
}
\]

The same integer is therefore addressed simultaneously by:

\[
\boxed{
\text{magnitude pillar}
+
\text{factoradic wave}
+
\text{divisor pillar}
+
\text{vertical multiplier depth}
+
\text{full modular signature}.
}
\]

---

# 21. Step 2 V3 Entry Point

The next proof phase should begin with the simplest structural identities before implementing prime bridges:

1. prove the outer-shell theorem;
2. prove generalized factorial-reset divisibility;
3. prove modular-addition coordinate transport;
4. prove modular-multiplication coordinate transport;
5. formalize factorial magnitude indexing;
6. formalize factorial divisor depth;
7. formalize factoradic resolution;
8. prove both routes reconstruct the same modular coordinate.

Only then should V3 reconnect to the existing primorial/CRT layer.

---

# 22. V3 Architectural Principle

\[
\boxed{
\text{Large factorials locate the scale;}
}
\]

\[
\boxed{
\text{smaller factorials resolve the additive position;}
}
\]

\[
\boxed{
\text{the largest factorial divisor exposes multiplicative depth;}
}
\]

\[
\boxed{
\text{the multiplier exposes vertical exponent structure;}
}
\]

and

\[
\boxed{
\text{modular addition and multiplication transport every representation into the same quotient/residual signature.}
}
