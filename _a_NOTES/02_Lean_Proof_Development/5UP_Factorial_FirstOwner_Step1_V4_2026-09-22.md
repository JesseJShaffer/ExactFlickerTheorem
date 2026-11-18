# 5UP / MUR / 5iBER — Step 1 V4
## Factorial Pillars, All-Integer First Ownership, Exponent Fibers, Survivor Reconstruction, and the Prime-Free Primorial Bridge

**Date:** 2026-09-22  
**Version:** V4  
**Status:** Revised Step 1 definition freeze / research architecture  
**Role:** Prime-free arithmetic construction layer upstream of the existing primorial / CRT / FiberSpace / MUR machinery  
**Core change from V3:** The all-integer first-owner procession is now the central factorial-to-primorial bridge. Prime indices are not preselected; they emerge as the nonempty owner stages.

---

# 0. V4 Executive Summary

V4 retains the useful V3 coordinate systems:

1. factorial magnitude pillar;
2. factorial-wave / factoradic address;
3. factorial divisor pillar;
4. factorial multiplier;
5. vertical exponent depth;
6. modular addition and multiplication transport.

But the central bridge is now:

\[
\boxed{
n!
\rightarrow
\text{all-integer first-owner procession}
\rightarrow
\text{disjoint owner layers}
\rightarrow
\text{survivor set + nonempty owner labels}
\rightarrow
n\#
}
\]

with no prime list required to construct the procession.

The vertical exponent structure is retained separately as a stacked exponent fiber, so assigning a whole integer to one horizontal owner does not discard the multiplicative structure of that integer.

The intended downstream integration remains:

\[
\boxed{
\text{derived generator stages}
\rightarrow
\text{existing primeGenerators / crtOrbitPeriod}
\rightarrow
\text{FiberSpace / MUR}.
}
\]

---

# 1. Primitive Quotient/Residual State

For \(N\in\mathbb N\) and modulus \(d\ge1\),

\[
\boxed{
C(N,d)
=
\left(
Q_d(N),
R_d(N)
\right)
=
\left(
\left\lfloor\frac Nd\right\rfloor,
N\bmod d
\right).
}
\]

The full modular signature is indexed by

\[
D(N)=\{d:2\le d\le N\}.
\]

Thus

\[
S_N(d)=C(N,d).
\]

Quotient/residual remains the primitive 5UP arithmetic state.

---

# 2. Quotient-1 Outer Shell

For

\[
\frac N2<d<N,
\]

we have

\[
1<\frac Nd<2,
\]

so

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

Therefore

\[
\boxed{
\frac N2<d<N
\Rightarrow
C(N,d)=(1,N-d)
}
\]

and no such \(d\) can be a proper divisor of \(N\).

The terminal coordinate is

\[
\boxed{
C(N,N)=(1,0).
}
\]

If \(N\) is even,

\[
C(N,N/2)=(2,0).
\]

This outer-shell theorem remains an important compression rule for full-signature reconstruction.

---

# 3. Factorial Reset Pillar

The canonical factorial pillar is

\[
\boxed{
F(n)=n!.
}
\]

More generally define

\[
\boxed{
\operatorname{FactorialReset}(A,n)
\iff
0<A
\land
n!\mid A.
}
\]

Every positive multiple

\[
A=c\,n!,
\qquad c\ge1,
\]

is a common reset through modulus \(n\):

\[
1\le d\le n
\Rightarrow
d\mid A.
\]

The exact factorial is therefore a canonical representative of a larger horizontal reset class.

---

# 4. Factorial Magnitude and Factoradic Coordinates

These V3 coordinates remain useful but are no longer the central primorial bridge.

## 4.1 Magnitude pillar

\[
\boxed{
K_{\mathrm{mag}}(N)
=
\max\{k:k!\le N\}.
}
\]

Then

\[
K_{\mathrm{mag}}(N)!
\le N
<
(K_{\mathrm{mag}}(N)+1)!.
\]

## 4.2 Factoradic / factorial-wave address

Every nonnegative integer has an expansion

\[
\boxed{
N=\sum_{k=1}^{K}a_k k!,
\qquad
0\le a_k\le k.
}
\]

This gives the nested additive wave:

\[
k!=k(k-1)!.
\]

Large factorials provide scale; smaller factorials resolve the exact additive position.

---

# 5. Factorial Divisor Pillar

Define

\[
\boxed{
K_{\mathrm{div}}(N)
=
\max\{k:k!\mid N\}.
}
\]

Then

\[
P_{\mathrm{div}}(N)
=
K_{\mathrm{div}}(N)!
\]

and

\[
\boxed{
M_F(N)
=
\frac{N}{K_{\mathrm{div}}(N)!}.
}
\]

By maximality,

\[
(K_{\mathrm{div}}(N)+1)\nmid M_F(N).
\]

This remains a useful multiplicative coordinate independent of the first-owner bridge.

---

# 6. New V4 Central Object: All-Integer First-Owner Layers

Fix \(n\ge2\).

Start from the finite domain

\[
\boxed{
U_n=\{2,3,\ldots,n\}.
}
\]

For each integer stage

\[
d=2,3,\ldots,\lfloor\sqrt n\rfloor,
\]

define the first-owner layer

\[
\boxed{
E_d(n)
=
\left\{
m\in U_n:
d\mid m
\land
\forall j,\ 2\le j<d\Rightarrow j\nmid m
\right\}.
}
\]

Interpretation:

- \(d\) owns \(m\) exactly when \(d\mid m\);
- no smaller integer stage already owns \(m\).

No primality predicate appears in the definition.

Equivalent owner function:

\[
\boxed{
\operatorname{owner}(m)
=
\min\{d\ge2:d\mid m\}
}
\]

for composite \(m\) and for primes \(m\) when the stage reaches \(m\).

The layer relation is

\[
m\in E_d(n)
\iff
\operatorname{owner}(m)=d.
\]

---

# 7. Disjointness: PIE-Free Horizontal Accounting

If

\[
d_1\ne d_2,
\]

then

\[
\boxed{
E_{d_1}(n)\cap E_{d_2}(n)=\varnothing.
}
\]

Reason: an integer has only one least stage index that divides it.

Thus

\[
\boxed{
\{E_d(n)\}
}
\]

forms a disjoint first-owner procession over the extracted part of the domain.

This is the V4 mechanism for avoiding inclusion-exclusion at the horizontal ownership level.

Instead of overlapping sets

\[
\{m:p\mid m\},
\]

V4 uses disjoint owner classes

\[
\{m:\operatorname{owner}(m)=d\}.
\]

---

# 8. Prime Stages Emerge Without Preselection

For

\[
2\le d\le n,
\]

the owner layer satisfies

\[
\boxed{
E_d(n)\ne\varnothing
\iff
d\text{ is prime}.
}
\]

This is a theorem target, not a definition.

Why:

- If \(d\) is prime, then \(m=d\) belongs to \(E_d(n)\).
- If \(d\) is composite, some integer \(j\) satisfies
  \[
  2\le j<d,\qquad j\mid d.
  \]
  Hence every multiple of \(d\) is already divisible by a smaller stage \(j\), so \(E_d(n)=\varnothing\).

Therefore the procession may run over **all integers**, and the generator stages emerge as exactly the nonempty ones.

This avoids assuming the prime list before constructing the reset/generator structure.

---

# 9. V4 Example: First-Owner Extraction from \(50!\)

Start from

\[
50!=1\cdot2\cdot3\cdots50.
\]

Process all integer stages through

\[
\lfloor\sqrt{50}\rfloor=7.
\]

## Stage 2

\[
E_2(50)
=
\{2,4,6,8,\ldots,48,50\}.
\]

## Stage 3

After stage 2 owns all even terms,

\[
E_3(50)
=
\{3,9,15,21,27,33,39,45\}.
\]

## Stage 4

\[
\boxed{
E_4(50)=\varnothing.
}
\]

Every multiple of 4 already has owner 2.

## Stage 5

\[
E_5(50)=\{5,25,35\}.
\]

Other multiples of 5 are already owned by 2 or 3.

## Stage 6

\[
\boxed{
E_6(50)=\varnothing.
}
\]

## Stage 7

\[
E_7(50)=\{7,49\}.
\]

Thus the nonempty owner stages through \(\sqrt{50}\) are

\[
\boxed{
2,3,5,7.
}
\]

They were not preselected as primes.

---

# 10. Survivor Set After the \(\sqrt n\) Owner Procession

Define the extracted union

\[
\boxed{
X_{\le\sqrt n}
=
\bigcup_{2\le d\le\lfloor\sqrt n\rfloor}
E_d(n).
}
\]

Define the survivor set

\[
\boxed{
S_{\mathrm{surv}}(n)
=
U_n\setminus X_{\le\sqrt n}.
}
\]

Every composite \(m\le n\) has a divisor

\[
2\le d\le\sqrt m\le\sqrt n.
\]

Therefore every composite \(m\le n\) is owned and extracted by some stage at or below \(\sqrt n\).

Hence the survivors are exactly the primes above \(\sqrt n\):

\[
\boxed{
S_{\mathrm{surv}}(n)
=
\{p:\sqrt n<p\le n,\ p\text{ prime}\}.
}
\]

If the domain includes 1, then 1 survives separately as the multiplicative identity.

Again, primality describes the proven survivor set; it is not needed to run the extraction.

---

# 11. Factorial-to-Primorial Reconstruction

Let

\[
G_{\mathrm{low}}(n)
=
\{d:
2\le d\le\sqrt n,\;
E_d(n)\ne\varnothing
\}.
\]

Let

\[
S_{\mathrm{high}}(n)
=
S_{\mathrm{surv}}(n).
\]

Then

\[
G_{\mathrm{low}}(n)
\]

contains exactly the primes at or below \(\sqrt n\), while

\[
S_{\mathrm{high}}(n)
\]

contains exactly the primes above \(\sqrt n\) and at most \(n\).

Therefore

\[
\boxed{
n\#
=
\left(
\prod_{d\in G_{\mathrm{low}}(n)}d
\right)
\left(
\prod_{m\in S_{\mathrm{high}}(n)}m
\right).
}
\]

This is the V4 prime-free construction path:

\[
\boxed{
n!
\rightarrow
\text{all-integer ownership}
\rightarrow
\text{nonempty low-stage labels + high survivors}
\rightarrow
n\#.
}
\]

---

# 12. Extracted Product View

Define

\[
\boxed{
P_{\mathrm{extract}}(n)
=
\prod_{d=2}^{\lfloor\sqrt n\rfloor}
\prod_{m\in E_d(n)}m.
}
\]

Because the owner layers are disjoint, this product contains each extracted domain element exactly once.

Then

\[
\boxed{
\frac{n!}
{P_{\mathrm{extract}}(n)}
}
\]

is, up to the multiplicative identity \(1\), the product of the high survivor primes.

This quotient is not itself the complete primorial because the low owner labels \(2,3,5,\ldots\) were extracted as domain elements too.

The complete primorial is reconstructed by multiplying the survivor product by the nonempty owner labels.

---

# 13. Horizontal Ownership Does Not Preserve Full Multiplicity by Itself

Assigning a whole integer \(m\) to a single first owner deliberately makes the horizontal partition disjoint.

Example:

\[
12=2^2\cdot3.
\]

Horizontally,

\[
\operatorname{owner}(12)=2.
\]

If we retained only the owner label, the internal factor 3 would disappear from the representation.

V4 therefore introduces a second object: the **stacked exponent fiber**.

---

# 14. Stacked Exponent Fiber

For \(N>0\) and base \(b\ge2\), define

\[
\boxed{
V_N(b)
=
\{e\ge1:b^e\mid N\}.
}
\]

Because divisibility by powers is nested,

\[
V_N(b)
=
\{1,2,\ldots,v_b(N)\}
\]

where

\[
v_b(N)
=
\max\{e:b^e\mid N\}.
\]

For prime \(p\),

\[
v_p(N)
\]

is the usual \(p\)-adic valuation.

For composite \(b\), \(v_b(N)\) is the largest whole power of the composite base dividing \(N\).

Candidate names:

```text
exponentStack
verticalExponentFiber
VerticalShieldDepth
```

---

# 15. Exponent Layers: Dual Set Representation

The same incidence structure can be rotated.

Define

\[
\boxed{
L_e(N)
=
\{b\ge2:b^e\mid N\}.
}
\]

Then

\[
L_1(N)\supseteq L_2(N)\supseteq L_3(N)\supseteq\cdots.
\]

The vertical-stack and horizontal-layer views satisfy

\[
\boxed{
e\in V_N(b)
\iff
b\in L_e(N).
}
\]

Thus the exponent structure can be represented either:

- vertically by base;
- horizontally by exponent layer.

This set-valued form is suitable for injection and cardinality arguments.

---

# 16. Owner–Exponent Fiber

For each domain element \(m\), retain both:

1. its unique horizontal owner;
2. its vertical exponent structure.

Define conceptually

\[
\boxed{
\mathcal F(m)
=
\left(
\operatorname{owner}(m),
\;
\{(b,e):b^e\mid m\}
\right).
}
\]

A reduced prime-base form is

\[
\boxed{
\mathcal F_{\mathrm{prime}}(m)
=
\left(
\operatorname{owner}(m),
\;
\{(p,e):p^e\mid m,\ p\text{ prime}\}
\right).
}
\]

The full experimental form does not need to preselect primes; the reduced form can be derived after generator stages are identified.

Examples:

\[
12=2^2\cdot3
\]

has owner 2 and prime exponent stack

\[
\{(2,1),(2,2),(3,1)\}.
\]

\[
36=2^2 3^2
\]

has owner 2 and prime exponent stack

\[
\{(2,1),(2,2),(3,1),(3,2)\}.
\]

Thus horizontal ownership is disjoint while vertical multiplicity remains available.

---

# 17. Why V4 May Reduce PIE Dependence

Ordinary divisor sets overlap:

\[
A_d=\{m:d\mid m\}.
\]

Hence unions of the \(A_d\) generally require inclusion-exclusion or Bonferroni correction.

Owner layers are disjoint:

\[
E_d\cap E_j=\varnothing
\qquad(d\ne j).
\]

So for a finite owner range,

\[
\boxed{
\left|
\bigcup_d E_d
\right|
=
\sum_d|E_d|.
}
\]

No PIE correction is required for that horizontal union.

The exponent fibers then restore multiplicity information without reintroducing horizontal ownership overlap.

This does **not** yet prove that every PIE/Bonferroni step in the current MUR/FiberSpace proof can be removed.

The exact research question is:

> Can the proof-critical overlapping obstruction family be replaced or refined by a first-owner × exponent-fiber state in which the needed accounting becomes disjoint?

That remains a theorem-design problem.

---

# 18. Connection to Existing MUR First Ownership

V4 is structurally aligned with the existing MUR/LPF first-owner idea.

Existing MUR logic uses unique first ownership of an obstruction/candidate.

V4 supplies a prime-free arithmetic precursor:

\[
\boxed{
\text{all integer stages}
\rightarrow
\text{first nonempty ownership}
\rightarrow
\text{derived generator stages}.
}
\]

The proposed refinement is:

\[
\boxed{
\text{first owner}
+
\text{vertical exponent fiber}.
}
\]

This may allow the same disjoint accounting philosophy to carry additional multiplicative depth information.

---

# 19. Factorial Detection Pillar vs Direct-Factor Pillar

For a target \(N\), two factorial cutoffs remain useful.

## Detection pillar

\[
\boxed{
P_{\mathrm{detect}}(N)
=
\lfloor\sqrt N\rfloor!
}
\]

This covers every possible first divisor needed to detect compositeness.

Higher factors can be reconstructed by reflection / complementary multiplication.

## Direct-factor pillar

\[
\boxed{
P_{\mathrm{direct}}(N)
=
\lfloor N/2\rfloor!
}
\]

This directly resets every possible proper-divisor modulus.

Thus:

- \(\sqrt N\)-scale factorial supports compressed factor discovery;
- \(N/2\)-scale factorial supports direct proper-factor-modulus coverage;
- the quotient-1 outer shell above \(N/2\) is deterministic.

---

# 20. Modular Addition Transport

If

\[
C(A,d)=(q_A,r_A)
\]

and

\[
C(B,d)=(q_B,r_B),
\]

then with carry

\[
c_+
=
\left\lfloor
\frac{r_A+r_B}{d}
\right\rfloor,
\]

we have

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

This transports factoradic / factorial-wave additions into the modular signature.

---

# 21. Modular Multiplication Transport

If

\[
C(A,d)=(q_A,r_A),
\qquad
C(B,d)=(q_B,r_B),
\]

then

\[
\boxed{
R_d(AB)
=
(r_A r_B)\bmod d.
}
\]

With

\[
c_\times
=
\left\lfloor
\frac{r_A r_B}{d}
\right\rfloor,
\]

\[
\boxed{
Q_d(AB)
=
q_Aq_Bd
+
q_A r_B
+
q_B r_A
+
c_\times.
}
\]

This transports factorial-divisor / multiplier decompositions into the same modular signature.

---

# 22. Recursive Quotient / Vertical Depth

For base \(b\),

\[
Q_b^{(0)}(N)=N,
\]

\[
Q_b^{(j+1)}(N)
=
\left\lfloor
\frac{Q_b^{(j)}(N)}b
\right\rfloor.
\]

Define

\[
R_b^{(j)}(N)
=
Q_b^{(j)}(N)\bmod b.
\]

The exact base-power depth \(e\) satisfies

\[
R_b^{(0)}(N)
=
\cdots
=
R_b^{(e-1)}(N)=0
\]

and

\[
R_b^{(e)}(N)\ne0.
\]

Thus the exponent stack is derivable from the primitive quotient/residual procession.

---

# 23. Historical “Modulo-1 Field”

The historical phrase “modulo-1 field” is retained only as a reference to a representational slot.

It is not a mathematical modulo coordinate.

Literal arithmetic remains

\[
N\bmod1=0.
\]

V4 preferred names:

```text
exponentStack
verticalExponentFiber
verticalShield
exponentLayer
```

The representation slot may hold or point to a **set-valued exponent fiber**, including stacked exponents.

---

# 24. V4 5iBER Relations

Recommended relations:

## Reset

\[
R_{\mathrm{reset}}(A,n)
\iff
0<A\land n!\mid A.
\]

## Magnitude

\[
R_{\mathrm{mag}}(N,k)
\iff
k!\le N<(k+1)!.
\]

## Factoradic

\[
R_{\mathrm{factadic}}(N,(a_k))
\iff
N=\sum a_k k!.
\]

## Factorial divisor

\[
R_{\mathrm{divpillar}}(N,j)
\iff
j!\mid N\land(j+1)!\nmid N.
\]

## Owner

\[
R_{\mathrm{owner}}(m,d)
\iff
d\mid m
\land
\forall j,\ 2\le j<d\Rightarrow j\nmid m.
\]

## Owner layer

\[
R_{\mathrm{ownerLayer}}(n,d,E)
\iff
E=E_d(n).
\]

## Survivor

\[
R_{\mathrm{survivor}}(n,m)
\iff
m\le n
\land
m\notin
\bigcup_{d\le\sqrt n}E_d(n).
\]

## Exponent incidence

\[
R_{\mathrm{exp}}(N,b,e)
\iff
b^e\mid N.
\]

## Exact vertical depth

\[
R_{\mathrm{verticalDepth}}(N,b,e)
\iff
b^e\mid N
\land
b^{e+1}\nmid N.
\]

## Modular coordinate

\[
R_{\mathrm{coordinate}}(N,d,q,r)
\iff
q=\lfloor N/d\rfloor
\land
r=N\bmod d.
\]

These relations preserve typed distinctions between reset, ownership, exponent, survivor, and modular state.

---

# 25. Candidate Step 1 V4 Definition Inventory

The definition layer should expose objects equivalent to:

```text
factorialAnchor
factorialMultipleAnchor
FactorialReset

factorialMagnitudeIndex
factorialMagnitudePillar
factoradicValue
factorialWaveAddress

factorialDivisorDepth
factorialDivisorPillar
factorialMultiplier

fullModularDomain
modularCoordinate
fullModularSignature
zeroResidualSupport
singularTerminalZero

firstOwner
firstOwnerLayer
ownerStageNonempty
ownerExtractedUnion
ownerSurvivorSet

exponentStack
exponentLayer
VerticalShieldDepth
ownerExponentFiber

modularAddCoordinate
modularMulCoordinate

quotientIter
residualAtDepth
```

The first Lean implementation should prefer finite predicates / `Finset.filter` definitions that are easy to prove against before optimizing computation.

---

# 26. Step 1 V4 Exact Mathematical Claims

These are safe to use as immediate theorem targets:

1. Owner layers are pairwise disjoint.
2. Composite stage \(d\) has empty owner layer.
3. Prime stage \(d\le n\) has nonempty owner layer because \(d\in E_d(n)\).
4. Therefore:
   \[
   E_d(n)\ne\varnothing\iff\operatorname{Nat.Prime}(d).
   \]
5. Every composite \(m\le n\) has an owner at or below \(\sqrt n\).
6. Survivors after stages through \(\sqrt n\) are exactly primes in \((\sqrt n,n]\).
7. Nonempty low-stage labels plus high survivors reconstruct the primorial.
8. Exponent-stack incidence is nested.
9. Owner assignment and exponent-stack assignment are distinct structures.
10. Horizontal owner unions are exactly additive in cardinality.
11. Modular addition and multiplication transport reproduce ordinary quotient/residual arithmetic.

---

# 27. Claims Not Yet Promoted to the Proof Spine

The following remain research questions:

- whether owner × exponent fibers eliminate all proof-critical PIE/Bonferroni terms in MUR;
- whether exponent-stack injections yield a strict bound strong enough for Goldbach closure;
- whether factorial reset geometry produces a simpler CRT remainder theorem;
- whether the direct factorial-to-primorial bridge materially shortens the current Lean proof chain;
- whether square-multiple or parity properties of exponent stacks provide useful invariants.

These should be tested and formalized before entering the final theorem dependency chain.

---

# 28. Recommended Lean Module Sequence After V4 Freeze

1. `FactorialFirstOwnerDefs.lean`
   - domain, owner predicate, owner layers, survivor set

2. `FactorialFirstOwnerDisjoint.lean`
   - pairwise disjointness

3. `FactorialOwnerStageCharacterization.lean`
   - nonempty stage iff prime

4. `FactorialSqrtCoverage.lean`
   - every composite \(\le n\) owned by a stage \(\le\sqrt n\)

5. `FactorialSurvivorPrimes.lean`
   - characterize high survivor set

6. `FactorialPrimorialReconstruction.lean`
   - low owner labels × high survivors = primorial

7. `ExponentFiber.lean`
   - exponent stack / exponent layers / incidence duality

8. `OwnerExponentFiber.lean`
   - attach exponent information to disjoint owners

9. `ModularTransport.lean`
   - addition/multiplication coordinate transport

10. `FactorialPrimorialCRTAdapter.lean`
    - prove compatibility with existing `primeGenerators` / `crtOrbitPeriod`

11. `OwnerExponentMURBridge.lean`
    - test whether exponent-refined ownership can replace any overlap accounting

---

# 29. Step 2 V4 Entry Point

Step 2 should begin with the all-integer owner construction, not with prime enumeration.

Suggested theorem order:

\[
\boxed{
\text{owner uniqueness}
}
\]

then

\[
\boxed{
E_d(n)\cap E_j(n)=\varnothing
}
\]

then

\[
\boxed{
E_d(n)\ne\varnothing
\iff
\operatorname{Nat.Prime}(d)
}
\]

then

\[
\boxed{
m\le n,\ m\text{ composite}
\Rightarrow
\operatorname{owner}(m)\le\sqrt n
}
\]

then

\[
\boxed{
\text{survivors}
=
\text{high primes}
}
\]

and finally

\[
\boxed{
\text{nonempty owner labels}
\times
\text{survivors}
=
n\#.
}
\]

Only after that should the exponent-fiber refinement be attached.

---

# 30. V4 Architectural Principle

\[
\boxed{
\text{The factorial supplies the complete finite multiplicative universe.}
}
\]

\[
\boxed{
\text{All integer stages partition that universe by first ownership.}
}
\]

\[
\boxed{
\text{Prime generator stages emerge as the nonempty owner stages.}
}
\]

\[
\boxed{
\text{The } \sqrt n \text{ cutoff removes every composite.}
}
\]

\[
\boxed{
\text{The surviving high terms plus low nonempty stage labels reconstruct the primorial.}
}
\]

\[
\boxed{
\text{Stacked exponent fibers preserve multiplicity while horizontal ownership remains disjoint.}
}
\]

\[
\boxed{
\text{This gives a prime-free construction layer that can feed the existing prime-indexed CRT/MUR kernel.}
}
