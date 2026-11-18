# 5UP / MUR / 5iBER — Step 1 (Revised)
## Factorial Reset Classes, Factorial Brackets, Quotient/Residual State, and Vertical Shield Definitions

**Date:** 2026-09-22  
**Status:** STEP 1 — revised definition freeze  
**Role:** Research-layer definitions upstream of the existing primorial / CRT / FiberSpace machinery  
**Proof status:** Definitions and theorem targets only. Compilation against the current user kernel remains an integration check.

---

# 0. Architectural Decision

The earlier Step 1 treated `n!` as the primary anchor.

The revised Step 1 makes the more general object primary:

\[
\boxed{
A \text{ is a factorial reset through } n
\iff
0<A\ \land\ n!\mid A.
}
\]

Thus the exact factorial \(n!\) is only the canonical minimal constructor in the multiplicative reset family

\[
\mathcal A_n
=
\{A>0:n!\mid A\}.
\]

Every positive multiple

\[
A=c\,n!,\qquad c\ge1,
\]

has the same ordinary zero-residual reset property for every modulus \(d\le n\).

The multiplier \(c\) is not invisible: it changes prime-power / exponent depth. That information belongs to the **vertical shield**.

---

# 1. Existing Objects That Remain Unchanged

The revised layer is an adapter and must not initially redefine:

- `primeGenerators`
- `oddPrimeGenerators`
- `crtOrbitPeriod`
- `crtAnchorFamily`
- FiberSpace physical-stage definitions
- MUR / OMC ownership definitions

The current primorial/CRT layer remains a downstream target.

The intended flow is:

```text
integer arithmetic
      │
      ▼
factorial reset class
      │
      ├──────────────┐
      ▼              ▼
quotient/residual   vertical depth
      │              │
      └──────┬───────┘
             ▼
   forward / reverse bridge
             │
             ▼
  derived divisor / prime state
             │
             ▼
 existing primeGenerators / CRT
             │
             ▼
      FiberSpace / MUR
```

---

# 2. Primitive 5UP Modular State

For integer \(N\) and modulus \(d\),

\[
\boxed{
C(N,d)
=
\left(
\left\lfloor\frac Nd\right\rfloor,
N\bmod d
\right).
}
\]

The quotient and residual remain primitive.

For the full modular signature of \(N\), the active index set is

\[
D(N)=\{d:2\le d\le N\}.
\]

The signature is the indexed map

\[
S_N(d)=C(N,d),\qquad d\in D(N).
\]

This preserves the existing quotient/residual interpretation and keeps the modulus index explicit for 5iBER.

---

# 3. Canonical Factorial Anchor

Define

\[
\boxed{
F(n)=n!.
}
\]

Lean candidate:

```lean
factorialAnchor
```

This remains useful as the canonical reset representative, but theorems should be generalized where possible to arbitrary factorial-reset anchors.

---

# 4. General Factorial Reset Predicate

Define

\[
\boxed{
\operatorname{FactorialReset}(A,n)
\iff
0<A\land n!\mid A.
}
\]

Lean candidate:

```lean
FactorialReset
```

This explicitly excludes \(A=0\), which would satisfy divisibility trivially but is not intended as an anchor.

A multiplier representation is

\[
A=c\,n!,
\qquad c\ge1.
\]

Lean constructor candidate:

```lean
factorialMultipleAnchor n c := c * n.factorial
```

The positivity condition on `c` is a theorem hypothesis when this constructor is used as an anchor.

---

# 5. Reset Range

If

\[
\operatorname{FactorialReset}(A,n),
\]

then the target Step 2 theorem is

\[
\boxed{
1\le d\le n
\Rightarrow
d\mid A.
}
\]

Therefore

\[
A\bmod d=0
\]

through the full reset range.

This is the fundamental property later used by both forward and reverse coset reconstruction.

---

# 6. Factorial Bracket

For a target \(P\), define a bracket index \(n\) satisfying

\[
\boxed{
n!<P<(n+1)!.
}
\]

Use

\[
L=n!,
\qquad
U=(n+1)!.
\]

Lean candidate proposition:

```lean
FactorialBracket P n
```

with fields / conditions:

```text
n! < P
P < (n+1)!
```

No primality assumption is part of the bracket definition.

A primorial may be supplied later as the target \(P\), but the bracket is an ordinary integer relation.

---

# 7. Forward and Reverse Gaps

Define

\[
\boxed{
\Delta(P,n)=P-n!
}
\]

and

\[
\boxed{
R(P,n)=(n+1)!-P.
}
\]

Lean candidates:

```lean
lowerGap
upperGap
```

Under `FactorialBracket P n`,

\[
P=n!+\Delta
\]

and

\[
P=(n+1)!-R.
\]

Also

\[
\boxed{
\Delta+R
=
(n+1)!-n!
=
n\cdot n!.
}
\]

These identities become Step 2 theorem targets.

---

# 8. General Reverse Coset Point

For an arbitrary reset anchor \(A\), define

\[
\boxed{
X_A(k)=A-k.
}
\]

Lean candidate:

```lean
reverseCosetPoint
```

This is no longer tied specifically to `n!`.

For any modulus reset by \(A\),

\[
A-k\equiv-k\pmod d.
\]

The reverse coset preserves zero-residual / divisor incidence, not the original quotient value.

---

# 9. Zero-Residual Support

Define

\[
\boxed{
Z_0(N)
=
\{d\in D(N):N\bmod d=0\}.
}
\]

Lean candidate:

```lean
zeroResidualSupport
```

Use this name instead of a generic `Z` to avoid collision with historical `Z_inv`.

For `d ∈ Z_0(N)`, the modulus index is an actual divisor.

---

# 10. Terminal `(1,0)` and Singular Terminal Zero

For every \(N\ge2\),

\[
C(N,N)=(1,0).
\]

Define

\[
\boxed{
\operatorname{STZ}(N)
\iff
Z_0(N)=\{N\}.
}
\]

Lean candidate:

```lean
singularTerminalZero
```

Important interpretation:

- `(1,0)` is the terminal coordinate of the actual signature of \(N\);
- a reverse anchor point generally preserves the zero-support but not that quotient;
- the full `(1,0)` signature statement is recovered after pullback/reconstruction.

The theorem

\[
\operatorname{STZ}(N)\iff\operatorname{Nat.Prime}(N)
\]

remains a later proof target, not a Step 1 assumption.

---

# 11. Quotient Tower

The existing exponential-space work shows that exponent depth can be derived from quotient/residual recursion.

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
\frac{Q_b^{(j)}(N)}{b}
\right\rfloor.
}
\]

Lean candidate:

```lean
quotientIter
```

At depth \(j\), define

\[
\boxed{
R_b^{(j)}(N)
=
Q_b^{(j)}(N)\bmod b.
}
\]

Lean candidate:

```lean
residualAtDepth
```

Thus vertical information remains derived from the primitive quotient/residual procession.

---

# 12. Vertical Shield Depth

For \(b\ge2\) and \(N>0\), define exponent depth \(e\) by

\[
\boxed{
b^e\mid N
\quad\land\quad
b^{e+1}\nmid N.
}
\]

Lean candidate relation:

```lean
VerticalShieldDepth N b e
```

This relation is deliberately defined without relying on a particular Mathlib valuation API.

Equivalent quotient-tower interpretation to prove later:

\[
R_b^{(0)}(N)
=
R_b^{(1)}(N)
=
\cdots
=
R_b^{(e-1)}(N)
=
0,
\]

while

\[
R_b^{(e)}(N)\ne0.
\]

For prime \(p\),

\[
e=v_p(N).
\]

For a composite base \(b\), this is the largest integer \(e\) for which \(b^e\mid N\).

This is useful because the 5UP representation need not restrict the vertical shield to prime bases.

---

# 13. Historical “Modulo-1 Field” Convention

The phrase **“modulo-1 field”** is retained only as a historical / representational reference to the location where exponent information may be stored.

It is **not** a new arithmetic operation.

Literal modulo arithmetic remains

\[
N\bmod1=0.
\]

The value stored in that representational slot should be interpreted as one of:

- `verticalExponent`
- `verticalShieldDepth`
- `exponentField`

rather than as a nonzero remainder modulo \(1\).

This preserves the intended 5UP layout while keeping ordinary modular arithmetic unchanged.

---

# 14. Prime-Power / Base-Power Stripped Core

Given a certified vertical depth \(e\), define

\[
\boxed{
\operatorname{strip}(N,b,e)
=
\frac{N}{b^e}.
}
\]

Lean candidate:

```lean
strippedCore
```

Under `VerticalShieldDepth N b e`,

\[
b\nmid \operatorname{strip}(N,b,e).
\]

For a prime base \(p\), the stripped core is coprime to \(p\).

For a composite base, “not divisible by \(b\)” is the direct generic statement; pairwise coprimality with \(b\) is stronger and does not always follow merely from maximal \(b\)-power stripping.

This distinction is frozen into the revised definitions.

---

# 15. Multiplier / Vertical-Shield Relation

For

\[
A=c\,n!,
\]

ordinary residual reset behavior through \(n\) is unchanged.

The vertical depth changes.

For prime \(p\),

\[
\boxed{
v_p(c\,n!)
=
v_p(c)+v_p(n!).
}
\]

For generic base \(b\), the corresponding base-power depth should be derived from the quotient tower or from the prime valuations of \(b\).

This separates:

\[
\boxed{
\text{horizontal reset class}
\quad\text{from}\quad
\text{vertical multiplicity class}.
}
\]

Two anchors can be horizontally identical over the reset range while having different vertical shields.

---

# 16. Square-Multiple Subfamily

For

\[
A=c^2n!,
\]

and prime \(p\),

\[
v_p(A)
=
v_p(n!)
+
2v_p(c).
\]

Thus the multiplier contributes even valuation depth.

This motivates—but does not yet prove useful—the research observable

\[
v_p(A)\bmod2.
\]

Square multiples receive special research status, not special axiomatic status.

---

# 17. 5iBER Relations

Recommended typed relations:

\[
R_{\rm reset}(A,n)
\iff
\operatorname{FactorialReset}(A,n).
\]

\[
R_{\rm multiplier}(A,n,c)
\iff
A=c\,n!.
\]

\[
R_{\rm bracket}(P,n)
\iff
n!<P<(n+1)!.
\]

\[
R_{\rm reverse}(A,k,x)
\iff
x=A-k.
\]

\[
R_{\rm coordinate}(N,d,q,r)
\iff
q=\lfloor N/d\rfloor
\land
r=N\bmod d.
\]

\[
R_{\rm vertical}(N,b,e)
\iff
b^e\mid N
\land
b^{e+1}\nmid N.
\]

This places the reset, bracket, modular, and exponent states in 5iBER without renaming the current proof kernel.

---

# 18. Revised Lean Definition Set

Step 1 should introduce only definition-level objects:

```text
factorialAnchor
factorialMultipleAnchor
FactorialReset
FactorialBracket
lowerGap
upperGap
fullModularDomain
modularCoordinate
fullModularSignature
zeroResidualSupport
singularTerminalZero
reverseCosetPoint
quotientIter
residualAtDepth
VerticalShieldDepth
strippedCore
```

No `Nat.Prime` is required to define any of them.

This is important: prime classification is postponed to a proved bridge.

---

# 19. Step 1 Theorem Boundary

The following are **not** assumed by Step 1 and belong to later steps:

- every `d ≤ n` divides a factorial-reset anchor;
- reverse zero-support equivalence;
- bracket forward/reverse reconstruction;
- quotient reconstruction formulas;
- `STZ ↔ Nat.Prime`;
- valuation addition;
- quotient-depth ↔ base-power divisibility;
- derived prime generator equality;
- derived primorial equality;
- compatibility with the current CRT orbit.

Step 1 defines the objects needed to state these exactly.

---

# 20. Revised Step 1 Acceptance Criteria

- [x] General reset class replaces “only \(n!\)” as the main anchor notion.
- [x] Exact factorial remains available as canonical constructor.
- [x] Positive-anchor requirement excludes the degenerate anchor \(0\).
- [x] Factorial bracket is separated from reset-anchor membership.
- [x] Lower and upper gaps are explicit.
- [x] Reverse coset is generalized to arbitrary reset anchors.
- [x] Quotient/residual remains primitive.
- [x] Vertical exponent is derived from quotient/residual structure.
- [x] Historical “modulo-1 field” is preserved only as an exponent-storage convention.
- [x] Generic base-power depth and prime \(p\)-adic valuation are distinguished.
- [x] Generic stripping is distinguished from the stronger prime-coprime result.
- [x] Existing primorial / CRT / FiberSpace definitions remain downstream.
- [x] Square multiples are marked as a research subfamily rather than assumed to have special proof power.
- [ ] Compile the candidate Lean definitions against the current Third Run / FiberSpace kernel.
- [ ] Resolve any namespace collision found only in files outside the indexed checkpoint.

---

# 21. Step 2 Entry Point

Once the definition file compiles, Step 2 begins with the most general reset lemma:

\[
\boxed{
\operatorname{FactorialReset}(A,n)
\land
1\le d\le n
\Rightarrow
d\mid A.
}
\]

From this derive:

\[
A\bmod d=0,
\]

\[
(A-k)\bmod d=(-k)\bmod d,
\]

and

\[
d\mid(A-k)\iff d\mid k.
\]

Only after that should the factorial-bracket forward/reverse reconstruction be added.

---

# 22. Revised Working Principle

\[
\boxed{
\text{Factorial reset class}
+
\text{primitive quotient/residual}
+
\text{derived vertical depth}
}
\]

is now the foundational research state.

The primorial is a downstream arithmetic object to be bridged into—not the object required to create the reset layer in the first place.
