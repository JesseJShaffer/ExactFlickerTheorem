# 5UP / MUR Factorial Anchor Research — Step 1 Definition Audit

**Date:** 2026-09-22  
**Status:** STEP 1 — definition freeze / compatibility audit  
**Proof status:** Definitions only. No new theorem is claimed here.

## A. Existing project objects that remain authoritative

### A.1 `primeGenerators`
The current kernel uses a prime-filtered generator set of the form

```lean
def primeGenerators (N_max : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt (2 * N_max))).filter Nat.Prime
```

This remains unchanged during the factorial-anchor experiment.

### A.2 CRT period and anchor family
The current FiberSpace/5UP CRT layer defines

```lean
noncomputable def crtOrbitPeriod (primes : Finset ℕ) : ℕ :=
  ∏ p ∈ primes, p

noncomputable def crtAnchorFamily (primes : Finset ℕ) : Finset ℕ :=
  Finset.range (crtOrbitPeriod primes)
```

The factorial research layer must not redefine these names. Its purpose is to test whether a prime-free anchor can precede this prime-indexed CRT layer.

### A.3 Full modular signature
Retain the canonical quotient/residual coordinate

\[
C(N,d)=\left(\left\lfloor\frac Nd\right\rfloor,\;N\bmod d\right),
\qquad 2\le d\le N.
\]

The full modular signature is the divisor/modulus-indexed family of these coordinates for `d = 2,...,N`.

The quotient field is retained. The residual field is retained. Modulo 1 is not redefined.

### A.4 5iBER role
5UP remains the project umbrella.  
5iBER remains **5UP Indexed Bundle of Embedded Relations**.

The factorial-anchor construction is a candidate new typed relation/state family inside 5iBER. It is not a rename or replacement of FiberSpace, MUR, OMC, or the current Lean proof spine.

---

# B. New definitions frozen for the factorial-anchor branch

## B.1 Factorial anchor

\[
F(n):=n!.
\]

Lean candidate name:

```lean
factorialAnchor
```

Interpretation: a prime-independent common modular reset candidate.

---

## B.2 Full modular domain

\[
D(N):=\{d\in\mathbb N:2\le d\le N\}.
\]

Lean candidate name:

```lean
fullModularDomain
```

Use `d` as the modulus index. Existing Python material sometimes calls this field `divisor`; mathematically it becomes an actual divisor only when the residual is zero.

---

## B.3 Modular coordinate

\[
C(N,d):=(N/d,\;N\bmod d).
\]

Lean candidate name:

```lean
modularCoordinate
```

This is the atomic quotient/residual state.

---

## B.4 Full modular signature

Treat the signature as an indexed state map, not merely an untyped bag of points:

\[
S_N:d\mapsto C(N,d),
\qquad d\in D(N).
\]

Lean candidate name:

```lean
fullModularSignature
```

The domain is carried separately by `fullModularDomain`.

This representation aligns naturally with 5iBER because the modulus index remains explicit.

---

## B.5 Zero-residual support

\[
Z_0(N):=
\{d\in D(N):N\bmod d=0\}.
\]

Lean candidate name:

```lean
zeroResidualSupport
```

Do **not** name this `Z`, because the historical kernel already uses `Z_inv` terminology.

For `d ∈ Z_0(N)`, `d` is an actual divisor of `N`.

---

## B.6 Singular terminal zero

\[
\operatorname{STZ}(N)
:\iff
Z_0(N)=\{N\}.
\]

Lean candidate name:

```lean
singularTerminalZero
```

This means the terminal modulus `d=N` is the only zero-residual location.

Separately, the terminal coordinate is

\[
C(N,N)=(1,0).
\]

Therefore the phrase **singular `(1,0)` signature** is shorthand for two facts:

1. the terminal coordinate at `d=N` is `(1,0)`;
2. there are no earlier zero-residual coordinates.

The proof `singularTerminalZero N ↔ Nat.Prime N` is **Step 3**, not assumed in Step 1.

---

## B.7 Reverse factorial coset point

For `k ≤ n`,

\[
X_n(k):=n!-k.
\]

Lean candidate name:

```lean
reverseCosetPoint
```

This is the point reached by moving backward `k` units from the factorial anchor.

---

## B.8 Reverse factorial residual

For an active modulus `d`,

\[
R^-_{n,k}(d):=(n!-k)\bmod d.
\]

Lean candidate name:

```lean
reverseFactorialResidual
```

The Step 2 theorem target is

\[
R^-_{n,k}(d)=0
\iff
k\bmod d=0
\]

under the appropriate bounds.

---

## B.9 Anchor pullback coordinate

For an anchor `A` and reverse point `x ≤ A`, define

\[
\operatorname{Pull}_A(x,d)
=
C(A-x,d)
=
\left(
\left\lfloor\frac{A-x}{d}\right\rfloor,
(A-x)\bmod d
\right).
\]

Lean candidate name:

```lean
anchorPullbackCoordinate
```

For the factorial case `A=n!` and `x=n!-k`, this reconstructs the **actual full modular coordinate of `k`**.

---

# C. Critical distinction: reverse point vs reconstructed signature

The full modular signature of the ambient reverse point `n!-k` is **not** the same object as the full modular signature of `k`.

In particular, at modulus `d=k`,

\[
(n!-k)\bmod k=0
\]

when `k≤n`, but its quotient there is

\[
\frac{n!-k}{k},
\]

not generally `1`.

Therefore the reverse point does **not** itself carry coordinate `(1,0)` at `d=k`.

What is preserved by reverse translation from a factorial anchor is the **zero-residual/divisor support**:

\[
d\mid(n!-k)
\iff
d\mid k
\]

for the relevant moduli.

The terminal `(1,0)` belongs to the reconstructed signature of `k`, obtained by pulling the displacement back from the anchor.

This distinction is now frozen for the research branch.

---

# D. Proposed 5iBER typing

A factorial-anchor research state can be represented schematically as

\[
(n,k,d)
\longmapsto
\big(
F(n),
X_n(k),
C(k,d),
R^-_{n,k}(d)
\big).
\]

Candidate relations:

\[
R_{\rm reverse}(n,k,x)
\iff
x=F(n)-k,
\]

\[
R_{\rm zero}(N,d)
\iff
d\in D(N)\land N\bmod d=0,
\]

\[
R_{\rm pullback}(A,x,d,c)
\iff
c=C(A-x,d).
\]

These are research-layer relations. They do not alter the existing physical variables `E`, `M`, `R`, `p`, `q`, or `P_z`.

---

# E. Naming / collision decisions

| Concept | Frozen candidate name | Reason |
|---|---|---|
| factorial anchor | `factorialAnchor` | direct, no existing collision found |
| modular index domain | `fullModularDomain` | keeps index explicit |
| quotient/residual point | `modularCoordinate` | matches existing signature semantics |
| full signature | `fullModularSignature` | matches existing Python terminology |
| zero-support | `zeroResidualSupport` | avoids collision with historical `Z_inv` |
| singular terminal zero | `singularTerminalZero` | says exactly what is required |
| reverse point | `reverseCosetPoint` | preserves reverse-coset language |
| reverse residual | `reverseFactorialResidual` | distinguishes residual from full signature |
| anchor pullback | `anchorPullbackCoordinate` | avoids falsely equating reverse-point signature with `S(k)` |

---

# F. Step 1 acceptance criteria

Step 1 is complete when:

- [x] quotient/residual signature notation is preserved;
- [x] modulo 1 is not repurposed;
- [x] current `primeGenerators` is not redefined;
- [x] current `crtOrbitPeriod` / `crtAnchorFamily` is not redefined;
- [x] 5UP / 5iBER / MUR / FiberSpace terminology remains normalized;
- [x] new names do not collide with the inspected current combined checkpoint;
- [x] reverse-point zero support is distinguished from reconstructed `(1,0)` signature;
- [ ] candidate Lean definition module is compiled in the user's current `FiberSpace-Sept20_v4` environment;
- [ ] any naming conflict present only in files not included in the inspected checkpoint is resolved before integration.

The two unchecked items are integration checks, not mathematical-definition gaps.
