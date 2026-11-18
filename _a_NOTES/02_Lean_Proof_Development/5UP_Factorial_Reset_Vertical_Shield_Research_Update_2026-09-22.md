# 5UP / MUR — Factorial Reset Classes, Factorial Brackets, and the Vertical Shield

**Ledger date:** 2026-09-22  
**Status:** Updated research architecture  
**Supersedes/extends:** `5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md` and the Step 1 definition audit  
**Purpose:** Generalize the factorial-anchor idea from a single anchor \(n!\) to the full reset class \(A=c\,n!\), preserve the existing primorial/FiberSpace machinery downstream, and add an exponent/valuation layer ("vertical shield") without redefining ordinary modulo arithmetic.

---

# 1. Updated Core Idea

The fundamental reset object is not only the factorial \(n!\), but any positive multiple of it:

\[
A=c\,n!,\qquad c\ge 1.
\]

Since every \(d\le n\) divides \(n!\),

\[
d\mid n! \Rightarrow d\mid c\,n!.
\]

Therefore every member of the reset class

\[
\boxed{
\mathcal A_n=\{A\in\mathbb N_{>0}:n!\mid A\}
}
\]

is a simultaneous zero-residual anchor for every modulus \(1\le d\le n\).

This gives the abstract reset predicate

\[
\boxed{
\operatorname{FactorialReset}(A,n)
:\iff
n!\mid A.
}
\]

The original factorial \(n!\) is the minimal member of this multiplicative class, but the proof-level reset statements can often be phrased for arbitrary \(A\in\mathcal A_n\).

---

# 2. Preserve the Existing Primorial Architecture

The current prime-indexed / CRT machinery should remain downstream.

Do **not** initially replace:

- `primeGenerators`
- `oddPrimeGenerators`
- `crtOrbitPeriod`
- `crtAnchorFamily`
- the FiberSpace physical telescope
- MUR / OMC stage accounting

Instead insert a new upstream adapter:

```text
prime-free arithmetic
        │
        ▼
factorial reset class A = c·n!
        │
        ├── horizontal modular reset layer
        │
        └── vertical valuation / exponent layer
        │
        ▼
forward / reverse coset reconstruction
        │
        ▼
derived modular/divisor signature
        │
        ▼
derived generator / prime bridge
        │
        ▼
existing primeGenerators / crtOrbitPeriod
        │
        ▼
existing FiberSpace / MUR machinery
```

The research objective is to reduce the amount of existing code that must be reworked.

---

# 3. Factorial Brackets Around a Primorial Target

For a target integer \(P\), especially a primorial already used by the existing code, choose the unique factorial bracket

\[
n!<P<(n+1)!
\]

when \(P\) is not itself factorial.

Define

\[
L:=n!,
\qquad
U:=(n+1)!,
\]

\[
\Delta:=P-L,
\qquad
R:=U-P.
\]

Then

\[
\boxed{
P=L+\Delta=U-R
}
\]

and

\[
\Delta+R=U-L=n\cdot n!.
\]

For every \(d\le n\),

\[
L\equiv U\equiv0\pmod d,
\]

so

\[
\boxed{
P\bmod d=\Delta\bmod d=(-R)\bmod d.
}
\]

This gives two exact descriptions of the same target:

- **forward set/coset reconstruction** from the lower factorial;
- **reverse coset reconstruction** from the upper factorial.

The two are linked by

\[
\boxed{
\Delta\equiv-R\pmod d
}
\qquad(d\le n).
\]

This is an exact consistency relation, not an approximation.

---

# 4. Full Quotient/Residual Reconstruction

Retain the canonical modular coordinate

\[
C(N,d)
=
\left(
\left\lfloor\frac Nd\right\rfloor,
N\bmod d
\right).
\]

## 4.1 Lower-factorial reconstruction

For \(d\le n\),

\[
L=q_Ld,
\qquad
\Delta=q_\Delta d+r_\Delta.
\]

Therefore

\[
P=L+\Delta
\]

has

\[
\boxed{
C(P,d)
=
\left(
q_L+q_\Delta,
r_\Delta
\right).
}
\]

Equivalently,

\[
\boxed{
C(P,d)
=
\left(
\frac{n!}{d}
+
\left\lfloor\frac{\Delta}{d}\right\rfloor,
\Delta\bmod d
\right).
}
\]

## 4.2 Upper-factorial reverse reconstruction

Write

\[
U=q_Ud,
\qquad
R=q_Rd+r_R.
\]

Then

\[
P=U-R.
\]

Hence

\[
C(P,d)=
\begin{cases}
(q_U-q_R,\;0),&r_R=0,\\[2mm]
(q_U-q_R-1,\;d-r_R),&r_R>0.
\end{cases}
\]

So the same quotient/residual coordinate can be reconstructed independently from either side of the factorial bracket.

Target theorem:

\[
\boxed{
C_{\mathrm{forward}}(P,d)
=
C(P,d)
=
C_{\mathrm{reverse}}(P,d).
}
\]

---

# 5. Generalized Reset Anchors

The bracket need not use only the raw factorials.

If

\[
A=c\,n!,
\]

then for every \(d\le n\),

\[
A\bmod d=0.
\]

Thus for a reverse displacement \(k\),

\[
A-k\equiv-k\pmod d.
\]

Therefore

\[
\boxed{
d\mid(A-k)\iff d\mid k
}
\]

for all active \(d\le n\).

This suggests replacing the earlier narrow definition

```lean
factorialAnchor n := n.factorial
```

with a more general predicate:

```lean
def FactorialReset (A n : ℕ) : Prop :=
  n.factorial ∣ A
```

The exact factorial remains a canonical constructor, while theorems about zero-reset behavior can be stated against `FactorialReset A n`.

---

# 6. The Vertical Shield

Ordinary modular residuals tell us whether a modulus divides a number.

For a prime \(p\),

\[
N\bmod p=0
\]

detects divisibility by \(p\), but does not tell us how many copies of \(p\) divide \(N\).

The vertical shield stores the prime-power depth

\[
\boxed{
E_p(N):=v_p(N),
}
\]

where \(v_p(N)\) is the largest exponent \(e\) such that

\[
p^e\mid N.
\]

Thus the horizontal and vertical layers are:

\[
\boxed{
\text{horizontal: }N\bmod p
\qquad
\text{vertical: }v_p(N).
}
\]

At a zero residual, the vertical layer measures the **depth of the zero**.

---

# 7. Factorial Valuation Structure

For prime \(p\),

\[
v_p(n!)
=
\sum_{j\ge1}
\left\lfloor\frac{n}{p^j}\right\rfloor.
\]

For a generalized reset anchor

\[
A=c\,n!,
\]

the valuation adds:

\[
\boxed{
v_p(A)
=
v_p(c)+v_p(n!).
}
\]

Therefore multiplying by an additional factor changes the vertical shield while preserving the ordinary reset property through \(n\).

Example:

\[
v_2(20!)
=
10+5+2+1
=
18.
\]

Hence

\[
v_2(2\cdot20!)=19,
\]

and

\[
v_2(4\cdot20!)=20.
\]

All of

\[
20!,
\quad
2\cdot20!,
\quad
4\cdot20!,
\quad
c\cdot20!
\]

remain zero-residual reset anchors for every modulus \(d\le20\), while their vertical \(2\)-depths differ.

---

# 8. Prime-Power Stripping

To remove the complete \(p\)-power component from \(N\), define

\[
\boxed{
\operatorname{strip}_p(N)
=
\frac{N}{p^{v_p(N)}}.
}
\]

Then

\[
\boxed{
\gcd(\operatorname{strip}_p(N),p)=1.
}
\]

For example,

\[
v_2(20!)=18,
\]

so

\[
\operatorname{strip}_2(20!)
=
\frac{20!}{2^{18}}
\]

is odd.

For

\[
2\cdot20!,
\]

\[
v_2(2\cdot20!)=19,
\]

and therefore

\[
\operatorname{strip}_2(2\cdot20!)
=
\frac{2\cdot20!}{2^{19}}
=
\frac{20!}{2^{18}}.
\]

This is the exact arithmetic interpretation of “exponentiating the power out.”

---

# 9. Special Role of Square Multiples

If

\[
A=c^2n!,
\]

then

\[
\boxed{
v_p(A)=v_p(n!)+2v_p(c).
}
\]

Thus every affected valuation changes by an even amount.

This suggests a parity-sensitive vertical observable

\[
v_p(A)\bmod2.
\]

A square multiplier preserves valuation parity relative to the underlying factorial.

Research questions:

1. Does valuation parity define a useful invariant in the existing vertical-shield geometry?
2. Can square multipliers be used to move anchors while preserving a desired parity class?
3. Can prime-power stripping followed by horizontal modular analysis expose a useful coprime layer?
4. Can the square-multiple family simplify reverse-coset reconstruction or CRT projection?

No proof role is claimed yet; this is a targeted research branch.

---

# 10. “Modulo-1 Field” Terminology

The existing research conversation has used the phrase **“modulo-1 field”** as a location/slot in the 5UP representation.

This must not be interpreted as redefining literal modulo arithmetic.

Mathematically,

\[
N\bmod1=0
\]

for every integer \(N\).

Therefore the updated convention is:

> The historical “modulo-1 field” may be used as an **auxiliary storage slot for exponent / valuation metadata**, but its contents are not a remainder modulo \(1\).

Recommended normalized name in new code/documents:

- `verticalExponent`
- `valuationShield`
- `exponentField`

rather than a theorem-level name implying a nonstandard modulo-1 operation.

This preserves the user's intended representation while keeping the arithmetic semantics standard.

---

# 11. Updated 5iBER Interpretation

A generalized reset state may be typed as

\[
(A,n,c,k,d,p)
\]

with relations such as

\[
R_{\rm factorialReset}(A,n)
\iff
n!\mid A,
\]

\[
R_{\rm multiplier}(A,n,c)
\iff
A=c\,n!,
\]

\[
R_{\rm reverse}(A,k,x)
\iff
x=A-k,
\]

\[
R_{\rm residual}(N,d,r)
\iff
r=N\bmod d,
\]

\[
R_{\rm valuation}(N,p,e)
\iff
e=v_p(N),
\]

\[
R_{\rm strip}(N,p,s)
\iff
s=N/p^{v_p(N)}.
\]

This gives a clean 5iBER separation:

- quotient/residual state;
- reset-anchor state;
- reverse-coset state;
- valuation/vertical-shield state;
- stripped coprime state;
- derived prime-generator state.

---

# 12. Revised Lean Module Path

Recommended sequence:

1. `FactorialReset.lean`
   - `FactorialReset A n := n.factorial ∣ A`
   - exact factorial constructor
   - multiples preserve reset

2. `FactorialBracket.lean`
   - lower/upper factorial bounds
   - `lowerGap`
   - `upperGap`
   - forward/reverse target identities

3. `FactorialBracketSignature.lean`
   - quotient/residual reconstruction
   - forward/reverse equality

4. `FactorialReverseCoset.lean`
   - generalized `A-k` residual theorems under `FactorialReset`

5. `VerticalShield.lean`
   - prime valuations
   - valuation addition under multiplication
   - factorial valuation formula if needed

6. `PrimePowerStrip.lean`
   - remove \(p^{v_p(N)}\)
   - prove coprimality of stripped component

7. `SignaturePrimality.lean`
   - terminal `(1,0)`
   - singular-terminal-zero criterion

8. `DerivedPrimeGenerators.lean`

9. `FactorialPrimorialBridge.lean`

10. `AnchorSubstitutionAudit.lean`

Existing `crtOrbitPeriod` remains downstream.

---

# 13. Updated Theorem Targets

## Reset layer

\[
\operatorname{FactorialReset}(A,n)
\land d\le n
\Rightarrow
d\mid A.
\]

## Reverse layer

\[
\operatorname{FactorialReset}(A,n)
\land d\le n
\Rightarrow
(A-k)\bmod d=(-k)\bmod d.
\]

## Divisor-support layer

\[
\operatorname{FactorialReset}(A,n)
\land d\le n
\Rightarrow
[d\mid(A-k)\iff d\mid k].
\]

## Bracket layer

\[
P=L+\Delta=U-R.
\]

## Dual reconstruction

\[
C_{\rm forward}(P,d)
=
C_{\rm reverse}(P,d)
=
C(P,d).
\]

## Valuation layer

\[
v_p(c\,n!)=v_p(c)+v_p(n!).
\]

## Stripping layer

\[
\gcd\left(
\frac{N}{p^{v_p(N)}},
p
\right)=1.
\]

---

# 14. Immediate Research Tasks

1. Verify exact Mathlib API for factorial divisibility.
2. Verify exact Mathlib API for `padicValNat` / natural-number \(p\)-adic valuation.
3. Determine whether the pinned Lean version already contains Legendre's factorial valuation theorem.
4. Formalize `FactorialReset`.
5. Formalize `FactorialBracket`.
6. Prove lower and upper quotient/residual reconstruction.
7. Generalize reverse-coset zero-support from `n!` to arbitrary multiples of `n!`.
8. Formalize the vertical-shield state independently of the ordinary residual.
9. Test square-multiple valuation parity computationally.
10. Build the adapter theorem from the derived factorial/reset layer into the existing `crtOrbitPeriod` interface.
11. Do not modify the current FiberSpace proof spine until the adapter theorem is compiled.

---

# 15. Updated Architectural Summary

The new candidate architecture is

\[
\boxed{
\text{integer arithmetic}
\rightarrow
\operatorname{FactorialReset}(A,n)
\rightarrow
\begin{cases}
\text{horizontal quotient/residual layer}\\
\text{vertical valuation shield}
\end{cases}
\rightarrow
\text{forward/reverse coset reconstruction}
\rightarrow
\text{prime/divisor signature}
\rightarrow
\text{derived prime generators}
\rightarrow
\text{existing primorial / CRT period}
\rightarrow
\text{FiberSpace / MUR}
}
\]

The main conceptual upgrade is:

> **The factorial is not the only reset anchor. Every multiple of the factorial is a valid common reset through the factorial cutoff, and the multiplier is visible in the vertical valuation layer even when the ordinary residual layer remains identically zero.**
