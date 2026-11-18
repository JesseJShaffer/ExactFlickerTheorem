# 5UP / MUR / 5iBER Checkpoint
## MUR Zero-Fiber Set Bridge, Arbitrary Anchors, and Exact Countercase Formulation

**Date:** 2026-09-26  
**Authoritative Lean kernel:** `FiberSpace-Sept25_V2`  
**Research status:** active intermediary checkpoint  
**Proof policy:** exact arithmetic and set identities first; no `sorry`, no proof-closing `decide` / `native_decide`, no project-added axioms.

---

# 1. New research direction

The working idea is to generalize MUR from:

> match two prime endpoints

to:

> match the reflected **zero-modulo obstruction sets** on both endpoints, then characterize the uncovered set exactly.

For a fixed even target

\[
E=2M,
\]

take a lower candidate \(x\) with reflected complement

\[
E-x.
\]

For each prime modulus \(q\), the two basic zero conditions are:

\[
x\equiv 0\pmod q
\]

and

\[
x\equiv E\pmod q.
\]

The second condition is exactly:

\[
q\mid(E-x).
\]

Thus the MUR reflection acts on the modular pair:

\[
\boxed{0 \longleftrightarrow E\bmod q}.
\]

When \(q\mid E\), the two forbidden classes coincide.  
When \(q\nmid E\), they are two distinct reflected modular classes.

This gives a natural set-theoretic version of MUR.

---

# 2. Source-prime formulation

A particularly clean version is to use the horizontal processions to identify lower primes first.

Define:

\[
C_E=\{p:2\le p\le M,\ p\text{ prime}\}.
\]

For each relevant prime divisor candidate \(q\), define the reflected upper zero fiber:

\[
B_{E,q}
=
\{p\in C_E:
p\bmod q=E\bmod q\}.
\]

Equivalently:

\[
p\in B_{E,q}
\iff
q\mid(E-p).
\]

Let

\[
D_E=
\{q:q\text{ prime},\ q^2\le E\}.
\]

Define the survivor set:

\[
S_E
=
C_E\setminus\bigcup_{q\in D_E}B_{E,q}.
\]

For \(E=2M\ge 6\), the intended exact theorem is:

\[
\boxed{
p\in S_E
\iff
p\text{ prime and }E-p\text{ prime}
}
\]

for \(p\in[2,M]\).

Therefore:

\[
\boxed{
\text{Goldbach at }E
\iff
S_E\ne\varnothing
}
\]

and:

\[
\boxed{
\text{countercase at }E
\iff
C_E=\bigcup_{q\in D_E}B_{E,q}.
}
\]

This gives an exact true/false certificate at every fixed even target.

---

# 3. Proper-zero version on the full physical space

If we begin from all odd physical candidates instead of lower primes only, the endpoint exception must be preserved.

For each prime \(q\), define:

\[
L_q(E)
=
\{x:q^2\le x,\ q\mid x\},
\]

\[
U_q(E)
=
\{x:q^2\le E-x,\ q\mid(E-x)\}.
\]

Then:

\[
Z_q(E)=L_q(E)\cup U_q(E)
\]

is the proper paired zero fiber.

The square conditions ensure that a prime endpoint equal to its own modulus is not incorrectly classified as composite merely because \(q\mid q\).

This version aligns directly with existing paired-obstruction and first-owner machinery.

---

# 4. Arbitrary-anchor reconstruction

For any positive modulus \(d\), define the complete quotient-remainder coordinate:

\[
C_d(A)
=
(Q_d(A),r_d(A))
=
\left(\left\lfloor\frac Ad\right\rfloor,A\bmod d\right).
\]

The reconstruction identity is:

\[
\boxed{
A=d\,Q_d(A)+r_d(A).
}
\]

A single complete coordinate \((d,Q,r)\) determines \(A\), and therefore determines the entire modular signature of \(A\).

Example:

\[
(Q_5,r_5)=(5,3)
\]

forces:

\[
A=5\cdot5+3=28.
\]

Therefore:

\[
(Q_6,r_6)=(4,4),
\qquad
(Q_7,r_7)=(4,0).
\]

A remainder alone does **not** determine the number; the complete \(Q,r\) coordinate does.

---

# 5. General-anchor wave transport

Write:

\[
x=kA+t.
\]

For modulus \(d\),

\[
A=dQ_d(A)+r_d(A).
\]

Therefore:

\[
x
=
kdQ_d(A)+kr_d(A)+t,
\]

so:

\[
\boxed{
x\bmod d
=
(k\,r_d(A)+t)\bmod d.
}
\]

Hence the reflected upper zero condition becomes:

\[
\boxed{
x\in B_{E,d}
\iff
(k\,r_d(A)+t)\bmod d
=
E\bmod d.
}
\]

This shows that an anchor does **not** need to be factorial or primorial.

Any number whose modular signature is known can serve as an anchor.

The difference is:

- a factorial/primorial anchor has many zero phases;
- a general anchor has a known nonzero phase vector.

Across repeated anchor blocks, the phase for modulus \(d\) advances by:

\[
r_d(A)=A\bmod d.
\]

The block phase returns after:

\[
\boxed{
\frac d{\gcd(A,d)}
}
\]

blocks.

For a finite modulus set \(D\), the complete phase vector repeats after:

\[
\boxed{
H_D(A)
=
\operatorname{lcm}_{d\in D}
\frac d{\gcd(A,d)}.
}
\]

Thus the modular wave structure is periodic for every finite family of moduli.

---

# 6. Factorial anchors as zero-phase special cases

For \(A=n!\) and every \(d\le n\),

\[
A\bmod d=0.
\]

The exact coordinate is:

\[
\boxed{
C_d(n!)
=
\left(\frac{n!}{d},0\right).
}
\]

Therefore:

\[
(k\,n!+t)\bmod d=t\bmod d
\]

for all \(d\le n\).

This is the exact reason the supported modular wave repeats identically from:

\[
n!\to2n!\to3n!\to\cdots.
\]

The quotient coordinates continue to increase; it is the residue pattern that repeats.

For a finite divisor family, factorial anchors give a common zero-phase anchor.

There is no natural-number object corresponding to a literal \(\infty!\); the rigorous replacement is the directed family of finite factorial anchors.

---

# 7. Reverse reflection

For a known anchor \(A\), reverse displacement satisfies:

\[
A-t\equiv A+(-t)\pmod d.
\]

For Goldbach reflection:

\[
x\longmapsto E-x,
\]

the residue relation is:

\[
\boxed{
r_d(E-x)
\equiv
r_d(E)-r_d(x)
\pmod d.
}
\]

Thus the forward and reflected horizontal processions are algebraically coupled.

This is a direct set-theoretic formulation of the MUR mirror.

---

# 8. Exponential rays

For:

\[
x=kB^e+a,
\qquad e\ge1,
\]

if \(q\mid B\), then:

\[
B^e\equiv0\pmod q,
\]

so:

\[
\boxed{
x\bmod q=a\bmod q.
}
\]

Thus for base primes dividing \(B\), the zero-fiber condition is fixed by the residue \(a\):

\[
a\bmod q=0
\]

or:

\[
a\bmod q=E\bmod q.
\]

A paired-safe residue avoids both.

For \(q\nmid B\), the exponent phase:

\[
B^e\bmod q
\]

moves through a finite multiplicative orbit.

Therefore the same zero fiber can be expressed in:

1. direct integer coordinates;
2. arbitrary-anchor \(Q,r\) coordinates;
3. exponential-ray phase coordinates.

This gives three exact representations of the same obstruction sets.

---

# 9. First-owner refinement

Raw zero fibers overlap.

If a complement has several prime divisors, then the source prime belongs to several raw zero fibers.

MUR already contains the correct canonical disjointification: **first ownership**.

Define the owner fiber:

\[
O_{E,q}
=
\{p\in C_E:
\minFac(E-p)=q\}.
\]

Then the owner fibers are disjoint.

The exact intended partition is:

\[
\boxed{
C_E
=
S_E
\;\dot\cup\;
\coprod_q O_{E,q}.
}
\]

Hence:

\[
\boxed{
|C_E|
=
|S_E|
+
\sum_q|O_{E,q}|.
}
\]

Countercase:

\[
S_E=\varnothing
\]

gives:

\[
\boxed{
|C_E|
=
\sum_q|O_{E,q}|.
}
\]

Goldbach:

\[
S_E\ne\varnothing
\]

gives strict nonsaturation of the owner partition.

This converts the overlapping zero-fiber cover into an exact MUR ownership ledger.

---

# 10. Depth-four tail structure now available

`FiberSpace-Sept25_V2` now includes the compiled:

```text
AntiShieldTailDepthFourCore.lean
```

The exact cube-cutoff condition is:

\[
\boxed{
2M<(N+1)^3.
}
\]

Every tail factor is \(>N\), hence at least \(N+1\).

If three tail factors divided one endpoint, then:

\[
(N+1)^3
\le
pqr
\le
x
\le
2M,
\]

contradicting the cube cutoff.

Therefore each physical endpoint is triple-free with respect to tail factors.

This is the arithmetic source of:

\[
\text{at most two distinct tail factors per endpoint}.
\]

For a reflected pair, the target multiplicity bound becomes:

\[
\boxed{
m(x)\le4.
}
\]

---

# 11. Exact Bonferroni target

V2 also contains the audited finite Bonferroni API.

If every physical candidate has zero-fiber multiplicity at most four, then every fifth-order incidence vanishes:

\[
\binom{m(x)}5=0.
\]

Therefore the zero-fiber union admits an exact terminating inclusion-exclusion formula:

\[
\boxed{
\left|
\bigcup_q B_{E,q}
\right|
=
T_1-T_2+T_3-T_4.
}
\]

This is stronger than a first-moment union bound.

The intended countercase equation becomes:

\[
\boxed{
|C_E|
=
T_1-T_2+T_3-T_4.
}
\]

The Goldbach branch becomes:

\[
\boxed{
T_1-T_2+T_3-T_4
<
|C_E|.
}
\]

This is the current strongest exact set-theoretic target.

---

# 12. Current V2 kernel context

`FiberSpace-Sept25_V2` is now authoritative.

Its target list includes, among others:

```text
AntiShieldNestedAnchorCounterPhase
AntiShieldTailDepthFourCore
AntiShieldCountercaseRayReduction
AntiShieldCountercaseRayPopulation
AntiShieldCountercaseRayOwnerStructure
AntiShieldCountercaseRayInjection
AntiShieldCountercaseTailSlot
AntiShieldCountercaseTailCapacity
AntiShieldCountercasePhaseCompatibility
AntiShieldCountercaseImpossible
UnitModularJointOwnerCofactorGap
LPFFiniteBonferroni
LPFBonferroniIntersectionSums
LPFPhysicalBonferroni
ModularSignatureDirectArithmetic_v3
ModularSignatureCrossFieldArithmetic_v2
AnchoredPhaseTranslation
FactorialPrimorialPhaseCompatibility
AffineExponentPeriodicity
AffineExponentOrder
```

Therefore the new work should reuse these interfaces rather than reproduce them.

---

# 13. New Lean path

## Module 1 — `MURZeroFiberPhysicalSets.lean`

Define:

```text
lowerPrimeCandidates
activePrimeDivisors
upperZeroFiber
zeroFiberBlocked
zeroFiberSurvivors
```

First target theorem:

\[
p\in zeroFiberSurvivors(M)
\iff
p\in lowerPrimeCandidates(M)
\land
Prime(2M-p).
\]

Then prove:

\[
zeroFiberSurvivors(M).Nonempty
\iff
goldbachSet(M).Nonempty.
\]

Also prove the exact countercase cover:

\[
zeroFiberSurvivors(M)=\varnothing
\iff
lowerPrimeCandidates(M)
=
\bigcup_q upperZeroFiber(M,q).
\]

---

## Module 2 — `MURZeroFiberOwnerPartition.lean`

Replace overlapping zero fibers by first-owner cells.

Targets:

```text
ownerZeroFiber
ownerZeroFiber_disjoint
ownerZeroFiber_union_eq_blocked
source_eq_survivor_disjointUnion_owner
```

Cardinality identity:

\[
|C_E|
=
|S_E|
+
\sum_q|O_{E,q}|.
\]

---

## Module 3 — `MURZeroFiberAnchorPhase.lean`

Prove the arbitrary-anchor membership identity:

\[
kA+t\in B_{E,q}
\iff
(k(A\bmod q)+t)\bmod q
=
E\bmod q.
\]

Add:

- factorial zero-phase specialization;
- primorial specialization;
- arbitrary known-signature specialization;
- reverse/reflected phase form.

---

## Module 4 — `MURZeroFiberExponentPhase.lean`

Translate the same zero-fiber membership to:

\[
kB^e+a.
\]

Split:

- \(q\mid B\): constant residue phase;
- \(q\nmid B\): finite exponent orbit.

Use the existing exponent-order and periodicity modules.

---

## Module 5 — `MURZeroFiberDepthFour.lean`

Bridge concrete zero-fiber multiplicity to:

```text
AntiShieldTailDepthFourCore
```

Targets:

\[
leftTailFiber.card\le2,
\]

\[
rightTailFiber.card\le2,
\]

\[
pairedTailFiber.card\le4.
\]

---

## Module 6 — `MURZeroFiberExactBonferroni.lean`

Use:

```text
LPFFiniteBonferroni
LPFBonferroniIntersectionSums
```

to prove fifth-order terms vanish and obtain:

\[
\left|\bigcup B_{E,q}\right|
=
T_1-T_2+T_3-T_4.
\]

---

## Module 7 — `MURZeroFiberCountercase.lean`

Assume exact saturation:

\[
C_E=\bigcup_qB_{E,q}.
\]

Translate it simultaneously into:

- first-owner cells;
- arbitrary-anchor phases;
- exponential phases;
- exact order-four intersection counts.

The resulting theorem should characterize the full Goldbach countercase as an exact finite modular state.

From there the proof may proceed by:

- demonstrating nonsaturation;
- showing an impossible owner/phase configuration;
- obtaining a naturally arising strict capacity result;
- or producing a formal counterexample certificate if one exists.

No branch is presupposed.

---

# 14. Immediate next action

Begin with:

```text
MURZeroFiberPhysicalSets.lean
```

and use the existing V2 physical definitions rather than introducing a disconnected Goldbach representation.

The first checkpoint should compile the equivalence:

\[
\boxed{
p\in S_E
\iff
p\text{ is a lower source prime and }2M-p\text{ is prime}.
}
\]

Once this compiles, the true/false set branches are formally established and the owner/anchor/exponent layers can be attached without ambiguity.

---

# 15. Epistemic status

## Already exact / established in current development

- complete \(Q,r\) reconstruction;
- arbitrary-anchor phase transport;
- factorial/primorial phase compatibility;
- nested QR rebasing;
- exponential phase transport;
- reflected endpoint obstruction machinery;
- first-owner decomposition machinery;
- primorial safe-ray machinery;
- tail cube-cutoff / triple-free core;
- finite Bonferroni infrastructure.

## Exact mathematics proposed here

- lower-prime zero-fiber cover;
- exact survivor iff prime-complement identity;
- exact countercase cover identity;
- first-owner disjointification of zero fibers;
- arbitrary-anchor zero-fiber membership equation;
- exact depth-four zero-fiber inclusion-exclusion.

## Open theorem

The remaining decisive uniform question is whether, for every \(M\ge3\),

\[
\left|\bigcup_qB_{2M,q}\right|
<
|C_{2M}|.
\]

Equivalently: can the exact structured zero-fiber system ever saturate the full lower-prime source set?

The new MUR zero-fiber formulation is designed so that either outcome is formally expressible.

---

**End checkpoint.**
