# 5UP / 5iBER — Exponential Modular Space Lean Outline

**Date:** 2026-09-22  
**Project:** 5UP / 5iBER / FiberSpace  
**Status:** Lean planning checkpoint  
**Research source:** “Hypothesize 5UP Space Structure” conversation and the Sept. 21–22 exponential modular-space / affine-scan checkpoints.

---

## 1. Architectural decision

The exponential/scale layer should **not** become a second arithmetic foundation.

The current model is:

```text
quotient/residual signature
        ↓
recursive quotient tower
        ↓
zero-residual depth
        ↓
derived scale/exponent coordinate
        ↓
5iBER relations to modular / owner / OMC / physical states
```

The quotient/residual state remains primitive 5UP information.

The exponent/scale coordinate remains useful as a separate research coordinate, but it is **derived from information already present in the quotient structure** rather than treated as an independent source of arithmetic information.

The active FiberSpace proof spine remains separate and unchanged:

```text
PairedFirstOwnerBridge                 [COMPILED]
        ↓
LPFPhysicalOwnerUnion                  [COMPILED]
        ↓
Generic finite Bonferroni
        ↓
LPFAffineCosetResidues
        ↓
LPFCRTCosetIntersections
        ↓
physical T4/T5 owner bounds
        ↓
OwnerRefinedGeometricBound
        ↓
D(M) < A(M)
```

The exponential/recursive-quotient branch should connect into this proof line only where it sharpens affine-coset, first-owner, or remainder analysis.

---

## 2. Canonical affine scale state

Use the canonical affine representation

\[
\boxed{N = M B^e + C}
\]

with conditions

\[
B>1,\qquad M>0,\qquad e>0,\qquad 0\le C<B,\qquad B\nmid M.
\]

The current affine scanner uses this same canonical rule.

### Important correction

For the pure-scale case \(C=0\),

\[
e=\max\{k:B^k\mid N\}.
\]

For the general affine case,

\[
N=MB^e+C,
\]

the correct carrier is

\[
\boxed{X=N-C=MB^e}.
\]

Therefore the exact depth is

\[
\boxed{
e=\max\{k:B^k\mid N-C\}.
}
\]

The recursive quotient theory should therefore operate on the affine carrier \(N-C\), or equivalently on the quotient after the initial residual \(C\) is separated.

---

# 3. Proposed Lean dependency lane

```text
AffineScaleCore
        ↓
RecursiveQuotientProcession
        ↓
ScaleDepthFromQuotients
        ↓
BasePowerScaleDepthEquiv
        ↓
AffinePrimeRegimes
        ↓
AffineExponentResidues
        ├───────────────┐
        ↓               ↓
FullModularQuotientBands
                        │
                        ▼
                 Scale5iBERBridge
                        │
                        ▼
              LPFAffineCosetResidues
                        │
                        ▼
              LPFCRTCosetIntersections
```

Recommended first compilation sequence:

1. `AffineScaleCore.lean`
2. `RecursiveQuotientProcession.lean`
3. `ScaleDepthFromQuotients.lean`
4. `BasePowerScaleDepthEquiv.lean`
5. `AffinePrimeRegimes.lean`
6. `AffineExponentResidues.lean`
7. `FullModularQuotientBands.lean`
8. `Scale5iBERBridge.lean`

---

# 4. Module 1 — `AffineScaleCore.lean`

## Purpose

Establish one canonical definition of the affine-scale state.

### Suggested definitions

```lean
namespace FiveUP

def affineValue (B M e C : ℕ) : ℕ :=
  M * B ^ e + C

def AffineScaleRel
    (N B e M C : ℕ) : Prop :=
  1 < B ∧
  0 < M ∧
  0 < e ∧
  C < B ∧
  ¬ B ∣ M ∧
  N = affineValue B M e C

def affineOffset (B N : ℕ) : ℕ :=
  N % B

def affineCarrier (B N : ℕ) : ℕ :=
  N - affineOffset B N
```

## Initial theorem targets

### `affineScaleRel_offset_eq`

\[
\boxed{C=N\bmod B}
\]

under `AffineScaleRel`.

### `affineScaleRel_carrier_eq`

\[
\boxed{N-C=MB^e}
\]

under the canonical hypotheses.

### `affineScaleRel_offset_unique`

For fixed \(N,B\), two canonical affine representations must have the same \(C\).

### Later uniqueness target

After scale-depth theory exists, prove the full canonical uniqueness of

\[
(M,e,C).
\]

---

# 5. Module 2 — `RecursiveQuotientProcession.lean`

## Purpose

Formalize the recursive quotient object already implicit in the Full Modular Signature.

### Suggested definitions

```lean
def quotientStep (B n : ℕ) : ℕ :=
  n / B

def quotientIter (B : ℕ) : ℕ → ℕ → ℕ
  | 0,     n => n
  | j + 1, n => quotientIter B j n / B

def quotientResidual (B j n : ℕ) : ℕ :=
  quotientIter B j n % B
```

Alternative implementation may use `Function.iterate` if it simplifies later theorem reuse.

## Main theorem

### `quotientIter_eq_div_pow`

For \(B>0\),

\[
\boxed{
Q_B^{(j)}(N)
=
\left\lfloor\frac{N}{B^j}\right\rfloor.
}
\]

This should be proved without introducing any scale/exponent semantics yet.

Useful supporting lemmas:

```text
quotientIter_zero
quotientIter_succ
quotientResidual_eq
quotientIter_monotone_depth
quotientIter_eventually_zero
```

---

# 6. Module 3 — `ScaleDepthFromQuotients.lean`

## Purpose

Describe base-power scale depth entirely through the quotient/residual procession.

### Suggested definitions

```lean
def ZeroResidualPrefix
    (B X k : ℕ) : Prop :=
  ∀ j < k, quotientResidual B j X = 0

def HasExactScaleDepth
    (B X e : ℕ) : Prop :=
  ZeroResidualPrefix B X e ∧
  quotientResidual B e X ≠ 0
```

## Important logical point

A single statement

\[
\left(\left\lfloor X/B^j\right\rfloor\bmod B\right)=0
\]

is not, by itself, equivalent to \(B^{j+1}\mid X\).

The correct statement uses the **entire zero prefix**:

\[
\boxed{
\left[
\forall j<k,\;
\left(\left\lfloor X/B^j\right\rfloor\bmod B\right)=0
\right]
\iff
B^k\mid X.
}
\]

That cumulative formulation should be used in Lean.

## Core theorem

### `mul_pow_hasExactScaleDepth`

If

\[
X=M B^e
\]

and

\[
B\nmid M,
\]

then

\[
\boxed{
\operatorname{HasExactScaleDepth}(B,X,e).
}
\]

### Affine specialization

### `affineScaleRel_hasExactScaleDepth`

\[
\boxed{
\operatorname{AffineScaleRel}(N,B,e,M,C)
\Rightarrow
\operatorname{HasExactScaleDepth}(B,N-C,e).
}
\]

---

# 7. Module 4 — `BasePowerScaleDepthEquiv.lean`

## Purpose

Prove that the vertical quotient-tower view and horizontal base-power divisibility view encode the same arithmetic state.

### Main theorem

### `zeroResidualPrefix_iff_pow_dvd`

\[
\boxed{
\operatorname{ZeroResidualPrefix}(B,X,k)
\iff
B^k\mid X.
}
\]

Expected hypotheses should explicitly handle \(B>1\) or at least \(B>0\), depending on which direction requires what.

### Exact-depth theorem

### `hasExactScaleDepth_iff`

\[
\boxed{
\operatorname{HasExactScaleDepth}(B,X,e)
\iff
B^e\mid X
\land
B^{e+1}\nmid X.
}
\]

This formally establishes:

```text
recursive quotient zero chain
        ⇕
base-power divisibility
        ⇕
canonical exponent depth
```

This is the central formal statement behind the observation that the exponential coordinate is already encoded in the quotient field.

---

# 8. Module 5 — `AffinePrimeRegimes.lean`

## Purpose

Formalize the three exact prime-action regimes now visible in the scanner output.

The original two-way distinction

```text
p | B       → locked
p ∤ B       → orbit
```

is incomplete.

The exact classification is:

\[
\boxed{
\begin{array}{lll}
p\mid B
&\Rightarrow&
\text{base-locked},\\[2mm]
p\nmid B\land p\mid M
&\Rightarrow&
\text{core-locked},\\[2mm]
p\nmid B\land p\nmid M
&\Rightarrow&
\text{exponent orbit}.
\end{array}}
\]

### Suggested datatype

```lean
inductive AffinePrimeRegime
  | baseLocked
  | coreLocked
  | exponentOrbit
```

### Suggested classifier

```lean
def affinePrimeRegime
    (B M p : ℕ) : AffinePrimeRegime :=
  if p ∣ B then
    .baseLocked
  else if p ∣ M then
    .coreLocked
  else
    .exponentOrbit
```

## Core theorems

### `affine_modEq_offset_of_dvd_base`

For \(e>0\),

\[
p\mid B
\Rightarrow
MB^e+C\equiv C\pmod p.
\]

### `affine_modEq_offset_of_dvd_core`

\[
p\mid M
\Rightarrow
MB^e+C\equiv C\pmod p.
\]

### `exponentOrbit_coprime_base`

For prime \(p\),

\[
p\nmid B
\Rightarrow
\gcd(B,p)=1.
\]

### `exponentOrbit_coprime_core`

For prime \(p\),

\[
p\nmid M
\Rightarrow
\gcd(M,p)=1.
\]

---

# 9. Module 6 — `AffineExponentResidues.lean`

## Purpose

Formalize the genuine exponent orbit only in the third regime:

\[
p\nmid BM.
\]

For prime \(p\),

\[
p\mid MB^e+C
\]

becomes in \(\mathbb Z/p\mathbb Z\)

\[
\boxed{
B^e=-CM^{-1}.
}
\]

For a paired target \(E\),

\[
p\mid E-(MB^e+C)
\]

is equivalent to

\[
MB^e+C\equiv E\pmod p,
\]

hence

\[
\boxed{
B^e=(E-C)M^{-1}.
}
\]

## Lean representation

Prefer `ZMod p` here rather than natural subtraction.

Possible theorem targets:

```text
source_obstructed_iff_pow_eq
complement_obstructed_iff_pow_eq
source_obstruction_periodic
complement_obstruction_periodic
```

Only after the basic orbit equivalence compiles should we introduce multiplicative-order statements.

### Later theorem

For a solvable orbit condition:

\[
\boxed{
e\equiv e_0
\pmod{\operatorname{ord}_p(B)}.
}
\]

This creates the exact **exponent-axis obstruction class**.

For several primes, intersections become generalized CRT constraints on the multiplicative-order moduli.

---

# 10. Module 7 — `FullModularQuotientBands.lean`

## Purpose

Formalize the second major structure from the conversation: exact quotient-band compression of the Full Modular Signature.

For

\[
F_N(m)=
\left(
\left\lfloor N/m\right\rfloor,
N\bmod m
\right),
\]

prove the canonical terminal anchor

\[
\boxed{F_N(N)=(1,0)}
\]

for \(N>0\).

### Suggested quotient-band definition

```lean
def quotientBand (N q : ℕ) : Finset ℕ :=
  Finset.Icc (N / (q + 1) + 1) (N / q)
```

with \(q>0\).

## Main characterization

\[
\boxed{
m\in\operatorname{quotientBand}(N,q)
\iff
\left\lfloor N/m\right\rfloor=q.
}
\]

## Cardinality

\[
\boxed{
|\operatorname{quotientBand}(N,q)|
=
\left\lfloor\frac Nq\right\rfloor
-
\left\lfloor\frac N{q+1}\right\rfloor.
}
\]

## Residual ramp

Within a quotient-\(q\) band,

\[
R=N-qm.
\]

Therefore adjacent descending moduli change the residual by exactly \(q\).

### Terminal band

For

\[
N/2<m\le N,
\]

\[
\boxed{
F_N(m)=(1,N-m).
}
\]

This gives an exact universal terminal alignment region.

---

# 11. Module 8 — `Scale5iBERBridge.lean`

## Purpose

Expose the scale/exponent state as a typed **derived relation**, not a new primitive procession.

### Conceptual relation

\[
\boxed{
R_{\rm scale}(N,B,e,M,C)
}
\]

means that the existing quotient/residual state encodes the canonical affine relation

\[
N=MB^e+C.
\]

Suggested Lean wrapper:

```lean
def ScaleRel
    (N B e M C : ℕ) : Prop :=
  AffineScaleRel N B e M C
```

The important content is supplied by bridge theorems to:

- recursive quotient depth;
- base-power divisibility;
- modular states;
- prime-action regime;
- OMC ownership;
- physical first ownership;
- affine coset states;
- LPF / inverse procession;
- Partition / 19UP research coordinates.

Avoid introducing an unnecessarily generic topological “fiber bundle” abstraction. Keep the implementation typed and theorem-facing.

---

# 12. Connection to the existing physical coset branch

The natural integration point is:

\[
\boxed{
\texttt{AffinePrimeRegimes}
+
\texttt{AffineExponentResidues}
\longrightarrow
\texttt{LPFAffineCosetResidues}.
}
\]

The current physical coset layer uses paired residues

\[
R\equiv\pm M\pmod p.
\]

An affine exponential family

\[
R_e=A B^e+C
\]

transforms the physical obstruction condition into:

\[
A B^e+C\equiv\pm M\pmod p.
\]

In the true exponent-orbit regime,

\[
\boxed{
B^e
\equiv
(\pm M-C)A^{-1}
\pmod p.
}
\]

For fixed \(e\),

\[
\boxed{
A
\equiv
(\pm M-C)B^{-e}
\pmod p.
}
\]

Thus there are two compatible exact overlap representations:

```text
physical residue-coset CRT intersections
                +
exponent-class CRT intersections
```

The second uses constraints such as

\[
e\equiv e_p
\pmod{\operatorname{ord}_p(B)}.
\]

This may later sharpen Bonferroni intersection counts or incomplete-block/remainder analysis.

---

# 13. Relation to the current primorial-lattice scans

The current research configuration uses:

\[
B=30=2\cdot3\cdot5
\]

and target stride

\[
L=2310=2\cdot3\cdot5\cdot7\cdot11.
\]

The target lattice therefore freezes early target phase while allowing higher-prime owner/exponent behavior to vary.

Current scanner settings include:

- canonical affine states;
- exponents \(1,2,3\);
- legal Goldbach raw offsets;
- prime-power modular signatures;
- exponent-sieve sidecars;
- OMC sidecars;
- endpoint-exception ledger.

The first completed scans show all three prime-action regimes:

```text
BASE LOCK
    p | B

CORE LOCK
    p ∤ B
    p | M

EXPONENT ORBIT
    p ∤ B*M
```

The Lean formalization should match these regimes exactly.

---

# 14. Immediate implementation order

## Phase A — arithmetic foundation

### A1. `AffineScaleCore.lean`
Goal:
- canonical affine relation;
- offset recovery;
- carrier identity.

### A2. `RecursiveQuotientProcession.lean`
Goal:
- recursive quotient definition;
- prove iteration equals division by \(B^j\).

### A3. `ScaleDepthFromQuotients.lean`
Goal:
- cumulative zero-residual prefix;
- exact scale depth for \(MB^e\);
- affine carrier specialization.

### A4. `BasePowerScaleDepthEquiv.lean`
Goal:
- zero-prefix iff \(B^k\mid X\);
- exact depth iff \(B^e\mid X\) and \(B^{e+1}\nmid X\).

At this point the central quotient-field discovery is fully formal.

## Phase B — modular action

### B1. `AffinePrimeRegimes.lean`
Goal:
- base-lock;
- core-lock;
- exponent-orbit classification.

### B2. `AffineExponentResidues.lean`
Goal:
- `ZMod` orbit equations;
- source/complement obstruction transport;
- multiplicative-order periodicity.

## Phase C — signature geometry

### C1. `FullModularQuotientBands.lean`
Goal:
- terminal `{1,0}`;
- exact quotient-band boundaries;
- band cardinality;
- residual ramp.

### C2. `Scale5iBERBridge.lean`
Goal:
- typed relation between derived scale state and other 5UP states.

## Phase D — proof integration

Integrate only proven, useful results into:

```text
LPFAffineCosetResidues
LPFCRTCosetIntersections
LPFPhysicalOwnerBonferroni
OwnerRefinedGeometricBound
```

---

# 15. Proof-development rules for this lane

Maintain the project constraints:

- no `sorry`;
- no `admit`;
- no project-added mathematical axioms;
- no `native_decide`;
- no theorem-closing `by decide`;
- preserve physical endpoint semantics;
- use exact Nat/Int/ZMod identities before introducing analytic estimates;
- keep experimental scan evidence separate from theorem status;
- use scanner results for theorem discovery, not proof substitution;
- `#print axioms` on major bridge theorems;
- preserve SHA-256/source/build provenance for compiled checkpoints.

---

# 16. Current theorem-discovery questions

1. Can recursive quotient depth be proved equivalent to base-power divisibility with a minimal theorem stack?
2. Can the canonical affine tuple \((M,e,C)\) be proved unique under \(C<B\) and \(B\nmid M\)?
3. Can base-lock and core-lock be unified as one theorem involving \(p\mid MB\), while retaining the three-way research classification?
4. Can exponent obstruction classes be represented without choosing a discrete logarithm witness until needed?
5. Can pairwise/higher exponent-class intersections be expressed as exact CRT compatibility statements on `ord_p(B)`?
6. Can that exponent-overlap representation sharpen the physical Bonferroni intersection terms?
7. Can quotient-band geometry provide exact remainder control when the physical interval cuts an affine/CRT block?
8. Which parts should remain research-only versus proof-critical?

---

# 17. Working principle

\[
\boxed{
\text{The exponential coordinate is not external to 5UP modular space.}
}
\]

It is an exact derived coordinate recoverable from the recursive quotient/residual structure.

For the affine family,

\[
\boxed{
N=MB^e+C,
\qquad
N-C=MB^e,
}
\]

the canonical exponent \(e\) is the exact base-power depth of the affine carrier.

The first formal goal is therefore not to add an exponent dimension, but to prove:

\[
\boxed{
\text{quotient zero-prefix}
\iff
\text{base-power divisibility}
\iff
\text{canonical scale depth}.
}
\]

Once compiled, that derived scale state can be used freely as a 5iBER research coordinate and related to prime action, OMC ownership, physical first ownership, affine cosets, and CRT intersections.
