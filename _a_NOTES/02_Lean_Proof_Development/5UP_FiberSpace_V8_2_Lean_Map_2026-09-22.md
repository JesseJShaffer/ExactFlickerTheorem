# 5UP / FiberSpace Lean Map — V8_2 Checkpoint

**Date:** 2026-09-22  
**Checkpoint folder:** `Third Round/FiberSpace-Sept22_V8_2`  
**Latest user-confirmed build checkpoint:** `Scale5iBERBridge.lean` — build completed successfully at **8962 jobs**.  
**Formalization policy:** no `sorry`, no `admit`, no project-added mathematical axioms, no `native_decide`, no proof-producing `by decide`. Standard Lean/Mathlib foundational dependencies such as `propext`, `Classical.choice`, and `Quot.sound` are acceptable.

## 1. Current kernel map

The current kernel has two major exact lanes that are now ready to be joined at the physical obstruction level.

### Lane A — physical / first-owner / paired-obstruction spine

```text
LPFMidpointParitySpace
        ↓
LPFStageTwoParityReduction
        ↓
LPFOddStageSurvivors
        ↓
PairedFirstOwnerBridge
        ↓
LPFPhysicalOwnerUnion
        ↓
LPFLeastEarlierOwnerBridge
        ↓
LPFPriorHitOverlapClassification
        ↓
LPFPriorHitMinFacSplit
        ├──────── same-endpoint prior overlap
        │
        └──────── cross-endpoint prior overlap
                       ↓
             LPFCrossEndpointOwnerBridge
                       ↓
             LPFPairedOwnerExponentFiber
                       ↓
             LPFCrossEndpointPriorInjection
```

This lane represents exact physical ownership and prior-hit structure.

Core physical identities already formalized include:

\[
U_{<p}=\Omega_M\setminus survivorsBeforeOdd(M,p)
\]

\[
U_{\le p}=U_{<p}\dot\cup pairedFirstOwnerSet(M,p)
\]

\[
|U_{\le p}|=|U_{<p}|+N_p
\]

and

\[
|U_{<p}|+S_p=|\Omega_M|=(M-1)/2.
\]

The cross-endpoint branch has now refined prior overlap using the least prime factor of the canonical obstructed endpoint:

- if `minFac(current endpoint) < p`, the overlap is same-endpoint;
- if `minFac(current endpoint) = p`, the current endpoint is first-owned by `p` and the earlier obstruction is forced to the opposite endpoint.

The paired owner/exponent fiber retains endpoint side, owner, endpoint value, base, and exponent incidence. The current injection is exact but is not yet a final physical capacity inequality.

---

### Lane B — affine scale / quotient / exponent-orbit / 5iBER spine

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
        ↓
AffineExponentPeriodicity
        ↓
AffineExponentOrder
        ↓
FullModularQuotientBands
        ↓
Scale5iBERBridge
```

This lane formalizes the derived affine state

\[
N=M B^e+C
\]

under canonical conditions

\[
1<B,\quad 0<M,\quad 0<e,\quad C<B,\quad B\nmid M.
\]

The affine carrier is

\[
Y=N-C=N-(N\bmod B)=M B^e.
\]

The quotient tower is

\[
Q_B^{(j)}(Y)=\left\lfloor \frac{Y}{B^j}\right\rfloor.
\]

The exact quotient-depth equivalence is now kernel-backed:

\[
ZeroResidualPrefix(B,Y,k)\iff B^k\mid Y
\]

and

\[
HasExactScaleDepth(B,Y,e)
\iff
B^e\mid Y\land B^{e+1}\nmid Y.
\]

Thus the exponent coordinate is a derived coordinate of the pre-existing quotient/residual structure.

---

## 2. Affine prime regimes

The new branch formalizes three exact prime/modulus regimes:

\[
p\mid B
\Rightarrow
\text{base-locked},
\]

\[
p\nmid B,\ p\mid M
\Rightarrow
\text{core-locked},
\]

\[
p\nmid BM
\Rightarrow
\text{exponent-orbit}.
\]

In either locked regime:

\[
M B^e+C\equiv C\pmod p.
\]

Only the exponent-orbit regime requires multiplicative-order analysis.

For a genuine exponent-orbit prime:

\[
M B^e+C\equiv T\pmod p
\iff
B^e=(T-C)M^{-1}
\quad\text{in }ZMod\,p.
\]

The multiplicative order is defined by

\[
d=\operatorname{orderOf}(B\bmod p).
\]

If one witnessed exponent \(e_0\) hits the target, then the entire hit set is exactly:

\[
Hit(e)\iff e\equiv e_0\pmod d.
\]

This formalizes the exponent-class structure observed experimentally without adding an independent discrete-log coordinate.

---

## 3. Full modular quotient bands

The full modular state is

\[
F_N(m)=\left(\left\lfloor N/m\right\rfloor,N\bmod m\right).
\]

For positive quotient \(q\),

\[
N/m=q
\iff
\frac{N}{q+1}<m\le \frac Nq.
\]

The exact quotient band is therefore:

\[
quotientBand(N,q)
=
\left[
\left\lfloor \frac{N}{q+1}\right\rfloor+1,\;
\left\lfloor \frac Nq\right\rfloor
\right].
\]

Its cardinality is:

\[
|quotientBand(N,q)|
=
\left\lfloor\frac Nq\right\rfloor
-
\left\lfloor\frac{N}{q+1}\right\rfloor.
\]

Inside a band:

\[
F_N(m)=(q,N-qm).
\]

The top band \(q=1\) gives the terminally aligned region:

\[
F_N(m)=(1,N-m),
\qquad
N/2<m\le N.
\]

---

## 4. Current compiled sequence from the Sept. 22 affine lane

| Module | Build checkpoint | Status |
|---|---:|---|
| `AffineScaleCore.lean` | 8952 | FORMALIZED_COMPILED |
| `RecursiveQuotientProcession.lean` | 8954 | FORMALIZED_COMPILED |
| `ScaleDepthFromQuotients.lean` | 8955 | FORMALIZED_COMPILED |
| `BasePowerScaleDepthEquiv.lean` | 8956 | FORMALIZED_COMPILED |
| `AffinePrimeRegimes.lean` | 8957 | FORMALIZED_COMPILED |
| `AffineExponentResidues.lean` | 8958 | FORMALIZED_COMPILED |
| `AffineExponentPeriodicity.lean` | 8959 | FORMALIZED_COMPILED |
| `AffineExponentOrder.lean` | 8960 | FORMALIZED_COMPILED |
| `FullModularQuotientBands.lean` | 8961 | FORMALIZED_COMPILED |
| `Scale5iBERBridge.lean` | 8962 | FORMALIZED_COMPILED |

User-reported axiom audits for these modules contain only accepted foundational dependencies such as:

```text
propext
Classical.choice
Quot.sound
```

---

## 5. Relationship between the two exponent notions

The project currently contains two related but distinct exponent structures.

### General divisibility fiber

The older `ExponentFiber` lane uses:

\[
e\in exponentStack(N,b)
\iff
b^e\mid N.
\]

This is a generic divisibility stack.

### Canonical affine scale depth

The new affine lane uses:

\[
HasExactScaleDepth(B,N-C,e)
\]

which is equivalent to:

\[
B^e\mid(N-C)
\land
B^{e+1}\nmid(N-C).
\]

These should not be silently identified.

The exact future bridge is:

\[
HasExactScaleDepth(B,Y,e)
\Rightarrow
e\in exponentStack(Y,B)
\]

and

\[
e+1\notin exponentStack(Y,B).
\]

This provides a clean connection without redefining either structure.

---

## 6. Frozen physical telescope

The exact physical telescope remains the proof spine.

Let:

- \(S_p\) = physical survivors before stage \(p\),
- \(N_p\) = physical first-owner hits at stage \(p\),
- \(\nu_p\in\{1,2\}\) = local paired-ray count,
- \(\Delta_p=pN_p-\nu_pS_p\).

Then:

\[
pS_{\text{after}}
=
(p-\nu_p)S_{\text{before}}
-
\Delta_p.
\]

The exact global identity already proved is:

\[
|GoldbachSet(M)|=A(M)-D(M)
\]

with:

\[
|GoldbachSet(M)|>0
\iff
D(M)<A(M).
\]

The remaining proof-critical task is therefore to derive an exact-enough upper bound on physical discrepancy / first-owner incidence from the modular geometry.

---

## 7. Historical branches — retain but do not use as current closure

The following modules remain useful as regression/history but should not be interpreted as the current unconditional terminal path without checking their explicit hypotheses:

```text
FiberSpaceMasterTheorem
FiberSpaceTerminal
FiberSpaceUnconditional
LPFDirectCertificate
```

Historical shifted-anchor/direct-certificate closure routes were superseded by the exact physical owner/discrepancy architecture.

---

## 8. V8_2 project audit notes

The Sept. 22 V8_2 snapshot is structurally coherent.

Two `lakefile.toml` housekeeping duplicates were observed in `defaultTargets`:

```text
FactorialUnitCoordinateBridge
FactorialSurvivorPrimes
```

Each appears twice. This is a configuration cleanup item, not a mathematical issue.

The project manifest pins the Mathlib revision and the Lean ecosystem dependencies. The CLI dependency is associated with `v4.35.0-rc2`.

The V8_2 snapshot includes a dedicated `lean-toolchain` file, so the archived checkpoint carries the intended Lean toolchain alongside the pinned Lake manifest.

The existing `BUILD_AND_STATUS.md` describes an earlier UnitModular A–F/G0 package and is behind the current V8_2 source state. This Lean Map supersedes it as the current agent-facing topology checkpoint.

---

## 9. Immediate integration target

The next arithmetic integration module should connect the new affine congruence machinery to the physical paired-obstruction semantics.

Recommended module:

```text
LPFAffineCosetResidues.lean
```

Objective:

1. express lower-endpoint obstruction
   \[
   p\mid(M-R)
   \]
   as an affine residue/coset condition;

2. express upper-endpoint obstruction
   \[
   p\mid(M+R)
   \]
   as the reflected affine residue/coset condition;

3. prove the two forbidden residue classes coincide iff
   \[
   p\mid2M;
   \]

4. recover the physical local-ray count
   \[
   \nu_p=
   \begin{cases}
   1,&p\mid M,\\
   2,&p\nmid M
   \end{cases}
   \quad\text{for odd prime }p;
   \]

5. bridge these exact cosets to `PairedObstructs` / `stageStrictHitsOdd`;

6. preserve distinction between raw modular cosets and first-owner/new-hit sets.

This module should not yet assert disjointness across distinct primes or short-window existence.

---

## 10. Proof-critical path after affine cosets

```text
LPFAffineCosetResidues
        ↓
LPFCRTCosetIntersections
        ↓
LPFFiniteBonferroni
        ↓
physical T4/T5 specialization
        ↓
LPFCosetBlockRemainder
        ↓
OwnerRefinedGeometricBound
        ↓
LPFPhysicalBudgetClosure
```

The order of `LPFFiniteBonferroni` and the affine/CRT modules is modular: the generic Bonferroni theorem can be built independently. For integration momentum, the immediate next module is the affine-to-physical residue bridge.

---

## 11. Status vocabulary

Use:

- **FORMALIZED_COMPILED** — Lean kernel compiled in the pinned project environment.
- **FORMALIZED_PENDING_BUILD** — Lean source drafted but user build not yet confirmed.
- **VERIFIED_IDENTITY** — mathematical identity proved in the current Lean chain.
- **OBSERVED** — computational result only.
- **OPEN** — intended theorem not yet proved.
- **HISTORICAL / RETIRED ROUTE** — preserved for provenance but not current proof spine.

---

## 12. Current synthesis

The project now contains:

1. an exact physical first-owner telescope;
2. an exact owner-union decomposition;
3. a refined same-endpoint / cross-endpoint prior-overlap split;
4. an exact owner × exponent incidence architecture;
5. a canonical affine scale factorization derived from quotient/residual data;
6. a formal three-regime prime classification;
7. exact exponent-orbit power equations in `ZMod p`;
8. exact multiplicative-order exponent classes;
9. exact full modular quotient-band geometry;
10. a typed 5iBER bridge joining those arithmetic descriptions.

The next useful step is not another abstract coordinate. It is the exact physical bridge from paired obstruction to affine residue/coset geometry.
