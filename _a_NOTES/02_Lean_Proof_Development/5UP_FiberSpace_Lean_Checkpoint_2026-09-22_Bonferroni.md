# 5UP / FiberSpace Lean Checkpoint — Sept. 22, 2026

**Project:** 5UP / MUR / FiberSpace  
**Authoritative source checkpoint:** `Third Round/FiberSpace-Sept22_V8_3`  
**Date:** 2026-09-22  
**Latest confirmed successful build:** `LPFBonferroniIntersectionSums.lean` — **8996 jobs**  
**Next module prepared:** `LPFPhysicalBonferroni.lean` — **FORMALIZED_PENDING_BUILD**

## 1. Proof-policy requirements

The current formalization lane remains governed by the referee-facing proof requirements:

- no `sorry`;
- no `admit`;
- no project-added mathematical axioms;
- no `native_decide`;
- no proof-producing `by decide`.

Accepted foundational Lean/Mathlib dependencies include:

- `propext`;
- `Classical.choice` / `choice`;
- `Quot.sound`.

The recent compiled modules have reported only these accepted foundational dependencies.

---

## 2. Authoritative build checkpoint

The authoritative project snapshot is:

```text
Third Round/FiberSpace-Sept22_V8_3
```

The V8_3 meta log records:

```text
Build completed successfully (9313 jobs).
lake build > FiberSpace-Compile-V8_3-Sept22-2200.txt
tail -n +1 lakefile.toml >> FiberSpace-Compile-V8_3-Sept22-2200.txt
ls -alr >> FiberSpace-Compile-V8_3-Sept22-2200.txt
```

This makes the V8_3 compile log useful for:

1. successful full-project build evidence;
2. Lake target provenance;
3. exact source-tree inventory at the checkpoint.

Subsequent focused module builds reported:

```text
LPFCRTCosetIntersections.lean
Build completed successfully (8994 jobs).

LPFFiniteBonferroni.lean
Build completed successfully (8995 jobs).

LPFBonferroniIntersectionSums.lean
Build completed successfully (8996 jobs).
```

The difference between the focused build job counts and the full V8_3 build count is treated as build-target/environment bookkeeping, not as a mathematical distinction.

---

## 3. Current Lean map

### A. Frozen physical / first-owner spine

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
        ├── same-endpoint prior overlap
        └── cross-endpoint prior overlap
                  ↓
        LPFCrossEndpointOwnerBridge
                  ↓
        LPFPairedOwnerExponentFiber
                  ↓
        LPFCrossEndpointPriorInjection
```

The frozen physical telescope remains:

\[
pS_{\rm after}
=
(p-\nu_p)S_{\rm before}
-
\Delta_p,
\]

with

\[
\Delta_p=pN_p-\nu_pS_p.
\]

The exact global discrepancy identity remains:

\[
|GoldbachSet(M)|=A(M)-D(M),
\]

and therefore

\[
|GoldbachSet(M)|>0
\iff
D(M)<A(M).
\]

The proof-critical problem is to obtain a sufficiently strong exact upper control on first-owner incidence / discrepancy from modular geometry.

---

### B. Affine-scale / quotient / exponent-orbit lane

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

This lane formalizes the canonical affine state

\[
N=MB^e+C
\]

and carrier

\[
N-C=MB^e.
\]

The exact scale-depth equivalence is:

\[
HasExactScaleDepth(B,N-C,e)
\iff
B^e\mid(N-C)
\land
B^{e+1}\nmid(N-C).
\]

For a genuine exponent-orbit prime \(p\nmid BM\),

\[
MB^e+C\equiv T\pmod p
\iff
B^e=(T-C)M^{-1}
\quad\text{in }ZMod\,p.
\]

If one witnessed exponent \(e_0\) hits the target, then the entire hit set is the single class

\[
e\equiv e_0
\pmod{\operatorname{orderOf}(B\bmod p)}.
\]

---

### C. New affine-coset / CRT lane

```text
Scale5iBERBridge
        ↓
LPFAffineCosetResidues
        ↓
LPFCRTCosetIntersections
```

`LPFAffineCosetResidues` connects the physical paired obstruction geometry to the affine/exponent lane.

The two raw rays are:

\[
R\equiv M\pmod p,
\qquad
R\equiv -M\pmod p.
\]

Their collision condition is exact:

\[
M\equiv-M\pmod p
\iff
p\mid 2M.
\]

For odd prime \(p\),

\[
\text{collision}\iff p\mid M.
\]

Thus the affine ray count recovers the already-compiled physical quantity:

\[
affineRayCount(M,p)=\nuOdd(M,p).
\]

The physical affine residue envelope is connected to the existing raw kernel:

\[
physicalAffineResidueEnvelope(M,p)
=
midpointParitySpace(M)
\cap
pairedDivisibilityOffsets(M,p).
\]

Strict physical hits remain explicitly distinguished from raw modular divisibility:

\[
stageStrictHitsOdd(M,p)
\subseteq
physicalAffineResidueEnvelope(M,p).
\]

The raw/strict difference is retained as a correction ledger rather than silently discarded.

---

## 4. Exact two-prime CRT intersection geometry

`LPFCRTCosetIntersections.lean` is compiled.

For two distinct prime stages \(p\neq q\), paired obstruction requires one of four sign combinations:

\[
(+,+),\quad (+,-),\quad (-,+),\quad (-,-).
\]

For each fixed sign pair, CRT gives exactly one congruence class modulo \(pq\).

Thus:

\[
pairedHit_p(R)\land pairedHit_q(R)
\]

is exactly a union of at most four CRT classes modulo \(pq\).

This is important because inter-prime overlaps are now represented exactly; no independence or disjointness assumption is used.

Compiled checkpoint:

```text
LPFCRTCosetIntersections.lean
Build completed successfully (8994 jobs).
```

---

## 5. Generic finite Bonferroni layer

`LPFFiniteBonferroni.lean` is compiled.

For multiplicity \(m\), define:

\[
T_4(m)=
\begin{cases}
0,&m=0,\\
1-\binom{m-1}{4},&m>0,
\end{cases}
\]

and

\[
T_5(m)=
\begin{cases}
0,&m=0,\\
1+\binom{m-1}{5},&m>0.
\end{cases}
\]

The pointwise inequality is:

\[
T_4(m)\le 1_{\{m>0\}}\le T_5(m).
\]

The file proves the usual alternating forms:

\[
T_4(m)
=
\binom m1-\binom m2+\binom m3-\binom m4,
\]

\[
T_5(m)
=
\binom m1-\binom m2+\binom m3-\binom m4+\binom m5.
\]

For a finite family \(A_i\),

\[
T_4\le \left|\bigcup_i A_i\right|\le T_5.
\]

User compile repairs were API/proof-normalization only:

- explicit `rw [Nat.choose_one_right]` before `linarith`;
- explicit use of `Finset.filter_nonempty_iff`.

Compiled checkpoint:

```text
LPFFiniteBonferroni.lean
Build completed successfully (8995 jobs).
```

---

## 6. Intersection-sum Bonferroni bridge

`LPFBonferroniIntersectionSums.lean` is compiled.

For

\[
m(x)=|\{i:x\in A_i\}|,
\]

the exact double-counting identity is:

\[
\sum_x \binom{m(x)}k
=
\sum_{\substack{J\subseteq I\\|J|=k}}
\left|\bigcap_{j\in J}A_j\right|.
\]

Define:

\[
I_k
=
\sum_{\substack{J\subseteq I\\|J|=k}}
\left|\bigcap_{j\in J}A_j\right|.
\]

Then the geometric Bonferroni truncations are:

\[
T_4=I_1-I_2+I_3-I_4,
\]

\[
T_5=I_1-I_2+I_3-I_4+I_5.
\]

Therefore:

\[
I_1-I_2+I_3-I_4
\le
\left|\bigcup_iA_i\right|
\]

and

\[
\left|\bigcup_iA_i\right|
\le
I_1-I_2+I_3-I_4+I_5.
\]

User compile repairs were again proof-normalization changes only:

- explicit unpacking of `powersetCard` membership;
- replacement of brittle cardinality `simp` steps with `Finset.sum_boole`.

Compiled checkpoint:

```text
LPFBonferroniIntersectionSums.lean
Build completed successfully (8996 jobs).
```

---

## 7. Next module prepared — physical Bonferroni specialization

Prepared file:

```text
LPFPhysicalBonferroni.lean
```

Status:

```text
FORMALIZED_PENDING_BUILD
```

The purpose is to specialize the generic finite-family Bonferroni theory to the actual strict physical obstruction layers:

\[
A_q=physicalObstructionLayer(M,q)
=stageStrictHitsOdd(M,q).
\]

The intended exact identifications are:

\[
\bigcup_{q<p}A_q
=
physicalOwnerUnionBefore(M,p),
\]

\[
\bigcup_{q\le p}A_q
=
physicalOwnerUnionThrough(M,p).
\]

This should produce:

\[
T_{4,<p}\le U_{<p},
\]

\[
U_{\le p}\le T_{5,\le p}.
\]

Using the already-proved exact physical owner decomposition

\[
U_{\le p}=U_{<p}+N_p,
\]

the target stage theorem is:

\[
\boxed{
N_p\le T_{5,\le p}-T_{4,<p}.
}
\]

The file also lifts the strict-to-raw inclusion

\[
physicalObstructionLayer(M,q)
\subseteq
physicalAffineResidueEnvelope(M,q)
\]

to fixed \(J\)-fold intersections and total \(k\)-fold intersection sums:

\[
I_k^{strict}\le I_k^{affine}.
\]

This is the formal handoff from the physical telescope to CRT-countable affine geometry.

---

## 8. Immediate future Lean path

Assuming `LPFPhysicalBonferroni.lean` compiles, the next proof-critical path is:

```text
LPFPhysicalBonferroni
        ↓
LPFAffineIntersectionCounts
        ↓
LPFCosetBlockRemainder
        ↓
OwnerRefinedGeometricBound
        ↓
LPFPhysicalBudgetClosure
```

A more detailed version is:

### Step 1 — physical Bonferroni specialization

Prove and compile:

\[
N_p\le T_{5,\le p}-T_{4,<p}.
\]

This identifies exactly which intersection quantities need control.

### Step 2 — affine CRT intersection counts

Develop exact or bounded counts for:

\[
I_2^{affine},\ I_3^{affine},\ I_4^{affine},\ I_5^{affine}.
\]

Use the existing CRT structure rather than independence assumptions.

The two-prime lane is already available through `LPFCRTCosetIntersections`.

For higher intersections, reuse the existing project CRT infrastructure where possible, including modules such as:

```text
LPFTripleCRTResidues
LPFTripleCRTUnionCount
CRTFiniteProductCount
CRTCanonicalBlock
CRTMembership
CRTNormalizedCount
LPFOverlapCRTCount
```

These should be audited and reused instead of duplicating proven CRT machinery.

### Step 3 — block/remainder decomposition

For a CRT modulus \(Q\), a physical interval/window count should be decomposed as:

\[
\text{complete blocks}
+
\text{remainder}.
\]

The key goal is an exact count or rigorous upper/lower envelope for each relevant signed CRT class over the midpoint-parity window.

This is where complete-period CRT facts must be translated carefully to the finite physical window.

No inference of short-window existence from full-period positivity is permitted.

### Step 4 — owner-refined geometric bound

Use:

- first-owner uniqueness;
- same-endpoint/cross-endpoint classification;
- owner/exponent incidence;
- affine CRT intersection bounds;
- Bonferroni overlap corrections.

Target: obtain a deterministic bound on the physical stage new-hit count / discrepancy that is stronger than the raw one-prime capacity estimate.

### Step 5 — physical budget closure

Insert the resulting bound into the exact physical discrepancy telescope.

The ultimate target remains:

\[
D(M)<A(M),
\]

equivalently:

\[
|GoldbachSet(M)|>0.
\]

No closure theorem should be promoted until every intermediate inequality is formally proved.

---

## 9. Reuse before invention

Before creating new CRT counting machinery, the following current project modules should be checked for reusable exact lemmas:

```text
CRTFiniteProductCount
CRTCanonicalBlock
CRTMembership
CRTOffsetSemantics
CRTNormalizedCount
LPFOverlapCRTCount
LPFOverlapCellCRTBridge
LPFTripleCellCRTBridge
LPFTripleCRTResidues
LPFTripleCRTUnionCount
LPFTripleMultiplicityBridge
LPFCrtPrefixBound
LPFSlidingPrefixBound
```

The current strategy is to integrate the new Bonferroni/affine lane with existing exact CRT infrastructure rather than replace it.

---

## 10. Important semantic boundaries

The following distinctions remain proof-critical.

### Raw coset vs strict physical obstruction

\[
raw\ modular\ divisibility
\neq
strict\ physical\ obstruction
\]

without accounting for endpoint equality / boundary correction.

### Strict hit vs first owner

\[
stageStrictHitsOdd
\neq
stageNewHitsOdd.
\]

A new hit also excludes every earlier owner.

### Complete CRT period vs physical window

A residue class occurring in a complete CRT period does not by itself imply an occurrence in an arbitrary short midpoint window.

### Divisibility exponent fiber vs canonical affine scale depth

The generic fiber

\[
b^e\mid N
\]

and the canonical affine depth

\[
B^e\mid(N-C),\qquad B^{e+1}\nmid(N-C)
\]

are related but should not be identified without the carrier bridge.

---

## 11. Current status summary

### FORMALIZED_COMPILED

Recent integration modules:

```text
AffineScaleCore
RecursiveQuotientProcession
ScaleDepthFromQuotients
BasePowerScaleDepthEquiv
AffinePrimeRegimes
AffineExponentResidues
AffineExponentPeriodicity
AffineExponentOrder
FullModularQuotientBands
Scale5iBERBridge
LPFAffineCosetResidues
LPFCRTCosetIntersections
LPFFiniteBonferroni
LPFBonferroniIntersectionSums
```

Latest confirmed focused build:

```text
LPFBonferroniIntersectionSums.lean
Build completed successfully (8996 jobs).
```

### FORMALIZED_PENDING_BUILD

```text
LPFPhysicalBonferroni.lean
```

### NEXT RESEARCH / FORMALIZATION TARGET

Exact affine CRT intersection counts for the \(I_2,\dots,I_5\) terms, followed by physical block/remainder control.

---

## 12. Checkpoint conclusion

The Sept. 22 development has now connected four previously separate structures:

1. the exact physical first-owner telescope;
2. canonical affine/exponent geometry;
3. exact CRT overlap classes;
4. finite Bonferroni inclusion-exclusion bounds.

The next build determines whether the physical first-owner count can now be bounded directly by the Bonferroni gap

\[
T_{5,\le p}-T_{4,<p}.
\]

If successful, the remaining work becomes increasingly concrete: count or bound the actual signed CRT intersection classes over the finite midpoint-parity window and propagate those bounds into the exact discrepancy ledger.
