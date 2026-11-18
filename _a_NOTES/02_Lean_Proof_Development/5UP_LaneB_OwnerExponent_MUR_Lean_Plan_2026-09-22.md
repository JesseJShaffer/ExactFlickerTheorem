# 5UP / MUR / 5iBER Lean Plan — Owner–Exponent Fiber Bridge

**Date:** 2026-09-22  
**Project:** 5UP / MUR / 5iBER / FiberSpace  
**Purpose:** Reusable agent-to-agent Lean checkpoint and forward plan  
**Status:** Active research kernel; compiled theorem spine through the prior-hit minFac split

---

## 1. Current Research Objective

The current program is building a formal bridge between:

1. the existing physical Goldbach/MUR obstruction ledger in `FiberSpace`,
2. an all-integer first-owner construction that derives the active prime generator set without assuming primes in the construction, and
3. a vertical exponent-fiber structure that records divisibility multiplicity while preserving exact horizontal first ownership.

The immediate objective is **not** to replace the existing FiberSpace theorem spine. The strategy is to add exact adapters and enriched state spaces around it.

The current structural model is:

\[
\boxed{
\text{horizontal first ownership}
\times
\text{vertical divisibility/exponent incidence}
}
\]

Horizontal first ownership is disjoint. Vertical divisibility information is nested and may contain multiple bases/exponents. This separation is intended to support a more exact treatment of overlap multiplicity in the MUR ledger.

---

## 2. Proof Constraints

The final kernel must retain the project constraints:

- no project `sorry`,
- no proof-closing `decide`,
- no `native_decide`,
- no project-added axioms,
- retain symbolic theorem proofs suitable for referee inspection.

Standard Lean/Mathlib dependencies such as `propext`, `choice`, and `Quot.sound` appearing in `#print axioms` output are upstream logical foundations and are not project-added assumptions.

---

## 3. Compiled Lane A: All-Integer First Owner → Derived Generators → CRT

Lane A is complete through the arithmetic/CRT interface.

### 3.1 First-owner relation

Canonical relation:

```lean
def IsFirstOwner (m d : ℕ) : Prop :=
  2 ≤ d ∧
  d ∣ m ∧
  ∀ j, 2 ≤ j → j < d → ¬ j ∣ m
```

This is the least integer divisor ≥ 2, expressed relationally.

Compiled results include:

- uniqueness of first owner,
- pairwise disjoint first-owner layers,
- existence via `Nat.minFac`,
- equality of first owner with `Nat.minFac`,
- first owner is prime,
- composite numbers have first owner ≤ `sqrt`,
- every composite in the finite domain is owned by a low stage,
- high survivors are exactly primes above `sqrt`.

### 3.2 Derived generator reconstruction

The low nonempty owner stages and high survivors reconstruct the entire prime set:

\[
G_{\mathrm{derived}}(n)
=
\{d:2\le d\le n,\ \operatorname{Prime}(d)\}.
\]

The low/high product factorization is compiled:

\[
\prod_{d\in G_{\mathrm{derived}}(n)}d
=
\left(\prod_{d\in G_{\mathrm{low}}(n)}d\right)
\left(\prod_{d\in S_{\mathrm{surv}}(n)}d\right).
\]

### 3.3 CRT adapter

At the existing physical cutoff

\[
n=\sqrt{2M},
\]

the derived generator set is literally equal to the existing:

```lean
primeGenerators M
```

and, after removing 2, to:

```lean
oddPrimeGenerators M
```

The existing CRT period and anchor-family definitions are therefore unchanged.

**Lane A conclusion:** the all-integer construction reaches the existing physical CRT interface without rewriting downstream FiberSpace modules.

---

## 4. Compiled Lane B Core: Exponent Fibers

### 4.1 Exponent stack

For integer \(N\) and base \(b\):

\[
V_N(b)=\{e\ge1:b^e\mid N\}.
\]

Lean finite representation:

```lean
noncomputable def exponentStack (N b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun e => b ^ e ∣ N)
```

Dual layer:

\[
L_e(N)=\{b\ge2:b^e\mid N\}.
\]

### 4.2 Compiled vertical geometry

Compiled theorems establish:

\[
e\in V_N(b)\iff b\in L_e(N)
\]

within the finite ranges,

\[
b^{e+1}\mid N\Rightarrow b^e\mid N,
\]

full downward closure, and exact depth.

With:

```lean
def VerticalShieldDepth (N b e : ℕ) : Prop :=
  0 < N ∧
  2 ≤ b ∧
  b ^ e ∣ N ∧
  ¬ b ^ (e + 1) ∣ N
```

the stack satisfies:

\[
\operatorname{VerticalShieldDepth}(N,b,e)
\Rightarrow
V_N(b)=\{1,\dots,e\}.
\]

Exact vertical depth is unique.

---

## 5. Compiled Owner × Exponent State Space

The next layer combines the two geometries:

```lean
def OwnerExponentState (m d b e : ℕ) : Prop :=
  IsFirstOwner m d ∧
  b ∈ Finset.Icc 2 m ∧
  e ∈ exponentStack m b
```

and the finite owner fiber:

```lean
ownerExponentFiber n d
```

contains states of the form:

\[
(m,(b,e)).
\]

Important compiled properties:

- distinct owner fibers are disjoint,
- vertical downward closure remains valid inside a fixed owner fiber,
- every enriched state projects back to the ordinary first-owner layer,
- every ordinary owner point has a canonical state `(m,(d,1))`,
- owner-layer nonemptiness is equivalent to exponent-fiber nonemptiness,
- active labels remain exactly the prime labels,
- canonical embedding is injective.

Cardinality:

\[
|E_d(n)|\le |\operatorname{ownerExponentFiber}(n,d)|.
\]

This proves the exponent structure is an enrichment; it does not discard horizontal owner states.

---

## 6. Compiled Physical MUR → Owner/Exponent Bridge

The physical odd-stage process uses:

```lean
stageNewHitsOdd M p
stagePriorHitsOdd M p
stageStrictHitsOdd M p
survivorsBeforeOdd M p
```

A new hit at stage \(p\) has survived every earlier active odd generator and is obstructed at \(p\).

### 6.1 First-owner theorem for physical new hits

For an active odd generator \(p\):

\[
R\in\operatorname{stageNewHitsOdd}(M,p)
\]

implies that \(p\) is the all-integer first owner of at least one obstructed endpoint:

\[
\operatorname{IsFirstOwner}(M-R,p)
\quad\text{or}\quad
\operatorname{IsFirstOwner}(M+R,p).
\]

The corresponding \(p\)-stack contains exponent level 1.

### 6.2 Canonical new-hit endpoint and injection

A deterministic endpoint is chosen:

- lower endpoint if \(p\) obstructs it,
- otherwise upper endpoint.

This map is injective in \(R\), and the physical state embeds into:

\[
\operatorname{ownerExponentFiber}(2M,p).
\]

Compiled cardinal result:

\[
\boxed{
|\operatorname{stageNewHitsOdd}(M,p)|
\le
|\operatorname{ownerExponentFiber}(2M,p)|
}
\]

for active odd \(p\) and \(M\ge3\).

This is the first exact physical MUR-to-fiber capacity injection.

---

## 7. Compiled Prior-Hit Classification

A prior hit at current stage \(p\) is a strict hit that was already removed by an earlier odd generator.

### 7.1 Earlier obstruction witness

Compiled:

\[
R\in\operatorname{stagePriorHitsOdd}(M,p)
\Rightarrow
\exists q<p
\]

such that \(q\) is an active odd generator and obstructs the pair.

A canonical obstruction endpoint is defined for arbitrary paired obstructions.

### 7.2 Same-endpoint vs cross-endpoint overlap

For a fixed earlier/current witness \((q,p,R)\), the obstruction endpoints are classified as:

- **same-endpoint overlap**,
- **cross-endpoint overlap**.

Compiled ownership consequence:

\[
\text{same-endpoint overlap}
\Rightarrow
p\text{ is not first owner of the shared endpoint}.
\]

This rules out the overly simple interpretation “all prior hits are higher levels of the current \(p\)-owner fiber.”

---

## 8. Compiled Least Earlier Owner Bridge

For each prior hit, define the least earlier odd obstruction:

\[
q_0
=
\min\{q<p:
q\in\operatorname{oddPrimeGenerators}(M),
\ q\text{ obstructs the pair}\}.
\]

Compiled results:

1. \(q_0\) is an active odd generator.
2. \(q_0<p\).
3. The offset survives every active odd stage below \(q_0\).
4. \(q_0\) is the all-integer first owner of its canonical obstructed endpoint.
5. Exponent level \(1\) exists at base \(q_0\).
6. The state lies in:

\[
\operatorname{ownerExponentFiber}(2M,q_0).
\]

This is the correct horizontal owner coordinate for prior overlap.

---

## 9. Compiled minFac Prior-Hit Split

For a prior hit at current stage \(p\), let:

\[
x_R
=
\operatorname{canonicalObstructionEndpoint}(M,p,R).
\]

Because \(p\mid x_R\),

\[
\minFac(x_R)\le p.
\]

This yields an exact proof-independent split.

### 9.1 Same-endpoint branch

\[
\minFac(x_R)<p.
\]

The current canonical endpoint already has an earlier all-integer owner.

### 9.2 Cross-endpoint branch

\[
\minFac(x_R)=p.
\]

The current canonical endpoint is first-owned at the current stage.

### 9.3 Exact partition

Compiled:

\[
\operatorname{stagePriorHitsOdd}
=
\operatorname{sameEndpointPriorHits}
\;\dot\cup\;
\operatorname{crossEndpointPriorHits}.
\]

Thus:

\[
\boxed{
|\operatorname{stagePriorHitsOdd}|
=
|\operatorname{sameEndpointPriorHits}|
+
|\operatorname{crossEndpointPriorHits}|
}
\]

### 9.4 Same-endpoint capacity injection

For the same-endpoint branch:

\[
q=\minFac(x_R)
\]

is the horizontal first owner, while the current obstruction \(p\) appears as a distinct base-incidence:

\[
1\in V_{x_R}(p).
\]

The state is represented as:

\[
(q,x_R,p,1).
\]

A tagged global owner–exponent fiber was introduced so that the owner coordinate is retained explicitly.

Compiled:

\[
\boxed{
\operatorname{sameEndpointPriorHits}(M,p)
\hookrightarrow
\operatorname{taggedOwnerExponentFiber}(2M)
}
\]

and hence:

\[
\boxed{
|\operatorname{sameEndpointPriorHits}(M,p)|
\le
|\operatorname{taggedOwnerExponentFiber}(2M)|.
}
\]

---

# 10. Next Lean Gates

The immediate next work should continue in small, exact modules.

## Gate B1 — Cross-endpoint theorem

**Proposed file:**

```text
LPFCrossEndpointOwnerBridge.lean
```

### Target theorem

For:

```lean
R ∈ crossEndpointPriorHits M p
```

prove explicitly that the earlier physical obstruction occurs on the endpoint opposite the current canonical endpoint.

The key compiled premise is:

\[
\minFac(x_R)=p.
\]

Therefore no \(q<p\) can divide the current canonical endpoint. Since prior-hit status guarantees an earlier obstruction exists, that obstruction must occur on the other endpoint.

### Required results

1. Define the opposite endpoint deterministically.
2. Prove the least earlier obstruction does not divide the current canonical endpoint.
3. Prove it obstructs the opposite endpoint.
4. Prove the least earlier obstruction is the first owner of the opposite endpoint.
5. Lift both endpoint states into a side-aware fiber.

---

## Gate B2 — Side-tagged paired fiber

**Proposed file:**

```text
LPFPairedOwnerExponentFiber.lean
```

The single-endpoint fiber is insufficient for cross-endpoint overlap because a Goldbach candidate has two arithmetic endpoints.

Introduce an endpoint-side tag, for example:

```lean
inductive EndpointSide
| lower
| upper
```

and a paired state concept such as:

```lean
(owner, side, endpoint, base, exponent)
```

or an equivalent product type.

Required exact properties:

- lower and upper sides are disjoint by tag,
- projection recovers the endpoint value,
- owner relation remains exact on the selected endpoint,
- base/exponent incidence is retained,
- side-tagged map is injective in the physical offset.

This should be an extension of the current tagged owner–exponent space, not a replacement.

---

## Gate B3 — Cross-endpoint prior-hit injection

**Proposed file:**

```text
LPFCrossEndpointPriorInjection.lean
```

Construct:

\[
\operatorname{crossEndpointPriorHits}(M,p)
\hookrightarrow
\operatorname{pairedOwnerExponentFiber}(2M).
\]

Target cardinal bound:

\[
|\operatorname{crossEndpointPriorHits}(M,p)|
\le
|\operatorname{pairedOwnerExponentFiber}(2M)|.
\]

Do not combine this with the same-endpoint capacity until disjointness of the images is explicit.

---

## Gate B4 — Unified prior-hit injection

**Proposed file:**

```text
LPFPriorHitOwnerExponentInjection.lean
```

Use the exact partition:

\[
P=S\dot\cup C
\]

where:

- \(S\) = same-endpoint prior hits,
- \(C\) = cross-endpoint prior hits.

Construct a single injection:

\[
\operatorname{stagePriorHitsOdd}(M,p)
\hookrightarrow
\operatorname{pairedOwnerExponentCapacity}(2M)
\]

with a disjoint image decomposition.

The theorem should preserve the physical distinction rather than use a loose sum bound.

---

## Gate B5 — Incidence-level rather than offset-level overlap

The existing `stagePriorHitsOdd M p` counts prior-hit **offsets at a fixed later stage**. The window/MUR ledger ultimately contains prior **multiplicity**:

\[
\operatorname{obstructionMultiplicity}(M,R)-1.
\]

These are not the same object.

A later module must therefore define a finite incidence type such as:

```lean
(R, p)
```

with:

- `p` an obstruction of `R`,
- `p` not the least owner.

This is the correct domain for the full overlap correction.

**Proposed file:**

```text
LPFPriorObstructionIncidence.lean
```

Then prove:

\[
\#\{\text{prior obstruction incidences}\}
=
\sum_R(\operatorname{obstructionMultiplicity}(M,R)-1)
\]

on the relevant candidate/window set.

This step is essential before claiming that owner–exponent capacity controls the MUR prior-multiplicity term.

---

## Gate B6 — Window-restricted incidence bridge

**Proposed file:**

```text
LPFWindowOwnerExponentBridge.lean
```

Restrict the prior-incidence construction to:

```lean
combinedWindowCandidateSet
combinedWindowOwnedSlice
combinedWindowPriorMultiplicity
```

The existing exact window identity is:

\[
\text{raw multiplicity mass}
=
\text{candidate count}
+
\text{prior multiplicity}
\]

under window emptiness.

The goal is to re-express the prior-multiplicity component through the new paired owner–exponent incidence space.

At this gate the task is still an **identity/reindexing theorem**, not yet an inequality.

---

## Gate B7 — Capacity theorem search

Only after Gates B1–B6 compile should we test a theorem of the form:

\[
\text{prior incidence mass}
\le
\text{available owner–exponent capacity}
\]

or a sharper signed/injective version.

Possible useful notions:

- unused vertical states,
- additional base incidences above the first owner,
- endpoint-side separation,
- owner-stage disjointness,
- exact exponent-stack depth,
- CRT/factorial-derived generator structure.

This is the theorem-discovery gate. No universal inequality should be asserted before the exact incidence domain and codomain are formalized.

---

# 11. Recommended Immediate File Order

The recommended next sequence is:

1. `LPFCrossEndpointOwnerBridge.lean`
2. `LPFPairedOwnerExponentFiber.lean`
3. `LPFCrossEndpointPriorInjection.lean`
4. `LPFPriorHitOwnerExponentInjection.lean`
5. `LPFPriorObstructionIncidence.lean`
6. `LPFWindowOwnerExponentBridge.lean`
7. `LPFOwnerExponentCapacity.lean`
8. adapter into the existing signed/window terminal chain if the capacity theorem succeeds.

This ordering keeps theorem obligations local and prevents a capacity argument from being built on an ambiguous overlap object.

---

# 12. Mathematical Interpretation of the Current Checkpoint

The current Lean kernel has established a nontrivial structural fact:

> Physical first removal at an odd generator is compatible with all-integer first ownership of an obstructed endpoint, and repeated physical obstruction can be separated according to whether it acts on an endpoint already owned earlier or on the opposite endpoint.

The exponent-fiber layer is therefore not simply “prime powers.” It is an incidence space in which:

- one coordinate records the **unique least owner** of an endpoint,
- another coordinate records **other divisibility bases** acting on that same endpoint,
- exponent depth records repeated powers of each base,
- a side tag will distinguish the two Goldbach endpoints.

That is the appropriate structure for attempting a collision-free representation of MUR overlap multiplicity.

---

# 13. Current Evidence Level

## Compiled / verified

- all-integer first-owner construction,
- first-owner uniqueness/disjointness,
- prime characterization of nonempty owner labels,
- sqrt composite coverage,
- prime survivor characterization,
- derived generator equality,
- low/high product factorization,
- CRT generator/period/anchor equality,
- exponent stack and dual layer,
- downward nesting,
- exact initial-interval stack theorem,
- unique vertical depth,
- owner × exponent state,
- canonical owner embedding,
- physical new-hit first-owner bridge,
- injective new-hit fiber map,
- prior-hit earlier obstruction existence,
- same/cross witness classification,
- least earlier obstruction owner theorem,
- minFac same/cross finite partition,
- same-endpoint prior-hit tagged-fiber injection.

## Open theorem obligations

- explicit opposite-endpoint theorem for the cross branch,
- side-tagged paired endpoint fiber,
- cross-endpoint injection,
- unified prior-hit injection,
- incidence-level representation of multiplicity,
- window-restricted reindexing,
- capacity inequality strong enough to affect the MUR terminal bound.

---

# 14. Kernel Discipline Going Forward

For each new file:

1. keep definitions finite and explicit,
2. separate identity/reindexing results from inequalities,
3. compile before adding the next conceptual layer,
4. grep for `sorry`, `axiom`, `decide`, `native_decide`,
5. inspect theorem dependencies when a new bridge enters the final spine,
6. do not rewrite stable existing FiberSpace modules unless an adapter is impossible,
7. keep physical offsets, arithmetic endpoint values, owner labels, vertical bases, exponent levels, and endpoint side as distinct coordinates.

This coordinate discipline is especially important now that the overlap problem involves multiple notions of “owner” and “incidence.”

---

## Checkpoint Summary

The current forward path is:

\[
\boxed{
\text{first-owner arithmetic}
\rightarrow
\text{exponent fibers}
\rightarrow
\text{physical new-hit injection}
\rightarrow
\text{prior-hit split}
\rightarrow
\text{paired endpoint incidence}
\rightarrow
\text{MUR multiplicity reindex}
\rightarrow
\text{capacity theorem}
}
\]

The next file should be:

```text
LPFCrossEndpointOwnerBridge.lean
```

with the explicit theorem that a cross-branch prior hit has its earlier owner on the endpoint opposite the current \(p\)-owned endpoint.
