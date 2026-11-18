# 5UP / MUR / 5iBER Lean Kernel Checkpoint
## Post-Merge Exact-Structure Development

**Project date:** 2026-09-23  
**Authoritative branch/checkpoint:** `FiberSpace-Sept23_V2-PostMerge`  
**Current development theme:** exact arithmetic ownership, overlap, endpoint cofactors, Anti-Shield base/tail/final structure, and owner/exponent incidence geometry.

---

## 1. Purpose of this checkpoint

This file records the current Lean development state after:

1. completion of the factorial/all-integer first-owner lane;
2. construction of owner/exponent fibers;
3. connection of physical MUR new-hit and prior-hit structure to those fibers;
4. exact reindexing of prior obstruction multiplicity as explicit incidences;
5. exact window occupancy / residual-capacity representations;
6. merge of the Gate G / UnitModular joint-owner and Anti-Shield research branch;
7. construction of post-merge adapters between Gate G and the owner/exponent lane.

This is an **intermediate research checkpoint**, intended for reuse by other agents and future Lean development.

The project should continue to prioritize:

> **Exact arithmetic structure → exact classification → forced consequences.**

A strict inequality may eventually arise, but it is **not assumed to be the final route**. The final resolution may instead come from exact number-theoretic properties forcing a prime complement, an endpoint-prime pair, a structural contradiction to an all-blocked configuration, or a genuine counterconfiguration.

---

# 2. Global proof constraints

Final proof requirements remain:

- no project `sorry`;
- no proof-closing `decide`;
- no `native_decide`;
- no project-added axioms;
- no unproved analytic or probabilistic bridge;
- theorem dependencies should reduce only to standard Lean/Mathlib logical foundations such as:
  - `propext`
  - `choice`
  - `Quot.sound`

Recent `#print axioms` outputs on the new theorem spine report only:

```text
[propext, choice, Quot.sound]
```

A final referee-facing audit should still perform a complete source-tree grep and `#print axioms` pass.

---

# 3. Current authoritative build state

The merged project checkpoint is:

```text
FiberSpace-Sept23_V2-PostMerge
```

The merged full-build checkpoint contains approximately:

```text
9353 jobs
```

Targeted module builds have different job counts depending on import closure and should **not** be interpreted as a monotonic version number.

Recent successful targeted builds in this development sequence include:

```text
LPFPriorHitOwnerExponentInjection              8997 jobs
LPFPriorObstructionIncidence                   9005 jobs
LPFAllGeneratorIncidenceOwnerExponentBridge    9006 jobs
LPFWindowOwnerExponentBridge                   9012 jobs
LPFOwnerExponentAvailableCapacity              9013 jobs
LPFOwnerExponentOccupiedLedger                 9041 jobs
LPFOwnerExponentResidualCriterion              9042 jobs
AntiShieldOwnerExponentCapacityAdapter         9035 jobs
AntiShieldJointOwnerBaseTailAdapter            9041 jobs
```

The most recently generated module:

```text
AntiShieldConditionalTailOwner.lean
```

is **proposed / draft and awaiting user build** at the time of this checkpoint.

---

# 4. Core existing FiberSpace / physical MUR spine

The project retains the established physical Goldbach midpoint / obstruction architecture.

Important existing modules include:

```text
LPFMidpointParitySpace
LPFStageTwoParityReduction
LPFOddStageSurvivors
LPFOddStageDiscrepancy
LPFObstructionMultiplicity
LPFWindowOwnerPartition
LPFWindowMassReindex
LPFArbitraryCandidateLedger
CRTPhaseOrbit
FiberSpaceTerminal
```

Important physical definitions include:

```lean
def GoldbachL (M R : ℕ) : ℕ := M - R
def GoldbachU (M R : ℕ) : ℕ := M + R
```

```lean
def EndpointObstructs (p x : ℕ) : Prop :=
  Nat.Prime p ∧ p ∣ x ∧ p < x

def PairedObstructs (p t : ℕ) (L U : ℕ → ℕ) : Prop :=
  EndpointObstructs p (L t) ∨ EndpointObstructs p (U t)
```

The odd-stage physical partition remains:

```lean
stageStrictHitsOdd
survivorsBeforeOdd
stageNewHitsOdd
survivorsAfterOdd
stagePriorHitsOdd
```

with the exact decomposition:

\[
H_p = N_p + O_p.
\]

---

# 5. Lane A — all-integer first-owner construction

## 5.1 First-owner definition

The prime-free/all-integer ownership relation is:

```lean
def IsFirstOwner (m d : ℕ) : Prop :=
  2 ≤ d ∧ d ∣ m ∧
    ∀ j, 2 ≤ j → j < d → ¬ j ∣ m
```

This identifies the least integer divisor at least `2`.

It is connected exactly to `Nat.minFac`.

---

## 5.2 Completed modules

### `FactorialFirstOwnerDefs.lean`

Completed:

- `IsFirstOwner`
- `firstOwnerLayer`
- uniqueness of first owner
- pairwise disjoint first-owner layers

### `FactorialFirstOwnerExistence.lean`

Completed:

- `minFac_isFirstOwner`
- `firstOwner_eq_minFac`
- `exists_firstOwner`
- `firstOwner_prime`
- `firstOwner_sq_le_self`
- `firstOwner_le_sqrt`
- `exists_firstOwner_le_sqrt`

### `FactorialOwnerStageCharacterization.lean`

Completed:

- prime self-ownership;
- first-owner stage nonempty iff prime;
- non-prime stages empty.

### `FactorialSqrtCoverage.lean`

Defines:

```lean
def OwnedThroughSqrt (n m : ℕ) : Prop :=
  ∃ d, d ∈ Finset.Icc 2 n.sqrt ∧ IsFirstOwner m d
```

Completed:

- every composite `m ≤ n` is owned through `√n`;
- primes above `√n` are not owned by the low stages;
- low primes own themselves.

### `FactorialSurvivorPrimes.lean`

Defines:

```lean
noncomputable def ownerSurvivorSet (n : ℕ) : Finset ℕ := ...
```

and proves:

\[
m\in ownerSurvivorSet(n)
\iff
2\le m\le n
\land Prime(m)
\land \sqrt n<m.
\]

### `FactorialDerivedGenerators.lean`

Defines:

```lean
lowOwnerGenerators
derivedGenerators
standardPrimeSet
```

and proves:

\[
derivedGenerators(n)=standardPrimeSet(n).
\]

### `FactorialPrimorialFactorization.lean`

Compiled.

Proves exact low-owner / high-survivor primorial factorization.

### `FactorialPrimorialCRTAdapter.lean`

Compiled.

Defines:

```lean
derivedPrimeGenerators
derivedOddPrimeGenerators
```

and proves exact equality with the existing FiberSpace generator sets and CRT period/anchor family.

---

# 6. Lane B — exponent fibers

## 6.1 `ExponentFiber.lean`

Compiled.

Definitions:

```lean
noncomputable def exponentStack (N b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun e => b ^ e ∣ N)

noncomputable def exponentLayer (N e : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun b => b ^ e ∣ N)
```

Developed:

- stack membership;
- layer membership;
- incidence duality;
- downward closure;
- nested exponent levels;
- `VerticalShieldDepth`.

## 6.2 `ExponentFiberInitialInterval.lean`

Compiled.

Proves the exponent stack is an initial interval through the vertical shield depth.

## 6.3 `OwnerExponentFiber.lean`

Compiled.

Defines:

```lean
def OwnerExponentState (m d b e : ℕ) : Prop := ...

noncomputable def ownerExponentFiber (n d : ℕ) :
  Finset (ℕ × (ℕ × ℕ)) := ...
```

Interpretation:

- `d` = unique all-integer first owner;
- `m` = owned integer;
- `b` = divisor/exponent base;
- `e` = exponent level.

This deliberately distinguishes the first owner from other divisor bases.

## 6.4 `OwnerExponentFiberIncidence.lean`

Compiled.

Developed:

- canonical point `(m,(d,1))`;
- membership;
- injectivity;
- nonempty characterization;
- prime-stage characterization;
- owner-layer cardinality bound into the fiber.

---

# 7. Physical new-hit → owner/exponent bridge

## 7.1 `LPFNewHitOwnerExponentBridge.lean`

Compiled.

Key theorem:

For a physical new hit at stage `p`, the endpoint actually obstructed by `p`
has:

```lean
IsFirstOwner endpoint p
```

because surviving all earlier physical odd stages eliminates the possibility
of a smaller first divisor.

Also proves level-one exponent membership.

## 7.2 `LPFNewHitOwnerExponentInjection.lean`

Compiled.

Defines:

```lean
def canonicalNewHitEndpoint (M p R : ℕ) : ℕ := ...
```

and constructs an injection:

\[
stageNewHitsOdd(M,p)
\hookrightarrow
ownerExponentFiber(2M,p).
\]

---

# 8. Physical prior-hit classification

## 8.1 `LPFPriorHitOverlapClassification.lean`

Compiled.

Defines:

```lean
PriorOverlapWitness
SameEndpointPriorOverlap
CrossEndpointPriorOverlap
```

Separates:

- later obstruction of the same endpoint;
- earlier obstruction on the opposite endpoint.

## 8.2 `LPFLeastEarlierOwnerBridge.lean`

Compiled.

Defines:

```lean
leastEarlierObstruction
```

and proves that the least earlier physical obstruction is the all-integer
first owner of its canonical obstructed endpoint.

## 8.3 `LPFPriorHitMinFacSplit.lean`

Compiled.

Defines:

```lean
sameEndpointPriorHits
crossEndpointPriorHits
taggedOwnerExponentFiber
```

and proves exact disjoint union:

\[
stagePriorHitsOdd
=
sameEndpointPriorHits
\;\dot\cup\;
crossEndpointPriorHits.
\]

The same-endpoint branch injects into the tagged owner/exponent fiber.

## 8.4 `LPFCrossEndpointOwnerBridge.lean`

Compiled.

Defines the opposite endpoint and proves the two-owner decomposition for the
cross-endpoint prior branch.

## 8.5 `LPFPairedOwnerExponentFiber.lean`

Compiled.

Introduces explicit endpoint-side tags:

```lean
inductive EndpointSide
  | lower
  | upper
```

and a paired owner/exponent state space.

## 8.6 `LPFCrossEndpointPriorInjection.lean`

Compiled.

Injects cross-endpoint prior-hit offsets into a side-aware pair of tagged
owner/exponent states.

## 8.7 `LPFPriorHitOwnerExponentInjection.lean`

Compiled successfully:

```text
8997 jobs
```

Combines same- and cross-endpoint prior-hit branches using a disjoint `Sum`
codomain.

Main result:

\[
stagePriorHitsOdd(M,p)
\hookrightarrow
priorHitOwnerExponentCapacity(2M).
\]

Only warnings were deprecated / unused `if_pos` / `if_neg` simp names.

---

# 9. Exact prior-obstruction incidence ledger

## 9.1 `LPFPriorObstructionIncidence.lean`

Compiled successfully:

```text
9005 jobs
```

Rather than merely counting prior-hit offsets, this module builds explicit
physical incidences:

\[
(R,p)
\]

where `p` is a genuine later obstruction stage after the unique least owner
of `R`.

It reuses the existing:

```lean
laterObstructingPrimeGenerators
obstructionMultiplicity
```

and proves exactly:

\[
|\text{later incidence fiber above }R|
=
obstructionMultiplicity(M,R)-1.
\]

Global result:

\[
|\operatorname{priorObstructionIncidences}(M)|
=
\sum_r
\sum_{R\in lpfSlice(M,r)}
(obstructionMultiplicity(M,R)-1).
\]

This is the exact finite object corresponding to the existing MUR `k-1`
correction.

---

# 10. All-generator incidence → owner/exponent geometry

## `LPFAllGeneratorIncidenceOwnerExponentBridge.lean`

Compiled successfully:

```text
9006 jobs
```

Every genuine prior obstruction incidence `(R,p)` is encoded by:

\[
\boxed{
(\minFac(x_{R,p}),\,x_{R,p},\,p,\,1)
}
\]

where `x_{R,p}` is the canonical endpoint actually obstructed by `p`.

Important coordinate separation:

- true endpoint first owner;
- endpoint value;
- actual obstruction base;
- exponent level.

The map is injective across the full generator inventory, including
stage-2 cases.

Main capacity consequence:

\[
|\operatorname{priorObstructionIncidences}(M)|
\le
|\operatorname{taggedOwnerExponentFiber}(2M)|.
\]

This inequality is a consequence of the exact injection, not the assumed
destination of the project.

---

# 11. Window-restricted incidence bridge

## `LPFWindowOwnerExponentBridge.lean`

Compiled successfully:

```text
9012 jobs
```

Defines:

```lean
windowPriorObstructionIncidences
```

and proves the exact identity:

\[
|\operatorname{windowPriorObstructionIncidences}(M,B,W)|
=
combinedWindowPriorMultiplicity(M,B,W).
\]

The window incidence set embeds into the global incidence set and therefore
into the tagged owner/exponent geometry.

---

# 12. Baseline occupancy vs later-incidence occupancy

## 12.1 `LPFOwnerExponentAvailableCapacity.lean`

Compiled successfully:

```text
9013 jobs
```

Defines baseline owner occupancy.

Key exact result:

For `R ∈ lpfSlice M r`,

\[
\minFac(x_{R,r})=r.
\]

Thus the physical LPF owner is exactly the all-integer owner of its canonical
endpoint.

Defines:

```lean
ownerOccupancy
availableOwnerExponentCapacity
```

and proves later-incidence states are disjoint from baseline owner states.

Hence prior incidences lie in the tagged fiber after removing baseline owner
occupancy.

Again, this is useful structural information even if the final proof does not
use a cardinal inequality.

---

# 13. Exact occupied-fiber MUR ledger

## `LPFOwnerExponentOccupiedLedger.lean`

Compiled successfully:

```text
9041 jobs
```

Defines:

```lean
windowOwnerOccupancy
windowPriorTaggedImage
windowOccupiedTaggedStates
```

and proves the exact disjoint decomposition:

\[
windowOccupiedTaggedStates
=
windowOwnerOccupancy
\;\dot\cup\;
windowPriorTaggedImage.
\]

Most important exact identities:

\[
\boxed{
|windowOccupiedTaggedStates|
=
combinedWindowMultiplicityMass
}
\]

and

\[
\boxed{
combinedWindowSignedObstructionCount
=
|windowOwnerOccupancy|.
}
\]

Thus the MUR raw/prior/signed ledger now has an exact finite geometric
realization:

\[
\text{raw multiplicity}
=
\text{first-owner occupancy}
+
\text{later-incidence occupancy}.
\]

---

# 14. Residual-capacity criterion

## `LPFOwnerExponentResidualCriterion.lean`

Compiled successfully:

```text
9042 jobs
```

Defines:

```lean
windowUnoccupiedTaggedCapacity
windowPostPriorOwnerCapacity
```

and proves exact capacity decompositions.

For example:

\[
|\text{tagged fiber}|
=
combinedWindowPriorMultiplicity
+
|\text{post-prior owner capacity}|.
\]

Also proves the conditional implication:

\[
|\text{post-prior owner capacity}|
<
|\text{window candidate set}|
\Longrightarrow
\text{combined Goldbach window is nonempty}.
\]

Equivalent arithmetic form:

\[
|\text{tagged fiber}|
-
combinedWindowPriorMultiplicity
<
|\text{candidate set}|
\Longrightarrow
\text{survivor}.
\]

### Important interpretation

This theorem is retained as one exact consequence of the geometry.

It is **not** being treated as the required final strategy.

The project may resolve instead through an exact arithmetic necessity in the
owner/cofactor/complement structure.

---

# 15. Gate G / UnitModular branch merged into main kernel

The post-merge checkpoint integrates the Gate G arithmetic branch.

Important merged modules include:

```text
UnitModularArithmeticPairMatching
UnitModularJointOwnerPartition
UnitModularJointOwnerCofactor
AntiShieldBaseTailLedger
AntiShieldCapacityGate
```

The merged full build includes these modules.

---

# 16. Gate G physical pair model

## `UnitModularArithmeticPairMatching.lean`

Defines the actual physical endpoint pair:

```lean
def arithmeticPair (M R : ℕ) : ℕ × ℕ :=
  (M - R, M + R)
```

and finite sets:

```lean
arithmeticCandidatePairs
arithmeticBlockedPairs
arithmeticSurvivorOffsets
arithmeticMatchedPairs
```

Important exact bridges:

- midpoint offset → actual endpoint pair is injective;
- all physical candidate pairs split into obstructed and matched pairs;
- arithmetic survivor offsets equal the existing final odd-stage survivors;
- matched pairs correspond to physical prime endpoint pairs;
- matched-pair cardinality connects to the existing `goldbachSet`.

---

# 17. Joint endpoint-owner partition

## `UnitModularJointOwnerPartition.lean`

Merged and compiled.

Defines:

```lean
jointOwnerPairSet M p q
jointOwnerIndices M
allJointOwnerPairs M
```

Interpretation:

For physical pair:

\[
(x,y)=(M-R,M+R),
\]

the labels:

\[
(p,q)
\]

are the first owners of the **lower and upper endpoints separately**.

They are not automatically the same as the first physical stage that blocks
the pair.

Key properties:

- every physical candidate pair has two bounded endpoint owners;
- distinct ordered owner labels define disjoint cells;
- the union of all joint-owner cells equals the entire arithmetic candidate
  pair set.

---

# 18. Joint-owner cofactors

## `UnitModularJointOwnerCofactor.lean`

Merged and compiled.

For a physical pair in joint-owner cell `(p,q)`, obtains explicit cofactors:

\[
(M-R,M+R)=(p z,q w)
\]

with:

\[
\boxed{
p z+q w=2M.
}
\]

The owners are first owners of the corresponding endpoint factors.

Key exact primality relation:

\[
\text{first-owned endpoint prime}
\iff
\text{its cofactor}=1.
\]

Key exact matched-pair relation:

\[
\boxed{
\text{pair matched}
\iff
z=1\land w=1.
}
\]

Equivalent owner-coordinate form:

\[
\text{matched pair}
\iff
(M-R,M+R)=(p,q).
\]

Diagonal joint-owner classes retain a target-divisibility condition:

\[
p=q
\Longrightarrow
p\mid 2M.
\]

---

# 19. Anti-Shield base/tail/final ledger

## `AntiShieldBaseTailLedger.lean`

Merged and compiled.

Defines:

```lean
antiShieldBaseStages
antiShieldTailStages
antiShieldBaseOffsets
antiShieldTailBlockedOffsets
antiShieldFinalOffsets
```

Interpretation:

- **base offsets** survive every active stage at or below a chosen cutoff;
- **tail blocked offsets** are distinct base survivors removed by some later
  active stage;
- **final offsets** survive both base and tail.

Key exact identity:

```lean
antiShieldFinalOffsets M cutoff
=
arithmeticSurvivorOffsets M
```

Thus the Anti-Shield final set is the same physical survivor population as the
existing Gate G arithmetic sieve.

The base set partitions exactly into:

\[
\boxed{
base = tailBlocked \;\dot\cup\; final.
}
\]

---

# 20. Anti-Shield capacity interface

## `AntiShieldCapacityGate.lean`

Merged and compiled.

Defines a typed certificate:

```lean
structure AntiShieldCapacityCertificate
    (M cutoff : ℕ) (Slot : Type*) [DecidableEq Slot] where
  slots : Finset Slot
  charge : ℕ → Slot
  mapsTo : ...
  injectiveOn : ...
```

This is a generic finite injective-capacity interface.

It proves that if a separately constructed slot family is strictly smaller
than the Anti-Shield base population, the final set is nonempty.

### Project interpretation

This interface is valid and retained.

However:

> a capacity inequality is one possible consequence of exact arithmetic
> structure, not the assumed final destination.

---

# 21. Post-merge owner/exponent ↔ Anti-Shield adapter

## `AntiShieldOwnerExponentCapacityAdapter.lean`

Compiled successfully:

```text
9035 jobs
```

Theorem dependency output:

```text
[propext, choice, Quot.sound]
```

Defines:

```lean
antiShieldLeastTailStage
antiShieldOwnerExponentCharge
antiShieldOwnerExponentCertificate
```

For every conditional Anti-Shield tail loss `R`, chooses the least qualifying
tail stage and encodes the corresponding genuine obstruction by:

\[
\boxed{
R\mapsto
(\minFac(x_{R,p}),\,x_{R,p},\,p,\,1).
}
\]

Constructs an actual:

```lean
AntiShieldCapacityCertificate
  M cutoff TaggedOwnerExponentPoint
```

using the existing tagged owner/exponent fiber.

This proves a structural injection of Anti-Shield tail losses into the
owner/exponent state space.

---

# 22. Exact joint-owner / Anti-Shield base-tail adapter

## `AntiShieldJointOwnerBaseTailAdapter.lean`

Compiled successfully:

```text
9041 jobs
```

Recent theorem output:

```text
'FiveUP.UnitModular.antiShieldTail_has_composite_cofactor'
depends on axioms: [propext, choice, Quot.sound]
```

This module implements the exact-property route after the Gate G merge.

### 22.1 Final survivor classification

For:

\[
(M-R,M+R)=(p z,q w),
\]

with endpoint first owners `(p,q)`:

\[
\boxed{
R\in antiShieldFinal
\iff
z=1\land w=1.
}
\]

Equivalent:

\[
\boxed{
R\in antiShieldFinal
\iff
(M-R,M+R)=(p,q).
}
\]

### 22.2 Conditional tail classification

Inside the Anti-Shield base population:

\[
\boxed{
R\in antiShieldTailBlocked
\iff
z\ge2\lor w\ge2.
}
\]

Thus a tail loss means at least one endpoint is composite in the exact
first-owner/cofactor coordinates.

### 22.3 First active paired obstruction

The previously defined:

```lean
antiShieldLeastTailStage
```

is proved to be the first **active paired-obstruction stage** among all active
Gate G stages, not merely the least stage numerically above the cutoff.

### 22.4 Endpoint owner vs paired blocker

If the selected tail stage is `r₀`, then:

\[
\boxed{
p\le r_0\quad\lor\quad q\le r_0.
}
\]

This correctly preserves the distinction:

- endpoint owner = first divisor of one endpoint;
- paired blocker = first active stage obstructing either endpoint.

### 22.5 Exact tail factorization package

Every conditional tail loss has:

\[
\boxed{
(M-R,M+R)=(p z,q w)
}
\]

with:

\[
\boxed{
p z+q w=2M
}
\]

and:

\[
\boxed{
z\ge2\lor w\ge2.
}
\]

This is an exact description of the hypothetical blocked population and is a
key starting point for the next research stage.

---

# 23. Current draft — conditional tail owner structure

## `AntiShieldConditionalTailOwner.lean`

**Status:** generated / proposed; awaiting user build.

Purpose:

1. partition every conditional tail loss by its exact first active paired
   obstruction stage;
2. prove those first-tail-stage slices are pairwise disjoint;
3. prove they exhaust the entire `antiShieldTailBlockedOffsets` population;
4. strengthen the relationship between the first paired blocker and the two
   endpoint owners.

Proposed definition:

```lean
antiShieldFirstTailStageSlice M cutoff r
```

Expected exact partition:

\[
\boxed{
antiShieldTailBlockedOffsets
=
\bigsqcup_r antiShieldFirstTailStageSlice(r).
}
\]

---

## 23.1 Proposed stronger endpoint-owner theorem

The draft aims to prove:

If the first paired blocker `r₀` hits the lower endpoint, then:

\[
\boxed{r_0=p.}
\]

If it hits the upper endpoint, then:

\[
\boxed{r_0=q.}
\]

Therefore:

\[
\boxed{
r_0=p\quad\lor\quad r_0=q.
}
\]

This is stronger than the previously compiled:

\[
p\le r_0\lor q\le r_0.
\]

---

## 23.2 Proposed exact cofactor cases

For:

\[
(M-R,M+R)=(p z,q w),
\]

the draft aims to prove:

### Lower composite, upper prime

\[
z\ge2,\quad w=1
\Longrightarrow
\boxed{r_0=p.}
\]

### Lower prime, upper composite

\[
z=1,\quad w\ge2
\Longrightarrow
\boxed{r_0=q.}
\]

### Both composite

\[
z\ge2,\quad w\ge2
\Longrightarrow
\boxed{r_0=\min(p,q).}
\]

If compiled, this would give an exact first-blocker classification from the
two endpoint owner/cofactor coordinates.

Build command:

```bash
lake build AntiShieldConditionalTailOwner
```

---

# 24. Mathematical interpretation of the current kernel

The current Lean architecture has progressed beyond merely counting hits.

For every physical candidate offset `R`, the project can now represent:

\[
x=M-R,\qquad y=M+R,
\]

their two endpoint owners:

\[
p=owner(x),\qquad q=owner(y),
\]

their cofactors:

\[
x=pz,\qquad y=qw,
\]

their exact target identity:

\[
\boxed{pz+qw=2M,}
\]

their Anti-Shield status:

```text
base survivor
tail loss
final survivor
```

their later obstruction incidences:

```text
(R,r)
```

and their owner/exponent state:

```text
(true endpoint owner, endpoint, obstruction base, exponent level)
```

This provides several distinct but now connected coordinate systems for the
same physical arithmetic objects.

---

# 25. Research principle going forward

The next phase should **not assume that the proof must terminate in an
inequality**.

The project began by investigating exact properties of integers and should
continue that way.

Possible final mechanisms include:

### A. Prime availability

Exact properties of the endpoint-owner partition may force at least one
endpoint to have cofactor `1`.

### B. Prime-complement availability

For an admissible prime `p`, exact properties of the complement:

\[
2M-p
\]

may force at least one complement to be prime.

### C. Joint-owner incompatibility

The assumption that every physical candidate satisfies:

\[
z\ge2\lor w\ge2
\]

may create an impossible global arithmetic configuration.

### D. First-tail-owner rigidity

If the proposed conditional-tail-owner theorem compiles, every blocked base
candidate will be controlled by one of its own endpoint first owners.

This may strongly constrain the hypothetical all-blocked population.

### E. Factorial / CRT / exponent structure

Reset phases, first-owner layers, exponent fibers, and complementary
processions may force an exact prime-pair state.

### F. Capacity / non-saturation

A strict finite bound remains a valid route if exact structure naturally
produces it.

### G. Countercase

If exact arithmetic permits a valid configuration in which every admissible
pair is blocked, the correct outcome is to characterize and prove that
counterconfiguration.

Both positive proof and provable countercase remain valid research outcomes.

---

# 26. Recommended immediate development sequence

## Step 1 — compile `AntiShieldConditionalTailOwner.lean`

Target:

```bash
lake build AntiShieldConditionalTailOwner
```

If it compiles, record:

- job count;
- warnings;
- `#print axioms` results.

---

## Step 2 — exact first-tail-owner partition consequences

Proposed module:

```text
AntiShieldTailOwnerPartitionConsequences.lean
```

Primary goals:

1. define the tail population indexed by actual endpoint owner;
2. prove exact disjointness / coverage;
3. derive the relationship between:
   - lower owner `p`,
   - upper owner `q`,
   - first paired blocker `r₀`,
   - cofactor pattern `(z,w)`.

Target structural statement:

\[
r_0=
\begin{cases}
p,&z\ge2,\;w=1,\\
q,&z=1,\;w\ge2,\\
\min(p,q),&z\ge2,\;w\ge2.
\end{cases}
\]

No density estimate should be introduced at this stage.

---

## Step 3 — characterize the hypothetical all-blocked configuration

Proposed module:

```text
AntiShieldAllBlockedStructure.lean
```

Assume temporarily:

```lean
¬ (antiShieldFinalOffsets M cutoff).Nonempty
```

Then every base survivor must satisfy:

\[
z\ge2\lor w\ge2.
\]

Derive the exact consequences of:

\[
pz+qw=2M.
\]

Questions to formalize:

- which owner pairs `(p,q)` are possible?
- which diagonal classes `p=q` are possible?
- what divisibility of `2M` follows?
- what can be said about `min(p,q)`?
- how do cofactor sizes constrain complementary endpoint values?
- can every admissible physical offset satisfy these conditions
  simultaneously?

This should be treated as a classification problem, not initially a
cardinality problem.

---

## Step 4 — endpoint-complement exactness

Potential module:

```text
AntiShieldPrimeComplementStructure.lean
```

Investigate exact transformations:

\[
x=pz,\qquad y=2M-x.
\]

If `x` is prime (`z=1`), characterize the possible owner/cofactor states of
the complement `y`.

Likewise for prime upper endpoints.

Goal:

Determine whether exact complement arithmetic forces some:

\[
z=w=1.
\]

---

## Step 5 — joint-owner diagonal/off-diagonal split

Potential module:

```text
AntiShieldJointOwnerDiagonalSplit.lean
```

Separate:

### Diagonal

\[
p=q.
\]

Existing result:

\[
p\mid2M.
\]

Expand this to exact cofactor relations:

\[
p(z+w)=2M.
\]

### Off-diagonal

\[
p\ne q.
\]

Study:

\[
pz+qw=2M
\]

together with first-owner restrictions.

This may expose exact incompatibilities invisible in the aggregate
cardinality ledger.

---

## Step 6 — only then choose a terminal route

After exact blocked-state classification, determine which route the arithmetic
supports:

```text
exact contradiction
exact prime-complement forcing
finite exceptional family
capacity/non-saturation
CRT/factorial placement
counterconfiguration
```

Do not choose the conclusion in advance.

---

# 27. Suggested future modules

Near-term proposed modules:

```text
AntiShieldConditionalTailOwner.lean
AntiShieldTailOwnerPartitionConsequences.lean
AntiShieldAllBlockedStructure.lean
AntiShieldPrimeComplementStructure.lean
AntiShieldJointOwnerDiagonalSplit.lean
```

Possible later modules depending on what the arithmetic reveals:

```text
AntiShieldOwnerCofactorComplement.lean
AntiShieldAllBlockedContradiction.lean
AntiShieldCounterconfiguration.lean
AntiShieldFactorialPlacementBridge.lean
AntiShieldCRTPlacementBridge.lean
AntiShieldExponentCofactorBridge.lean
AntiShieldExactTerminal.lean
```

These names are provisional and should follow the mathematics rather than
forcing a predetermined proof shape.

---

# 28. Current major theorem chain

The current structural chain can be summarized as:

```text
all-integer first owner
        ↓
Nat.minFac equivalence
        ↓
prime generator reconstruction
        ↓
CRT generator compatibility
        ↓
owner × exponent fiber
        ↓
physical new-hit / prior-hit bridge
        ↓
explicit obstruction incidences (R,p)
        ↓
exact k-1 prior multiplicity
        ↓
window incidence ledger
        ↓
baseline owner occupancy ⊔ later incidence occupancy
        ↓
exact raw/prior/signed MUR geometry
        ↓
Gate G merge
        ↓
physical arithmetic pair (M-R,M+R)
        ↓
joint endpoint owners (p,q)
        ↓
cofactors (z,w)
        ↓
pz + qw = 2M
        ↓
final ↔ z=w=1
tail  ↔ z≥2 or w≥2
        ↓
first active paired blocker
        ↓
[CURRENT] determine exact relationship to endpoint owners
        ↓
[NEXT] characterize all-blocked arithmetic
        ↓
proof / finite reduction / countercase / capacity consequence
```

---

# 29. Terminology discipline

Maintain these distinctions consistently.

## Endpoint first owner

For endpoint `x`:

```lean
IsFirstOwner x p
```

Equivalent to:

```text
p = Nat.minFac x
```

under the established hypotheses.

## Paired obstruction stage

A stage `r` that obstructs either endpoint of the physical pair.

This is a property of the pair, not necessarily the same label as both
endpoint owners.

## First paired obstruction stage

The least active physical stage that obstructs the pair.

Current research indicates this should be one of the endpoint owners; the
full theorem is in `AntiShieldConditionalTailOwner.lean` awaiting build.

## Cofactor

If:

\[
x=pz
\]

with `p` the first owner of `x`, then:

\[
x\text{ prime}\iff z=1.
\]

## Exponent base

The base coordinate in an owner/exponent state need not equal the endpoint
first owner.

This is essential for representing later overlap.

---

# 30. Standing warnings

1. **Do not identify an offset `R` with an endpoint `M-R` or `M+R`.**

2. **Do not identify first owner with arbitrary later divisor.**

3. **Do not identify endpoint owner with first paired blocker without proof.**

4. **Do not treat exponent level `1` as evidence that the obstruction base is
   the first owner.**

5. **Do not replace exact paired density with `φ(E)/E`.**

6. **Do not infer universal existence from complete-block CRT averages alone.**

7. **Do not infer that a positive unused ambient fiber state is a physical
   Goldbach survivor.**

8. **Do not force a capacity inequality if exact arithmetic yields a more
   direct result.**

9. **Treat an all-blocked configuration as a mathematical object to
   characterize, not merely as a contradiction target.**

10. **A genuine countercase, if provable, is as valid a research result as a
    positive proof.**

---

# 31. Immediate next command

The current next build target is:

```bash
lake build AntiShieldConditionalTailOwner
```

After success, inspect:

```bash
#print axioms FiveUP.UnitModular.firstTailStageSlices_eq_tailBlocked
#print axioms FiveUP.UnitModular.antiShieldLeastTailStage_eq_lowerOwner_or_upperOwner
#print axioms FiveUP.UnitModular.antiShieldLeastTailStage_eq_min_owners_of_both_composite
#print axioms FiveUP.UnitModular.antiShieldTail_has_exact_first_owner_case
```

Expected acceptable dependency profile:

```text
[propext, choice, Quot.sound]
```

---

# 32. Checkpoint state

### Compiled and integrated

- all-integer first-owner lane;
- primorial / CRT adapters;
- exponent-fiber lane;
- new-hit owner/exponent bridge;
- prior-hit same/cross classification;
- prior-hit unified injection;
- exact prior-obstruction incidence ledger;
- all-generator incidence → owner/exponent bridge;
- window owner/exponent bridge;
- owner occupancy / available capacity;
- occupied owner/exponent ledger;
- residual criterion;
- Gate G physical pair matching;
- joint-owner partition;
- joint-owner cofactors;
- Anti-Shield base/tail/final ledger;
- Anti-Shield capacity interface;
- owner/exponent Anti-Shield certificate adapter;
- joint-owner Anti-Shield base-tail exact adapter.

### Awaiting build

```text
AntiShieldConditionalTailOwner.lean
```

### Next research frontier

> **Exact arithmetic structure of the hypothetical all-blocked tail population
> in the joint-owner/cofactor coordinates.**

The key state equation is:

\[
\boxed{
pz+qw=2M
}
\]

with:

\[
\boxed{
z=w=1
\iff
\text{matched prime pair}
}
\]

and, for every conditional tail loss:

\[
\boxed{
z\ge2\lor w\ge2.
}
\]

The immediate goal is to determine exactly what the first paired blocker adds
to this structure.

---

**End of checkpoint.**
