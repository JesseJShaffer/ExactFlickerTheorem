# 5UP Track B — Countercase Ray Lean Path
**Date:** 2026-09-25  
**Current kernel baseline:** `Third Round/FiberSpace-Sept25_V1_1`  
**Track definition:** Track A = positive Goldbach proof; Track B = exact countercase / counterproof route.

## 1. Current Track B interpretation

Track B does not begin by estimating the number of Goldbach survivors. It begins by defining the exact state that a counterexample would require.

For midpoint `M`, cutoff `N`, and the existing strict physical Anti-Shield definitions:

\[
\operatorname{AntiShieldAllBlocked}(M,N)
\]

means the final physical survivor set is empty. Therefore every base survivor must be caught by a strict active tail obstruction.

The current kernel already formalizes this through:

- `AntiShieldBaseTailLedger`
- `AntiShieldConditionalTailOwner`
- `AntiShieldTailOwnerPartitionConsequences`
- `AntiShieldAllBlockedStructure_v2`
- `AntiShieldPrimeComplementStructure`

The new primorial work supplies an independent family of candidate points which are guaranteed to avoid every base obstruction through a chosen cutoff:

- `AntiShieldPrimorialRay`
- `AntiShieldPrimorialCRTExistence`

The Track B strategy is to combine these two facts.

## 2. Canonical paired-safe CRT ray

For target `E = 2*M` and cutoff `N`, the kernel defines a canonical CRT residue

\[
a_{M,N}
=
\operatorname{pairedPrimorialCRTResidue}(2M,N)
\]

such that for every prime `p ≤ N`,

\[
a_{M,N}\not\equiv 0\pmod p,
\qquad
a_{M,N}\not\equiv 2M\pmod p.
\]

Let

\[
P_N=\prod_{\substack{p\le N\\p\ \text{prime}}}p
\]

and define the ray

\[
X_k=kP_N+a_{M,N}.
\]

Every point on this ray preserves the same safe base residues. When

\[
3\le X_k\le M,
\]

the offset

\[
R_k=M-X_k
\]

belongs to the physical midpoint parity space and escapes every strict base obstruction stage through `N`.

Thus:

\[
R_k\in\operatorname{antiShieldBaseOffsets}(M,N).
\]

## 3. Exact Track B reduction

Assume the countercase:

\[
\operatorname{AntiShieldAllBlocked}(M,N).
\]

Since every base survivor is tail-blocked,

\[
R_k\in\operatorname{antiShieldTailBlockedOffsets}(M,N).
\]

The existing first-tail-owner machinery then supplies a canonical selected stage

\[
r_k=\operatorname{antiShieldLeastTailStage}(R_k)
\]

with

\[
N<r_k
\]

and

\[
\operatorname{modularProperPaired}(M,r_k,R_k).
\]

Therefore every physically placed canonical safe ray point forces a **strict tail owner above the entire base cutoff**.

This is a necessary structural condition on a hypothetical Goldbach counterexample, not a survivor-density estimate.

## 4. Owner/cofactor consequence

The compiled all-blocked classification writes the physical endpoints as

\[
(M-R_k,\;M+R_k)=(p z,\;q w)
\]

with

\[
pz+qw=2M.
\]

Under the countercase, exactly one of the following must hold:

\[
2\le z,\quad w=1,\quad N<p,
\]

or

\[
z=1,\quad 2\le w,\quad N<q,
\]

or

\[
2\le z,\quad 2\le w,\quad N<\min(p,q).
\]

So the countercase must assign every safe physical ray point to an admissible endpoint-owner configuration whose responsible first owner lies above `N`.

This is the structure to attack next.

## 5. Finite physical ray population

Define the finite set

\[
\mathcal R_{M,N}
=
\{R\in\operatorname{midpointParitySpace}(M):
\exists k,\;
M-R=kP_N+a_{M,N}\}.
\]

The first Lean population theorem aims to prove

\[
\mathcal R_{M,N}
\subseteq
\operatorname{antiShieldBaseOffsets}(M,N).
\]

Under the all-blocked hypothesis,

\[
\mathcal R_{M,N}
\subseteq
\operatorname{antiShieldTailBlockedOffsets}(M,N).
\]

Hence every member receives a strict active owner above `N`.

This produces the finite population that a Track B capacity or impossibility argument must saturate.

## 6. Lean modules drafted today

### `AntiShieldCountercaseRayReduction.lean`
**Status:** drafted, local build pending.

Definitions:

- `antiShieldCanonicalCRTRayPoint`
- `antiShieldCanonicalCRTRayOffset`

Theorems:

- `antiShieldCanonicalCRTRay_safe`
- `antiShieldCanonicalCRTRayPoint_odd`
- `antiShieldCanonicalCRTRayOffset_mem_base`
- `antiShieldAllBlocked_canonicalCRTRayOffset_mem_tail`
- `antiShieldAllBlocked_canonicalCRTRay_firstStage_gt`
- `antiShieldAllBlocked_canonicalCRTRay_exists_tail_obstruction`
- `antiShieldAllBlocked_canonicalCRTRay_exists_prime_tail_owner`

### `AntiShieldCountercaseRayOwnerStructure.lean`
**Status:** drafted, local build pending.

Theorems:

- `antiShieldAllBlocked_canonicalCRTRay_exact_owner_cases`
- `antiShieldAllBlocked_canonicalCRTRay_has_endpoint_owner_above_cutoff`

This module specializes the existing all-blocked owner/cofactor theorem to the canonical safe ray.

### `AntiShieldCountercaseRayPopulation.lean`
**Status:** drafted, local build pending.

Definitions:

- `antiShieldCanonicalCRTRayOffsets`

Theorems:

- `mem_antiShieldCanonicalCRTRayOffsets_iff`
- `antiShieldCanonicalCRTRayOffsets_subset_base`
- `antiShieldCanonicalCRTRayOffsets_subset_tail_of_allBlocked`
- `antiShieldCanonicalCRTRayOffsets_have_tail_owner_of_allBlocked`

## 7. Next Track B modules

### `AntiShieldCountercaseTailSlot.lean`
Define a non-circular finite slot family for admissible tail-owner assignments.

Potential slot information:

- selected owner stage `r>N`;
- lower/upper endpoint side;
- first-owner label;
- endpoint cofactor;
- owner-exponent fiber;
- canonical target phase;
- factorial/primorial bracket phase.

The slot definition must not use final-survivor membership.

### `AntiShieldCountercaseRayInjection.lean`
Construct a map

\[
\mathcal R_{M,N}\to\mathcal S_{M,N}
\]

from the physical canonical-ray population to admissible tail-owner slots and prove the required injectivity or bounded multiplicity statement.

### `AntiShieldCountercaseTailCapacity.lean`
Prove an arithmetic upper bound

\[
|\mathcal S_{M,N}|<
|\mathcal R_{M,N}|
\]

for a valid cutoff/phase policy.

This is the direct contradiction form:

\[
\operatorname{AntiShieldAllBlocked}(M,N)
\Longrightarrow
|\mathcal R_{M,N}|
\le
|\mathcal S_{M,N}|
<
|\mathcal R_{M,N}|.
\]

### `AntiShieldCountercasePhaseCompatibility.lean`
Use the arbitrary-anchor/factorial/primorial phase modules to remove owner assignments that are phase-incompatible with the exact target.

Relevant existing kernel:

- `AnchoredModularBracket`
- `FactorialBracketIdentity`
- `FactorialResetBracketAdapter`
- `CommonAnchorPhaseBridge`
- `FactorialPrimorialPhaseAdapter`
- `ModularBracketIdentity`
- `AnchoredPhaseTranslation`
- `FactorialPrimorialPhaseCompatibility`

### `AntiShieldCountercaseImpossible.lean`
Ultimate Track B theorem target:

\[
3\le M
\Longrightarrow
\neg\operatorname{AntiShieldAllBlocked}(M,N(M))
\]

for a proven cutoff policy `N(M)`.

The proof may be a strict capacity contradiction, a phase incompatibility, a descent, or another exact structural impossibility. The architecture should not assume in advance that only one type of contradiction can close Track B.

## 8. Build order for today's draft

```bash
lake build AntiShieldCountercaseRayReduction
lake build AntiShieldCountercaseRayOwnerStructure
lake build AntiShieldCountercaseRayPopulation
```

If all three succeed, add them to `lakefile.toml` and run:

```bash
lake build
```

Then record:

- exact source hashes;
- theorem types;
- axiom output;
- full build job count.

## 9. Proof-status discipline

Current claims:

- the primorial paired-safe residue existence theorem is already in the current kernel;
- the all-blocked base→tail structure is already in the current kernel;
- today's three modules are **drafted but not compiled here**;
- no universal Track B contradiction is claimed yet;
- the next proof-critical task is a non-circular tail-owner capacity/phase restriction on the finite canonical-ray population.

## 10. Central Track B statement

The new reduction can be summarized as:

\[
\boxed{
\begin{array}{c}
\text{paired-safe physical CRT ray point}\\
\Downarrow\\
\text{base survivor}\\
\Downarrow\quad(\text{assume countercase})\\
\text{tail loss}\\
\Downarrow\\
\text{first strict owner}>N\\
\Downarrow\\
\text{exact owner/cofactor/phase constraints}
\end{array}}
\]

Track B now asks whether all members of the finite safe-ray population can satisfy those tail constraints simultaneously.
