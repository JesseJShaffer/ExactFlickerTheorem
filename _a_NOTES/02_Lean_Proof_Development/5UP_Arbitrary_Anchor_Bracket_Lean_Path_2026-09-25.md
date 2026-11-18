# 5UP Arbitrary-Anchor / Bracket Lean Path
**Date:** 2026-09-25  
**Project:** 5UP-MUR-Space / FiberSpace  
**Purpose:** Formalize arbitrary-anchor phase translation, factorial/primorial phase compatibility, and an Anti-Shield block+remainder capacity path without coupling this work to the two V3 targets currently under repair.

## 1. Current branch position

The current V3 line already contains the core Unit/Anti-Shield structures needed downstream:

- `AntiShieldBaseTailLedger.lean`
- `AntiShieldCapacityGate.lean`
- `AntiShieldRawBaseEnvelope.lean`
- `AntiShieldTailRawFirstMoment.lean`
- `AntiShieldConditionalTailOwner.lean`
- `AntiShieldTailOwnerPartitionConsequences.lean`
- `AntiShieldOwnerExponentCapacityAdapter.lean`
- `AntiShieldJointOwnerBaseTailAdapter.lean`
- `AntiShieldAllBlockedStructure_v2.lean`
- `AntiShieldPrimeComplementStructure.lean` (newer branch)
- `AntiShieldFactorialPhaseTransport.lean` (newer branch)
- `UnitModularTargetShield.lean` (newer branch)
- `UnitModularSignatureComplementBridge.lean` (newer branch)

The currently reported build failures are:

- `ModularSignatureKernelOperations`
- `UnitModularPrimeSourcePhysicalBridge`

This bracket/phase work is deliberately drafted so that its first three modules do **not** depend on either failing target. The Anti-Shield capacity interface depends only on the already established first-moment path.

## 2. Mathematical idea

Let `A` be an exact anchor and `B > 0` a chosen period/reset base. Define

\[
q=\left\lfloor\frac{A}{B}\right\rfloor,\qquad r=A\bmod B.
\]

Then

\[
A=qB+r,\qquad 0\le r<B,
\]

so

\[
qB\le A<(q+1)B.
\]

The reverse distance to the next multiple is

\[
s=(q+1)B-A=B-r,
\]

hence

\[
r+s=B.
\]

The key arbitrary-anchor principle is:

\[
d\mid B
\quad\Longrightarrow\quad
A\bmod d=(A\bmod B)\bmod d.
\]

For a forward walk by `t`,

\[
d\mid B
\quad\Longrightarrow\quad
(A+t)\bmod d=((A\bmod B)+t)\bmod d.
\]

Therefore a zero-reset anchor is only the special case `r = 0`. The modular period is unchanged; an arbitrary anchor shifts the phase.

### Factorial specialization

For `B = n!`, every positive `d ≤ n` divides `n!`. Therefore one factorial remainder controls every lower residue:

\[
A\bmod d=(A\bmod n!)\bmod d.
\]

And for a walk,

\[
(A+t)\bmod d=((A\bmod n!)+t)\bmod d.
\]

This is the exact formal version of the “pattern walk” idea.

### Factorial/primorial compatibility

Let `F` and `P` be two bases that need not divide one another. Let

\[
g=\gcd(F,P).
\]

For the same exact anchor `A`,

\[
(A\bmod F)\bmod g=(A\bmod P)\bmod g.
\]

Thus factorial and primorial coordinates share a mandatory phase on their common modulus support. A later CRT theorem can combine compatible phases into a residue modulo `lcm(F,P)`.

## 3. Anti-Shield use

The currently compiled independent first-moment path has the form

\[
|T(M,c)|\le B_1(M,c),
\]

with

\[
B_1(M,c)<|H(M,c)|\Longrightarrow G(M)>0.
\]

The bracket path should refine the arithmetic side into

\[
B_{\mathrm{bracket}}
=
q\cdot C_{\mathrm{full}}
+
C_{\mathrm{partial}}(r)
+
C_{\mathrm{endpoint}},
\]

where:

- `q` is the number of complete periodic blocks;
- `C_full` is the exact cost of one complete period;
- `r` is the anchor/interval phase remainder;
- `C_partial(r)` is the phase-sensitive incomplete-block cost;
- `C_endpoint` preserves strict/proper endpoint corrections.

This capacity must remain independent of:

- `antiShieldTailBlockedOffsets`;
- final survivor membership;
- `goldbachSet`.

The mathematical target remains:

\[
\operatorname{tailRawFirstMoment}(M,c)
\le B_{\mathrm{bracket}}(M,c)
<
|\operatorname{rawSafeBase}(M,c)|.
\]

The first inequality is arithmetic/CRT counting. The second is the non-saturation theorem.

## 4. New Lean module path

### Module A — `ModularBracketIdentity.lean`
**Status:** drafted 2026-09-25; local build pending.

Purpose: generic quotient/remainder geometry independent of factorials and primes.

Draft theorem targets:

- `bracket_reconstruct`
- `bracket_phase_lt`
- `bracket_lower_le`
- `bracket_lt_upper`
- `bracket_reverse_eq`
- `bracket_phase_add_reverse`

Acceptance: exact half-open bracket and reverse-distance identities compile in the pinned FiberSpace toolchain.

### Module B — `AnchoredPhaseTranslation.lean`
**Status:** drafted 2026-09-25; local build pending.

Purpose: show that divisors of the base see only the bracket phase.

Draft theorem targets:

- `anchored_mod_eq_phase_mod`
- `anchored_add_mod`
- `factorial_phase_controls_lower_mod`
- `factorial_remainder_controls_lower_mod`
- `factorial_phase_walk`

Acceptance: no use of `ModularSignatureKernelOperations`; no dependence on prime-source restriction.

Signed forward/reverse transport should continue to use the existing `AntiShieldFactorialPhaseTransport` ZMod machinery rather than duplicating natural-number subtraction semantics.

### Module C — `FactorialPrimorialPhaseCompatibility.lean`
**Status:** drafted 2026-09-25; local build pending.

Purpose: formalize shared phase across non-nested factorial/prime-product bases.

Draft theorem targets:

- `bracket_phases_agree_mod_gcd`
- `remainders_agree_mod_gcd`
- `factorial_primeProduct_phase_compatibility`

Future extension after first compile:

- existence of a common compatible phase modulo `lcm(F,P)`;
- uniqueness in `[0,lcm(F,P))`;
- specialization to the project's preferred primorial representation;
- translation to existing CRT anchor families.

### Module D — `AntiShieldBracketCapacity.lean`
**Status:** drafted interface 2026-09-25; local build pending.

Purpose: establish the independent block+remainder capacity shape without pretending the open quantitative estimate is already proved.

Definitions:

- `PeriodicCapacityProfile`
- `bracketCapacity`

Draft theorem:

- `antiShield_goldbach_of_bracketCapacity`

The theorem consumes an independently proved inequality

\[
\operatorname{tailRawFirstMoment}\le\operatorname{bracketCapacity}
\]

and a strict inequality against `rawSafeBase.card`, then reuses the compiled first-moment Goldbach gate.

## 5. Next modules after the four drafts compile

### `AntiShieldBracketCRTCount.lean`
Build the actual complete-block and partial-block count for raw tail incidences. Reuse:

- `LPFCRTCosetIntersections`
- `LPFAffineIntersectionCounts`
- existing physical parity domain
- strict/raw endpoint distinction

Required output:

\[
\operatorname{tailRawFirstMoment}(M,c)
\le
\operatorname{bracketCapacity}(N,P).
\]

No final survivor set may occur in the definition of the bound.

### `FactorialPrimorialLCMTranslation.lean`
Complete the factorial↔primorial translation:

\[
r_F\equiv r_P\pmod{\gcd(F,P)}
\]

plus generalized CRT reconstruction modulo `lcm(F,P)`.

This should bridge to the existing CRT orbit/anchor APIs rather than creating a second CRT framework.

### `AntiShieldBracketEndpointCorrection.lean`
Separate:

- periodic raw incidence;
- non-strict endpoint equality;
- proper/strict obstruction.

The goal is to prevent a clean periodic count from accidentally deleting the endpoint exceptions already preserved in `AntiShieldRawBaseEnvelope`.

### `AntiShieldBracketNonSaturation.lean`
Proof-critical stage:

\[
B_{\mathrm{bracket}}(M,c)<|\operatorname{rawSafeBase}(M,c)|
\]

for an explicitly chosen cutoff/period/phase policy.

This is not to be supplied as an assumption in the final theorem.

### `AntiShieldGateGBracketClosure.lean`
Only after a genuine uniform non-saturation theorem exists:

- feed it to the current Anti-Shield first-moment/capacity gate;
- recover actual `goldbachSet M` nonemptiness;
- isolate finite/small-target closure separately.

## 6. Exact block-count identity to formalize

For a `B`-periodic predicate `P`, and `N=qB+r`,

\[
\sum_{x<N}1_P(x)
=
q\sum_{x<B}1_P(x)
+
\sum_{x<r}1_P(x).
\]

This should become a generic finite-count theorem before it is specialized to Anti-Shield raw incidence.

Important restriction: only genuinely periodic predicates may use this identity directly. First-owner conditions, square-root cutoffs, properness, and changing stage ranges require explicit correction or a fixed local regime.

## 7. Build order for the current draft package

```bash
lake build ModularBracketIdentity
lake build AnchoredPhaseTranslation
lake build FactorialPrimorialPhaseCompatibility
lake build AntiShieldBracketCapacity
```

After individual builds pass:

```bash
lake build
```

Then audit theorem assumptions/axioms and add the exact source hashes to the next checkpoint.

## 8. Proof-status discipline

- The mathematical bracket and phase identities are exact.
- The new Lean files are drafts until the user's local build succeeds.
- `AntiShieldBracketCapacity` is only a consumer/interface theorem at this stage.
- No universal Anti-Shield non-saturation result is claimed.
- The current failures in `ModularSignatureKernelOperations` and `UnitModularPrimeSourcePhysicalBridge` remain separate debugging work.
- Do not silently replace the established Unit/first-owner/MUR APIs with duplicate definitions.

## 9. Immediate implementation sequence

1. Compile `ModularBracketIdentity`.
2. Repair only syntax/API issues found by Lean.
3. Compile `AnchoredPhaseTranslation`.
4. Compile factorial/prime-product gcd compatibility.
5. Compile the Anti-Shield capacity interface.
6. Add the generic exact periodic block-count theorem.
7. Specialize it to the physical raw-tail incidence sets.
8. Compare the new bracket capacity numerically and formally against the current `tailRawFirstMoment`.
9. Only then attack uniform strictness.
