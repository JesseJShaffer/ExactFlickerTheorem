# 5UP-MUR-Space — complementary owner–cofactor arithmetic matching

**Local date:** 2026-09-22. **Development branch:** `~/FiberSpace_GateG`. **Main kernel:** `FiberSpace-Sept22_V8_2`. **Status:** first Lean module authored; pending Director's local Lean build. This is an independent arithmetic theorem package, not an assumption that the Goldbach outcome must follow from a capacity/saturation inequality.

## Already compiled, according to Director's local logs

- Gate G: 9,013 jobs. All-integer stage generation, prime-free modular proper paired predicate, exact physical MUR compatibility.
- Stage II common interface: 9,014 jobs. No replacement of physical universe or telescope.
- Stage III V8.2 owner-overlap bridge: 9,028 jobs. Exact same/cross prior-hit split and finite owner/exponent capacity, retaining corrections.
- Arithmetic pair matching: 9,029 jobs. Actual injective pair map `(M-R, M+R)`, blocked/matched partition, exact modular-avoidance certificate and prime-pair membership equivalence.

The 9,029-job build does not establish a new universal Goldbach existence theorem, nor is a discrepancy bound designated as the required route.

## Development principle

**Complete one self-contained arithmetic nugget, then integrate it into V8.2.** Keep the full parity-valid physical MUR midpoint domain distinct from source-prime OMC; keep arithmetic *first ownership of an endpoint* distinct from physical *first stage to block a pair*; retain endpoint-equality exceptions. No rewrite of the working kernel until the new module builds.

## Nugget A — owned lower cofactor and its complement (the attached file)

Let `E = 2*M`, choose a first owner `p` and cofactor `z`, and put `x=p*z`, `y=E-x`, and `R=M-x`. Work only with `3 ≤ x ≤ M`, `x` odd, and `IsFirstOwner x p`. Finite sets are defined by those constraints without a preselected prime list.

Targets:

1. `R ∈ midpointParitySpace M` and `arithmeticPair M R = (p*z,E-p*z)`.
2. The exact identity `p*z + y = E` and consequent `q ∣ x ∧ q ∣ y → q ∣ E`.
3. First-owner stages `p` are derived primes, not primality filters in the constructor.
4. The image sets `ownedLowerOffsetFiber M p` for distinct `p` are disjoint by uniqueness of arithmetic first owner. **These owner fibers are NOT the physical first-hit sets `modularNewHitsOdd M p`.**

The module implements all four targets with named theorems. Its compiler status is **NOT YET VERIFIED** locally.

## Nugget B — explicit same/cross divisibility and modular phases (next)

For a different prime `q`, prove `q ∣ p*z ↔ q ∣ z` for `q ≠ p`. For the opposite endpoint, establish exact residue semantics for `q ∣ E-p*z` using natural-subtraction-safe hypotheses, distinguishing `q=p` and `p∣E`. Prove that when `q∣x` and `q∣E`, then `q∣y`; when `q∣x` and `q∣y`, then `q∣E`. These are *arithmetic constraints*, not claims about the existence of any survivor.

## Nugget C — owner-labeled complementary endpoint sets

Construct finite **actual endpoint/pair** fibers and the lower-owned/upper-owned, lower-owned/upper-prime, and prime/prime portions. Express complement as a function whose involution is proved on `[0,E]`. Verify the lower-candidate convention and diagonal case separately; compare the endpoint-owner classes with V8.2 `canonicalObstructionEndpoint`, `oppositeObstructionEndpoint`, and cross-prior-hit owner data. This is a map between genuine sets, not simply a renaming of Goldbach survivors.

## Nugget D — search for an arithmetic pairing certificate

Propose explicit maps between the owner-labeled classes using the cofactor and CRT constraints, and check on finite data for collisions, omitted elements, and prime/endpoint exceptions. A theorem strong enough to force a prime/prime match must supply a *new arithmetic construction or principle*, not rephrase `arithmeticMatchedPairs_nonempty_iff_modularCertificate` or assume nonemptiness of its target.

## Optional integration after nugget certification

Test additive imports in a **copy** of `FiberSpace-Sept22_V8_2`, verify source/manifest compatibility, retain the V8.2 signed-discrepancy and sliding-window branches as optional consumers, and promote only certified module files. Do not merge the entire development folder into the primary kernel.

## Current build instruction

Copy `UnitModularComplementaryOwnerCofactor.lean` beside the already compiled `UnitModularArithmeticPairMatching.lean` in `~/FiberSpace_GateG` and run:

```bash
cd ~/FiberSpace_GateG
set -o pipefail
lake build UnitModularComplementaryOwnerCofactor.lean 2>&1 | tee UnitModularComplementaryOwnerCofactor-build.log
```

Return the complete output on failure, or the final `#print axioms` and `Build completed successfully` lines on success. No `lake update`; do not overwrite any compiled module.
