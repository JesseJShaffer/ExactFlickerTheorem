# R019 — Native Cube-Safe First-Owner Transport: Lean and Mathematical Handoff

**Stage:** source draft only; **not compiled**. Do not install or edit pinned kernel sources. **Parent:** canonical R018 immutable registry SHA256 `38949dcca4b4668b34cdfd06a191c6d3773970ecdc98ede95972842c72e8e3e7`. The R017-derived cube-safe branch was rebased as R019 to avoid conflicting R018 histories.

## Exact new mathematical reduction

For `E=2*M≥6`, define `N = Nat.floor` of the cube root of `E-3`, so `(N+1)^3>E-3`. Use **proper** primes `p<n` for base exclusions on both `x` and `E-x`, where odd `3≤x≤M`. This retains prime-self endpoints. A composite endpoint `n` surviving the base sieve has every prime factor `>N`; the cube bound prevents three prime factors counted with multiplicity. Thus `n=p*q` with `N<p≤q` prime. The **unique** first owner is the only prime divisor `r` with `r*r≤n`, and no earlier-prime Bonferroni is needed inside one endpoint.

Let `S` be the two-sided base-safe odd carrier, `Lbad` its lower-composite subset, `Ubad` its upper-composite subset. For `1≤width≤M-1`, the native H5 weight at lower x is `min(width,M-width,x-1,M-x+1)`, also counted by starts `a=2..M+1-width` satisfying `a≤x<a+width`. Then

`weightedGoldbach = weight(S) - weight(Lbad) - weight(Ubad) + weight(Lbad∩Ubad)`.

`restrictedJointOwner E N K` is a subset of this final overlap by the square owner guard, so the **noncircular finite certificate**

`Bcube = weight(S) - weight(Lbad) - weight(Ubad) + weight(restrictedJointOwner) ≤ weightedGoldbach`.

It is increasing in `K`. At K=N there is no cross credit and positivity of `weight(S)>weight(Lbad)+weight(Ubad)` suffices. **Do not assume this positivity for all E**. The raw odd-multiple sums are valid upper bounds on bad populations only when each contribution carries its clipped H5 weight; dropping weights for width>1 is invalid.

## Ordered Lean proof tasks

1. Compile the stand-alone definitions file `5UP_R019_CubeSafe_FirstOwner_Adapter_Draft.lean` in a detached pinned Mathlib workspace. Resolve any syntax/type issues without modifying source files inside installed kernel. Run `#print axioms` on newly proved lemmas and a full dependent import build; do not equate source syntax with kernel acceptance.
2. `properSmallPrime` and `baseSafe`: prove `Nat.minFac` characterization for composite numbers and the self-prime endpoint guard; include E=6, 8, x=3, and p=q resonance.
3. `cubeEndpointSemiprime`: induction on prime factors, using `(N+1)^3 > E-3` and every prime factor `>N`. Prove `squareGuardOwner` is iff unique first owner; separate the square p=q case.
4. Disjointness of lowerOwnerCell p and p′ and of upperOwnerCell q and q′. For cross pair p,q, prove CRT compatibility `p≠q` coprime or `p=q` requires `p|E`; preserve all physical inequalities.
5. Bridge H5 `slidingStartCoverageMultiplicity_eq_min_four` from offset `R=M-x`, maintaining `x∈[3,M]`, `1≤width≤M−1`. Avoid identifying Track B ray / Track C prime-source carriers with R019's full odd lower carrier.
6. Prove weighted four-cell identity over ℤ and the restricted-credit subset inequality `cubeMargin≤sum weightedGoldbach`. Compile the conditional `cubeMargin>0` Goldbach consumer with only ordinary Lean/Mathlib axioms.
7. **Quantitative open gate:** prove a global strict margin with a specified cutoff `N(E)`, width policy, and feasible uncomputed tail/cross credit; or exhibit a mathematical counterexample to that specific policy. Bounded scans are not substitutes.

## Native source references and evidence classes

- H5 `LPFSlidingCoverageWeights.lean` exact min-four weight, window incidence (source-reviewed earlier; no new compilation).
- TrackC S02-10G5 `TrackC_ResonanceCappedCapacity`, `TrackC_ProperFactorWheelCredit`, `TrackC_ResidualSlackDecomposition`: source-reported native cube cutoff `2*M<(N+1)^3`, prime-source guard and conditional first-tail upper. **Different carrier** from two-sided R018.
- TrackC S02-10H import-only `TrackC.lean` closes 58/58 source review; no fresh compile.
- TrackBC S02-11A `TrackBC_CountercaseEquivalence`, `TrackBC_SpeciesCofactorBounds`, `TrackBC_SpeciesPrunedRayCapacity`, `TrackBC_ESNativeCofactorFloor`, `TrackBC_ESPhysicalSpeciesCapacity`: native source-reported conditional capacity, physical ray and species-injection guards. All-even strict inequality remains premise.
- V71 C12 host-accepted isolated staging (unchanged); V71 C13 ProofFix1 host receipt not verified.

## Independent tests and negative regressions

Primary: **1,204 target values / 14,192 configurations**. Independent SPF oracle: **193 targets / 766 configurations**. `E=2000,N=12,width=1`: two-sided base-safe S=79, lower composite 16, upper composite 31, cross both 5; Bcube(K=N)=32, actual prime-pair count 37. At E=100000,N=46 zero-credit Bcube=642 vs prime-pair count 810. A weaker, raw odd-ray upper cap yields nonpositive bounds in **13,208** configurations and does not support a uniform margin. Without the cube guard the semiprime claim fails: E=690,N=5,x=343=7³ (216=(N+1)³≤E−3).

Host resource limits: keep each test ≤570 seconds and under 8 GiB RAM, log complete command/return code/axioms; this file is a handoff, not a host compilation receipt. Upload any host outputs as new versioned artifacts; never overwrite earlier registries.
