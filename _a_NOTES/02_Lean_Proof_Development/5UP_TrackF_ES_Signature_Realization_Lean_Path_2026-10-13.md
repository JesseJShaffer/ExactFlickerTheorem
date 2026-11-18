---
title: "5UP Track F — ES/EX Deployment, Signature Realization and Physical Continuation Lean Path"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "2.0"
status: "Deployment package prepared; receiving host acceptance precedes ESR development"
kernel_reference: "FiberSpace-Oct13_Staged"
track: "F / Exact Species / PrimeEX"
first_action: "Deploy accepted staged modules and verify the receiving build"
first_module: "TrackF_ES_SignatureChoiceRealization.lean"
---

# Track F ES/EX: deployment, exact realization and physical continuation

## 1. Objective and completion target

**User-approved execution order:** deploy the accepted staged modules first, then proceed with the ES implementation plan.

Connect finite prime-support/exponent choices to distinct native integers, their actual physical positions, proper-prime ownership, and matched capacity/continuation ledgers. The first implementation module after deployment is **`TrackF_ES_SignatureChoiceRealization.lean`**.

The revised chain is:

1. **ESR0:** deploy accepted A5/v0.6.0/A1/A2/L0–L4 sources into the current receiving kernel.
2. **ESR1:** realize and recover canonical support/exponent choices.
3. **ESR2:** bound finite signature families and their admitted EX depth coordinates.
4. **ESR3:** prove actual native species placement and distinct physical projection through L4.
5. **ESR4:** bridge native proper support to matched ownership/incidence/excess ledgers.
6. **ESR5:** supply certified refined capacity bounds to the accepted Track F interfaces.
7. **ESR6:** receive those bounds on source-preserving carried/entrant populations for exact signed continuation.

Completion requires native realization/reconstruction, bounded-family counting, actual-class inclusion in independently generated envelopes, physical deduplication, matched capacity certificates, and accepted receiving builds/audits.

Each reduction retains its population type: assignment labels, distinct integers, physical radii, proper-prime incidences, or capped owner cost. Reconstruction, a coordinate refinement, a class inclusion and an independent quantitative bound each have their own theorem gate.

**Current delivery:** revised path and deployable registration package. Nine proof sources have prior staged host acceptance. The receiving-kernel deployment and new ESR theorem builds require their actual host receipts. This document records no new ESR compilation.

## 2. Reviewed baseline and dependency custody

### 2.1 Current uploaded snapshot

Reviewed snapshot: [FiberSpace-Oct13_Staged](https://drive.google.com/drive/folders/1_X3grcb0QbxKubGgoBDqyAKpSzkCrsUm).

Verified baseline:

- toolchain `leanprover/lean4:v4.35.0-rc3`;
- **459 registered libraries**;
- Lake configuration SHA-256 `a0d3caa012c14f89d61c59a95a1cc5bcd2bb8426cb188e9de0049948a3cbaefb`;
- all eleven reviewed Track F ES sources match the previous accepted source pins byte for byte;
- current Track F entrypoint and reviewed BC V58/V59/V59C definitions retain their pinned interfaces;
- earlier Track A prefix/advance modules are registered; the nine newer proof-source names below are absent from the current registry.

Deployment adds those nine proof sources and one import aggregator, producing **469 libraries**. It imports the aggregator from `FiberSpaceTrackF` and adds that existing entrypoint to default targets. The existing 459 library entries and earlier default targets retain their order and definitions.

Source review and prior staged acceptance are separate from the receiving build. A full receiving-kernel build has not run in this runtime.

### 2.2 Existing surfaces to reuse

| Surface | Verified role and use |
|---|---|
| Installed ES12A | Native support/exponents, named species, full profiles, LPF/GPF roles and physical species/owner/phase partitions |
| Installed ESMIN1–3 | Profile reconstruction, root/consecutive-prime floors and repeated-signature minima |
| Installed ESMIN4–5 | Odd activation, radius envelopes, A/BC adapters and bounded physical counts/capacity |
| PEX6/PEX8 | Native exponent/depth bridges and certified PrimeEX execution |
| Accepted A5 v0.5.1 | Product bounds, diagonal and owner/species refined-count bridge; 14 reports |
| Accepted v0.6.0 pair | Fixed-GPF primorial semiprime fibers and physical Flicker; 19 reports |
| Accepted A1 v0.7.0 ProofFix1 | Primorial owner population and block transport; 22 reports |
| Accepted A2 v0.7.1 ProofFix3 | Native species/windows and binomial signature choices; 32 reports |
| Accepted consolidated L4 v0.9.3 Fix1 | L0 carrier/inverse, L1 witness/blocked, L2 proper owners/excess, L3 retained-source transport and L4 filtered placement/secant geometry; 95 reports |
| Installed BC V58/V59/V59C | Proper strikes, selected endpoint/LPF convention, raw row/prime fibers and redundancy |
| Twin T5 historical audit and C3b/C4 | Cofactor-mask/signed-count targets and native prefix/Shear interfaces; verify receiving imports before reuse |
| ET7/ET8 | Finite support/depth hierarchy and matched target transports; inputs to new EX proofs |
| Twin R8 staged handoff | Conditional algebra/extraction source; host compilation pending, separate from this accepted-source deployment |

Install **consolidated L4 Fix1 once**. Its source is 57,139 bytes with SHA-256 `c0d3e8d8032e756ae74b30980846f0d15820ac7c3d73de30bbc712259d396049`. The supplied transcript records `L4_FIX1_EXIT_STATUS=0`; its separate compiler log has all 95 reports with standard foundations. Earlier cumulative L0/L1/L2/L3 providers retain their historical role and are reconciled before sharing an import closure.

A5/v0.6.0/A1/A2 manifests provide exit-zero compilation receipts and source pins. The deployment checks these, the supplied L4 exit marker, and every staged historical report name. The former L1 source-intake gap is resolved by the reviewed consolidated L4 source.

### 2.3 Dependency direction

| Gate | Reuses | Supplies |
|---|---|---|
| ESR0 | Current registry/source map and staged receipts | Installed importable A5/A1/A2/L0–L4 basis |
| ESR1 | A2 choices and native ES reconstruction | Exact choice realization/counting |
| ESR2 | ESR1, accepted minima, PrimeEX and ET7/ET8 contracts | Bounded signature/depth catalog |
| ESR3 | ESR1–2 and L4 | Actual native classes, clipped envelopes and exact product images |
| ESR4 | Native ES profiles, L2 and BC V59C | Horizon-matched support/ownership/excess |
| ESR5 | ESR3–4 and accepted demand/capacity | Refined bounds on declared populations |
| ESR6 | ESR3–5 and L3/L4 transport | Signed carried/entrant gain/loss certificates |

New ESR modules sit downstream of the accepted parents. A2 already imports older Track F bounds; preserve that direction. The deployment aggregator imports the accepted sources, and the Track F entrypoint consumes it. Future Track A adapters consume ESR3 rather than importing new receiving modules back into A2 or L4.

## 3. Common mathematical contract

For `M >= 3`, `E = 2*M`, use the existing carrier:

```text
physicalRadii(M) = midpointParitySpace M
R <= M-3
R % 2 != M % 2
L = M-R
U = M+R
C = L*U
L+U = 2*M
C + R^2 = M^2
```

Retain the prime diagonal at `R=0` when `M` is odd and the endpoint floor of 3.

For a carrier `x >= 2`:
- `omega5UP x` counts distinct supported primes;
- `bigOmega5UP x` counts prime multiplicity;
- `nativeExponentValue x p` is certified by `NativeExponentAt` / exact scale depth;
- LPF is the least supported prime;
- greatest proper factor is `x / LPF(x)`;
- GPF is the greatest supported prime.

GPF-rooted combinatorial counting and LPF-owned obstruction counting use different indices. Their correspondence must be proved for the actual decoded carrier.

A normalized exponent shape retains repeated entries, e.g. `[2,2]`. Keep the full prime-labelled native profile on each realized member. Shape is a grouping key; the complete profile certifies reconstruction and prime-specific placement.

**Two semiprime roles:**
- witness product `C=L*U` with `Omega(C)=2` on the physical domain;
- an endpoint itself having `Omega=2`, which may be an obstruction.

Where product depth is used, prove its native multiplicative law and the endpoint guards. Shared primes add exponents; disjoint support is not required for `Omega(L*U)=Omega(L)+Omega(U)`.

## 4. ESR0 — deployment and receiving-source gate

**Package:** `5UP_TrackF_Staged_Deployment_v0_2_0.zip`.

| Accepted delivery | Proof sources | Designated reports |
|---|---:|---:|
| A5 MUR product witness v0.5.1 | 1 | 14 |
| v0.6.0 population and physical Flicker | 2 | 19 |
| A1 v0.7.0 ProofFix1 | 2 | 22 |
| A2 v0.7.1 ProofFix3 | 3 | 32 |
| Consolidated L4 v0.9.3 Fix1 | 1 | 95 |
| **Staged total** | **9** | **182** |

Deployment places the nine accepted sources byte for byte under `TrackA/Exact_Prefix_and_Advance`; registers their logical names; adds the import-only `TrackA/Integration/FiberSpaceTrackAExtensions.lean`; imports it from `FiberSpaceTrackF`; and adds that entrypoint to default targets.

The package checks 32 receiving source/configuration pins and historical acceptance. It rejects conflicting registered cumulative geometry providers, conflicting destinations and baseline drift. Generated Lean content consists of imports and consumer/audit commands.

Run after downloading to `~/Downloads`:

```bash
cd ~/Downloads
unzip -o 5UP_TrackF_Staged_Deployment_v0_2_0.zip
cd 5UP_TrackF_Staged_Deployment_v0_2_0
python3 register_staged.py ~/Fork/FiberSpaceCombined --install --build
```

Acceptance requires:

1. the reviewed toolchain, source/import map and historical source receipts;
2. sequential builds of the ten new roots in dependency order;
3. registered Track F/BC and receiving default builds;
4. a consumer importing `FiberSpaceTrackF` and resolving declarations across all stages;
5. exactly **642 ES + 71 earlier Track A + 182 staged = 895** designated reports with standard foundations;
6. installed source/configuration receipts showing only planned changes.

Writes are journaled with backups. Failure restores this transaction's source/configuration changes, preserving intervening edits. A repeat run verifies the exact installed state without copying sources again.

**Local checks:** 17 transaction/memory tests passed. Simulated compiler output tests transaction behavior; real process tests check memory monitoring. This runtime has no Lean/lake executable or workstation checkout, so the receiving compiler result comes from the host command.

**ES development gate:** receive the accepted deployment's `registration_summary.json` and installed import/source pins before building ESR1.

## 5. ESR1 — native signature-choice realization

**Proposed file:** `TrackF_ES_SignatureChoiceRealization.lean`.

### Existing construction

In `FiveUP.TrackA.PrimorialSignatureChoicesV071`:
- `earlierGenerators p` contains primes preceding the fixed prime root `p`;
- `supportChoices p k` chooses `k-1` earlier distinct primes;
- `exponentCuts k m` chooses `k-1` cut positions in `[1,m)`;
- `signatureChoices p k m` is their product.

For prime `p`, the existing theorem counts these choices:

```text
(signatureChoices p k m).card
  = (generatorCount p - 1).choose (k - 1)
      * (m - 1).choose (k - 1)
```

The realization contract adds `1 <= k <= m`. These hypotheses are necessary for interpreting the cuts as k positive exponent slots.

### Proof targets

1. Decode sorted cut positions, with boundaries 0 and m, into k positive exponent gaps summing to m.
2. Sort the chosen support together with root p, then assign the exponent gaps in that fixed order.
3. Realize the choice as a finite product of prime powers.
4. Prove its native support, exact exponents, `omega=k`, `bigOmega=m`, and `nativeGreatestPrimeFactor=p`.
5. Encode a native carrier of that state back to its support/cut choice.
6. Prove encode/decode reconstruction and injectivity using the accepted native profile reconstruction.
7. Define a height-bounded native root/depth family and prove that its cardinality is at most the existing choice count.
8. Add odd/support-cutoff restrictions as explicit subsets of the choice family. Preserve prime-equality exceptions when translating a proper-prefix condition.

Where an entire choice family fits the height, a stronger equality may follow from the same realization correspondence. The bounded upper-count bridge is the primary completion target.

### Acceptance

- Correctness covers prime powers, repeated signatures and distinct support.
- Equal exponents retain multiplicity and do not create duplicate product owners.
- Every member is represented once.
- Counting refers to distinct integer carriers, with the stated root and height.
- No witness or countercase label is used to generate the arithmetic choices.

**Research input:** existing source mathematics is sufficient to begin. Finite Python fixtures validate the constructor correspondence and boundary handling.

## 6. ESR2 — bounded signatures and activation

**Proposed file:** `TrackF_ES_BoundedSignatureActivation.lean`.

### Proof targets

1. Normalize native exponent values to a descending list/multiset while preserving their count and sum.
2. Derive the finite depth ceiling from the installed theorem `b^Omega(x) <= x`, for a certified supported-prime floor `b >= 2` and height `x <= H`.
3. Construct the candidate signature family independently of the image of already observed non-PP carriers.
4. Prove every eligible native carrier belongs to that catalog.
5. Formalize the aggregate support/depth minimum:
   - unrestricted: `2^(m-k) * product(first k primes)`;
   - odd: `3^(m-k) * product(first k odd primes)`;
   - shifted eligible-prime versions when their support hypotheses are certified.
6. Reuse the accepted descending-assignment and fixed-root signature minima for finer shape activation.
7. Certify empty height-bounded groups when their minimum exceeds H, or the required distinct primes are unavailable below the GPF root.

For odd endpoints, depth-four repeated shapes illustrate the refinement:

| Shape | Minimum eligible odd integer |
|---|---:|
| (4) | 81 |
| (3,1) | 135 |
| (2,2) | 225 |
| (2,1,1) | 315 |

The installed coarse higher-repeated species uses minimum 81. The receiving layer exposes the stronger shape-specific bounds to candidate generation.

### Exponent semantics

Retain the certified PrimeEX root depth and distinguish it from a size-derived exponent ceiling. A log/power ceiling bounds a possible depth; it is not an exact valuation.

A generic power-cutoff lemma can support a bounded catalog beyond the cube-specialized region. The existing ES12C6 demand formula keeps its own cube hypotheses until a separately proved source-count extension supplies a replacement.

### EX extension from ET7/ET8

Proposed ESR2 companion: **`TrackF_EX_BoundedDepthCoordinates.lean`**, consuming native Wave/Shear quotient/residual coordinates.

For numeric cutoff `N`, use

\[
W_N=\prod_{\substack{q\le N\\q\ \mathrm{prime}}}q,\quad
\Lambda_N=\operatorname{lcm}(1,\ldots,N),\quad A_N=N!,
\qquad W_N\mid\Lambda_N\mid A_N.
\]

Primorial support, full-modular prime-power visibility and factorial extra depth retain separate coordinates. For anchor `B`, visible depth is \(\min(v_q(n),v_q(B))\). Complete native quotient/residual reconstruction retains `n` and its exact depth certificate.

For \(a<v_q(B)\), receive exact depth `a` from \(q^a\mid n\) and \(q^{a+1}\nmid n\), using residual congruence modulo those powers. Zero residual at the largest visible power is a capped depth state; the quotient or an additional power proof determines deeper exponents.

Also receive the unique primorial-relative bracket for `q ≥ 2` and `W ≥ 1`:

\[
q^a\le W<q^{a+1},\qquad t_*=\lfloor W/q^a\rfloor.
\]

Prime index, anchor cutoff, endpoint height and total multiplicity keep distinct indices. The endpoint height supplies its own bounded-exponent proof.

At `N=6`, `W=30`, `Λ=60`, `A=720`. Integers 9 and 39 share the primorial residue and have different 3-depth. ET8 checks eleven cutoffs on 249,500 physical rows and 14,920 stage-specific target transports. Factorial-only depth occurrences refine those same endpoint coordinates.

**Counting contract:** depth refinements restrict admitted labels and certify native species. A repeated prime contributes one distinct-prime support key, with exponent stored separately. Capacity credit uses the admitted physical set and its proved inclusion/cardinality.

The composite-geometry checkpoint reinforces retaining full labelled profiles: compact statistics have collisions. Its square-divisor and divisor-depth-polynomial targets are optional consumers of those profiles.

**Strict cube-band contract:** for a composite endpoint \(n\le B<q^3\) with LPF \(q\), establish \(\Omega(n)=2\) and \(n=q\,p\), `Prime p`, `q ≤ p`. The composite/proper-owner premise is explicit. Both distinct-prime semiprimes and prime squares remain in the class.

## 7. ESR3 — physical signature placement and finite projection

**Proposed file:** `TrackF_ES_PhysicalSignaturePlacement.lean`.

### Reuse consolidated L0–L4

L4 exports `GeometricCarrierV083.physicalRadiusProductEquiv`, `GeometricWitnessV090` witness/blocked partitions, `GeometricStrikeV091` owner/excess bridges, `GeometricContinuanceV092` transport, and `GeometricInverseV093.productClass_eq_radiusImage` / `card_productClass`.

The generic exact class filter is the hook for **`TrackA_ActualSpeciesPlacement`**. ESR3 supplies the genuine native endpoint species/profile predicate and its envelope inclusion, then reuses L4 for exact product images and cardinalities.

Actual native class membership and independently generated necessary-envelope membership have separate predicates. Each profile retains prime identities, exponents and endpoint side. The depth pair is a coarser projection.

### Proof targets

1. Define bounded endpoint-choice families and their reflected pair admission at fixed M.
2. Prove unique native endpoint reconstruction and physical tuple membership.
3. Apply certified endpoint floors to the existing radius envelope:
   `B-M <= R <= M-A`, with `A <= M`, physical parity and range.
4. Prove empty ordered groups when `A+B>2*M`.
5. Add target/endpoint modulo-4 and modulo-12 compatibility as necessary admission predicates:
   - `E % 4 = 0`: endpoint residues (1,3) or (3,1), product residue 3;
   - `E % 4 = 2`: endpoint residues (1,1) or (3,3), product residue 1.
   Two odd-square endpoints therefore occupy only the second target class.
6. Transport native class predicates through the product/radius equivalence and prove direct and inverse routes describe the same admitted tuples.
7. Prove native product-depth addition and the physical product-depth-two witness characterization, if not already supplied by a reviewed receiving interface.
8. Retain full profiles for shared-prime target-depth compatibility.
9. Project the filtered candidates to **distinct** endpoint/slot/radius members and prove:
   `ActualMembers -> RefinedPhysicalEnvelope subset OriginalPhysicalEnvelope`.
10. Prove disjoint group sums or use an image/union cardinality where candidate descriptions overlap.

### ET5 and ET6 receiving contract

The latest research checkpoint reports ET5's hypothetical assignments decreasing from **54,724,082** to **11,668,916**. Its **2,333,714 tail-prime capacity incidences remained unchanged**. Use those figures as assignment-filter evidence.

A receiving module must certify the projection from assignment labels to distinct physical members before any reduction is credited to capacity. Several eligible labels attached to one radius are not several blocked radii.

ET5's independent factorization oracle covers **18 complete shells, 6,324 rows and 4,450 side-species labels**. Retain that scope in regression claims.

ET6 offers ordered residue-fiber controls. Preserve M, the integer residue signature, endpoint residues and the period quotient. The recorded periods 2310 and 4620 belong to the specific tested signature. For a general modulus, derive the actual native Wave/Shear period and finite clipped index range. A raw phase return is not a return of the full ES profile.

**Product role:** A global GPF family of C and GPF families of L/U have different roots. Declare which family is being realized and counted at every map.

## 8. ESR4 — native proper support and redundancy

**Proposed file:** `TrackF_ES_ProperSupportExcessBridge.lean`.

For a finite stage set J, define the mathematical target

```text
ProperSupport_J(x)
  = { q in nativePrimeSupport x : q in J and q < x }
```

For a physical radius:

```text
d_J(M,R)
  = card(ProperSupport_J(L) union ProperSupport_J(U))
```

### Accepted L2 balance to reuse

`GeometricStrikeV091.rawRayPrime_card_eq_blocked_add_excess` and `rawRayPrime_witness_balance` already supply

\[
I=B+X,\qquad I+G=P+X.
\]

ESR4 connects native full-profile support to that exact proper-prime fiber, preserving the native selected-endpoint/LPF policy and divisor horizon. Reuse these balances after deployment rather than constructing a competing ledger.

### Proof targets

1. Identify membership with the existing V58 proper prime strike on that endpoint.
2. Identify the projected BC raw ray-prime fiber with this union when J is its full stage envelope.
3. State the same correspondence for a specified filtered carrier S and stage set J.
4. Define the covered radius set and exact excess `sum_R (d_J(M,R)-1)`, using natural subtraction and the nonempty-fiber guard on covered radii.
5. Prove:
   `raw incidence card = covered radius card + excess`.
6. Split this identity by disjoint ES/root/signature groups.
7. Use native shared-prime/depth compatibility to constrain cross-endpoint support intersections.
8. Map Track F's prime-source fresh-tail population into the same physical carrier by its existing reflection bridge.

### Counting policies

- Prime endpoint self-divisibility contributes no proper strike.
- A prime square has one distinct supported proper prime.
- A mixed semiprime has two proper prime factors in the full ledger.
- A common prime properly striking both endpoints contributes one ray-prime incidence, with separate side-incidence accounting.
- Exponent multiplicity and distinct-strike multiplicity are different fields.

BC's full q envelope is through 2M. Track F's filtered tail first moment uses its declared active divisor horizon. Intersect with that horizon before transporting excess. In particular, the accepted distinct-semiprime credit requires the larger root to be inside the active horizon.

Keep LPF first ownership, selected BC endpoint ownership, and Track C GPF stage ownership typed separately.

## 9. ESR5 — matched refined capacity and integration

**Proposed file:** `TrackF_ES_RefinedCapacityIntegration.lean`.

### Receiving routes

**A. Candidate-envelope route**
- Prove each actual owner/source charge has a representative in the refined candidate envelope.
- Count canonical distinct projected members.
- Prove that the refined upper bound is at most the matched existing bound.

**B. Proper-incidence/excess route**
- On a fixed carrier and horizon, bound the raw incidence total and certify an excess lower bound.
- Use their exact covered-set balance to bound distinct losses.
- If both routes bound the same population, combine them by the minimum of their upper bounds.

A raw excess correction is not automatically an additional credit on a GPF capacity that already counts canonical owners once.

### Capped cost and demand

For existing stage costs, define the additional effective credit through the difference of the old and new **capped** costs. Retain the accepted resonance branch and all eligibility guards.

Reuse `es12c6Demand` and its equality to the base-safe source count under the accepted hypotheses. The target receiving result is the corresponding cardinal lower bound with the refined capacity replacing the old upper bound.

### Acceptance and installation

1. Compile and audit each staged module against its pinned parent.
2. Prove actual-loss inclusion, subset monotonicity and count correctness on the same carrier.
3. Report separately:
   - assignment counts;
   - distinct carrier/slot/radius counts;
   - proper-prime incidence counts;
   - effective changes after capping.
4. Reconcile the finite controls with native semantics.
5. Prepare the registration/import changes and resource-aware installation package.
6. Retain the existing accepted source guards and rollback behavior.
7. Verify the registered Track F target, matched A/BC dependencies and exact audit inventory.

**Completion boundary:** a reviewed, installed receiving chain and a reproducible report of its actual count/capacity effect under its stated hypotheses.

## 9A. ESR6 — signed physical species continuation

Proposed module: **`TrackF_ES_SignedPhysicalContinuance.lean`**.

L3 already proves the physical map

\[
(M,R)\mapsto(M+k,R+k),\quad
L'=L,\quad U'=U+2k,\quad C'=C+2kL.
\]

L4 supplies its retained-source secant pivot. ESR6 receives the actual native classes and independent bounds from ESR3–5 on the same map.

Define disjoint carried witness losses, carried witness gains and entrant witnesses. Prove

\[
|W_{M+k}|+|\mathrm{Loss}|
=|W_M|+|\mathrm{CarriedGain}|+|\mathrm{EntrantWitness}|.
\]

Partition these sets by species/profile and native owner. Retain aligned upper-phase conditions `q ∣ 2*k`, properness, new square-frontier owners and both endpoint bounds. Reuse unchanged lower-source Wave reconstruction.

This is the receiving interface for **`TrackA_IndependentCapacityContinuance`**. Its quantitative certificate applies independently proved lower gains and upper losses at every intermediate target. Entrants have an explicit gain convention; the accounting identity and estimates have separate acceptance records.

For **`TrackA_CounterCoverGeometry`**, plan a downstream certificate assigning every physical radius a prime/side/quotient and proper-division proof. Its inhabitation corresponds to full proper cover and the existing witness-empty predicate. ESR4 supplies the owner/fiber connection.

## 9B. Cross-track exact-solution integration

| Other path responsibility | Shared Track F interface | Scope |
|---|---|---|
| Track A `ActualSpeciesPlacement` | ESR3 actual native class/product image and envelope inclusion | Main species/geometry connection |
| Track A `PhaseSpeciesSlotGeometry` | ESR2 depths and ESR3 clipped native phase slots | Optional detailed companion |
| Track A `CounterCoverGeometry` | ESR4 owner keys and certificate-bearing cover | Downstream adapter |
| Track A `IndependentCapacityContinuance` | ESR5 bounds and ESR6 carried/entrant balance | Quantitative receiving layer |
| Twin v2 L5 prime-cofactor rails | ESR1 realization and ESR2 strict cube band | Explicit LPF/GPF and endpoint-bound adapter |
| Twin v2 L6 masks/occupancy | Native cofactor filtering and disjoint owner counts | Set-to-count bridge reusing T5 algebra |
| Twin v2 L7 return | Matched mask return with higher-owner/frontier corrections | Distinct transport from Goldbach target advance |
| Twin v2 L8/L9 estimates | Independently proved occupancy/loss envelope | Separate quantitative proof inputs |
| Twin R8 conditional bridge | Consumer after its host source/axiom acceptance | Outside this deployment |

### Exact common geometry

For an odd twin lower endpoint \(x\ge3\),

\[
M=x+1,\quad R=1,\quad L=x,\quad U=x+2,\quad C=(x+1)^2-1.
\]

A twin candidate has fixed radius 1 on a **varying midpoint**. A planned twin placement adapter specializes the same native profile/product predicates to this slice. A fixed Goldbach target fixes `M` and varies `R`; their carriers and counts remain explicit.

### Native support, root and owner conditions

For Goldbach endpoints \(L+U=E\), a shared prime divisor divides `E`. For twins \(U=L+2\), a shared prime divisor divides 2; odd endpoints have disjoint prime support. These give exact paired-profile restrictions with proper-prime guards.

On a twin cofactor rail \(n=q\,p\), `q` is LPF/first-owner and `p` is prime cofactor/GPF, with `q ≤ p`. ESR1's choice root is a **fixed GPF**; this change of role needs a proved adapter. `p=q` retains the prime-square profile.

The T5 one-residue mask applies to a clipped prime-cofactor population with `ℓ<q≤p` and explicit orientation. Receive its signed identity

\[
J_\ell=C_--(\ell-1)M_\ell
=(\ell-1)C_+-(\ell-2)C_-
\]

and cumulative discrepancy recurrence through actual native set-to-count correspondence. The R3 fixture `q=1279`, `ℓ=41`, `C_-=154`, `M_ℓ=5`, `J=-46` checks both signs.

Owner policies remain typed: native BC selected composite endpoint/LPF, twin earliest proper prime across endpoints, raw `(row,q)` incidences and side-labelled hits have distinct keys. Transferring a scalar count between policies requires a set map and cardinality proof.

### Work allocation

ESR1–5 remain the primary sequence after deployment. The EX companion and ESR6 extend its receiving contracts. Track A/twin adapters consume shared theorems once accepted. This revision runs no new Python experiment or optional sphere/inversion branch. ET9–ET11 remain the separately proposed research line; later results can supply owner/depth/continuation statements.

## 10. Proof and resource gates

### Formal requirements

- No new user axioms, `sorry`, `admit`, `decide` or `native_decide`.
- Approved foundation dependencies: `propext`, `Classical.choice`/`choice`, `Quot.sound`.
- Compiler exit status 0 and exact ordered audit names/counts.
- Separate source, compilation, audit and installation evidence.
- Use native `Nat`, finite sets, exact divisibility, quotient/residual and power arithmetic.
- Preserve physical guards around natural subtraction and integer square roots.

Deployment audits retain **642 ES + 71 earlier Track A + 182 accepted staged reports = 895**. The staged total includes A2's 32 and consolidated L0–L4's 95 designated reports. Future ESR gate totals are determined from their explicit audit inventories.

### Runtime controls for future packages

- At most six CPU cores.
- Sequential heavy targets; retain dependency caches.
- Prefer two Lean threads per heavy target.
- Use process-group PSS accounting where available; summed RSS is diagnostic and is not added to PSS.
- Preserve a host-memory reserve.
- Normal target around 12 GB accounted working memory; 15 GB panic ceiling, with exact units declared in the package.
- Record elapsed time, peak accounted memory, exit/termination reason and source pins.
- Choose meaningful module/audit checks before a full integration build.

### Boundary fixtures

Reuse:
- prime diagonal at E=6;
- prime equality (3,7) at E=10;
- composite diagonal (9,9) at E=18;
- shared proper primes across endpoints;
- root exponent versus tail exponent orientations;
- equal repeated exponents;
- first excluded signature minimum and the height just below it;
- inactive GPF rank;
- modulo-4 target-class transition;
- nonsquare product inverse rejection;
- active-horizon boundary and resonance cap.

For source-preserving continuation, the existing research map is
`(M,R)->(M+h/2,R+h/2)`, preserving L and changing U by h. Its member identities differ from comparisons at the same row index. A future continuation adapter is downstream work and is not required to finish ESR1.

## 11. Review inputs and source registry

Retrieved context covered the five requested conversations: **Track A Research Plan**, **Continue Track A Research Plan**, **Review research ledger**, **Twin Prime Proof Strategy**, and **Twin Prime Proof Strategy v2**. The interface returns relevant excerpts/continuity summaries; complete exported transcripts were unavailable. Current sources, accepted logs and full handoffs ground the implementation decisions.

Full documents reviewed include:

1. `5UP_TrackA_L0_L4_Installation_and_Mathematical_Handoff_2026-10-13.md` and the accepted Fix1 source/log: 95 audit names, native interfaces and custody.
2. `FUTURE_GEOMETRY_MODULES(1).md`, the October 13 secant/parabola/species handoff, and `5UP_TrackA_Improvements_Handoff_2026-10-12.md`: actual-species, cover and continuation responsibilities.
3. [Track A ET1–ET8 amendment](https://drive.google.com/file/d/11-wlyuTxdr1omvZDuFpowGbgCYSvERXk/view?usp=drivesdk): ET7 has 998 targets, 249,500 rows, 72 class summaries, 216 depth summaries and 18 bracket records. ET8 has 132 class summaries, 504 depth summaries, 42 bracket records, 12 period-activation records and 14,920 matched transports, with ten smoke/full CSV hashes reconciled in its handoff.
4. `5UP_Twin_Prime_Proof_Strategy_v2_Lean_Path_2026-10-12.md` and companion research roadmap: L0–L10 responsibilities and T1–T5/C-line lineage.
5. [TwinPrimesv2 R0–R7 results](https://drive.google.com/file/d/1OF4u_BrPzYHtFoKkphN3JZFPHVCyGT7_/view?usp=drivesdk) and `5UP_TwinPrimesv2_R8_Formal_Handoff_2026-10-13.md`: cofactor, distinct-owner, return and certificate fixtures; R8 conditional source remains host-pending.
6. [Composite geometry/signature/public-API checkpoint](https://drive.google.com/file/d/1YiypaVMOMxRf6egK47s3Cxfxm1oHfndl/view?usp=drivesdk): compact-signature collisions, full-profile consumers and known-factor native certificates.
7. A5/v0.6.0/A1/A2 accepted-stage manifests and exact source logs, retained in the deployment package.

Later L4 Fix1 acceptance supersedes older L4-pending/L1-intake statements. Later R8 handoff preparation supersedes the R0–R7 report's earlier R8 preparation status, while host Lean acceptance remains separate.

Finite fixture acceptance and native theorem correspondence retain their individual scopes. The package includes source/configuration pins and historical evidence for the nine accepted proof sources.

## 12. Reviewed source pins

### Accepted proof sources

| Logical module | SHA-256 |
|---|---|
| `TrackA_MURProductWitness_v0_5_1` | `a0598f6eeb96c331eb4135273d57b8e016feec700f735e9b05ec55f4f1508dbe` |
| `TrackA_PrimorialPopulation_v0_6_0` | `50dc633aaba090096491e6bcbb6aa1feb2894999e307acb0eeaab56d4cd19403` |
| `TrackA_FlickerPhysicalBridge_v0_6_0` | `a284857547c1eccca7b599bff7ef1695e89625e182ad8dd14cc153e41b676f84` |
| `TrackA_PrimorialOwnerPopulation_v0_7_0` | `d4ac22739f62828f3b5575e6d561be4f875e8d663c261427353b711e6f347802` |
| `TrackA_PrimorialBlockTransfer_v0_7_0` | `7e559af89f53b0018645447193f464d02da3a49b93ef704c9b01a32ea95ed6f0` |
| `TrackA_PrimorialSpeciesFibers_v0_7_1` | `f5530a5d3dd3d6877a4496777bb6076b1de83d4312169c1982cc900ca5c0b263` |
| `TrackA_PrimorialSpeciesWindows_v0_7_1` | `16832d194cd9fee3f68f52cedc8dcad264ef7eb2851371513f6db9a1ba853d03` |
| `TrackA_PrimorialSignatureChoices_v0_7_1` | `c2f8cf4c27dc3a61dfcfdb54d831aff184eb4fded4c60a1da8a224650ef5fc39` |
| `TrackA_L4_SecantInversePlacement_v0_9_3_Fix1` | `c0d3e8d8032e756ae74b30980846f0d15820ac7c3d73de30bbc712259d396049` |

### Current receiving pins

These 32 pins cover the reviewed deployment inputs; the table is a scoped source/configuration review of the 459-library snapshot.

```text
Core/Physical_Domain/LPFMidpointParitySpace.lean
ac82c1b0740a2dc26c536bb705d965ac0f422105ee551e9369ec1f47ecbed06d

TrackA/Exact_Prefix_and_Advance/TrackA_ExactPlacedPrefix_v0_2_1.lean
966f2db99605073990087d6bb10bf6a3b8b34fdbec90878e81c90d77650acc50

TrackA/Exact_Prefix_and_Advance/TrackA_ExactPrefixOwnerLedger_v0_1_1.lean
fa14c49e9d52bed6a94126da4071d56cef63ae450179fd630581bd18d3dc0d45

TrackA/Exact_Prefix_and_Advance/TrackA_RestrictedFrame_v0_3_1.lean
c865ae9672d8c5f93cf128ad193338b14006b30620cf9a816a84ffe2065398cc

TrackA/Exact_Prefix_and_Advance/TrackA_SignedTargetAdvance_v0_4_2.lean
6bad00349e0264fde54b694d63cdc198e81c2628222b60f0ea6762b84cc8908f

TrackBC/Capacity_and_Transfer/TrackBC_V56FrameInvariant.lean
bc05333366887574c0779dbd0c4c8bdd8a741a7150fc9a7c1b9ce2df8224ee9f

TrackBC/Capacity_and_Transfer/TrackBC_V56PrimorialPopulation.lean
daae432bba87e2b9274c8be20fd920a4cdc8b88ea49cf743129217287c5886e8

TrackBC/Capacity_and_Transfer/TrackBC_V56UniversalCountercase.lean
7579fddc613bc8d63b0ebb2d95662ae5efa5e3e9801bf85247dd57daed0b0c23

TrackBC/Capacity_and_Transfer/TrackBC_V58AntiShieldCoverage.lean
17d09f09bb344c7a8c01cbf1e2a836586b134d8f0f5dd030bcda96e2f5720c47

TrackBC/Capacity_and_Transfer/TrackBC_V58CanonicalBlockedOwners.lean
271f8d14602ca902a30ea92d6320a4e0798f86b7e3518b3da0a23bb2df080565

TrackBC/Capacity_and_Transfer/TrackBC_V58PhysicalWaveShear.lean
0daafc8ad93ba42f06b4b67278791cc36b6209262e5586caa5a17f31def369d1

TrackBC/Capacity_and_Transfer/TrackBC_V58ProperStrikeGeometry.lean
066618e0acab0bd32a8e8ae469ae18a4b04b2aaed598720e4bd2cb6fccff9da4

TrackBC/Capacity_and_Transfer/TrackBC_V59CRedundancyExcess.lean
3cad32c40d90d3483f126497097e6be7c76b50c9e88f52a51daa9dff54e30904

TrackBC/Capacity_and_Transfer/TrackBC_V59CanonicalEndpointBridge.lean
15372158d7fff9c968e0ca7562cb31109345372b50de736ad59ab533ae1744f7

TrackBC/Capacity_and_Transfer/TrackBC_V59RawStrikeFibers.lean
687e646da77b2ae0b15077edbad7509b4a617cdcee2650f49ef9ce5d943ff187

TrackBC/Integration/TrackBC.lean
ba74ac2efabe0cdcf5c6dadbf4dcce7dce3b9bd9085d74f72c3d57af46066d18

TrackF/ExactSpecies/TrackF_ES12A_OwnerDepthCompatibility.lean
46574d092390dc81a9351e619e0d784c31a111dae81aefd965cea043d649d7f4

TrackF/ExactSpecies/TrackF_ES12B_GlobalCapacityBridge.lean
a5b34d056e4fa8b6c43b94ecfde6853151502ec9598a0d86c1be25b7220d22c1

TrackF/ExactSpecies/TrackF_ES12C6_NativeDemandConstruction.lean
c679b85bf8dcaec286df13ef75904438f501ab364ddbfba8ea67c772d624e511

TrackF/ExactSpecies/TrackF_ES12_OverlapCreditSpeciesBridge.lean
63bea7a78ebf6a55f9b04c20e46ebf9d474401674e70f4f513d44f2bb12b1c7a

TrackF/ExactSpecies/TrackF_ES_BoundedCapacityIntegration.lean
957c106064e3278b4b494d80b1190c8cdadb6b32eea80735652f8c88fa16bc7b

TrackF/ExactSpecies/TrackF_ES_BoundedPhysicalCounts.lean
a7ae18afbc5b94188626825e6e4a1c65a0769c9ff926e00b7b3da51debbcfe00

TrackF/ExactSpecies/TrackF_ES_DistinctPrimeActivation.lean
9703c1c9145699fb2d58248aa864f7baa80622ca41998c569c7a1533a8760ec7

TrackF/ExactSpecies/TrackF_ES_MinimumProductBounds.lean
83edae1bce3167c0932e781d624d7476fba4d76e83eb9005277d1aea29b08fb8

TrackF/ExactSpecies/TrackF_ES_PhysicalCellActivation.lean
e5b1b2b7d5884e1c27d86915d48a9fdc989e304e6db2ba26b24a3c6e0b2b5cf0

TrackF/ExactSpecies/TrackF_ES_PhysicalCellAdapters.lean
914e561b7ec857af4c5f76e4e5ed27fda997a9196bfc9054530a880b704e317b

TrackF/ExactSpecies/TrackF_ES_RepeatedSignatureMinima.lean
e2114a7ecca65d50e0d85481f4d0bf99e52726af9ea63f160454113e5e8f6cac

TrackF/Integration/FiberSpaceCombined.lean
88502f0a84b7681c5c91013de11aece4e2fb9ce7cdae722d36515abe1265ef04

TrackF/Integration/FiberSpaceTrackF.lean
56ec88e9f51e0d1b80caba3d5773bf92f67cffe805ec78f409a758c757a3f602

lake-manifest.json
f8402d76ff2ca9dbf46eff9a3e37ff1ddcda4c8400148d8f454c0846a602a8fc

lakefile.toml
a0d3caa012c14f89d61c59a95a1cc5bcd2bb8426cb188e9de0049948a3cbaefb

lean-toolchain
fe01b15878e13f2e8ea907e8fa578aa59cca379a189394a60b7048045537f19f
```


