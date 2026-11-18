---
title: "5UP Track F — Exact Species Signature Realization and Physical Capacity Lean Path"
date: "2026-10-13"
timezone: "America/Phoenix"
version: "1.0"
status: "Source-grounded implementation plan; new ESR modules are proposed"
kernel_reference: "FiberSpace-Oct13_A-L1_BC-59c"
track: "F / Exact Species / PrimeEX"
first_module: "TrackF_ES_SignatureChoiceRealization.lean"
---

# Track F ES: signature realization, finite grouping, and physical capacity

## 1. Objective and completion target

Extend the accepted Exact Species framework by connecting finite prime-support/exponent choices to distinct native integer carriers, then to their actual reflected physical positions.

The intended chain is:

1. Realize and recover canonical support/exponent choices.
2. Bound and activate their finite signature families.
3. Project admitted candidates to distinct physical members.
4. Express proper-strike redundancy through native support profiles on a specified carrier and divisor horizon.
5. Supply a certified refined bound to the existing Track F demand/capacity interfaces.

The first module is **`TrackF_ES_SignatureChoiceRealization.lean`**. It reuses the staged A2 combinatorial construction. The next work is its native realization and counting bridge.

Completion means a compiled, audited receiving layer with:
- unique native realization and exact reconstruction;
- bounded-family cardinality bounds;
- actual-loss inclusion in an independently generated refined envelope;
- physical counting with canonical ownership and deduplication;
- a capacity bound no larger than the matched accepted bound;
- an installation package after the staged proof gates pass.

A numerical reduction must be attributed to its actual counting population: assignment labels, distinct carriers, physical radii, proper-prime incidences, or capped owner costs. These are different ledgers.

**Scope of this deliverable:** the Lean path and its source review. ESR0–ESR5 below are proposed development gates; this document does not record new ESR compilation or installation. ESMIN1–ESMIN5 remain the accepted baseline.

## 2. Reviewed baseline and dependency custody

### 2.1 Current uploaded snapshot

Reviewed snapshot: [FiberSpace-Oct13_A-L1_BC-59c](https://drive.google.com/drive/folders/1kWOzrJIJq-BVpZuyirEf5WhdA1rz3j2x).

Source inspection established:
- toolchain: `leanprover/lean4:v4.35.0-rc3`;
- `lakefile.toml`: **459 registered Lean libraries**;
- the eleven Track F ES sources match the previously reviewed I59C/October 11 sources byte for byte;
- the Track F entrypoint retains imports of `FiberSpaceCombined`, `TrackF_ES12B_GlobalCapacityBridge`, `TrackF_ES12C6_NativeDemandConstruction`, and `TrackF_ES_BoundedCapacityIntegration`;
- BC V59C's redundancy source retains its reviewed hash.

The active Lake configuration does **not** register the new A-L0/A-L1 or A2 module names. The main Track A source directories and `tracka_runs` inventory inspected in this snapshot contain the earlier installed/staged files. Use separately received staged sources and receipts as explicit dependencies until their current import placement is verified. The snapshot's name identifies the user's checkpoint; registration and source custody are verified separately.

No full kernel build was run for this planning document.

### 2.2 Existing surfaces to reuse

| Surface | Evidence and intended use |
|---|---|
| Installed ES12A | Native support, exact exponents, named species, full profiles, LPF states, GPF labels, physical species/owner/phase partitions, shared-prime target-depth compatibility |
| Installed ESMIN1–3 | Full-profile reconstruction, uniform/root floors, consecutive-prime floors, fixed-root signature minima and descending-exponent minimization |
| Installed ESMIN4–5 | Odd species activation, certified radius envelopes, A/BC adapters, bounded physical counts and capacity integration |
| PEX6/PEX8 | Native exponent/depth correspondence and certified executable PrimeEX depth |
| Staged A2 v0.7.1 | Support choices, exponent cuts and their binomial count; native frame/window fibers |
| Staged A-L0 v0.8.3 Fix1 | Native physical carrier and integer product/radius bijection; source inspected, hash matches the accepted handoff |
| A-L1 v0.9.0 Fix1 receipt | 24 L1 theorem reports, plus 17 L0 reports, using standard foundations; witness/blocked and product transports. Its current source hash and complete dependency payload must be pinned before import |
| Installed BC V58/V59/V59C | Proper prime strikes, physical coverage, selected composite endpoint, raw ray-prime fibers, and exact redundancy balance |

A2's manifest reports three successful compile return codes, 32 foundation reports, `installed=false`, `merged=false`. Its three module hashes match the inspected sources.

The A-L1 Fix1 log reports the `FiveUP.TrackA.GeometricWitnessV090` interfaces, including:
- `witnessRadii_eq_v56`;
- `blockedRadii_eq_v58Proper` and `blockedRadii_eq_v58RawCovered`;
- `witness_blocked_cover`, `witness_blocked_disjoint`;
- `card_witnessProducts`, `card_blockedProducts`;
- `allBlockedNative_iff_perfectAntiShield`.

Those names are receipt-grounded. Obtain the exact source and execution receipt before building a receiving import. A printed axiom log and active Lake registration are separate evidence.

### 2.3 Dependency direction

| New gate | Reuses | Supplies |
|---|---|---|
| ESR1 | A2 choices; installed ES reconstruction | Native choice realization and finite count bounds |
| ESR2 | ESR1; installed signature minima and PrimeEX | Bounded signature catalog and activation certificates |
| ESR3 | ESR1–2; A-L0/L1 placement; installed physical ES interfaces | Distinct physically admitted candidate members |
| ESR4 | Native ES profiles; BC V59C; exact filtered carrier/horizon | Proper-support and redundancy identities |
| ESR5 | ESR3–4; accepted ES12C6/bounded-capacity interfaces | Matched refined capacity and audited integration |

New receiving modules sit downstream. Preserve the existing ES core, A2, A-L0/L1, and BC source definitions. A2 already imports accepted ES bounds; importing a new receiving module back into those parent modules would create the wrong dependency direction.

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

## 4. ESR0 — source and import intake

Before the first proof package:

1. Pin the named snapshot's toolchain, Lake configuration, dependency revisions, and relevant ES/BC source hashes.
2. Pin A2 and its A1 dependencies from their staged manifests.
3. Record A-L0/L1 as separately staged dependencies. ESR1 can proceed without waiting for their placement adapter; ESR3 requires their exact sources.
4. Produce a concrete module/import map for an isolated overlay.
5. Build only the prerequisites required by that overlay and derive the exact audit inventory from its actual theorem names.
6. Preserve unrelated Track A, B, C and BC work.

**Exit artifact:** a reviewable source/import manifest and an ordered foundation inventory. Source drift is resolved against the current reviewed files and explicit intended changes, rather than silently replacing pins.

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

## 7. ESR3 — physical signature placement and finite projection

**Proposed file:** `TrackF_ES_PhysicalSignaturePlacement.lean`.

### Reuse A-L0/L1

A-L0 Fix1 provides:
- native/V56 carrier equality;
- `productAt` and `radiusOfProduct`;
- `squarePlacement`;
- `productAt_injOn_physical`;
- `physicalRadiusProductEquiv`;
- exact product-image and endpoint-pair cardinalities.

A-L1's receipt supplies the witness/blocked transports into the same physical objects. Reuse these interfaces after the staged import intake; extend them with native ES predicates.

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

## 10. Proof and resource gates

### Formal requirements

- No new user axioms, `sorry`, `admit`, `decide` or `native_decide`.
- Approved foundation dependencies: `propext`, `Classical.choice`/`choice`, `Quot.sound`.
- Compiler exit status 0 and exact ordered audit names/counts.
- Separate source, compilation, audit and installation evidence.
- Use native `Nat`, finite sets, exact divisibility, quotient/residual and power arithmetic.
- Preserve physical guards around natural subtraction and integer square roots.

Existing accepted Track F audit baseline: **642 reports**. A2's separately staged inventory: **32 reports**. The L1 Fix1 receipt contains **17 L0 + 24 L1 reports**. New gate totals are determined from the selected audit inventory, not by an unverified sum of every dependency's print output.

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

## 11. Research inputs and coordination

| Gate | Immediate input |
|---|---|
| ESR1 | Accepted A2/A1 sources and installed native reconstruction; no new empirical run needed to start |
| ESR2 | Existing minimum-product/signature proofs and the frontier identities |
| ESR3 | Exact A-L0/L1 staged source custody; ET5 constructor/labels and the declared oracle subset; ET6 integer-fiber controls |
| ESR4 | BC V59C source plus a precisely selected filtered carrier and divisor horizon |
| ESR5 | Native per-stage old/new projected counts, actual-loss inclusion and capped-cost receipts |

The October 13 ET1–ET6 checkpoint supersedes October 12 entries that called ET4–ET6 proposed. Its native ES/PrimeEX correspondence is still recorded as a separate interface task. Use the finite outputs as validation fixtures for that receiving adapter.

The optional factorial-component/primorial-partition and LCM prime-power period investigations remain in their own research custody. ESR1–ESR5 can use a separately certified supported-prime floor without introducing a new period or inversion model.

## 12. Source registry

### Current snapshot and installed interfaces

- [Current kernel](https://drive.google.com/drive/folders/1kWOzrJIJq-BVpZuyirEf5WhdA1rz3j2x)
- [Lake configuration](https://drive.google.com/file/d/1HL6cwEhiKh5V0LLu8N8Lbr4UdINoA5XV/view?usp=drivesdk)
- [ES native owner/profile framework](https://drive.google.com/file/d/1om64LCn1itebuIKMcawSFuDCnW38WB1n/view?usp=drivesdk)
- [Repeated signature minima](https://drive.google.com/file/d/1Wvz9QFk08lKM-jGvPol3wzkd5daghQpq/view?usp=drivesdk)
- [Bounded physical counts](https://drive.google.com/file/d/17_s20OdQD9WAUcKI3a-A6EUBSu7ClA3F/view?usp=drivesdk)
- [Accepted bounded capacity integration](https://drive.google.com/file/d/1AxgfoDyBrfotRlnjw0zHfJspEYa4zfYP/view?usp=drivesdk)
- [BC V59C redundancy](https://drive.google.com/file/d/1En5vljpWUcDe_rBBT7aU9fV42uOp_3ox/view?usp=drivesdk)

### Staged dependencies and research

- [A2 signature choices](https://drive.google.com/file/d/1X0xznCLWnCEN7at_L2m0WhQI6jhviwJL/view?usp=drivesdk)
- [A2 native species fibers](https://drive.google.com/file/d/1T_HkWb5vMZrirg5kcWpyigqgx-QQJJ_F/view?usp=drivesdk)
- [A2 species windows](https://drive.google.com/file/d/1Cp-x1URDEsP5dIyWI3gdS_sICXXzBBU9/view?usp=drivesdk)
- [A2 manifest](https://drive.google.com/file/d/1s_-_gAHz6_CPbq9m9slqX4E3PVRnGAql/view?usp=drivesdk)
- [A-L0 Fix1 source](https://chatgpt.com/api/library/files/libfile_6ca83bbd0c508191b915eada5dd9a98f/download)
- [A-L1 Fix1 audit log](https://chatgpt.com/api/library/files/libfile_8f482b0069bc81918bdfd367a7fb28a6/download)
- [Post-L0 arithmetic/ES handoff](https://chatgpt.com/api/library/files/libfile_0dfa446c05808191adfe5597e18004db/download)
- [ET1–ET6 checkpoint, October 13](https://drive.google.com/file/d/1vOZ9t7G9GHED79Rl_eztqyod-hc9FrTh/view?usp=drivesdk)
- [ET3/frontier checkpoint](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view?usp=drivesdk)
- [ES/PrimeEX/GPF formulations](https://drive.google.com/file/d/1ej2SqQM6bWw7QS7Gx9PfLNuYgenBS7uj/view?usp=drivesdk)
- [BC I59C accepted checkpoint](https://docs.google.com/document/d/1n74oQNlk6kgYRGFyDUC3YRMN630WeKAcc3wBeeSvO00/edit?usp=drivesdk)

## 13. Reviewed source pins

```text
lakefile.toml
a0d3caa012c14f89d61c59a95a1cc5bcd2bb8426cb188e9de0049948a3cbaefb

TrackF_ES12A_OwnerDepthCompatibility.lean
46574d092390dc81a9351e619e0d784c31a111dae81aefd965cea043d649d7f4

TrackF_ES12B_GlobalCapacityBridge.lean
a5b34d056e4fa8b6c43b94ecfde6853151502ec9598a0d86c1be25b7220d22c1

TrackF_ES12C6_NativeDemandConstruction.lean
c679b85bf8dcaec286df13ef75904438f501ab364ddbfba8ea67c772d624e511

TrackF_ES12_OverlapCreditSpeciesBridge.lean
63bea7a78ebf6a55f9b04c20e46ebf9d474401674e70f4f513d44f2bb12b1c7a

TrackF_ES_MinimumProductBounds.lean
83edae1bce3167c0932e781d624d7476fba4d76e83eb9005277d1aea29b08fb8

TrackF_ES_DistinctPrimeActivation.lean
9703c1c9145699fb2d58248aa864f7baa80622ca41998c569c7a1533a8760ec7

TrackF_ES_RepeatedSignatureMinima.lean
e2114a7ecca65d50e0d85481f4d0bf99e52726af9ea63f160454113e5e8f6cac

TrackF_ES_PhysicalCellActivation.lean
e5b1b2b7d5884e1c27d86915d48a9fdc989e304e6db2ba26b24a3c6e0b2b5cf0

TrackF_ES_PhysicalCellAdapters.lean
914e561b7ec857af4c5f76e4e5ed27fda997a9196bfc9054530a880b704e317b

TrackF_ES_BoundedPhysicalCounts.lean
a7ae18afbc5b94188626825e6e4a1c65a0769c9ff926e00b7b3da51debbcfe00

TrackF_ES_BoundedCapacityIntegration.lean
957c106064e3278b4b494d80b1190c8cdadb6b32eea80735652f8c88fa16bc7b

FiberSpaceTrackF.lean
56ec88e9f51e0d1b80caba3d5773bf92f67cffe805ec78f409a758c757a3f602

TrackBC_V59CRedundancyExcess.lean
3cad32c40d90d3483f126497097e6be7c76b50c9e88f52a51daa9dff54e30904

TrackA_PrimorialSpeciesFibers_v0_7_1.lean
f5530a5d3dd3d6877a4496777bb6076b1de83d4312169c1982cc900ca5c0b263

TrackA_PrimorialSpeciesWindows_v0_7_1.lean
16832d194cd9fee3f68f52cedc8dcad264ef7eb2851371513f6db9a1ba853d03

TrackA_PrimorialSignatureChoices_v0_7_1.lean
c2f8cf4c27dc3a61dfcfdb54d831aff184eb4fded4c60a1da8a224650ef5fc39

TrackA_GeometricCarrierComplete_v0_8_3_Fix1.lean
618d0083b28cf695083107a3a3a0b51480423ef298f228ac79dff1fbbe3e11e9
```

L1's exact source hash is an ESR0 intake item; this plan pins its available audit receipt separately.

