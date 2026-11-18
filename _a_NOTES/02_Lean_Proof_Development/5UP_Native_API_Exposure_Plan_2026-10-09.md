# Native 5iBER API exposure plan — FiberSpace-Oct8_Ref

Date: 2026-10-09 (America/Phoenix)  
Scope: expose the elements in the supplied `NATIVE_API_AUDIT(1).md` for research.

## 1. Target outcome

Research scripts can call the existing native Lean QR, Wave, Shear, Ray, PrefixMask, species and Track C arithmetic through a guarded Python API. Every advertised operation executes Lean and returns exact results with its actual domain and conditions.

This is an API extension. TF1a occupancy development and additional number-theory research are outside this work package.

Target source: [FiberSpace-Oct8_Ref](https://drive.google.com/drive/folders/1Qiejaxe27FJcxn0_ar1hK0pLpjIHaVcn).

## 2. Findings from the current source

The inspected public service is `API/Lean/MURHPCPythonAPIService.lean`, version `0.1.0`, protocol `murhpc-api-v1`. It advertises eight operations:

`health`, `bezout`, `affine_bounds`, `paired_family`, `family_point`, `family_page`, `parameter_at`, `parameter_index`.

Its two API Lean files match the corresponding existing client fingerprints. The client still expects the older relocated Lake configuration:

| Input | SHA-256 |
|---|---|
| Client-pinned Lake configuration | `36a1e46ec267f69eac008d26e72cf04612b59a15274b39332aec6223d2658b8d` |
| Inspected Oct8 reference Lake configuration | `26a589007896323cba55d082fd92815af126f831c7a81ddf85b951b2606301b9` |

The hashes differ. On the relocated startup branch, the inspected client would reject this configuration at its Lake fingerprint check if it reaches that check. This is a source-level finding; a live startup has not been run here. Update the validated installation contract together with the extension, rather than weakening verification.

Other relevant findings:

- The pinned toolchain is `leanprover/lean4:v4.35.0-rc3`.
- SignedQR, ShearWave, finite PrefixMask queries and Boolean owner predicates have executable definitions.
- `namedSpecies5UP` uses `Classical.choose`. Several Track C sets, stage costs and spectrum counts are explicitly `noncomputable`. These require executable Lean refinements with equality to the canonical definitions before runtime exposure.
- The cumulative Track F species implementation is in `TrackF_ES12A_OwnerDepthCompatibility.lean`; its filename alone does not describe every declaration it contains.
- `FiberSpaceTrackF.lean` imports the combined kernel and ES12B capacity bridge. Lake registers both ES12A and ES12B.
- The current research client still has `MAX_RSS = 8_000_000_000`. Carry forward the user's later explicit instruction to change the research-client limit to **12,000,000,000 bytes**, while retaining six CPUs and the four-hour session limit.

The historical conversation retrieval failed. Saved Post-C4 preflight packages were reviewed instead: version 0.2.0 resolves the earlier additional-source classification hold by distinguishing 417 accepted C4 sources from three separately pinned research files. Those historical counts are not asserted as the full Oct8 source inventory. That proof-development handoff is background only.

## 3. Exposure map

Endpoint names below are proposed public names, except the existing paired-family operations. Exact argument order and result schemas will be fixed against the current Lean declarations during implementation.

| Audit element | API exposure | Canonical implementation and required behavior |
|---|---|---|
| Full quotient/remainder | `signed_qr`, natural `qr_encode` / `qr_decode` | `MURHPC.SignedQR.encode/decode/normalize` and `FiveUP.UnitModular.qrEncode/qrDecode`. Keep signed and natural argument contracts explicit. |
| Wave value and residual | `wave_coordinate` | `MURHPC.ShearWave.coordinate/quotient/residual`; return represented value, quotient and residual. |
| Inverse residual phase | `inverse_phase` | `ShearWave.inversePhase/inverseQuotient`; validate positive modulus, canonical residual and the certificate `W*u + q*v = 1`. |
| Signed Shear transport | `shear_transport` | Evaluate the original and transported native coordinates corresponding to `segment_transport`; retain signed coordinates. |
| Complete finite residual/zero fiber and Ray | `wave_fiber_count`, `wave_fiber_page` | Use `residual_fiber_iff`, `coordinate_ray`, `zero_fiber_cofactor` and native bounded interval arithmetic. Count the complete requested window; page points separately. |
| Exact PrefixMask interval | `prefixmask_rank_interval` and bounded owner-query variants | `MURHPC.FiniteOwnerPrefix.query/segmentCount/buildWithin`; reuse `PairedOwnerQueries.ownerBuildWithin/sameOwnerBuildWithin` where the population is a paired owner family. |
| Normalized Track C owner capacity | `trackc_stage_cost`, `trackc_capacity` | `FiveUP.UnitModular.TrackC.factorCappedStageCost/factorCappedCapacity`; expose resonance, retained/excluded entries and effective credit using the existing definitions. |
| Exact source/semiprime partition | `source_prefix_card`, `source_species_counts` | Use the specified kernel source domain, Track F exact species and Track C ordered/proper owner definitions. Return the domain and normalization explicitly. |
| Signed owner transfer comparison | `signed_owner_spectrum` | Existing `ownerSpectrumCount`, `ownerTransferStages`, rise/fall/distance and signed-change identities. Include stages present at either target. |
| Physical paired-family point | Existing `paired_family`, `family_point`, `family_page` | Already exposed. Preserve their arithmetic geometry and `ownership_checked=false` contract. |
| Geometric PrimeEX signature | Capability tied to available canonical fields | Expose existing QR, native exponent/profile and owner geometry fields first. The audit labels the expanded PrimeEX classifier as proposed; register a full classifier when its canonical interface and executable refinement are available. |

The four research comparison names specifically requested by the audit are `source_prefix_card`, `source_species_counts`, `trackc_stage_cost` and `signed_owner_spectrum`.

## 4. Implementation sequence

### Step 1 — Prepare the API baseline and contracts

1. Inventory the exact current source paths, imports, receipts, toolchain and dependencies needed by the audit operations.
2. Record an operation-to-declaration map and classify each operation as directly executable, requiring an executable refinement, or awaiting a canonical definition.
3. Define typed request/result schemas and explicit finite row, stage, divisor-list and page limits.
4. Reconcile the API receipt and fingerprint chain with Oct8's Lake configuration.
5. Set the research client and validation harness to six CPUs, 12 GB aggregate process RSS and four hours.

Deliverable: a current baseline manifest and operation contract. Preserve the predecessor evidence and unrelated kernel sources.

### Step 2 — Expose scalar QR, Wave, Shear and Ray arithmetic

Add a small Lean dispatch module imported by the public service. Its wrappers call the existing definitions. Add the corresponding Python methods and result models.

Return exact decimal strings on the wire, decoded to Python integers by the client. Reject invalid inverse certificates. The inverse single-ray description applies under its existing coprimality hypotheses; other valid Wave steps need bounded native residual evaluation or a clearly declared unsupported inverse mode.

Keep the distinction between coordinate transport `(j,t) -> (j+h,t-h*Gamma)` and physical translation: the former preserves the represented integer.

Deliverable: live scalar native API calls with reconstruction and transport checks.

### Step 3 — Expose bounded fibers and PrefixMask queries

Use the existing cap-aware builders before allocation. Return the signed physical bounds, stored span, requested index interval, effective clipped interval and exact count. Use bounded pages for points.

A generic supplied bitmap is counted as that bitmap. A kernel-generated first-owner mask is identified as such only when its canonical predicate and required conditions are used. Distinct-owner and equal-owner families retain their existing separate implementations.

Deliverable: native finite counts and paged points that agree with the existing query/cardinality bridges.

### Step 4 — Expose the source, species, stage-cost and transfer results

For noncomputable definitions, implement bounded executable predicates/counts inside Lean and establish correspondence to the existing canonical sets or classifier. This is a runtime adapter, with the existing kernel definitions supplying its meaning.

Before choosing a source counter, fix its population: the raw physical interval, a Prefix-safe population and `baseSafeSources` have different predicates. Use explicit names or a validated domain selector; include that choice in each result.

Return exact counts, physical windows, semiprime-square/equality corrections and resonance flags. For Track C proper-factor credit, retain equality with a tested divisor and count each excluded multiplier once. Apply resonance capping after exclusion, as the kernel does.

For signed spectra, cast counts to integers before taking differences. Preserve stage ingress and disappearance through the union of the two stage supports. Any interpretation relying on the cubic cutoff reports and checks that hypothesis.

Deliverable: the four requested comparison endpoints plus their native stage/capacity helpers.

### Step 5 — Complete the audit-aligned signature capability

Expose only the geometric signature fields whose definitions have been located and validated. Record the full PrimeEX expansion separately if its canonical implementation is pending. Capability discovery must accurately distinguish live fields from a proposed classifier.

Deliverable: usable native signature data and an accurate capability list.

### Step 6 — Validate and package the extension

Update service routing, client methods, result models, health discovery, package versions, source inventories, receipts and documentation together. The transport protocol can remain v1 if the extension preserves its envelope and existing operation schemas; service/client versions must advance together under the new receipt.

The current client hard-codes the old service version, checkpoint and arithmetic scope in `health()`. Update that handshake deliberately for the expanded native research surface. Existing paired-family results keep their current meaning.

Produce one installable extension package for `~/Fork/FiberSpaceCombined`, with a resource-guarded build/audit runner, live smoke examples and an updated API guide.

## 5. Required validation

- Compile the exact service/import closure on the pinned toolchain.
- Audit new adapter declarations under the project's existing foundation policy; no `sorry`, new proof axioms, `decide` or `native_decide` in added proof code.
- Recheck the eight existing public operations.
- Check signed QR reconstruction, negative inputs, normalization, modulus one and invalid moduli.
- Check inverse certificates, residual bounds, both Ray directions and segment transport.
- Check empty/signed/clipped windows, segment-count agreement, page completion and pre-allocation cap refusal.
- Compare source/species counts with the canonical finite partition; retain semiprime squares and terminal equality.
- Compare stage costs and effective credit with existing Track C definitions; test resonant and nonresonant stages.
- Check signed spectrum balance, including entering and disappearing stages.
- Verify `health()['operations']` lists every live endpoint and excludes unimplemented ones.
- Verify fresh receipts/fingerprints and the 12 GB process guard using the installed client.

Independent Python references may check arithmetic correspondence in tests. Research calls themselves obtain their results from Lean.

## 6. Immediate next action

Prepare the baseline/contract and the first scalar QR/Wave/Shear wrappers, then add bounded PrefixMask/fiber queries and the four research comparison endpoints. Do not make this extension depend on completing TF1a.

Status of this planning turn: the attached audit, accepted API guide, saved preflight review, and selected Oct8 service/client/kernel sources were inspected. No kernel source was modified or compiled, and no endpoint has yet been installed.

## Sources reviewed

- Supplied `NATIVE_API_AUDIT(1).md`.
- `5UP_FiberSpace_Kernel_API_Guide_C4_Fix2_2026-10-06.md`.
- `MURHPC_PostC4_NextGate_Preflight_v0_1_0.zip` and `v0_2_0.zip`, especially the later source review.
- Current Oct8 API service/arithmetic, Python client/models/fingerprints/relocations, Lake configuration and toolchain.
- Current SignedQR, ShearWave, ShearBridge, FinitePrefix, OwnerQueries, OwnerBool and OwnerFiber.
- Current Track C proper-factor capacity, resonance capacity, owner spectrum/floor transfer, source-sieved capacity and GPF fiber modules.
- Current cumulative ES12A species/owner-depth source, ES12B capacity bridge and Track F umbrella.

