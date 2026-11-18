# Compute applications, containers, files and HPC Lean — source review and recommendations

2026-11-03 · companion to the ES_Zeros lemma catalog.

**Preserve ES_Zeros as the proof-development kernel and retain the compute runtimes as separately versioned consumers of exact arithmetic and codec contracts.** Selective FiberSpace ports provide the HPC proof layer. The compute applications already supply concrete formats, native C executors and recorded measurements.

## Sources reviewed

The supplied kernel source review acquired233 ES_Zeros Lean files and857 FiberSpaceCombined Lean files. This extension indexes60 HPC-core Lean source modules containing1,085 declarations, plus11 API/HPC-bridge modules containing241 declarations. A further133 folder listings locate1,218 entries in the separate ScriptSpace/5iBER_AI_POC tree. Content acquisition for this extension includes228 application/support files:94Python,10C,30shell,42Markdown and52JSON files, totaling3,216,928bytes; every acquired Python source parses successfully. The206 files inside the application tree and22 selected top-level ScriptSpace scripts/support files are recorded in the evidence inventory. Source-bearing optional and prior Step15 variants are labelled by path.

The .5ib5/.5ib7 payload files, model weights, third-party llama.cpp checkout, virtual environments and large numerical datasets retain their data/dependency roles. This pass reads the application implementations and the supplied result records; it performs source analysis and report validation. Existing user-accepted Lean compilation remains the build context. This task produces recommendations and source inventories; proposed declarations receive their own compilation/audit evidence when implemented.

The0.1.1 Python wheel was downloaded and unpacked for source inspection. Its client.py is byte-identical to the loose API/Python/murhpc_api/client.py. The separate v0.4.8 release receipt records32operations and successful local release checks.

## Current application implementations and useful next connections

| Application/source | Present implementation | Recommended connection |
|---|---|---|
| Step3 TensorIO | Frozen catalog of dtype, shape, file offsets and source hashes | Shared validated tensor identity consumed by every runtime |
| Step5 .5ib5 FirstOwner container | Physical metadata, RAW/XOR16/SUB16/row predictors, bounded dependency depth, CRC and SHA reconstruction | C12 exact dependency codec; retain serialized total costs |
| Step7 .5ib7 Babel tower | Sign1/exponent8/mantissa7 planes, strong keeps, offsets, exact Python reconstruction | C01/C11 byte-level Lean codec and bounded native parser |
| Steps8–10 native field compute/GEMV | Direct BF16 reconstruction into registers and identical-order arithmetic | C14/C16 shared parser and iterator refinement |
| Step11 layer owner portfolio | Separate storage, resident and compressed execution owners with full metrics | C07 typed legal choice; retain workload and actual cost |
| Step12 .5id12 |64-byte header and64-byte fixed directory entries; streamed linear execution | C13 role/index adapter, checked file access |
| Step13 | One transformer layer with its implemented norms, RoPE, attention and MLP | C17 state-transition refinement |
| Step14 .5id14 |224projection tensors across32layers, full traversal and persistent FP32 KV | C18 causal cache/index contract; distinguish schema from .5id12 |
| Step15 | Per-tensor calibration, budgeted persistent BF16 decode cache, all-Babel prefill | A01 independent comparison, A02 budget objective, C17 exact mixed dispatch |
| ES_Zeros Mode01 | BF16 QR split, dyadic escape reconstruction, escape rank and3-byte pair bijection | C02/C04 actual compact stream and whole-block serialization |
| ES_Zeros Mode03 | Integer hyperplane/QR reconstruction, Parseval and exact integer dot conservation | C06 actual bounded format; C10 numeric execution contract |
| Early Parquet/Phase2 scripts | Implemented synthetic sparse selection/quantization and QR coordinate reconstruction | A08 explicit selected population, value transform and dtype/error contract |

### Recorded application results

The uploaded Step15 T8_D1_R1 record reports hidden_max_abs_diff=0 and kv_max_abs_diff=0 for each internal mixed-owner budget. Recorded decode totals range from4545.231ms at0MiB persistent weight cache to1949.062ms at the full629,145,600-byte weight cache. These are observations for that supplied workload and run, with prefill8, decode1 and repeats1. T8_D2_R2 provides the separate two-decode-token/repeats2 workload. A02 retains that workload distinction when comparing timings.

The independent T8_D1_R1 reference record reports hidden_max_abs_diff=1.96875, hidden_allclose=false, status=MISMATCH, and KV extraction unavailable for the recorded DynamicCache object. A supplied hf_layer_kv_diagnostic.py already supports layer-local comparison work. A01 recommends completing this comparison with explicit cache/position/graph contracts and separate hidden/KV result statuses. The source record supplies the mismatch; its cause is a diagnostic target.

The Step5 sample result uses6,188,800source bytes. Its optimized .5ib5 file is4,951,388bytes including12,785metadata bytes, compared with4,960,109bytes for the same-format raw-owner file:8,721bytes saved, about0.176%. The whole-stream zlib comparator is a separate4,518,478-byte total. These actual-byte records support preserving both the native same-format comparison and the conventional baseline.

### Concrete source findings to address first

1. The native Step15 Babel path reads the anchor table using bi before checking the complete table extent. Its decompression destination lengths derive from raw_len while scratch capacity is allocated from a32KiB keep. C14 adds complete table, keep, scratch and shape checks before each dependent read/write.
2. Step15 maxdiff computes fabs(a−b) and updates only when d>maximum. NaN leaves that comparison false. C20 gives the exactness gate an explicit bitwise/finiteness contract.
3. Python .5ib7 decode_keep checks reconstructed keep CRC; the inspected native Step15 hot path reads the plane lengths and reconstructs values. C15 makes preparation integrity and runtime trust binding explicit and shared.
4. Runtime roles use1..7, while the Step97 canonicalTensorID theorem expects a role<7. C13 supplies roleIndex=roleCode−1 before using the Lean coordinate law.
5. The scalar four-mode min theorem takes supplied c2/c3 costs. C05–C08 attach actual formats, applicability, decoders, deterministic ties and full serialized lengths to those costs.
6. The source KV ratios count the fixed pair body. C09 carries escapes, shifts, headers, padding and indexes into the actual compressed cache allocation/file total.
7. The three-goal PoC estimates combined active states with int(predicted_levels*48/210); the QSE script sets qse_level_balance_ok=1. The lighthouse generator selects its remainder pool with gcd(u,30), including the configuration labelled W210. A06 makes these reported fields follow the executed finite predicate/count.
8. The native API release, the pinned original Python client target and the relocation manifest have distinct roles. A04 provides one versioned capability view and explicit API-target routing, preserving the current receipts.

## HPC Lean already available

The source inventory contains existing proofs for row/radius equivalence; exact progression enumeration and counts; first-owner disjointness and partition; sorted and unordered minimum owner execution; zero-sentinel code refinement; dense/list/array/sparse ray equivalence; segment assembly and owner-count summaries; periodic masks and prefix exceptions; query histograms and affine columns; signed QR comparison and arithmetic; ray/shear/OMC/zero-fiber bridges.

Examples to reuse include rowRadiusEquiv; progression_exact and progression_count_exact; owner_partition_card; owner_fold_minimum; minOwner_fold_minimum and firstObstruction_union; OwnerCode.decode_merge and boundedStep_refines; rayRun_refines_firstObstruction; partitionOwnerCount_whole; PeriodicMask.fastCount_correct; signedQR_lt_iff; signature_add_encoded and signature_mul_encoded. Namespaces and exact source statements are preserved in the existing-source JSON inventory.

The60HPC core modules include12registered modules outside the current default import closure and the source-present Pending_Integration/MURHPCSegmentDecomposition module awaiting optional registration. Its segmented_equals_whole/foldl_segments_eq_whole proofs already have declaration bodies. H08 integrates those existing results. The NativeAPIArithmetic/Service/TrackC048 source group is also present outside current configured library routing; A04/H24 reconcile it with the release and selected service target.

The48comment TARGET blocks are indexed separately. Exact-name declaration matches are recorded as navigation evidence. Several outlines have equivalent providers with different names: rowRadiusEquiv/filtered_card cover the row bijection pattern, signedQR_lt_iff covers signed lexicographic order, mergeSummary_assoc/comm/identity cover the summary algebra, and summary_partition_independent supplies a stronger partition comparison. The recommended work below reuses those providers and makes the remaining requested interfaces concrete.

## Detailed HPC recommendations

### H01 — Reuse row/radius and proper-policy equivalences [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `hpc_ES_radius_equiv`, `hpc_proper_hit_eq_ES`, `hpc_pair_owner_eq_min_endpoint_owners`.

**Math/contract:** HPC row j↔radius offsetAt j agrees with the ES physical parity window. strictProper is a prime proper-divisor hit; complete first ownership selects the least such divisor. The pair owner is the minimum of the present endpoint owners.

**Guards:** HPC Target.M≥3; preserve diagonal, endpoint≥3 and endpoint-side tags; complete smaller-stage coverage for least-factor identification; E=4 in M25.

**Implementation:** Port minimal domain/paired-domain adapters and prove ES set equivalence. Reuse rowRadiusEquiv and ownerMerge. Preserve separate endpoint-owner fibers when transporting bilateral sums.

**Sources:** [MURHPCPairedDomain.lean](https://drive.google.com/file/d/1vua48gQ4xRvdOtIK5i8heeC9QrUKxwIA/view?usp=drivesdk); [MURHPCDomain.lean](https://drive.google.com/file/d/10Qcd8JVKIx9gatMmZd94js5oq77NCi7A/view?usp=drivesdk); [MURHPCFirstOwnership.lean](https://drive.google.com/file/d/1H3qnYxho1BZkUPuIWd1n5a2o6qx9YNPE/view?usp=drivesdk); [MURHPCOwnerMerge.lean](https://drive.google.com/file/d/17EdQDMfW1O9gaYNHLmIbkoDCEA50I2bz/view?usp=drivesdk).

**Dependencies:** M04.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H02 — Complete-stage primality certificate [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `hpc_complete_unhit_iff_prime_pair`, `complete_result_certifies_primes`.

**Math/contract:** A physical row unhit by a complete correct stage inventory has prime endpoints; provide the strictProper and endpointSquare policy branches.

**Guards:** Physical row, complete stage cover, policy-specific small-divisor argument and endpoint bounds.

**Implementation:** Build the missing named adapter from existing kernel small-obstruction facts and the HPC contracts.

**Sources:** [MURHPCDomain.lean](https://drive.google.com/file/d/10Qcd8JVKIx9gatMmZd94js5oq77NCi7A/view?usp=drivesdk); [MURHPCRefinement.lean](https://drive.google.com/file/d/1kLlZnZqpjXUuT-5-HFgrHdVw-0c-mf-L/view?usp=drivesdk); [MURHPCPairedDomainGoldbach.lean](https://drive.google.com/file/d/1QNGbE15ZoZKsbcVcz0KpJSvd0KODK3rH/view?usp=drivesdk).

**Dependencies:** H01, M01.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H03 — Distinct-stage incidence count [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `incidence_depth_eq_hitset_card`.

**Math/contract:** incidenceFold.depth equals the cardinality of the true-hit stage set.

**Guards:** Stage list Nodup; the list-count identity already holds for arbitrary lists.

**Implementation:** Combine incidence_fold_depth_list with Nodup filter-cardinality; preserve duplicate event semantics for general lists.

**Sources:** [MURHPCExecutionLaws.lean](https://drive.google.com/file/d/1XvYmoNPes1ZqKtMuqh-Nfd5OjikDazum/view?usp=drivesdk); [MURHPCExecutionModes.lean](https://drive.google.com/file/d/1FXfy_rlzan1vQvO00b4tCSDdcUs33iRl/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H04 — Validated owner and incidence runners [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `owner_runner_refines`, `incidence_runner_refines`.

**Math/contract:** RunConfig plus correct hit oracle gives OwnerRefines and IncidenceRefines.

**Guards:** RunConfig sorted/valid stages and hitOracleCorrect; distinct stages for depth.

**Implementation:** Add thin wrappers around existing owner_fold_refines_firstObstruction and owner projection/depth laws.

**Sources:** [MURHPCRefinement.lean](https://drive.google.com/file/d/1kLlZnZqpjXUuT-5-HFgrHdVw-0c-mf-L/view?usp=drivesdk); [MURHPCFirstOwnership.lean](https://drive.google.com/file/d/1H3qnYxho1BZkUPuIWd1n5a2o6qx9YNPE/view?usp=drivesdk); [MURHPCExecutionLaws.lean](https://drive.google.com/file/d/1XvYmoNPes1ZqKtMuqh-Nfd5OjikDazum/view?usp=drivesdk).

**Dependencies:** H03.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H05 — Finite incidence balance [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `finite_incidence_balance`.

**Math/contract:** |physical|+ΣR(depth(R)−1)=|unhit|+ΣR depth(R), with Nat subtraction in the first sum.

**Guards:** Finite physical population; one policy and stage set on both sides.

**Implementation:** Prove the existing TARGET by rowwise depth-zero/positive cases and sum.

**Sources:** [MURHPCFiniteLedger.lean](https://drive.google.com/file/d/1cTgHXt_lT4WC9ZIDCudTJ75P5LpbbcaE/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H06 — Intersection moments and histogram [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `intersection_sum_eq_histogram`.

**Math/contract:** ΣJ⊆P,|J|=k |rows hit by every p∈J|=Σd histogram(d)*choose(d,k).

**Guards:** Finite P; depth counts distinct stage labels; includes k=0 and empty populations.

**Implementation:** Double count row/subset pairs and export a histogram consumer.

**Sources:** [MURHPCFiniteLedger.lean](https://drive.google.com/file/d/1cTgHXt_lT4WC9ZIDCudTJ75P5LpbbcaE/view?usp=drivesdk).

**Dependencies:** H03.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H07 — Signed stage recurrence and strict correction [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `stage_recurrence_signed`, `strict_policy_raw_ledger_adapter`.

**Math/contract:** after+newly=before implies p*after=(p−ν)*before−Δ over Int; transport the exact strict raw/union/overlap/endpoint ledger.

**Guards:** Same universe/policy; Δ=p*newly−ν*before; source-specific prime-self correction.

**Implementation:** Prove the ring recurrence and bind strict_raw_ledger_by_owners; export a separately identified endpointSquare ledger if used.

**Sources:** [MURHPCFiniteLedger.lean](https://drive.google.com/file/d/1cTgHXt_lT4WC9ZIDCudTJ75P5LpbbcaE/view?usp=drivesdk); [MURHPCFirstOwnership.lean](https://drive.google.com/file/d/1H3qnYxho1BZkUPuIWd1n5a2o6qx9YNPE/view?usp=drivesdk).

**Dependencies:** H05.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H08 — Integrate existing segment decomposition [P0]

**Work kind:** Existing proof integration.

**Existing declarations to integrate:** `segmented_equals_whole`, `foldl_segments_eq_whole`, `summary_partition_independent`.

**Math/contract:** Merging summaries over a disjoint exact row cover equals the whole-domain summary.

**Guards:** ValidPartition or the supplied weaker disjoint-cover hypotheses.

**Implementation:** Register/import the existing Pending_Integration/MURHPCSegmentDecomposition source as an optional HPC target and audit its exported results.

**Sources:** [MURHPCSegmentDecomposition.lean](https://drive.google.com/file/d/13A8XOovgPgZ3lbaFPkg88KW_tMiwE0qo/view?usp=drivesdk); [MURHPCSummaryLaws.lean](https://drive.google.com/file/d/1jzAtAcNhBiCkjmgL86hlrzTJHHTjNFlU/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H09 — Concrete bounded owner summary [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `streaming_owner_rows_refine_summary`.

**Math/contract:** A bounded sparse-owner array for one segment produces the owners/unhit fields of summarizeSegment.

**Guards:** Correct clipped rays; segment inside rowCount; valid stages; owner code0 means none.

**Implementation:** Compose existing rayRun_refines_firstObstruction, array refinement and partitionOwnerCount_whole.

**Sources:** [MURHPCSparseOwnerSweep.lean](https://drive.google.com/file/d/1VR7BAaYhJLwf6ACxe_wwDxP6Y0ve6v6G/view?usp=drivesdk); [MURHPCOwnerSegmentSummary.lean](https://drive.google.com/file/d/1L03vUbWMlh_YVsRexYKUogLeAxloDy0T/view?usp=drivesdk); [MURHPCPrefixMaskOwnerBridge.lean](https://drive.google.com/file/d/1f8CrtiC0-ay-OR-pFd-gnld3gNMYsZqy/view?usp=drivesdk).

**Dependencies:** H04, H08.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H10 — Concrete full-incidence summary [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `streaming_incidence_rows_refine_summary`.

**Math/contract:** A segment worker retaining every distinct stage hit produces depth histograms and the complete SegmentSummary.

**Guards:** Distinct stage events; correct rays; owner-only early exit selected only in ownerOnly mode.

**Implementation:** Implement the bounded full-incidence worker and prove per-row depth, then apply H08.

**Sources:** [MURHPCExecutionModes.lean](https://drive.google.com/file/d/1FXfy_rlzan1vQvO00b4tCSDdcUs33iRl/view?usp=drivesdk); [MURHPCSegmentFold.lean](https://drive.google.com/file/d/1pkXbC8RFy7FDRWHrpeH8pBF049T907ut/view?usp=drivesdk); [MURHPCExecutionLaws.lean](https://drive.google.com/file/d/1XvYmoNPes1ZqKtMuqh-Nfd5OjikDazum/view?usp=drivesdk).

**Dependencies:** H03, H08, H09.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H11 — Bounded machine-word owners [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `wordOwner_decode_refines`, `wordOwner_merge_refines`.

**Math/contract:** Fixed-width owner codes implement the existing Nat/Fin-cap code and minimum merge without overflow.

**Guards:** All present owner values in1..cap−1; cap≤word capacity;0 sentinel.

**Implementation:** Reuse boundedStep_refines and foldCodes_lt_capacity, then prove the concrete UInt conversion/array contract.

**Sources:** [MURHPCOwnerCode.lean](https://drive.google.com/file/d/1d2fVXyTVHePoAhuOd89bb6_kXDMGm9CO/view?usp=drivesdk); [MURHPCOwnerArrayRefinement.lean](https://drive.google.com/file/d/18Bto3Qjwe_ajKXK_WGlMHhStEeXXwlqF/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H12 — Actual live storage bound [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `bounded_working_storage`.

**Math/contract:** Peak live bytes≤shared stage/phase bytes+workers*segment scratch+output queues+runtime overhead according to an explicit allocation model.

**Guards:** Bounded workers, segment rows, word widths, queues and retained caches.

**Implementation:** Extend BufferShape logicalCells to the actual runner allocation lifecycle; expose configurable6-core/12GB/four-hour limits consistent with the earlier user setting.

**Sources:** [MURHPCRefinement.lean](https://drive.google.com/file/d/1kLlZnZqpjXUuT-5-HFgrHdVw-0c-mf-L/view?usp=drivesdk); [client.py](https://drive.google.com/file/d/1f-jCX033_npemEHRmhDk67afMZxvNNLI/view?usp=drivesdk).

**Dependencies:** H09, H10, H11.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H13 — Finite mask and library regeneration [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `mask_roundtrip`, `library_reference_roundtrip`.

**Math/contract:** (mask∩domain)∪(mask minus domain)=mask; decoding a valid library key and canonical QR reconstructs the original integer.

**Guards:** Library identity/version, valid key, positive modulus and canonical residual.

**Implementation:** Complete the existing regeneration TARGETs and bind serialized library references to them.

**Sources:** [MURHPCRegeneration.lean](https://drive.google.com/file/d/1pQZdE_laRaLx0Zkz8HTj-ntXGkreOFW6/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H14 — Composable exact codecs [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `codec_composition_roundtrip`.

**Math/contract:** If decA(encA x)=some x and decB(encB y)=some y, their Option.bind decoder composes to an exact codec.

**Guards:** Actual ExactCodec values; explicit invalid-input behavior.

**Implementation:** Prove generic composition once, then instantiate the storage formats and entropy adapters.

**Sources:** [MURHPCRegeneration.lean](https://drive.google.com/file/d/1pQZdE_laRaLx0Zkz8HTj-ntXGkreOFW6/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H15 — Cold-file reconstruction [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `cold_storage_roundtrip`, `serialized_row_order_preserved`.

**Math/contract:** decodeFile(encodeFile payload)=some payload, including row order, side tags and all bytes.

**Guards:** Versioned metadata, canonical representation, dependency/library binding, length checks and exact component codecs.

**Implementation:** Construct the whole-file codec using H13/H14 and actual container serializers.

**Sources:** [MURHPCRefinement.lean](https://drive.google.com/file/d/1kLlZnZqpjXUuT-5-HFgrHdVw-0c-mf-L/view?usp=drivesdk); [MURHPCRegeneration.lean](https://drive.google.com/file/d/1pQZdE_laRaLx0Zkz8HTj-ntXGkreOFW6/view?usp=drivesdk).

**Dependencies:** H13, H14, C04, C11.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H16 — Phase recurrence and complement reuse [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `phase_recurrence`, `affine_residue_recovery`, `complement_residue_reuse`.

**Math/contract:** inversePhase(B,p,e+1)=inversePhase(B,p,e)*(B modp)⁻¹; affine core recovery uses inverse cancellation; reflected residue is E−s modp.

**Guards:** Prime p and p∤B for inverse recovery; s≤E for Nat subtraction; base-locked e>0 and e=0 branches separate.

**Implementation:** Complete the PhaseCache contracts using pow_succ and existing anchor/locking exports.

**Sources:** [MURHPCPhaseCache.lean](https://drive.google.com/file/d/17U8Ao0i_h8PkLUUkJdE6OEPgUSwmWIxD/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H17 — Phase cache lookup [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `phase_cache_length`, `phase_cache_lookup`.

**Math/contract:** For e<count, inversePhasePrefix[e]?=some(inversePhase B p e), and prefix length=count.

**Guards:** Lookup bounds; actual inverse interpretation uses H16 guards.

**Implementation:** Prove the phaseSteps invariant with arbitrary initial multiplier, then specialize at1.

**Sources:** [MURHPCPhaseCache.lean](https://drive.google.com/file/d/17U8Ao0i_h8PkLUUkJdE6OEPgUSwmWIxD/view?usp=drivesdk).

**Dependencies:** H16.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H18 — Canonical affine scale code [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `affine_total_coverage`, `affine_unique_code`.

**Math/contract:** For B>1, every N has exactly one canonical small/scaled ScaleCode representing N.

**Guards:** Small N<B branch; positive scaled carrier; source whole-base depth/offset normalization.

**Implementation:** Reuse AffineScaleCore/BasePowerScaleDepthEquiv and finish the wrapper existence/uniqueness proof.

**Sources:** [MURHPCAffineCoverage.lean](https://drive.google.com/file/d/18GDZwU7fkfZJF70G9csZctNt_Nc73UPR/view?usp=drivesdk); [BasePowerScaleDepthEquiv.lean](https://drive.google.com/file/d/10LWp67Mnc9FegumVmvpgjUzq-pBoY5eh/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H19 — Generalized exponent-constraint intersection [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `periodic_constraints_compatible`, `mergeExponentConstraints_correct`.

**Math/contract:** For positive periods m,n and canonical r,s, a common exponent exists iff r≡s mod gcd(m,n); output period lcm(m,n).

**Guards:** m,n>0;r<m;s<n; unrestricted/empty branches explicit.

**Implementation:** Implement a total generalized-CRT constraint merger with its Holds equivalence.

**Sources:** [MURHPCExponentFibers.lean](https://drive.google.com/file/d/1WKu2insa1yzamPm5XIg66XhiT4t36CR6/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H20 — Vertical phase classification and pruning [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `phase_fiber_classification`, `affine_pruning_preserves_coverage`.

**Math/contract:** Classify base/core locks and invertible multiplicative orbits; the implemented pruning keeps exactly the represented physical states satisfying the constraints.

**Guards:** Explicit subgroup/orbit membership and a hit witness where source orbit lemmas require one; H18 canonical domain.

**Implementation:** Bind the actual constraint solver to ConstraintIntersection and prove pruning via equivalence.

**Sources:** [MURHPCExponentFibers.lean](https://drive.google.com/file/d/1WKu2insa1yzamPm5XIg66XhiT4t36CR6/view?usp=drivesdk); [MURHPCAffineCoverage.lean](https://drive.google.com/file/d/18GDZwU7fkfZJF70G9csZctNt_Nc73UPR/view?usp=drivesdk).

**Dependencies:** H16, H18, H19.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H21 — Full exponent-fiber payload [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `fiberPayload_serialize_roundtrip`, `owner_fiber_reuse_adapter`.

**Math/contract:** Serialization restores left and right exponent stacks, including diagonal side tags and finite-range owner-fiber data.

**Guards:** Original finite depth/range hypotheses; both endpoint sides; all requested run modes.

**Implementation:** Port the existing depth/vertical fiber exports and build a finite payload schema with a roundtrip.

**Sources:** [MURHPCExponentFibers.lean](https://drive.google.com/file/d/1WKu2insa1yzamPm5XIg66XhiT4t36CR6/view?usp=drivesdk).

**Dependencies:** H14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H22 — Signed QR query execution [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `signature_query_runner_refines`, `signed_decimal_signature_bridge`.

**Math/contract:** Positive-modulus canonical signed QR order is lexicographic; a typed query runner applies that rule and parses exact fixed-point decimal scales.

**Guards:** Common positive modulus; canonical remainders; scale agreement; declared finite-word bounds.

**Implementation:** Reuse signedQR_lt_iff and SignedQR exact arithmetic; add parser/column-page refinement.

**Sources:** [MURHPCQueryLaws.lean](https://drive.google.com/file/d/17cIeY1cjVmp9MvdLpvrjN0BlvgKVM3l9/view?usp=drivesdk); [SignedQR.lean](https://drive.google.com/file/d/1b5QNv140StaI7hudEoWvdTiGMZhpe5Yg/view?usp=drivesdk); [MURHPCColumnPlanQueries.lean](https://drive.google.com/file/d/1DrPHL-v-DJtd6-n02nEjYr-n0uBHTH2_/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H23 — Exact periodic query adapters [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `ES_periodic_window_count_eq_HPC`, `ES_query_summary_refines`.

**Math/contract:** HPC fastCount, prefix exception masks, histograms and column summaries evaluate the same concrete ES window predicates and counts.

**Guards:** Exact local wheel/exception mask; endpoint and interval conventions; all query guards.

**Implementation:** Selectively reuse existing fastCount_correct, prefix owner bridges and zoned query laws; bind ES W210/proper fibers.

**Sources:** [MURHPCPeriodicMask.lean](https://drive.google.com/file/d/1kj9SNhoYofV9M9HhLIYvqT3LF6eoBx1a/view?usp=drivesdk); [MURHPCPrefixFilter.lean](https://drive.google.com/file/d/198pvbNhmIKeGBcaMhNmq6Ja77D_NMX6A/view?usp=drivesdk); [MURHPCZonedQueryBridge.lean](https://drive.google.com/file/d/1ZF1dLLXLznu1hn6aGkogVXwTZjb9Uyaq/view?usp=drivesdk).

**Dependencies:** M20, H01.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### H24 — API operation correctness and exposure [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `ES_query_service_result_correct`, `proper_owner_page_result_correct`.

**Math/contract:** Each selected API operation returns the corresponding ES/HPC population, count or witness with its domain and coverage status.

**Guards:** Protocol version, op schema, proper policy, prefix/complete distinction, deterministic page offset/limit and exact integer transport.

**Implementation:** Create a versioned optional API target, expose H23 and species certificates, and preserve operation-specific API caps as data.

**Sources:** [MURHPCNativeAPIArithmetic.lean](https://drive.google.com/file/d/1OgdJmzmvUp7l1DXCf7vqC6Lf053kJegz/view?usp=drivesdk); [MURHPCNativeAPIService.lean](https://drive.google.com/file/d/1XPqfIPv6zarqy8khOlQAv69MrCEDgP24/view?usp=drivesdk); [MURHPCPythonAPIService.lean](https://drive.google.com/file/d/1eYmlrZDp3S1TyjA_UYpXXhTGloHpJsxm/view?usp=drivesdk).

**Dependencies:** H02, H23, M37.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

## Detailed codec/file mathematics

### C01 — Typed BF16 byte semantics [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `bf16Bytes_roundtrip`, `boundedBF16_fields_valid`.

**Math/contract:** For every16-bit word, sign/exponent/mantissa extraction and byte serialization reconstruct exactly, including all bit patterns.

**Guards:** Two-byte source word; sign<2, exponent<256,mantissa<128; declared byte order.

**Implementation:** Bind the existing BF16 word theorem to UInt8/ByteArray and the Babel/Python/C field layout.

**Sources:** [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk); [fiveber_babel_field_tower.py](https://drive.google.com/file/d/1Co7i14SBGFpEn0pgJWwsR2b_Ab7WBRbs/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C02 — Construct compact escape storage [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `buildEscapeStream_rank_lookup`, `escapeRank_surjective_on_escapes`.

**Math/contract:** Filtering the ordered finite exponent vector constructs the compact escape stream; lookup at escapeRank(i) returns exponent(i) for every escape lane.

**Guards:** Finite block length, i in range; Bool escape flag equivalent to the dyadic-band predicate.

**Implementation:** Discharge superblock_escape_stream_roundtrip h_store by the actual encoder; export a Bool-spec interface matching the source token policy.

**Sources:** [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk).

**Dependencies:** C01.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C03 — Bounded SWAR byte buffers [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `swar_pair_bytes_roundtrip`, `swar_tail_roundtrip`.

**Math/contract:** The existing pair bijection lifts to an ordered finite byte buffer with correct final odd-lane handling and escaped exponents.

**Guards:** Field bounds; block length and padding policy; actual escape stream C02.

**Implementation:** Build the finite buffer codec and prove byte count/roundtrip for all allowed block sizes.

**Sources:** [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk); [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk).

**Dependencies:** C01, C02.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C04 — Whole Mode01 superblock codec [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `mode01_superblock_roundtrip`, `mode01_payload_length`.

**Math/contract:** The composed BF16→dyadic nibble/escape→SWAR encoder decodes to the exact original ordered word vector.

**Guards:** Valid header, shift, block length, compact escapes and pair/tail schema.

**Implementation:** Compose C01–03 with a concrete serialized header and actual bounded fields.

**Sources:** [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk); [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk).

**Dependencies:** C01, C02, C03, H14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C05 — Mode02 candidate specification [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `mode02_codec_roundtrip`, `mode02_serialized_length`.

**Math/contract:** Specify the second compressed candidate behind cost c2, with actual encoder, decoder and serialized length.

**Guards:** One explicit chosen Mode02 format and applicability predicate.

**Implementation:** Define this candidate before registering it in four-mode selection; retain raw/Mode01 as already specified alternatives.

**Sources:** [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C06 — Finite Mode03 serialization [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `mode03_block_roundtrip`, `mode03_parameter_bytes`.

**Math/contract:** Serialize shared lane anchors, bounded signed residual quotients, remainders and radix; reconstruct every original value.

**Guards:** Positive radix for canonical remainder; finite lane table; bit widths or overflow escape; original word interpretation.

**Implementation:** Lift the existing Int reconstruction/Parseval/dot laws to a concrete finite codec with shared-anchor storage.

**Sources:** [FiveUP_Infra_RamanujanHyperplane_And_ParsevalMode03.lean](https://drive.google.com/file/d/13uTKGCvZt4L52J_FvrxDRO0Wo9P8O5kO/view?usp=drivesdk).

**Dependencies:** H14, C01.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C07 — Legal minimum-cost mode selection [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `best_valid_mode_roundtrip`, `best_valid_mode_cost_le`.

**Math/contract:** Choose a deterministic minimum among applicable exact codecs; its actual bytes≤each applicable candidate cost.

**Guards:** Nonempty legal candidate set includes RAW; every candidate carries its roundtrip and actual length.

**Implementation:** Lift minFourModeByteCost from scalar costs to validated encoded outputs with deterministic ties.

**Sources:** [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk); [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk).

**Dependencies:** C04, C06.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C08 — Full serialized byte accounting [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `superblock_total_bytes`, `mode01_break_even_exact`.

**Math/contract:** For256weights, Mode01 body384+2e versus raw512; include headers/flags/index/alignment/library overhead h before comparing:384+2e+h<512+h_raw.

**Guards:** Source two-byte escape cost; actual optional metadata terms identified; e escape lanes.

**Implementation:** Retain the existing e<64 payload law and export the full-file comparison used by runtime selection.

**Sources:** [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk).

**Dependencies:** C04, C07.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C09 — KV allocation plus codec overhead [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `kv_bytes_general`, `kv_encoded_total_bytes`, `fp32_bf16_word_roundtrip_of_low16_zero`.

**Math/contract:** Raw KV bytes=2*L*Hkv*d*T*b. Source geometry gives81920T FP32,40960T BF16 and30720T fixed SWAR body; encoded total adds escapes, shifts, framing and indexes. A32-bit word with zero low16bits reconstructs exactly from its high16bits.

**Guards:** Geometry from actual config; actual stored value type; odd dimensions/padding; C04 codec parameters. Mode01 consumes BF16 words. Exact FP32 transport carries an exact FP32 codec or a proved BF16-representability guard.

**Implementation:** Keep existing payload identities and bind actual allocation/serialized totals to the correct representation. Step14/15 KV is FP32, so supply the value-preserving representation adapter before selecting a BF16 cache codec.

**Sources:** [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk); [fiber_full_traversal.c](https://drive.google.com/file/d/10V9o1bDiqHMwQ0ATbQ3mJQeUJSq0UVi_/view?usp=drivesdk).

**Dependencies:** C08.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C10 — Arithmetic and float execution contracts [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `integerQR_dot_to_fixedpoint`, `float_field_path_equivalence`.

**Math/contract:** QR carry-dot identities hold exactly over Int; a fixed-point kernel refines them under width bounds, and a float field path reproduces the specified operation order/rounding.

**Guards:** Declared input scales, accumulator ranges, rounding/overflow and finite/special-value policy.

**Implementation:** Reuse the exact Int laws; specify the BF16→float direct path and finite reduction order separately.

**Sources:** [FiveUP_Infra_Reciprocity_Carry_And_WaveBlock.lean](https://drive.google.com/file/d/15NMbyDAAdOsNVhY-h9oTbwvFcPhJNgti/view?usp=drivesdk); [FiveUP_Infra_RamanujanHyperplane_And_ParsevalMode03.lean](https://drive.google.com/file/d/13uTKGCvZt4L52J_FvrxDRO0Wo9P8O5kO/view?usp=drivesdk); [babel_tensor_gemv.c](https://drive.google.com/file/d/1Ps_DhIRZBTORH7n_IJDBPlE2xot4V97D/view?usp=drivesdk).

**Dependencies:** C01.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C11 — Babel strong-keep file roundtrip [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `babel_split_join_roundtrip`, `babel_container_roundtrip`.

**Math/contract:** Formalize .5ib7: exact sign/exponent/mantissa planes,72-byte header,8-byte strong-anchor entries,20-byte keep records and original ordered BF16 payload.

**Guards:** Positive even parapet and keep geometry; checked offsets/lengths; component entropy codec contract.

**Implementation:** Bind the existing implemented Python codec and native decoder to C01/H14; derive the complete-file law.

**Sources:** [fiveber_babel_field_tower.py](https://drive.google.com/file/d/1Co7i14SBGFpEn0pgJWwsR2b_Ab7WBRbs/view?usp=drivesdk); [babel_native_bench.c](https://drive.google.com/file/d/1tuatIJ_P9DM6FL7LeC2LQAOoBxrNEGmg/view?usp=drivesdk).

**Dependencies:** C01, H14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C12 — FirstOwner dependency codec [P1]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `owner_predictor_roundtrip`, `owner_dependency_decode_terminates`.

**Math/contract:** For valid bounded acyclic dependencies, RAW/XOR16/SUB16/previous-row predictors reconstruct exact ordered source blocks.

**Guards:** Equal word counts; modulo2^16 arithmetic; topological dependency order; maximum depth and valid source indexes.

**Implementation:** Formalize the actual .5ib5 dependency codec and its cost selection, preserving the full candidate metrics.

**Sources:** [fiveber_owner_container.py](https://drive.google.com/file/d/1p1WkgXbWdeVULV5SOSGDAjCyUOFwj12B/view?usp=drivesdk).

**Dependencies:** H14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C13 — Container random access and directory IDs [P0]

**Work kind:** Existing provider port or adapter.

**Proposed interface declarations:** `tensor_role_code_equiv`, `directory_address_exact`, `keep_random_access_correct`.

**Math/contract:** Runtime role1..7 corresponds to Lean role0..6 via subtract1; tensor id=7layer+(role−1). Directory entry address64+64id; keep/parapet lookup decodes the requested interval.

**Guards:** Dense IDs; valid role; positive keep geometry; all index/offset bounds.

**Implementation:** Connect Step97 coordinates to .5id12/.5id14 and .5ib7 arithmetic indexing; expose the role adapter explicitly.

**Sources:** [Step97_DiskFirstCanonicalContainerAndKVBounds_v1.lean](https://drive.google.com/file/d/17BNS3qRcwiGmxtcwp5yH_7YOhhTVBFqr/view?usp=drivesdk); [runtime_directory.py](https://drive.google.com/file/d/133jWY8F3YMfH64er0KA8EtNWRgxF7Z_t/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C11.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C14 — Validated directory/keep parser [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `directory_parse_bounds`, `babel_keep_parse_bounds`.

**Math/contract:** Every read, decompression destination and output row access lies in its allocated range for any accepted directory/container.

**Guards:** Checked length arithmetic before access; complete anchor table; rl even and≤keep; plane lengths≤scratch; raw_bytes=2rows*cols; valid nonzero dimensions.

**Implementation:** Add a shared validated parser used before native hot loops; return structured errors on malformed/truncated data.

**Sources:** [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk); [fiber_linear_runtime.c](https://drive.google.com/file/d/1b7XOtF3SxN8h7VQpi7zYWktHHnKqKJcz/view?usp=drivesdk); [fiveber_babel_field_tower.py](https://drive.google.com/file/d/1Co7i14SBGFpEn0pgJWwsR2b_Ab7WBRbs/view?usp=drivesdk).

**Dependencies:** C13.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C15 — Integrity-bound runtime preparation [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `runtime_payload_matches_manifest`.

**Math/contract:** A prepared directory binds exact tensor bytes/shape/role/config to the source catalog and the runtime opens those bound objects.

**Guards:** Full source hashes and config hash; validated prepared artifact identity; per-keep integrity or equivalently validated immutable artifact.

**Implementation:** Centralize preparation validation and the trusted immutable-file contract; use existing CRC/SHA checks consistently across Python and C readers.

**Sources:** [fiveber_tensor_io.py](https://drive.google.com/file/d/1cRDHRknHYnz7mE8VuKmGOWw5JEHqdA2i/view?usp=drivesdk); [fiveber_babel_field_tower.py](https://drive.google.com/file/d/1Co7i14SBGFpEn0pgJWwsR2b_Ab7WBRbs/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C11, C14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C16 — Direct field iteration [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `babel_direct_visits_each_weight_once`, `direct_field_gemv_refines`.

**Math/contract:** The streaming field iterator visits exactly rows*cols values in row-major order, preserving every sign/exponent/mantissa bit and the chosen GEMV reduction order.

**Guards:** Validated containers; global index checked before writes; row/column and scratch bounds.

**Implementation:** Prove iteration and row alignment once and reuse across Step9–15 native paths.

**Sources:** [babel_tensor_gemv.c](https://drive.google.com/file/d/1Ps_DhIRZBTORH7n_IJDBPlE2xot4V97D/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C10, C14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C17 — Mixed-owner exactness [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `mixed_decode_owner_refines_reference`.

**Math/contract:** Any legal per-tensor choice of exact raw/Babel execution produces the same specified hidden/KV state given the same operation sequence.

**Guards:** C16 equivalence; same source tensors/config/input; identical arithmetic order; valid state shapes.

**Implementation:** Lift per-tensor equality through transformer state transitions and the runtime owner dispatch.

**Sources:** [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk); [run_step15.py](https://drive.google.com/file/d/1sSSvbUQJbh13fq_a4zChaQxx5H-Am8uK/view?usp=drivesdk).

**Dependencies:** C16.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C18 — KV state indexing and append [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `kv_index_injective`, `kv_append_preserves_prefix`, `kv_attention_prefix_exact`.

**Math/contract:** Layer/token/head/channel indexing is injective and in bounds; append preserves previous KV entries; attention reads exactly the available causal prefix.

**Guards:** Positive consistent geometry; H=Qheads*d; Qheads divisible by KVheads;0≤pos<capacity; bounded products.

**Implementation:** Specify persistent FP32 KV state for Step14/15; attach compression C09 only to an implemented cache codec.

**Sources:** [fiber_full_traversal.c](https://drive.google.com/file/d/10V9o1bDiqHMwQ0ATbQ3mJQeUJSq0UVi_/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C09, C14.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C19 — Execution memory and pipeline model [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `runtime_live_bytes_bound`, `compressed_pipeline_latency_bound`.

**Math/contract:** Account for cached weights, KV, activations, decompression scratch, mapping residency and queues; latency model includes I/O+decode+compute and actual overlap.

**Guards:** Explicit lifecycle and concurrency model; measured parameters; output/reference buffers counted.

**Implementation:** Extend the scalar max-overlap identities with decompression and buffering costs; derive memory limits from real allocations.

**Sources:** [FiveUP_Infra_ContainerKVWeld.lean](https://drive.google.com/file/d/1TIx1p92d7SDHisyt9lwYQ7NFyTKPd5QE/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C14, C18, H12.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### C20 — Finite exactness comparison [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `exact_float_buffers_equal`, `finite_maxdiff_sound`.

**Math/contract:** The exactness gate verifies word/byte equality when exact identity is required, or checks finiteness plus an explicitly stated float comparison.

**Guards:** Declared NaN, infinity and signed-zero policy; full expected buffer length.

**Implementation:** Replace maxdiff-only acceptance where exactness is intended; report byte equality and numerical diagnostics separately. In the current maxdiff loop NaN comparisons leave the maximum unchanged.

**Sources:** [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk); [babel_tensor_gemv.c](https://drive.google.com/file/d/1Ps_DhIRZBTORH7n_IJDBPlE2xot4V97D/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

## Application implementation recommendations

### A01 — Resolve the independent model comparison [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `framework_reference_contract`, `framework_KV_layout_adapter`.

**Math/contract:** Use equal prefill/decode inputs, positions, graph endpoint and tensor weights, then compare layer-local outputs and full KV with declared tolerances.

**Guards:** Pinned local framework/config; explicit cache structure; prefill and decode compared separately.

**Implementation:** Use the supplied hf_layer_kv_diagnostic to localize the uploaded mismatch; finish DynamicCache extraction and record hidden/KV statuses separately.

**Sources:** [independent_hf_reference.py](https://drive.google.com/file/d/1wDKRZegRUjW1FBiii7bJW9cHw0N--VcH/view?usp=drivesdk); [hf_layer_kv_diagnostic.py](https://drive.google.com/file/d/1BN5cDsoasbarSYhlH0rHkwLkHwk8Qj8T/view?usp=drivesdk); [independent_reference.json](https://drive.google.com/file/d/1sU3QB7UNn-V4KYwZyxdPvc2gnMnGoH1X/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A02 — Cache frontier objective and selection [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `cache_selection_budget_sound`, `cache_selection_value_certificate`.

**Math/contract:** Select tensor set X maximizing measured savings ΣΔt_i subject to Σbytes_i≤B; greedy ratio selection supplies a feasible heuristic, with a separately computed optimum/bound when useful.

**Guards:** Finite legal candidates; positive byte costs; same workload and calibration identity; cache build time amortized explicitly.

**Implementation:** Keep existing budget feasibility and fresh-process measurements; add workload-aware selection metadata and an exact/upper-bound comparison for the finite224-item selection problem if optimization work is approved.

**Sources:** [run_step15.py](https://drive.google.com/file/d/1sSSvbUQJbh13fq_a4zChaQxx5H-Am8uK/view?usp=drivesdk); [test_selection.py](https://drive.google.com/file/d/14UAQtSo-Ki2_RefYrqWZyzIovX6kAsro/view?usp=drivesdk).

**Dependencies:** C17.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A03 — Shared codec/runtime source authority [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `shared_babel_runtime_contract`.

**Math/contract:** All Step10–15 executors consume one versioned parser/field iterator/directory schema with declared format variants.

**Guards:** Source hash and format magic/version; reproducible local build flags.

**Implementation:** Consolidate copied C parser/iterator code and preserve Step12/14 format distinctions through typed adapters.

**Sources:** [babel_tensor_gemv.c](https://drive.google.com/file/d/1Ps_DhIRZBTORH7n_IJDBPlE2xot4V97D/view?usp=drivesdk); [fiber_linear_runtime.c](https://drive.google.com/file/d/1b7XOtF3SxN8h7VQpi7zYWktHHnKqKJcz/view?usp=drivesdk); [fiber_decode_frontier.c](https://drive.google.com/file/d/1PQ9gJ6OzdyW0YHuFlffISRLPiw72U1Vr/view?usp=drivesdk).

**Dependencies:** C14, C16.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A04 — Reconcile API release and client package [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `api_capability_manifest`, `client_service_release_match`.

**Math/contract:** Installed client/service capabilities and source hashes agree with the declared operation set and release version.

**Guards:** Versioned schema; actual native binary/source receipts; optional operation availability and domain caps.

**Implementation:** The supplied0.1.1 wheel and loose client are byte-identical; reconcile their original service target with the separate0.4.8 32-operation release via a versioned capability manifest.

**Sources:** [client.py](https://drive.google.com/file/d/1f-jCX033_npemEHRmhDk67afMZxvNNLI/view?usp=drivesdk); [MURHPCNativeAPIRelease_v048.json](https://drive.google.com/file/d/10geEueRpvohK-GGThzComdlZ0tuPYJ1A/view?usp=drivesdk); [MURHPCNativeAPIService.lean](https://drive.google.com/file/d/1XPqfIPv6zarqy8khOlQAv69MrCEDgP24/view?usp=drivesdk).

**Dependencies:** H24.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A05 — Connect configurable compute limits [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `resource_profile_valid`, `resource_profile_to_runner`.

**Math/contract:** Run profiles carry CPU affinity/thread count, RAM bytes, runtime cap and storage budget consistently into the actual process/worker settings.

**Guards:** User-approved settings; units explicit, including decimal GB versus GiB.

**Implementation:** Expose the earlier requested12GB memory profile; current client source retains8,000,000,000 bytes and6threads/four hours. Preserve actual runtime enforcement and report the chosen profile.

**Sources:** [client.py](https://drive.google.com/file/d/1f-jCX033_npemEHRmhDk67afMZxvNNLI/view?usp=drivesdk).

**Dependencies:** H12, C19.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A06 — Exact PoC result fields [P0]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `poc_active_state_count_exact`, `poc_report_status_from_checks`.

**Math/contract:** Count the actual kept quotient/wheel states; status is derived from executed checks, and each reported invariant has computed evidence.

**Guards:** Actual state predicate and exact finite enumeration/count; declared finite test domain.

**Implementation:** Replace predicted_levels*(48/210) with an exact retained-state count or an explicitly named estimate; assert reciprocity failure count; compute qse_level_balance_ok; bind the W210 pool to gcd(u,210) when W210 is the intended mask.

**Sources:** [fiveup_three_goal_poc_suite.py](https://drive.google.com/file/d/1KghWwbVAUuElcLcZHK8oKc5NzVpOb4RD/view?usp=drivesdk); [run_step97_and_qse_audit.py](https://drive.google.com/file/d/1HKvYWmwRWfIyw6SZknFYz3_GPpYUB3f-/view?usp=drivesdk).

**Dependencies:** M19.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A07 — General file delta encoder [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `lighthouse_delta_bytes_roundtrip`, `delta_escape_length`.

**Math/contract:** Store a base quotient, signed/wide quotient deltas or bounded-byte deltas with escapes, and canonical remainders; decode exactly for every accepted input.

**Guards:** A>0; remainder width fits A; signed/nonmonotone streams supported by declared format; bounds for cumulative reconstruction.

**Implementation:** Lift the current synthetic uint8-delta/zlib PoC into an input-validated file codec; charge framing/anchors/escapes in its actual size.

**Sources:** [fiveup_three_goal_poc_suite.py](https://drive.google.com/file/d/1KghWwbVAUuElcLcZHK8oKc5NzVpOb4RD/view?usp=drivesdk).

**Dependencies:** H14, C08.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A08 — Sparse and quantized application contracts [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `sparse_selection_semantics`, `quantized_value_error_contract`.

**Math/contract:** Exact coordinate reconstruction uses j=BQ+R; payload pruning/quantization records its selected population and explicit value/error transformation.

**Guards:** Actual selection rule, scales, dtype/range, rounding, original population and omitted-value semantics.

**Implementation:** Label early Parquet/Phase2 outputs as their implemented synthetic sparse/quantized workloads; introduce exact value codecs or explicit error bounds before integrating them with exact BF16 paths.

**Sources:** [POC_5iBER_Packer.py](https://drive.google.com/file/d/1yqbqpGbBmaPMSgiBWcR_WeTeG86ksW6e/view?usp=drivesdk); [Phase2_Omega_Cube_Cutoff.py](https://drive.google.com/file/d/1ZHeF_HfmdRt-N3c0L1qHSXK2YmaBxnN5/view?usp=drivesdk); [Phase3_Partitioned_Parquet_Writer_Extended.py](https://drive.google.com/file/d/1xOI3uuidHwAZmKN4icH9uELus4vNfE4K/view?usp=drivesdk).

**Dependencies:** Existing source providers.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A09 — Resumable segment output [P1]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `checkpoint_resume_exactly_once`, `checkpoint_binding_valid`.

**Math/contract:** A resumed run processes every required row/segment exactly once and produces the same summary and ordered payload as a complete run.

**Guards:** Checkpoint binds target, policy, stage inventory, segment partition, source/schema hashes; additive summary IDs deduplicated; ordered output indexed separately.

**Implementation:** Build checkpoint/restart on H08 plus explicit completed-segment identities. Owner min-merge is idempotent; additive counts require exactly-once accounting.

**Sources:** [MURHPCOwnerMerge.lean](https://drive.google.com/file/d/17EdQDMfW1O9gaYNHLmIbkoDCEA50I2bz/view?usp=drivesdk); [MURHPCSegmentFold.lean](https://drive.google.com/file/d/1pkXbC8RFy7FDRWHrpeH8pBF049T907ut/view?usp=drivesdk); [MURHPCSegmentDecomposition.lean](https://drive.google.com/file/d/13A8XOovgPgZ3lbaFPkg88KW_tMiwE0qo/view?usp=drivesdk).

**Dependencies:** H08, H09, H15.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

### A10 — Optional complete inference boundary [P2]

**Work kind:** Proposed proof/implementation interface.

**Proposed interface declarations:** `complete_model_io_contract`.

**Math/contract:** A language-model application composes tokenizer, embedding lookup, full traversal, final norm, LM head and token selection with explicit tensor sharing and configuration.

**Guards:** Use the actual model graph/config and validated Step15 state; logits/token acceptance appropriate to that graph.

**Implementation:** Keep this as an optional application extension after A01/C14/C20; use the existing transformer runtime as its core.

**Sources:** [README.md](https://drive.google.com/file/d/1_DZTY0YAVoOxtz4cN1m-BXjUclXTXloe/view?usp=drivesdk); [README.md](https://drive.google.com/file/d/1sw7wQLQktEyinCVb0xvispuITcp0b9XB/view?usp=drivesdk).

**Dependencies:** A01, C17, C18.

**Completion evidence:** Export the stated contract with its guards; compile and audit the selected consumer on the pinned target.

## Integration sequence and acceptance

| Order | Concrete deliverable | Item IDs |
|---:|---|---|
| 1 | Core proof applicability and exact physical counts | M01–M21 |
| 2 | Existing segment decomposition in an optional HPC target | H08 |
| 3 | Shared validated file parser, payload binding and exactness comparison | C13–C15,C20 |
| 4 | Concrete escape stream, Mode01 block codec and actual byte selection | C02–C08 |
| 5 | Independent framework/cache comparison with localized results | A01 |
| 6 | Species/Kmin/semiprime-credit/Fibonacci proof integrations | M22–M41 |
| 7 | Bounded worker/summary/API and runtime refinement | H01–H24,C16–C19,A04,A05,A09 |
| 8 | Later codec, phase-solver, cache-selection and complete-app extensions | P2 items |

Proof completion evidence is a compiled statement with the displayed guards and an actual consumer. Exact file completion evidence is an encoder/decoder roundtrip over the stated supported input domain, malformed-input handling and physically counted output lengths. Runtime completion evidence uses source-bound inputs/configuration, explicit internal or independent comparison contracts and workload-labelled existing/new local results. Performance results record their measured environment and workload. Source-policy acceptance follows the project's sorry/decide/native_decide/custom-axiom constraints, using direct arithmetic and explicit Bool specifications where needed.

Packaging recommendation: ES_Zeros remains the primary arithmetic package; a small optional exact-HPC/codec consumer target imports selected stable modules; native file/runtime code remains an application package. Align selected ports to ES_Zeros Lean4.36.0-rc1 and preserve source provenance from FiberSpace Lean4.35.0-rc3. Current shared sources already support selective reuse. This review recommends a common precise interface and dependency trimming; the final package boundary can be chosen after the selected ports have concrete dependency closures.

## Complete HPC/API source navigation

| Source | Routing | Declarations | Theorem/lemma declarations |
|---|---|---:|---:|
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Domains_and_Enumeration/MURHPCDomain.lean](https://drive.google.com/file/d/10Qcd8JVKIx9gatMmZd94js5oq77NCi7A/view?usp=drivesdk) | default reachable | 18 | 2 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Domains_and_Enumeration/MURHPCEnumeration.lean](https://drive.google.com/file/d/1V9WAB1AmiH29Zo-g4LMhVOZbHjDM8moF/view?usp=drivesdk) | default reachable | 16 | 16 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Domains_and_Enumeration/MURHPCIncidence.lean](https://drive.google.com/file/d/13AX_cdS7NQDJ928q1CKiOmHUixj72SKk/view?usp=drivesdk) | default reachable | 6 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Domains_and_Enumeration/MURHPCPairedDomain.lean](https://drive.google.com/file/d/1vua48gQ4xRvdOtIK5i8heeC9QrUKxwIA/view?usp=drivesdk) | default reachable | 31 | 26 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Domains_and_Enumeration/MURHPCProgressions.lean](https://drive.google.com/file/d/11wrrBg9desfJeKngNaVmZzIGdaqqQprt/view?usp=drivesdk) | default reachable | 7 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCExecutionLaws.lean](https://drive.google.com/file/d/1XvYmoNPes1ZqKtMuqh-Nfd5OjikDazum/view?usp=drivesdk) | default reachable | 9 | 8 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCExecutionModes.lean](https://drive.google.com/file/d/1FXfy_rlzan1vQvO00b4tCSDdcUs33iRl/view?usp=drivesdk) | default reachable | 8 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCFiniteLedger.lean](https://drive.google.com/file/d/1cTgHXt_lT4WC9ZIDCudTJ75P5LpbbcaE/view?usp=drivesdk) | default reachable | 8 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCOwnerSegmentSummary.lean](https://drive.google.com/file/d/1L03vUbWMlh_YVsRexYKUogLeAxloDy0T/view?usp=drivesdk) | default reachable | 18 | 12 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCRefinement.lean](https://drive.google.com/file/d/1kLlZnZqpjXUuT-5-HFgrHdVw-0c-mf-L/view?usp=drivesdk) | default reachable | 8 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCRegeneration.lean](https://drive.google.com/file/d/1pQZdE_laRaLx0Zkz8HTj-ntXGkreOFW6/view?usp=drivesdk) | default reachable | 15 | 5 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCSegmentFold.lean](https://drive.google.com/file/d/1pkXbC8RFy7FDRWHrpeH8pBF049T907ut/view?usp=drivesdk) | default reachable | 7 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Execution_and_Summaries/MURHPCSummaryLaws.lean](https://drive.google.com/file/d/1jzAtAcNhBiCkjmgL86hlrzTJHHTjNFlU/view?usp=drivesdk) | default reachable | 4 | 4 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPairedPrefixCount.lean](https://drive.google.com/file/d/1vlZmG_YFLOFH4lpFjiWcQQtQG1AISr8f/view?usp=drivesdk) | default reachable | 13 | 11 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPairedPrefixMask.lean](https://drive.google.com/file/d/1LhJ5uSrUbRqakayBhstSCp6lGL-A-Y5y/view?usp=drivesdk) | default reachable | 28 | 18 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPeriodicMask.lean](https://drive.google.com/file/d/1kj9SNhoYofV9M9HhLIYvqT3LF6eoBx1a/view?usp=drivesdk) | default reachable | 25 | 16 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPeriodicWindow.lean](https://drive.google.com/file/d/1ZOXVB3wYt06ICpN-3hpG9ZLVS0BZ1Ih9/view?usp=drivesdk) | default reachable | 12 | 10 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixExceptionQueries.lean](https://drive.google.com/file/d/1VzsuIUEVfeg-iNZI_ziFItqVHR5AYW5r/view?usp=drivesdk) | default reachable | 16 | 12 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixFilter.lean](https://drive.google.com/file/d/198pvbNhmIKeGBcaMhNmq6Ja77D_NMX6A/view?usp=drivesdk) | default reachable | 11 | 9 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixMaskExceptions.lean](https://drive.google.com/file/d/1aSjM5teL-q2P3XVNx2gL75ngPW_SRl51/view?usp=drivesdk) | default reachable | 25 | 17 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixMaskIndex.lean](https://drive.google.com/file/d/1WRYjLmcfGMdSMeN6vXJbyUocdaEaxpdh/view?usp=drivesdk) | default reachable | 31 | 21 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixMaskIndexBridge.lean](https://drive.google.com/file/d/13uRaHDCf0qInwKmcrpeNP_7VO7Qxb_Ik/view?usp=drivesdk) | default reachable | 12 | 9 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrefixMaskOwnerBridge.lean](https://drive.google.com/file/d/1f8CrtiC0-ay-OR-pFd-gnld3gNMYsZqy/view?usp=drivesdk) | default reachable | 13 | 10 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Masks_and_Prefixes/MURHPCPrimeMask.lean](https://drive.google.com/file/d/16ugG7dAd_WHJ_QjPqncjDpQ-XDAhVIpR/view?usp=drivesdk) | default reachable | 5 | 4 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCFirstOwnership.lean](https://drive.google.com/file/d/1H3qnYxho1BZkUPuIWd1n5a2o6qx9YNPE/view?usp=drivesdk) | default reachable | 28 | 28 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCOwnerArrayRefinement.lean](https://drive.google.com/file/d/18Bto3Qjwe_ajKXK_WGlMHhStEeXXwlqF/view?usp=drivesdk) | default reachable | 24 | 18 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCOwnerBuffer.lean](https://drive.google.com/file/d/10CvMZndXqH0FJJFy9YAr9SooLt-xdUi0/view?usp=drivesdk) | default reachable | 18 | 14 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCOwnerCode.lean](https://drive.google.com/file/d/1d2fVXyTVHePoAhuOd89bb6_kXDMGm9CO/view?usp=drivesdk) | default reachable | 30 | 23 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCOwnerMerge.lean](https://drive.google.com/file/d/17EdQDMfW1O9gaYNHLmIbkoDCEA50I2bz/view?usp=drivesdk) | default reachable | 41 | 35 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCOwnerSegments.lean](https://drive.google.com/file/d/1fs1d4nZnILmyCBvBPfVpTAAkFoQ3FX_J/view?usp=drivesdk) | default reachable | 14 | 13 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCSparseOwnerLaws.lean](https://drive.google.com/file/d/1ypiGgRFz0pfmN_Bk0Bw0BI4hUepZkMhs/view?usp=drivesdk) | default reachable | 6 | 6 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Owners_and_Storage/MURHPCSparseOwnerSweep.lean](https://drive.google.com/file/d/1VR7BAaYhJLwf6ACxe_wwDxP6Y0ve6v6G/view?usp=drivesdk) | default reachable | 25 | 17 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBezout.lean](https://drive.google.com/file/d/1gUuVwiGMHzqmpMonm1F-Z4gbW1WheThp/view?usp=drivesdk) | default reachable | 15 | 11 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds.lean](https://drive.google.com/file/d/12Beqb8xd014UV5zZmEzLhe8gH3Jb2ULM/view?usp=drivesdk) | default reachable | 25 | 15 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/FinitePrefix.lean](https://drive.google.com/file/d/1hPrA8arAJ2TG4N6nboROZq74ePJ13G1L/view?usp=drivesdk) | registered; optional import closure | 34 | 25 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/OwnerBool.lean](https://drive.google.com/file/d/1UUDsGraZGgw_otL5rEq1gLwsRcjAnA5N/view?usp=drivesdk) | registered; optional import closure | 20 | 12 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/OwnerFiber.lean](https://drive.google.com/file/d/1ZmlOv5UIy8ZnhUmzY_ZNDTO2-PlvknO6/view?usp=drivesdk) | registered; optional import closure | 27 | 19 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/OwnerIndex.lean](https://drive.google.com/file/d/1O7GRThpNNcA0HdP9rJct3c7scfYb1aIE/view?usp=drivesdk) | registered; optional import closure | 31 | 15 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/OwnerQueries.lean](https://drive.google.com/file/d/1YjoaXSsqMe8V4Ws2qnAzoyeCsawMx6QA/view?usp=drivesdk) | registered; optional import closure | 42 | 26 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/OwnershipMasks.lean](https://drive.google.com/file/d/1_mVEfkFaCV-_XFhUnY_Em2jPwDKngTjH/view?usp=drivesdk) | registered; optional import closure | 36 | 25 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/PeriodicMasks.lean](https://drive.google.com/file/d/1hI1lASuCZJnayKkxjeeISx4VJvVLk3Bi/view?usp=drivesdk) | registered; optional import closure | 15 | 14 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/QueryFiber.lean](https://drive.google.com/file/d/1cAOnzcDGS4XM2thxtpjnYdayREbNfWmi/view?usp=drivesdk) | registered; optional import closure | 8 | 8 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerBounds/ResidueMasks.lean](https://drive.google.com/file/d/1r5B4j1gZi_hZdpR82vZJ-3oh0WzmDn7o/view?usp=drivesdk) | registered; optional import closure | 22 | 15 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerCoordinates.lean](https://drive.google.com/file/d/16Suy6grqTBJLnm-nTNA_izvUOhmnAiVT/view?usp=drivesdk) | default reachable | 21 | 14 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerCoordinates/ShearWave.lean](https://drive.google.com/file/d/1rCOH_i0XAn-Hnv07my8A4N0xH-jCNKyp/view?usp=drivesdk) | registered; optional import closure | 23 | 17 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Paired_Owners/MURHPCPairedOwnerIntersection.lean](https://drive.google.com/file/d/1NOuE7bbSNy7g5c_tXuH8M6KXZULjFB5c/view?usp=drivesdk) | default reachable | 23 | 18 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Pending_Integration/MURHPCSegmentDecomposition.lean](https://drive.google.com/file/d/13A8XOovgPgZ3lbaFPkg88KW_tMiwE0qo/view?usp=drivesdk) | source present; optional target registration | 22 | 20 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCAffineCoverage.lean](https://drive.google.com/file/d/18GDZwU7fkfZJF70G9csZctNt_Nc73UPR/view?usp=drivesdk) | default reachable | 4 | 0 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCExponentFibers.lean](https://drive.google.com/file/d/1WKu2insa1yzamPm5XIg66XhiT4t36CR6/view?usp=drivesdk) | default reachable | 13 | 1 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCPhaseCache.lean](https://drive.google.com/file/d/17U8Ao0i_h8PkLUUkJdE6OEPgUSwmWIxD/view?usp=drivesdk) | default reachable | 6 | 3 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic.lean](https://drive.google.com/file/d/1ONfr_VMy_k6NK26w8P77qjtcpBqlYNER/view?usp=drivesdk) | default reachable | 20 | 7 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic/ShearBridge.lean](https://drive.google.com/file/d/1puMVxSAhWfyHr7ojedg1ZjbwiQ2Un09b/view?usp=drivesdk) | registered; optional import closure | 12 | 10 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Phase_and_Arithmetic/MURHPCSignatureArithmetic/SignedQR.lean](https://drive.google.com/file/d/1b5QNv140StaI7hudEoWvdTiGMZhpe5Yg/view?usp=drivesdk) | registered; optional import closure | 24 | 19 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCColumnPlanArithmetic.lean](https://drive.google.com/file/d/15h2wEXonx05wwd94ryhxBz5BVozRkWaq/view?usp=drivesdk) | default reachable | 10 | 9 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCColumnPlanQueries.lean](https://drive.google.com/file/d/1DrPHL-v-DJtd6-n02nEjYr-n0uBHTH2_/view?usp=drivesdk) | default reachable | 27 | 19 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCPairedDomainQueries.lean](https://drive.google.com/file/d/11auoQvweviFfnAuP2oC5Qtome0klnII1/view?usp=drivesdk) | default reachable | 12 | 9 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCQueryLaws.lean](https://drive.google.com/file/d/17cIeY1cjVmp9MvdLpvrjN0BlvgKVM3l9/view?usp=drivesdk) | default reachable | 5 | 4 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCResidueHistogram.lean](https://drive.google.com/file/d/1q7cDA4sqS9WCx2JVme1yfq_i72FinFrI/view?usp=drivesdk) | default reachable | 21 | 13 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCZonedQueryBridge.lean](https://drive.google.com/file/d/1ZF1dLLXLznu1hn6aGkogVXwTZjb9Uyaq/view?usp=drivesdk) | default reachable | 7 | 5 |
| [FiberSpaceCombined/Computational_and_Arithmetic/HPC/Queries_and_Columns/MURHPCZonedQuerySummary.lean](https://drive.google.com/file/d/1ETT50qJoCTF-cGNWxbC_EoJaPZ2qxTSL/view?usp=drivesdk) | default reachable | 28 | 16 |
| [FiberSpaceCombined/API/Lean/MURHPCNativeAPIArithmetic.lean](https://drive.google.com/file/d/1OgdJmzmvUp7l1DXCf7vqC6Lf053kJegz/view?usp=drivesdk) | source present; optional target registration | 58 | 24 |
| [FiberSpaceCombined/API/Lean/MURHPCNativeAPIService.lean](https://drive.google.com/file/d/1XPqfIPv6zarqy8khOlQAv69MrCEDgP24/view?usp=drivesdk) | source present; optional target registration | 33 | 0 |
| [FiberSpaceCombined/API/Lean/MURHPCNativeAPIServiceV048Shadow.lean](https://drive.google.com/file/d/1QuPu5HnQ_-ErtGFbyyqRR3qirqEusvgE/view?usp=drivesdk) | source present; optional target registration | 33 | 0 |
| [FiberSpaceCombined/API/Lean/MURHPCPythonAPIArithmetic.lean](https://drive.google.com/file/d/1W9kOQXAUnJGWCKuo4rAsaARCfhngcKn3/view?usp=drivesdk) | default reachable | 19 | 11 |
| [FiberSpaceCombined/API/Lean/MURHPCPythonAPIService.lean](https://drive.google.com/file/d/1eYmlrZDp3S1TyjA_UYpXXhTGloHpJsxm/view?usp=drivesdk) | default reachable | 19 | 0 |
| [FiberSpaceCombined/API/Lean/MURHPCTrackC048Arithmetic.lean](https://drive.google.com/file/d/1sXcrEPc9FS75ANY6_JBjxzhWELtxNfp-/view?usp=drivesdk) | source present; optional target registration | 13 | 8 |
| [FiberSpaceCombined/API/Lean/MURHPCTrackC048Service.lean](https://drive.google.com/file/d/1fK0lqbFB5PycFZLGohSYYHGjmSmxY9TT/view?usp=drivesdk) | source present; optional target registration | 12 | 0 |
| [FiberSpaceCombined/Bridges/HPC_MUR/MURHPCOMCBridge.lean](https://drive.google.com/file/d/1dFGaim7vupMUsm8DfINdmvSKsIqDanJt/view?usp=drivesdk) | default reachable | 6 | 0 |
| [FiberSpaceCombined/Bridges/HPC_MUR/MURHPCPairedDomainGoldbach.lean](https://drive.google.com/file/d/1QNGbE15ZoZKsbcVcz0KpJSvd0KODK3rH/view?usp=drivesdk) | default reachable | 8 | 7 |
| [FiberSpaceCombined/Bridges/HPC_MUR/MURHPCRayBridge.lean](https://drive.google.com/file/d/1chVV_qdtM4Doap9PL2HWR8tabYaSeU8X/view?usp=drivesdk) | default reachable | 27 | 25 |
| [FiberSpaceCombined/Bridges/HPC_MUR/MURHPCZeroFiberBridge.lean](https://drive.google.com/file/d/1tDZWPTFlSIZyH6T4JyRySl6Puz-XgFG4/view?usp=drivesdk) | default reachable | 13 | 6 |
