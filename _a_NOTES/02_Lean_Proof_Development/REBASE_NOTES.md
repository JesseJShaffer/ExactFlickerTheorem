# Sept26_V2 rebase notes and proof checkpoints

## Source provenance

Target snapshot: [FiberSpace-Sept26_V2](https://drive.google.com/drive/folders/1Arce5ZAzCMwEs7WxpmKjJpN232dcE-z5).
The reviewed files were freshly retrieved for this rebase. `rebase_manifest.json`
records their exact SHA-256 hashes, Drive identifiers, URLs and modification times.
The review uses the files at this folder's root, not an assumed replacement from its
nested FiberSpace subfolder. The toolchain file specifies Lean 4.35.0-rc3.

## Exact API connections

| Overlay declaration | Current kernel export |
|---|---|
| physicalOffsets_card | FiveUP.card_midpointParitySpace |
| domain_characterization | FiveUP.mem_midpointParitySpace_iff, with `3 ≤ M` |
| quotientResidual_eq_kernelCoordinate | FiveUP.UnitModular.qrEncode_eq_kernelCoordinate |
| quotient_residual_roundtrip | FiveUP.UnitModular.qrDecode_qrEncode |
| canonical_qr_unique | FiveUP.UnitModular.qrCanonical_decode_injective |
| signature_add_encoded | FiveUP.UnitModular.qrAdd_encoded |
| signature_mul_encoded | FiveUP.UnitModular.qrMul_encoded |
| signature_sub_encoded | FiveUP.UnitModular.qrSubBorrow_encoded, with non-underflow and positive modulus |
| signature_power_encoded | FiveUP.UnitModular.qrPow_encoded |
| signature_rebase_correct | FiveUP.UnitModular.qrRebaseDirect_eq_rebase, with positive target modulus |
| signature_cross_mul_encoded | FiveUP.UnitModular.qrCrossMul_encoded |
| anchor_phase_transport | FiveUP.UnitModular.anchorPoint_mod_eq_anchorPhase |
| factorial_phase_reuse | FiveUP.UnitModular.factorial_remainder_controls_lower_mod |
| exponent_base_lock | FiveUP.UnitModular.exponentPoint_mod_eq_offset_mod_of_base_dvd |
| depth_stack_interval | FiveUP.FactorialFirstOwner.exponentStack_eq_Icc_of_verticalShieldDepth |
| kernel_survivors_eq_goldbach | FiveUP.UnitModular.zeroFiberSurvivors_eq_goldbachSet |
| kernel_owner_union_eq_blocked | FiveUP.UnitModular.ownerZeroFiberUnion_eq_blocked |
| kernel_blocked_unique_owner | FiveUP.UnitModular.blocked_existsUnique_active_owner |
| kernel_source_card_partition | FiveUP.UnitModular.zeroFiber_survivor_add_blocked_card |

The arithmetic aliases also expose the existing square, cube and cross-add operations;
their underlying correctness results remain in the imported kernel. `signaturePow`
currently follows the kernel's decode/power/re-encode definition, so its semantic
correctness does not assert an optimized exponentiation algorithm.

The full-source zero-fiber partition is already available. The strict OMC-to-offset
conversion remains an explicit target because it has a different domain. Likewise,
the derived odd-stage inventory is not silently replaced with the full active divisor
inventory, which includes parity stage 2.

## Validation performed here

- Every overlay direct import is present in the snapshot listing, another overlay
  module or Mathlib; the local module dependency graph is acyclic.
- All 55 fully qualified project-reference names occur in the reviewed kernel sources
  as declarations or typed uses. This lexical check does not replace elaboration.
- All generated Lean files were scanned with comments removed for prohibited proof
  placeholders/commands. TARGET text was counted separately.
- The installer was exercised in a temporary copy: dry-run preservation, known V3
  backup/replacement, unchanged dependencies/default targets, repeat-install no-op,
  refusal of unknown overlay edits and rejection of source/toolchain drift passed.
- Lean compilation and axiom output inspection remain pending. No kernel build log
  from another revision is used as evidence that this overlay compiles.

## Next checkpoints

1. **Compilation:** install into the pinned checkout and build `MURHPCAPIAudit`.
   Resolve actual type/import errors without changing theorem assumptions.
2. **Execution refinement:** establish progression enumeration and endpoint clipping,
   then separately prove owner-fold and incidence-fold invariants.
3. **Physical domain bridge:** prove the strict-source restriction and offset map,
   retaining the diagonal correction. Use the full-source zero-fiber identities where
   that is the intended domain.
4. **Phase/fiber integration:** prove cache lookup and transport correctness; use
   locked-base and witnessed orbit branches under their stated hypotheses.
5. **Storage refinement:** choose the byte/value contract, implement a concrete
   versioned representation and prove/spec-test its exact decode and metadata binding.
   Add allocation and I/O contracts only once the concrete runner exists.

This is a reusable intermediary research artifact. Existing kernel exports, new
uncompiled proof terms, source checks and open TARGET obligations are distinguished
explicitly.

## FiberSpaceB installer correction (2026-09-27 UTC)

Diagnostic run 1 had 18 missing reviewed Lean files, an rc2 toolchain and older
locked dependencies. Runs 2 and 3 have 22 byte-identical review files, including all
reviewed Lean sources, the rc3 toolchain and lakefile.toml. Their only remaining
mismatch is lake-manifest.json. Both runs contain the exact same lockfile bytes.

An explicit JSON comparison establishes that only the Mathlib `rev` field changed:
`99f56c0c71dc987159c015bd29e766e547e0c761` →
`3cb72cfd416d1b5ec4b930d67648ef036a5df24f`.
The installer now recognizes that specific lockfile SHA-256 as an installation/test
variant. It does not waive arbitrary dependency changes, alter the user's lockfile,
or change the source baseline. Compiler compatibility is still an outstanding gate.

The previous `unknown target MURHPCAPIAudit` message followed installer rejection:
no overlay target had been registered. It was not an elaboration failure in the
new Lean modules. No Lean source changes are included in this installer correction.

## Compiler repair: Goldbach set namespace (2026-09-27)

User compilation reached MURHPCZeroFiberBridge and rejected `FiveUP.goldbachSet`.
The actual declaration is `UnitProgression.goldbachSet` in UnitProgression.lean.
MURZeroFiberPhysicalSets opens UnitProgression before referring to `goldbachSet`;
its enclosing FiveUP.UnitModular namespace does not relocate that definition.
The bridge theorem statement now uses the actual qualified name. The theorem
application and mathematical statement are otherwise unchanged.

The earlier lexical API check found a matching short name but did not validate its
namespace. This compiler feedback resolves that specific gap; it is not evidence of
a Mathlib revision incompatibility. Rebuild MURHPCAPIAudit to continue validation.
The installer can replace the exact previous overlay module with a backup.
