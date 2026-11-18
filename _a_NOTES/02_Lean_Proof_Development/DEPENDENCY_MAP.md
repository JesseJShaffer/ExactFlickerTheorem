---
title: "Track A Geometric Sets — G0 Source, Domain and Dependency Audit"
date: "2026-10-12"
status: "Read-only source inventory completed; host Lean #check gate pending"
kernel_reference: "FiberSpace-Oct11_A6_v58"
---

# G0 — Exact sources, type alignment and host audit

**Scope.** This is the requested G0 step before L0. It audits source versions and the *existing* native theorems only. No new Lean theorem has been proved, and no main-kernel files were modified.

## 1. Snapshot and frozen toolchain

- Current read-only source folder: `FiberSpace-Oct11_A6_v58` on Google Drive.
- Toolchain source: `leanprover/lean4:v4.35.0-rc3`.
- Current `lakefile.toml` SHA-256: `26744429d0cb4c03c7ec929e6f0c8fee04eeebde9b2978399e65624c27b65c80`; both `LPFMidpointParitySpace` and the four `TrackBC_V58*` modules are registered.
- A1–A6.1 are **staged accepted host builds**, not necessarily installed in the kernel. Preserve `.olean` and validated dependency receipts; do not import staged modules as if installed.
- **Host compilation of this exact V58 snapshot has not been performed in this response.** Accepted earlier A1–A6 staged receipts remain historical evidence; this source audit is not a replacement.

## 2. Source-pinned installed interfaces

These SHA-256 values were calculated from the source bytes retrieved from the V58 Drive folder in this review. Relative paths are under the V58 kernel.

| Exact relative source path | SHA-256 |
|---|---|
| `Core/Physical_Domain/LPFMidpointParitySpace.lean` | `ac82c1b0740a2dc26c536bb705d965ac0f422105ee551e9369ec1f47ecbed06d` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V56UniversalCountercase.lean` | `7579fddc613bc8d63b0ebb2d95662ae5efa5e3e9801bf85247dd57daed0b0c23` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V56FrameInvariant.lean` | `bc05333366887574c0779dbd0c4c8bdd8a741a7150fc9a7c1b9ce2df8224ee9f` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V58PhysicalWaveShear.lean` | `0daafc8ad93ba42f06b4b67278791cc36b6209262e5586caa5a17f31def369d1` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V58ProperStrikeGeometry.lean` | `066618e0acab0bd32a8e8ae469ae18a4b04b2aaed598720e4bd2cb6fccff9da4` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V58CanonicalBlockedOwners.lean` | `271f8d14602ca902a30ea92d6320a4e0798f86b7e3518b3da0a23bb2df080565` |
| `TrackBC/Capacity_and_Transfer/TrackBC_V58AntiShieldCoverage.lean` | `17d09f09bb344c7a8c01cbf1e2a836586b134d8f0f5dd030bcda96e2f5720c47` |
| `TrackA/Exact_Prefix_and_Advance/TrackA_RestrictedFrame_v0_3_1.lean` | `c865ae9672d8c5f93cf128ad193338b14006b30620cf9a816a84ffe2065398cc` |

### Existing authoritative declarations

| Purpose | Existing declaration(s) | Reuse/bridge action |
|---|---|---|
| Native carrier | `FiveUP.midpointParitySpace`, `mem_midpointParitySpace_iff`, `card_midpointParitySpace` | Native set equals the expected parity-and-range carrier for `M≥3`; avoid redefining. |
| V56 physical carrier | `FiveUP.UnitModular.TrackBC.v56PhysicalOffsets` | Concrete filter `Icc 0 (M-3)` with both odd endpoints; bridge this set to native midpoint carrier. |
| Positive physical set | `v56WitnessOffsets`; `v56PrimePairAt` | Already defined **without** a positivity assumption. |
| Negative physical set | `v56BlockedOffsets` | Already defined **without** a nonemptiness assumption. |
| Cover and disjointness | `v56_physical_cover`, `v56_physical_disjoint`, `v56_physical_count` | Existing exact partition; use by transport rather than reprove. |
| Target-zero set | `v56CountercaseTargets`, `v56_allBlocked_iff_witness_empty` | Already defined even if global set is empty. |
| Product parabola | `v56_product_identity`, `v58_physical_product_parabola` | Arithmetic product identity; no witness assumption. |
| Complete proper strike | `v58PrimeProperStrike`, `v58RayProperStrike`, `v58_proper_blocked_eq_v56` | Already equates composite-obstruction geometry with blocked offsets. |
| Canonical unique owner | `v58BlockedOwnerFiber`, `v58_blocked_card_eq_owner_sum`, `v58_distinct_owner_fibers_disjoint` | No duplicated owner counting. |
| Complete AntiShield | `v58PerfectAntiShield`, `v58PerfectAntiShieldTargets`, `v58_countercase_set_eq_v56` | Existing global exact zero-set equivalence, not an occupancy decision. |
| Track A exact frame | `RestrictedFrameV031.ownerMass_add_pp_eq_prefix`, `ownerMass_lt_prefix_iff_pp_pos` | Reuse only in its own typed frame/cutoff and source universe. |

## 3. One required L0 type bridge

For `3≤M`, the V56 set contains `R` iff `R≤M-3`, `(M-R)%2=1` and `(M+R)%2=1`. The native midpoint theorem characterizes membership by `R≤M-3` and `R%2 ≠ M%2`. These predicates are arithmetically equivalent on that range.

**Planned bridge theorem, not yet Lean compiled:**

```lean
-- PROPOSED; proof to be developed in L0 (not asserted during G0).
theorem v56_offsets_eq_native (M : ℕ) (hM : 3 ≤ M) :
  FiveUP.UnitModular.TrackBC.v56PhysicalOffsets M =
    FiveUP.midpointParitySpace M := by
  ...
```

The equality is necessary before transporting the accepted V56/V58 witnesses, block sets, owner fibers and counter-target characterizations into the new `R_M` naming scheme. **There is no need to reconstruct a second independent witness set.**

## 4. Accepted Track A staged dependency chain

The following lines were checked against the successful user-host archive manifests, and archived `.lean` source bytes were SHA-256 verified against any available manifest pin. A manifest's accepted status means the specified theorem inventory compiled with the runner's axiom audit, not that the strict universal capacity inequality was proved.

| Stage | Accepted archive | Modules | Theorems in manifest | Source pins |
|---|---|---:|---:|---|
| A1 | `tracka_a1_v0_7_0_20261011T094153073744Z.zip` | 2 | 22 | `TrackA_PrimorialOwnerPopulation_v0_7_0` `d4ac22739f62828f…`; `TrackA_PrimorialBlockTransfer_v0_7_0` `7e559af89f53b001…` |
| A2 | `tracka_a2_v0_7_1_20261011T104323829311Z.zip` | 3 | 32 | `TrackA_PrimorialSpeciesFibers_v0_7_1` `f5530a5d3dd3d687…`; `TrackA_PrimorialSpeciesWindows_v0_7_1` `16832d194cd9fee3…`; `TrackA_PrimorialSignatureChoices_v0_7_1` `c2f8cf4c27dc3a61…` |
| A3 | `tracka_a3_v0_7_2_20261011T110458441096Z.zip` | 3 | 29 | `TrackA_PairedWavePhaseCounts_v0_7_2` `2c8146e7d43dc31b…`; `TrackA_PairedPhysicalClipping_v0_7_2` `0d8b86f3067b26c5…`; `TrackA_PairedSpeciesClipping_v0_7_2` `16fa3af99f2f66a1…` |
| A4 | `tracka_a4_v0_7_3_20261011T112124997760Z.zip` | 3 | 42 | `TrackA_FlickerFirstOwner_v0_7_3` `e92af44c1ae9d0d1…`; `TrackA_FlickerSharedSupport_v0_7_3` `3f64721668068a9f…`; `TrackA_FlickerClippedTurnover_v0_7_3` `fe75de3cd5fda48a…` |
| A5 | `tracka_a5_v0_7_4_20261011T114745041238Z.zip` | 3 | 22 | `TrackA_ESPhysicalWindow_v0_7_4` `2726ebaf3befa592…`; `TrackA_PrimeEXWindowCertificates_v0_7_4` `8758595005dca613…`; `TrackA_ESPrimeEXCapacity_v0_7_4` `64049d060bb5078f…` |
| A6 | `tracka_a6_v0_8_0_20261011T120224449571Z.zip` | 2 | 12 | `TrackA_A6AggregateWindows_v0_8_0` `473c59094660d1d6…`; `TrackA_A6StrictUniformGate_v0_8_0` `408de3a3ebd63266…` |
| A6.1 | `tracka_a6_clipped_v0_8_1_20261011T121518109890Z.zip` | 1 | 8 | `TrackA_A6ClippedFloorCapacity_v0_8_1` `f7a74a329d165a21…` |

**Status:** The accepted stages are conditionally useful set/capacity lemmas. The A6 `UniformStrictCapacity` hypothesis remains open. The stage manifests refer to earlier v2/v3 snapshots; do not assert that their compiled `.olean` artifacts are ABI-compatible with V58 until the user-host G0 import check.

## 5. Secant proposal considered during G0 (future optional geometry, NOT a gate dependency)

Let `f_E(L)=L(E-L)`, on admissible smaller endpoints. For distinct physical `L1<L2`, the rational/integer secant slope is exact:

\[s_E(L_1,L_2)=\frac{f_E(L_2)-f_E(L_1)}{L_2-L_1}=E-L_1-L_2.\]

In radius coordinates `C(R)=M²-R²`, the radius-oriented secant is `-(R1+R2)`. Consecutive slopes for any three ordered points satisfy `s(L1,L2)-s(L2,L3)=L3-L1`. The chord deficit is `f_E(L)-\ell_{12}(L)=(L-L1)(L2-L)`.

One can therefore define **all-physical secants** without assuming witnesses; **witness-secants** are a filtered subset and may be empty. Do not claim any universal witness existence from these identities or silently append the secant module to L0. This is only a candidate for a separately authorized research/formalization stage.

## 6. G0 host verification probe

An accompanying `.lean` file contains only imports and `#check` / `#print axioms` queries on the already-installed native declarations. It is **not** a theorem patch and is not installed into the kernel. It should be compiled on the user's host with the current V58 snapshot to confirm import and symbol compatibility. The `.olean` compatibility of staged A1–A6 needs its own host preflight referencing their accepted stage directories; not presumed by the probe.

Host run (read-only source tree):

```bash
cd ~/Development/ScriptSpace
# Copy the supplied G0 interface probe here before running.
cd ~/Fork/FiberSpaceCombined
lake env lean ~/Development/ScriptSpace/TrackA_G0_InterfaceProbe_2026_10_12.lean   2>&1 | tee ~/Development/ScriptSpace/TrackA_G0_InterfaceProbe_2026_10_12.log
```

Read the return code and the printed declaration types. Stop before L0 if imported source, known theorem signature, or snapshot hash differs from this pinned inventory. Native snapshot trust is separate from Stage A1–A6 compiled receipts.

## 7. G0 audit result and status

- **Source map:** available and SHA-256-pinned for the selected native sources.
- **Prior A1–A6.1 staged receipts:** verified present, stage status accepted, relevant source hashes compared with manifest pins where available.
- **Native V56–V58 semantic mapping:** exact declarations reviewed; native midpoint equality identified as an L0 theorem candidate.
- **Current host Lean import/#check:** **PENDING** (Lean/Lake unavailable in assistant container).
- **L0 source or kernel edits:** **NONE**.
- **Outcome positivity / counterexample:** **NEITHER ASSUMED NOR PROVED**.
