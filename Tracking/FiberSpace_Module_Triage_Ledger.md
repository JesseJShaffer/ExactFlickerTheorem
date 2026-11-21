# `FiberSpace` Allow & Quarantine Triage Ledger (`v1.0` — Three-Tier Governance & Full `Computational_and_Arithmetic` Audit)

- **Version:** `v1.0`
- **Date:** `2026-11-17`
- **Audited Source Repository:** [FiberSpace](file:///home/nothideokuze/NewMagik/FiberSpace) (`leanprover/lean4:v4.35.0-rc3`, `857` non-`.lake` `.lean` files scanned via comment- & string-masked lexer)
- **Target Clean-Room Kernel:** [ExactFlickerTheorem](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem) (`leanprover/lean4:v4.36.0`)
- **Aligned Ledgers:** [Theory_Tracker_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Theory_Tracker_v1.md), [Crosswalk_Ledger_v1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Crosswalk_Ledger_v1.md), [ES_Zeros_Allow_And_Quarantine_Ledger.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/ES_Zeros_Allow_And_Quarantine_Ledger.md)

---

## ESRH and GRH research update of 21 November 2026

The new inventory audits 118 theorems from 29 files across the 857-file tree. Track A’s signed phase cancellation yields an entire periodic Dirichlet series and a worked zeta and character specialization. The current kernel reproduces the odd-modulus example from its own external-strike count. The research proof sources and axiom reports are retained in Tracking. [Inventory](FiberSpace_ESRH_Research_Inventory_2026-11-21.md) · [Declaration CSV](FiberSpace_ESRH_Declaration_Inventory_2026-11-21.csv) · [Stage 10 GRH notes](Specsheets/Stage10_RiemannHypothesis_Specsheet.md#grh-research-note-of-21-november-2026)

## 0. Comment-Masked Hygiene Census of `FiberSpace/` (`857` `.lean` Files)

| Scope | Total `.lean` | `0` Forbidden Tokens (`omega=0, decide=0, sorry=0, axiom=0`) | `omega` in Code | `decide` / `native_decide` | `sorry` / `admit` / `axiom` |
|:---|---:|---:|---:|---:|---:|
| **Entire `FiberSpace/` Repository** | **`857`** | **`337`** | **`520`** | **`8`** | **`0`** |
| **`FiberSpace/Computational_and_Arithmetic/` Subtree** | **`109`** | **`45`** | **`64`** *(`36` with `1–3` `omega`; `28` with `≥ 4` `omega`)* | **`0`** | **`0`** |

---

## 1. Deep-Dive Audit: `FiberSpace/Computational_and_Arithmetic/` (`109` `.lean` Files)

### 1A. Versioning & Completeness Comparison vs. `ES_Zeros/compute/`
Cross-comparing all `109` files inside [FiberSpace/Computational_and_Arithmetic](file:///home/nothideokuze/NewMagik/FiberSpace/Computational_and_Arithmetic) against [ES_Zeros/compute](file:///home/nothideokuze/NewMagik/ES_Zeros/compute) establishes three concrete provenance facts:
1. **`81` Shared Modules Have Identical Proof Bodies:** All `81` shared filenames (`18` exact + `63` with added `public import Mathlib`) contain **100% identical definitions and theorem proofs**; `ES_Zeros/compute/` only wrapped them in Lean `4.36` `module` / `public import` / `@[expose] public section ... end`.
2. **`28` Exclusive Modules Exist ONLY in `FiberSpace/Computational_and_Arithmetic/` (`NO_ES_COPY`):** `FiberSpace` is strictly more complete on anchor-phase brackets, `ShearBridge`/`SignedQR`, and the entire `16`-module `HPC/Paired_Owners/` (`C2b`/`C3` `OwnershipMasks`, `OwnerIndex`, `OwnerQueries`, `ShearWave`) suite, which were never copied into `ES_Zeros/compute/`.
3. **Version Caveat on `Modular_Signatures/PrimeEX/PEX1..PEX8`:** `PEX1`–`PEX8` formalize the earlier **4-field `(Q, R, Q2, R2)`** `PrimeEX` encoding (`qrEncode`), whereas `ExactFlickerTheorem` Stage 3 (`ExactSpecies/PrimeEX/*`) upgrades to the **6-field / `natMin` consumer API** (`linExp`, `sqExp`, `cbExp`, `sharedInd`, `(k, j_0, \ell, s; B)` with `j_0 = j - s` from `Step185` & `IdeasConvoContinued.pdf`). Reuse `PEX1`/`PEX6`/`PEX7` (`0` `omega`) strictly as low-level quotient-signature helpers under Stage 1 (`Topologies.Domains.ExactExponentDomains_PrimeEx` / `ModularSignatures`), not as a replacement for Stage 3's `j_0 = j - s` species records.

### 1B. Subfolder Breakdown of `Computational_and_Arithmetic/` (`109` Files)

| Subfolder (`Computational_and_Arithmetic/*`) | Total | Tier 1 (`0` `omega`) | Tier 2A (`1–3` `omega`) | Tier 2B (`≥ 4` `omega`) | Primary Target Stage(s) in `ExactFlickerTheorem` |
|:---|---:|---:|---:|---:|:---|
| **`Scale_and_Quotients/`** | `10` | **`6`** | **`3`** *(`1` `omega` each!)* | `1` *(`5` `omega`)* | Stage 1 (`ArithmeticTopologies`), Stage 7 (`O_5iBER_Topology_Extension`) |
| **`Anchors_and_Phases/`** | `11` | **`6`** *(`3` `FS`-only!)* | **`4`** *(`1–2` `omega`)* | `1` *(`6` `omega`)* | Stage 4 (`FactorialPrimorial_Anchor_Lighthouse`, `VariableAnchor`, `ExactSpeciesBridge`) |
| **`Modular_Signatures/` + `PrimeEX/`** | `11` | **`5`** | **`5`** *(`1–3` `omega`)* | `1` *(`11` `omega`)* | Stage 1 (`ModularSignatures`, `ExactExponentDomains_PrimeEx`), Stage 3 (`PrimeEX/*`) |
| **`Exponent_Fibers/`** | `5` | **`1`** | **`2`** *(`1` `omega` each)* | `2` *(`4–5` `omega`)* | Stage 1 (`ExactExponentDomains_PrimeEx`), Stage 6 (`LPFownershipRules`) |
| **`Paired_Arithmetic/`** | `9` | **`1`** | **`3`** *(`2–3` `omega`)* | `5` *(`4–13` `omega`)* | Stage 6 (`BilateralShieldCoalescence`), Stage 7 (`OMCPairwiseOperations`), Stage 8 (`limits/*`) |
| **`HPC/` (`7` active subfolders + `1` pending)** | `63` | **`26`** *(`8` `FS`-only!)* | **`19`** *(`1–3` `omega`)* | `18` *(`4–21` `omega`)* | Stage 4 (`PrefixCoset_Definition`), Stage 7 (`OMCBitwiseOperations`, `MURVariableWindowRules`) |
| **Total** | **`109`** | **`45`** | **`36`** | **`28`** | **`0` `decide`, `0` `sorry`, `0` `axiom` across all `109` files** |

### 1C. Complete `45`-File `0`-`omega` List Inside `Computational_and_Arithmetic/`
- **`Scale_and_Quotients/` (`6`):** `AffineExponentOrder.lean`, `AffineExponentPeriodicity.lean`, `AffineExponentResidues.lean`, `RecursiveQuotientProcession.lean`, `Scale5iBERBridge.lean`, `ScaleDepthFromQuotients.lean`.
- **`Anchors_and_Phases/` (`6`):** `AnchoredPhaseTranslation.lean`, `CommonAnchorPhaseBridge.lean` *(FS-only)*, `FactorialBracketIdentity.lean` *(FS-only)*, `FactorialPrimeProductNestedPhase.lean`, `FactorialPrimorialPhaseCompatibility.lean`, `FactorialResetDefinitions.lean` *(FS-only)*.
- **`Modular_Signatures/` & `PrimeEX/` (`5`):** `ModularSignatureCrossFieldArithmetic_v2.lean`, `ModularSignatureDirectArithmetic_v3.lean` (`735` L, `31` thms!), `PrimeEX/PEX1_PrimeEXCoordinate.lean`, `PrimeEX/PEX6_PrimeEXSpeciesBridge.lean`, `PrimeEX/PEX7_PrimeEXVisible.lean`.
- **`Exponent_Fibers/` & `Paired_Arithmetic/` (`2`):** `Exponent_Fibers/UnitModularExponentFiber.lean`, `Paired_Arithmetic/UnitModularComplementaryDivisibility.lean`.
- **`HPC/` (`26`, note `MURHPCSegmentDecomposition` requires pre-activation audit per `FOLDER_MAP.md` §5):** `MURHPCIncidence.lean`, `MURHPCProgressions.lean`, `MURHPCExecutionLaws.lean`, `MURHPCExecutionModes.lean`, `MURHPCFiniteLedger.lean`, `MURHPCRefinement.lean`, `MURHPCRegeneration.lean`, `MURHPCSegmentFold.lean`, `MURHPCSummaryLaws.lean`, `MURHPC.lean`, `MURHPCPairedPrefixMask.lean`, `MURHPCPrefixFilter.lean`, `MURHPCOwnerArrayRefinement.lean`, `MURHPCPairedOwnerBounds/Masks.lean` *(FS-only)*, `OwnerIndex.lean` *(FS-only, `15` thms)*, `OwnerQueries.lean` *(FS-only, `26` thms)*, `OwnershipMasks.lean` *(FS-only, `25` thms)*, `QueryFiber.lean` *(FS-only, `8` thms)*, `Shear.lean` *(FS-only)*, `MURHPCAffineCoverage.lean`, `MURHPCExponentFibers.lean`, `MURHPCPhaseCache.lean`, `MURHPCSignatureArithmetic/ShearBridge.lean` *(FS-only, `10` thms)*, `MURHPCSignatureArithmetic.lean`, `MURHPCZonedQueryBridge.lean`, *(+ pending `MURHPCSegmentDecomposition.lean`)*.

### 1D. High-Value `1–3` `omega` Surgical Rewrite Candidates (`36` Files in `Computational_and_Arithmetic/`)
Each file below needs only **1 to 3 `omega` calls replaced** by pure branch-free `ℕ` lemmas (`natMin`, `Nat.div_add_mod`, `Nat.sub_add_cancel`) before entering `ExactFlickerTheorem`:
- **`1` `omega` (`11` files):** `AffineScaleCore.lean` (`14` thms), `AffinePrimeRegimes.lean` (`18` thms), `BasePowerScaleDepthEquiv.lean` (`9` thms), `AnchoredModularBracket.lean` (`16` thms, *FS-only*), `FactorialResetBracketAdapter.lean` (`12` thms, *FS-only*), `ExponentFiber.lean` (`8` thms), `OwnerExponentFiber.lean` (`7` thms), `ModularSignatureKernelOperations.lean` (`8` thms), `PEX5_PrimeEXPrimeArithmetic.lean`, `MURHPCDomain.lean`, `MURHPCOwnerSegmentSummary.lean`, `MURHPCPrefixMaskOwnerBridge.lean`, `MURHPCSparseOwnerLaws.lean`.
- **`2–3` `omega` (`25` files):** `ModularBracketIdentity.lean` (`2`), `PrimeDenominatorAnchor.lean` (`2`, *FS-only*), `ShearWave.lean` (`2`, *FS-only*, `17` thms!), `PeriodicMasks.lean` (`2`, *FS-only*), `PEX2_PrimeEXAlgebra.lean` (`2`), `PEX3_PrimeEXQuotientBridge.lean` (`3`), `PEX4_PrimeEXDepthBridge.lean` (`2`), `UnitModularComplementaryOwnerMatching.lean` (`2`), `UnitModularComplementaryOwnerCofactor.lean` (`3`), `UnitModularTargetShield.lean` (`3`, *FS-only*), `MURHPCFirstOwnership.lean` (`2`, `28` thms!), `MURHPCOwnerMerge.lean` (`2`, `35` thms!), `MURHPCOwnerCode.lean` (`2`, `23` thms!), `MURHPCPeriodicMask.lean` (`2`), `MURHPCPeriodicWindow.lean` (`2`), `MURHPCPrefixMaskIndexBridge.lean` (`2`), `MURHPCResidueHistogram.lean` (`2`), `MURHPCPrefixMaskExceptions.lean` (`3`), `MURHPCPrimeMask.lean` (`3`), `MURHPCOwnerBuffer.lean` (`3`), `MURHPCColumnPlanQueries.lean` (`3`), `MURHPCQueryLaws.lean` (`3`), `MURHPCZonedQuerySummary.lean` (`3`).

---

## 2. Repository-Wide Three-Tier Governance (`FiberSpace/` Overall)

### Tier 1 — Allowlist (`omega`-Free, `decide`-Free & `GUARD-44` Compliant)
Safe to port directly once wrapped in Lean `4.36` `module` + `set_option autoImplicit false` + `@[expose] public section` and re-pointed to `ExactFlickerTheorem` Stage imports:
1. **`Core/` (`0` `omega`):** `UnitProgression`, `InverseProcession`, `GeometricBridge`, `Topology`, `SquareRootBridge`, `Telescope`, `FactorialFirstOwnerDefs`, `FactorialDerivedGenerators`, `FactorialPrimorialFactorization`, `FactorialSurvivorPrimes`, `UnitModularZeroDefs`, `UnitModularOwnerLayers`.
2. **`Computational_and_Arithmetic/` (`44` active `0`-`omega` modules listed in §1C):** Especially `Scale_and_Quotients/*`, `Anchors_and_Phases/*`, `ModularSignatureDirectArithmetic_v3`, `ShearBridge`, and `HPC/Paired_Owners/MURHPCPairedOwnerBounds/{OwnerIndex,OwnerQueries,OwnershipMasks,QueryFiber}`.
3. **`Bridges/` (`0` `omega`, after stripping diagnostic `Verification` imports):** `UnitModularMURAdapter`, `UnitModularFiberSpaceIntegration`, `UnitModularPrimeSourceOMCOwnerBridge`, `MURHPCZeroFiberBridge`.

### Tier 2 — Clean-Room Rewrite (Valid Non-CRT Math Using `omega` or `decide`)
Extract definitions/theorem statements only; rewrite proofs from scratch in pure branch-free `ℕ` (`natMin`, `sumFromTo`, `0` `omega`, `0` `decide`):
1. **`Computational_and_Arithmetic/` Tier 2A (`36` files with `1–3` `omega`, §1D) & Selected Tier 2B (`28` files with `≥ 4` `omega`):** Including `AffineScaleCore`, `AnchoredModularBracket`, `ShearWave`, `SignedQR`, `FullModularQuotientBands`, `UnitModularJointOwnerPartition`.
2. **`TrackC/` Cofactor-Coset & Semiprime Ownership (`41` files):** `TrackC_CofactorResidueBridge`, `TrackC_OrderedPrimeCofactorOwner`, `TrackC_PrimeCofactorCoset`, `TrackC_SourceSievedCofactorCapacity`, plus the `4` `TrackC` files containing `decide` (`TrackC_ResidueIntervalCount`, `TrackC_WheelCyclicArc`, `TrackC_WheelRemainderBudget`, `TrackC_ReflectedFactorPhaseCredit`).
3. **`TrackBC_V69*`/`V70*` & `TrackA_V71*`/`V72*` Wave-Shear / Placed-Owner Modules:** Rewrite `M - L` / `2 * M - L` subtraction proofs via `2 * r < M` sub-half guards (`0` `omega`, `0` `decide` on `TrackBC_V80/81/83`).

### Tier 3 — Hard Block (Permanently Barred From `ExactFlickerTheorem`)
**Never import or rewrite into the proof spine:**
1. **`GUARD-44` / `GUARD-14` / `CANDIDATE-GUARD-43` (1D CRT-Alone & Raw `firstMoment` Sieves):**
   - `TrackB/Base_and_Tail/AntiShieldTailRawFirstMoment.lean`, `TrackB/CRT_and_Phase/AntiShieldPhysicalCRTCount.lean`, `TrackB/Countercase_and_Rays/AntiShieldCountercaseTailCapacity.lean`, `TrackB/Zero_Fiber/MURZeroFiberBaseSafeCapacity.lean` (`firstMoment_le`),
   - `TrackA/CRT_and_Phase/*`, `TrackA/Counts_and_Overlap/LPFFiniteBonferroni.lean`, `LPFPhysicalBonferroni.lean`, `LPFBonferroniIntersectionSums.lean`, `TrackB/Zero_Fiber/MURZeroFiberExactBonferroni.lean`.
2. **`GUARD-03` (Dead Primorial-Above-$M$ Predecessor Shifts):**
   - `ESRH/Step21_PrimorialLockCover_v1.lean`, `ESRH/Step21_PrimorialLockWitness_v1.lean` (empty for $M \ge 289$).
3. **`FOLDER_MAP.md` §5 Inactive / Duplicate / Obsolete Variants & IPC Harnesses:**
   - `Misc/Duplicate_Sources/UnitModularFactorialBridge(1).lean`, `Misc/Variants/CommonAnchorPhaseBridge_V1.lean`, `TrackB/Pending_Integration/AntiShieldPhysicalCRTExactCount.lean`, `Misc/Scaffold/*`,
   - `API/Lean/*`, `API/Python/*` (`TwinFlickerT5C4GeneratedAudit.lean`), `Verification/API/*`, `Verification/HPC/*` (external IPC services & generated `decide` harnesses; note `5UPC` storage buffers stay isolated from discrete number-theoretic proofs per `GUARD-17`).
