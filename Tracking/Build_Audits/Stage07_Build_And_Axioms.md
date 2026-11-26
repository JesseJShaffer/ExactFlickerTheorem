# Stage 7 (`Operations/`) — Kernel `#print axioms` & Build Receipt (`v1.6.1`)

- **Date:** `2026-11-19`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4706 jobs).` (**`0` errors, `0` warnings** across all `97` active modules `#001`–`#097`)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage07_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`83` public Stage 7 theorems + `142` audited definitions + `24` pure `rfl` checkpoints** (`555` cumulative public theorems across Stages 1–7)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**; `58` declarations completely `Classical.choice`-free including `43` zero-axiom `[]` definitions/theorems)
- **Discrete Spine Quarantine:** `15 / 16` Stage 7 modules are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**); `#085` (`Operations.ReciprocityRules.ComplexReciprocalRules`) is strictly quarantined as an isolated leaf (`0` downstream importers in `MODULES_118`).

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,323` bytes, SHA-256 `ce2dc2692f60d41118be318f1bbc8d75db0288f2cdeb5b76bab7a4bc52ca3b5c`)

```toml
name = "ExactFlickerTheorem"
version = "0.7.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–7 activated: Topologies, PrimePulseGenerator, ExactSpecies, FlickerWaveform, FTDM_Orthogonal_WaveModulator, LimitsAndBounds & Operations library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform", "FTDM_Orthogonal_WaveModulator", "LimitsAndBounds", "Operations"]

[leanOptions]
autoImplicit = false

[[require]]
name = "mathlib"
scope = "leanprover-community"

# Activate [[lean_lib]] targets strictly in Stage 1 -> Stage 8 DAG order as .lean files go live:
[[lean_lib]]
name = "Topologies"
globs = ["Topologies.+"]

[[lean_lib]]
name = "PrimePulseGenerator"
globs = ["PrimePulseGenerator.+"]

[[lean_lib]]
name = "ExactSpecies"
globs = ["ExactSpecies.+"]

[[lean_lib]]
name = "FlickerWaveform"
globs = ["FlickerWaveform.+"]

[[lean_lib]]
name = "FTDM_Orthogonal_WaveModulator"
globs = ["FTDM_Orthogonal_WaveModulator.+"]

[[lean_lib]]
name = "LimitsAndBounds"
globs = ["LimitsAndBounds.+"]

[[lean_lib]]
name = "Operations"
globs = ["Operations.+"]
#
# [[lean_lib]]
# name = "Goldbach"
#
# [[lean_lib]]
# name = "TwinPrimes"
#
# [[lean_lib]]
# name = "ExactFlickerTheorem"
```

---

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#082`–`#097`, `v1.6.1`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#082` | [ReciprocityRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocityRules.lean) (`Operations.ReciprocityRules.ReciprocityRules`) | `false` | `116` | `5,159` | `3` | `3837fedac19947f91871f41771a6037a410c6dd878e01fccb9c8f05f5cdad617` |
| `#083` | [ReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ReciprocalRules.lean) (`Operations.ReciprocityRules.ReciprocalRules`) | `false` | `48` | `1,775` | `1` | `7c4a0764ec04707ab88228d9076685f916d6fd927d2ddc1425d6a4399238984c` |
| `#084` | [ModularComplementRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ModularComplementRules.lean) (`Operations.ReciprocityRules.ModularComplementRules`) | `false` | `800` | `43,692` | `8` | `efa6f7b740b061514c52d83bc4bfeeace02c760d7bf838449f12e0fca4bdcfde` |
| `#085` | [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean) (`Operations.ReciprocityRules.ComplexReciprocalRules`) | **`true` (QUAR)** | `21` | `671` | `1` | `afbdd36d534177eb61e0dc54656aa5791ec2ab8239e3fc4e924518ef41ae6427` |
| `#086` | [OMC5iBER_Definition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMC5iBER_Definition.lean) (`Operations.OMC.OMC5iBER_Definition`) | `false` | `790` | `46,548` | `4` | `42de8869e1c1bb801f7af08d78c51176b9b85a44b0a5b60070ad4f40e36ad25a` |
| `#087` | [OMCsubgroupDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCsubgroupDefinitions.lean) (`Operations.OMC.OMCsubgroupDefinitions`) | `false` | `897` | `53,839` | `5` | `edec53c76c0b2331660e318392bd6154dc42fbc0034644387c0ec088d0728040` |
| `#088` | [QuotientWaveShearCRT.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/QuotientWaveShearCRT.lean) (`Operations.OMC.QuotientWaveShearCRT`) | `false` | `892` | `54,267` | `11` | `0b5125450a9d59053943a959aa07ce8931e09480fe576eb690ce439c55301e1a` |
| `#089` | [OMCBitwiseOperations.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCBitwiseOperations.lean) (`Operations.OMC.OMCBitwiseOperations`) | `false` | `119` | `5,474` | `3` | `8c4f39eeecb9c0cdf9f8ec4f6cbd7751680f4cb0804edcf580d69aef018b28b0` |
| `#090` | [OMCPairwiseOperations.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMCPairwiseOperations.lean) (`Operations.OMC.OMCPairwiseOperations`) | `false` | `883` | `55,695` | `7` | `c4222afe482bd530655420fc1bc1ee911563cb5437b87ce92f0fde4d52f1fe43` |
| `#091` | [O_5iBER_Topology_Extension.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/O_5iBER_Topology_Extension.lean) (`Operations.OMC.O_5iBER_Topology_Extension`) | `false` | `455` | `23,718` | `3` | `f4899c9c38500f35ecb5244933ba790fa9ed485eb19478205eafdf52463eaec1` |
| `#092` | [MURminWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURminWindowRules.lean) (`Operations.MUR.MURminWindowRules`) | `false` | `267` | `14,521` | `3` | `44b323ebafee7c2cbd32ab0635ffa9e0543fd3e1b5a193644a49286e3db6255c` |
| `#093` | [MURmaxWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURmaxWindowRules.lean) (`Operations.MUR.MURmaxWindowRules`) | `false` | `486` | `26,377` | `5` | `455ea5e99c4c6d9f65174db29111e23ac2ff2008fe95c11d077b548baa6b06e6` |
| `#094` | [MURVariableWindowRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURVariableWindowRules.lean) (`Operations.MUR.MURVariableWindowRules`) | `false` | `814` | `44,047` | `8` | `680aab84fc220af5d49156ed06fc22b3c3f014d4d4e873e9dd71ecf3d3f0e19e` |
| `#095` | [MURWaveSymmetricSumRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURWaveSymmetricSumRules.lean) (`Operations.MUR.MURWaveSymmetricSumRules`) | `false` | `370` | `20,236` | `6` | `932ad3b576e5a5b2988a3a096a30c7ca0148ec533f15894319e70e61fb5c9d1e` |
| `#096` | [MURsummation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/MURsummation.lean) (`Operations.MUR.MURsummation`) | `false` | `515` | `28,926` | `5` | `6d0add0438f335e5a912d6343052df3c5e96a69f5dda0875b0816806c96a68b3` |
| `#097` | [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean) (`Operations.OvercomingSelbergParity`) | `false` | `423` | `23,978` | `10` | `f6365b8b4a39fd4c7b98b1ff343b9b28e6d15b731f73bbf9e48be1f23fa3fc7c` |
| **Total** | **`16` Stage 7 `.lean` Modules (`4` `ReciprocityRules/` + `6` `OMC/` + `5` `MUR/` + `1` root)** | **`1` Quarantined (`#085`) / `15` Discrete** | **`7,896`** | **`448,923`** | **`83`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (`0` `decide` / `native_decide`)

1. `ReciprocityRules.ModularComplementRules.omcDefect 17 5 = 3` (`rfl`)
2. `ReciprocityRules.ModularComplementRules.omcDefectCoord 17 5 = (3, 3)` (`rfl`)
3. `ReciprocityRules.ModularComplementRules.midpointLowerBorrow 20 5 6 = 1` (`rfl`)
4. `ReciprocityRules.ModularComplementRules.primeEXCarryPair 5 8 9 = (1, 0)` (`rfl`)
5. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 4 _).d_peeled = 4` (`rfl` — `CHG-S7-01` Repair 2)
6. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 4 _).q_shear = 1` (`rfl` — `CHG-S7-01` Repair 2)
7. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 6 _).d_peeled = 2` (`rfl` — `CHG-S7-01` Repair 2)
8. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 6 _).q_shear = 3` (`rfl` — `CHG-S7-01` Repair 2)
9. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 7 _).d_peeled = 1` (`rfl` — `CHG-S7-01` Repair 2)
10. `(OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState 6 _ 7 _).q_shear = 7` (`rfl` — `CHG-S7-01` Repair 2)
11. `OMC.QuotientWaveShearCRT.progSlotCount 6 10 30 1 = 3` (`rfl`)
12. `OMC.OMCBitwiseOperations.bonferroniTruncWeight 3 7 = 21` (`rfl`)
13. `OMC.O_5iBER_Topology_Extension.hpcRowCount 20 = 9` (`rfl`)
14. `OMC.O_5iBER_Topology_Extension.oddHalfInverse 7 = 4` (`rfl`)
15. `OMC.O_5iBER_Topology_Extension.hpcPrefixResidueCount 14 5 2 = 3` (`rfl`)
16. `MUR.MURmaxWindowRules.rowWindowCoverageWeight 10 4 2 = 3` (`rfl`)
17. `MUR.MURmaxWindowRules.offsetCoverageMinFour 11 4 2 = 3` (`rfl`)
18. `MUR.MURmaxWindowRules.murAnchorPhase 30 3 5 7 = 4` (`rfl`)
19. `MUR.MURVariableWindowRules.ceilDivExec 17 5 = 4` (`rfl`)
20. `MUR.MURsummation.allExactSpecies14.card = 14` (`rfl`)
21. `MUR.MURsummation.nonUnitExactSpecies13.card = 13` (`rfl`)
22. `MUR.MURWaveSymmetricSumRules.generalEndpointShearDelta 7 13 6 6 = 156` (`rfl`)
23. `(OvercomingSelbergParity.binaryDivisibilityShadow 10 30).card = 3` (`rfl`)
24. `OvercomingSelbergParity.bilateralOmegaExcess 9 15 = 2` (`rfl`)

---

## 4. Complete Kernel `#print axioms` Table (`142` Audited Definitions + `83` Public Theorems)

| # | Declaration (`ExactFlickerTheorem.Operations.*`) | Kind | Kernel Axioms |
|---:|:---|:---:|:---|
| `1` | `ReciprocityRules.ReciprocityRules.reciprocityCarry` | `def` | `none (`[]`)` |
| `2` | `ReciprocityRules.ReciprocityRules.zeroFiberWaveIndex` | `def` | `none (`[]`)` |
| `3` | `ReciprocityRules.ReciprocityRules.quotient_cofactor_reciprocity_symm` | `theorem` | `{propext}` |
| `4` | `ReciprocityRules.ReciprocityRules.quotient_cofactor_wave_reconstruct` | `theorem` | `{propext}` |
| `5` | `ReciprocityRules.ReciprocityRules.sqrt_qrEncode_reciprocity_and_semiprime_shear` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `6` | `ReciprocityRules.ReciprocalRules.reciprocal_first_segment_active_divisor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `7` | `ReciprocityRules.ModularComplementRules.targetComplement` | `def` | `none (`[]`)` |
| `8` | `ReciprocityRules.ModularComplementRules.midpointPair` | `def` | `none (`[]`)` |
| `9` | `ReciprocityRules.ModularComplementRules.omcDefect` | `def` | `none (`[]`)` |
| `10` | `ReciprocityRules.ModularComplementRules.omcDefectCoord` | `def` | `none (`[]`)` |
| `11` | `ReciprocityRules.ModularComplementRules.omcDefectDecode` | `def` | `none (`[]`)` |
| `12` | `ReciprocityRules.ModularComplementRules.primeEXCarryPair` | `def` | `none (`[]`)` |
| `13` | `ReciprocityRules.ModularComplementRules.rationalMirrorFloorA` | `def` | `none (`[]`)` |
| `14` | `ReciprocityRules.ModularComplementRules.rationalMirrorFloorB` | `def` | `none (`[]`)` |
| `15` | `ReciprocityRules.ModularComplementRules.oneCellReflectionDefect` | `def` | `none (`[]`)` |
| `16` | `ReciprocityRules.ModularComplementRules.midpointLowerBorrow` | `def` | `none (`[]`)` |
| `17` | `ReciprocityRules.ModularComplementRules.midpointUpperCarry` | `def` | `none (`[]`)` |
| `18` | `ReciprocityRules.ModularComplementRules.qrAddCarry` | `def` | `none (`[]`)` |
| `19` | `ReciprocityRules.ModularComplementRules.targetComplement_involutive` | `theorem` | `{propext}` |
| `20` | `ReciprocityRules.ModularComplementRules.dvd_targetComplement_iff_of_dvd_target` | `theorem` | `{propext}` |
| `21` | `ReciprocityRules.ModularComplementRules.midpointPair_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `22` | `ReciprocityRules.ModularComplementRules.midpointPair_coprime_transfer` | `theorem` | `{propext, Quot.sound}` |
| `23` | `ReciprocityRules.ModularComplementRules.omcDefect_reconstruct_algebra_reciprocity_and_moments` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `24` | `ReciprocityRules.ModularComplementRules.qrComplement_carry_borrow_primeEX_and_valuation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `25` | `ReciprocityRules.ModularComplementRules.oneCell_rational_mirror_and_prime_fan_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `26` | `ReciprocityRules.ModularComplementRules.midpoint_carry_conservation_equalDepth_valuation_and_cocycle` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `27` | `ReciprocityRules.ComplexReciprocalRules.conj_complexGridEmbed_normSq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `28` | `OMC.OMC5iBER_Definition.OMC5iBERCandidate` | `def` | `none (`[]`)` |
| `29` | `OMC.OMC5iBER_Definition.omcCanonicalPrimeSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `30` | `OMC.OMC5iBER_Definition.omcStrictOddPrimeSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `31` | `OMC.OMC5iBER_Definition.omcDiagonalIndicator` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `32` | `OMC.OMC5iBER_Definition.mkOMCComplementFiberEntry` | `def` | `none (`[]`)` |
| `33` | `OMC.OMC5iBER_Definition.omcPrimeComplementFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `34` | `OMC.OMC5iBER_Definition.omcActiveObstructionOwners` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `35` | `OMC.OMC5iBER_Definition.omcStrictFirstOwnerSlice` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `36` | `OMC.OMC5iBER_Definition.IsOMCSaturatedCountercase` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `37` | `OMC.OMC5iBER_Definition.omcSourceToRadius` | `def` | `none (`[]`)` |
| `38` | `OMC.OMC5iBER_Definition.isCubePincerEvenMod420` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `39` | `OMC.OMC5iBER_Definition.omc5iBER_sum_eq_two_mul_M` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `40` | `OMC.OMC5iBER_Definition.omc_fundamental_obstruction_conservation_and_adapterA` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `41` | `OMC.OMC5iBER_Definition.omc_unrestricted_pincer_and_cube_mod420_classifier` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `42` | `OMC.OMC5iBER_Definition.isOMCSaturatedCountercase_iff_and_adapterA_injOn` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `43` | `OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `44` | `OMC.OMCsubgroupDefinitions.pairedRayClassCount` | `def` | `{propext}` |
| `45` | `OMC.OMCsubgroupDefinitions.primePowerPairedRayCount` | `def` | `none (`[]`)` |
| `46` | `OMC.OMCsubgroupDefinitions.primePowerZeroAvoidCoset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `47` | `OMC.OMCsubgroupDefinitions.primeSupportLiftedCoset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `48` | `OMC.OMCsubgroupDefinitions.AreModuliCompatible` | `def` | `none (`[]`)` |
| `49` | `OMC.OMCsubgroupDefinitions.CompositeWaveQRState` | `def` | `none (`[]`)` |
| `50` | `OMC.OMCsubgroupDefinitions.firstOwnerPrimorialCoset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `51` | `OMC.OMCsubgroupDefinitions.omcBilateralRadiusCoset_mul_odd_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `52` | `OMC.OMCsubgroupDefinitions.paired_shifted_target_strike_phase_diff_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `53` | `OMC.OMCsubgroupDefinitions.primePower_collision_and_dual_wheel_counts` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `54` | `OMC.OMCsubgroupDefinitions.composite_qr_crt_compatibility_rebase_and_paired_rays` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `55` | `OMC.OMCsubgroupDefinitions.owner_coset_and_lighthouse_diagonal_defect_shear` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `56` | `OMC.QuotientWaveShearCRT.gpfMaxSupport` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `57` | `OMC.QuotientWaveShearCRT.quotientShearCofactor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `58` | `OMC.QuotientWaveShearCRT.quotientShearUpperFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `59` | `OMC.QuotientWaveShearCRT.sqrtPeeledDivisor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `60` | `OMC.QuotientWaveShearCRT.sqrtQuotientShear` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `61` | `OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `62` | `OMC.QuotientWaveShearCRT.mkPairedWaveShearAddress` | `def` | `none (`[]`)` |
| `63` | `OMC.QuotientWaveShearCRT.progSlotCount` | `def` | `none (`[]`)` |
| `64` | `OMC.QuotientWaveShearCRT.placedWaveWindowBreakdown` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `65` | `OMC.QuotientWaveShearCRT.buildBilateralFTDMPairCarrier` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `66` | `OMC.QuotientWaveShearCRT.prime_of_mem_sqrt_filter` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `67` | `OMC.QuotientWaveShearCRT.prime_dvd_finset_prod_pow` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `68` | `OMC.QuotientWaveShearCRT.sqrtPeeledDivisor_dvd_and_pos` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `69` | `OMC.QuotientWaveShearCRT.buildSqrtQuotientShearPeelState_sqrt_clear` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `70` | `OMC.QuotientWaveShearCRT.q_shear_gt_one_above_sqrt_is_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `71` | `OMC.QuotientWaveShearCRT.q_shear_eq_n_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `72` | `OMC.QuotientWaveShearCRT.obstructed_card_eq_quotientShear_sum_zero_slack` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `73` | `OMC.QuotientWaveShearCRT.pairedWaveShear_placed_prefix_and_transduction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `74` | `OMC.QuotientWaveShearCRT.noncoprime_wave_clock_discrepancy_and_splitEndpoint_crt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `75` | `OMC.QuotientWaveShearCRT.bilateralFTDMPairCarrier_quotientShear_and_address_sound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `76` | `OMC.QuotientWaveShearCRT.gpfMaxSupport_eq_gpfOf` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `77` | `OMC.OMCBitwiseOperations.compBit` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `78` | `OMC.OMCBitwiseOperations.primeBit` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `79` | `OMC.OMCBitwiseOperations.windowSiteExcess` | `def` | `none (`[]`)` |
| `80` | `OMC.OMCBitwiseOperations.bonferroniTruncWeight` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `81` | `OMC.OMCBitwiseOperations.primeBit_add_compBit_eq_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `82` | `OMC.OMCBitwiseOperations.bilateral_pointwise_four_cell_identity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `83` | `OMC.OMCBitwiseOperations.window_sitewise_and_bonferroni_binomial_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `84` | `OMC.OMCPairwiseOperations.omcProperPairedAt` | `def` | `none (`[]`)` |
| `85` | `OMC.OMCPairwiseOperations.modularActiveOddStages` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `86` | `OMC.OMCPairwiseOperations.modularRawHitsOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `87` | `OMC.OMCPairwiseOperations.modularStrictHitsOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `88` | `OMC.OMCPairwiseOperations.modularBeforeOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `89` | `OMC.OMCPairwiseOperations.modularNewHitsOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `90` | `OMC.OMCPairwiseOperations.modularPriorHitsOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `91` | `OMC.OMCPairwiseOperations.modularEndpointCorrectionOdd` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `92` | `OMC.OMCPairwiseOperations.canonicalObstructedEndpoint` | `def` | `none (`[]`)` |
| `93` | `OMC.OMCPairwiseOperations.modularSameEndpointPriorHits` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `94` | `OMC.OMCPairwiseOperations.modularCrossEndpointPriorHits` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `95` | `OMC.OMCPairwiseOperations.stageSignedDiscrepancyInt` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `96` | `OMC.OMCPairwiseOperations.stageRawSignedErrorInt` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `97` | `OMC.OMCPairwiseOperations.stageIdealSurvivalRateQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `98` | `OMC.OMCPairwiseOperations.idealPhysicalMassQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `99` | `OMC.OMCPairwiseOperations.stageDiscrepancyWeightQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `100` | `OMC.OMCPairwiseOperations.cumulativeSignedDiscrepancyQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `101` | `OMC.OMCPairwiseOperations.translatedPhaseHits` | `def` | `{propext, Quot.sound}` |
| `102` | `OMC.OMCPairwiseOperations.translatedPhaseErrorInt` | `def` | `{propext, Quot.sound}` |
| `103` | `OMC.OMCPairwiseOperations.familyIntersectionMoment` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `104` | `OMC.OMCPairwiseOperations.bonferroniTruncation` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `105` | `OMC.OMCPairwiseOperations.bonferroniFourthDefect` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `106` | `OMC.OMCPairwiseOperations.bonferroniFifthDefect` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `107` | `OMC.OMCPairwiseOperations.m64_stage_coset_quotient_shear_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `108` | `OMC.OMCPairwiseOperations.mkOMCPairwiseLedger_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `109` | `OMC.OMCPairwiseOperations.goldbach_pos_of_strict_omc_margin` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `110` | `OMC.OMCPairwiseOperations.adapterB_unitModular_four_part_mur_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `111` | `OMC.OMCPairwiseOperations.higher_order_bonferroni_and_cubic_fourPrime_frontiers` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `112` | `OMC.OMCPairwiseOperations.signed_stage_discrepancy_telescope_and_orbit_cancellation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `113` | `OMC.OMCPairwiseOperations.fourPrime_frontier_bonferroni_trunc3` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `114` | `OMC.O_5iBER_Topology_Extension.omc6DCellFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `115` | `OMC.O_5iBER_Topology_Extension.hpcRowCount` | `def` | `none (`[]`)` |
| `116` | `OMC.O_5iBER_Topology_Extension.hpcFirstOffset` | `def` | `none (`[]`)` |
| `117` | `OMC.O_5iBER_Topology_Extension.hpcRadiusAt` | `def` | `none (`[]`)` |
| `118` | `OMC.O_5iBER_Topology_Extension.hpcSourceRowReflect` | `def` | `none (`[]`)` |
| `119` | `OMC.O_5iBER_Topology_Extension.oddHalfInverse` | `def` | `none (`[]`)` |
| `120` | `OMC.O_5iBER_Topology_Extension.hpcLowerRayPhase` | `def` | `none (`[]`)` |
| `121` | `OMC.O_5iBER_Topology_Extension.hpcUpperRayPhase` | `def` | `none (`[]`)` |
| `122` | `OMC.O_5iBER_Topology_Extension.hpcPrefixResidueCount` | `def` | `none (`[]`)` |
| `123` | `OMC.O_5iBER_Topology_Extension.survivorConnectedRunsBeta0` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `124` | `OMC.O_5iBER_Topology_Extension.omc6DCellFiber_partition_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `125` | `OMC.O_5iBER_Topology_Extension.adapterC_hpc_row_rays_and_coherent_defect_tower` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `126` | `OMC.O_5iBER_Topology_Extension.survivorConnectedRunsBeta0_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `127` | `MUR.MURminWindowRules.murCoprimeRadiusWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `128` | `MUR.MURminWindowRules.windowProperPrimeSupport` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `129` | `MUR.MURminWindowRules.windowPairProperSupport` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `130` | `MUR.MURminWindowRules.windowCandidateCard` | `def` | `{propext, Quot.sound}` |
| `131` | `MUR.MURminWindowRules.windowRawProperIncidence` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `132` | `MUR.MURminWindowRules.windowPriorOverlapCredit` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `133` | `MUR.MURminWindowRules.windowUnobstructedSurvivors` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `134` | `MUR.MURminWindowRules.windowPrefixSurvivors` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `135` | `MUR.MURminWindowRules.windowTailObstructed` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `136` | `MUR.MURminWindowRules.isProperPrimeAdmissible` | `def` | `{propext}` |
| `137` | `MUR.MURminWindowRules.murProperScreenedRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `138` | `MUR.MURminWindowRules.murRawScreenedRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `139` | `MUR.MURminWindowRules.murPrimeSelfRescueRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `140` | `MUR.MURminWindowRules.murMinWindow_upper_composites_le_two` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `141` | `MUR.MURminWindowRules.fundamental_window_identity_and_certified_selection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `142` | `MUR.MURminWindowRules.properScreened_raw_rescue_split_and_sqrt_horizon` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `143` | `MUR.MURmaxWindowRules.lowerPrimeToRadius` | `def` | `none (`[]`)` |
| `144` | `MUR.MURmaxWindowRules.bertrandCoprimeLowerPrimes` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `145` | `MUR.MURmaxWindowRules.canonicalLowerSourceAt` | `def` | `none (`[]`)` |
| `146` | `MUR.MURmaxWindowRules.canonicalRadiusFromSourceRow` | `def` | `none (`[]`)` |
| `147` | `MUR.MURmaxWindowRules.canonicalRowRadiusWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `148` | `MUR.MURmaxWindowRules.integerSlidingRadiusWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `149` | `MUR.MURmaxWindowRules.rowWindowCoverageWeight` | `def` | `none (`[]`)` |
| `150` | `MUR.MURmaxWindowRules.offsetCoverageMinFour` | `def` | `none (`[]`)` |
| `151` | `MUR.MURmaxWindowRules.murAnchorPoint` | `def` | `none (`[]`)` |
| `152` | `MUR.MURmaxWindowRules.murAnchorPhase` | `def` | `none (`[]`)` |
| `153` | `MUR.MURmaxWindowRules.murLowerPrimeSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `154` | `MUR.MURmaxWindowRules.murActiveZeroStages` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `155` | `MUR.MURmaxWindowRules.murUpperZeroFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `156` | `MUR.MURmaxWindowRules.murOwnerZeroFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `157` | `MUR.MURmaxWindowRules.murZeroFiberBlocked` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `158` | `MUR.MURmaxWindowRules.murZeroFiberSurvivors` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `159` | `MUR.MURmaxWindowRules.lowerPrimeToRadius_bijOn` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `160` | `MUR.MURmaxWindowRules.sliding_boundary_exchange_and_weighted_coverage` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `161` | `MUR.MURmaxWindowRules.zeroFiber_anchorQR_and_reciprocal_quotient_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `162` | `MUR.MURmaxWindowRules.windowPairProperSupport_eq_pairProperSupport` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `163` | `MUR.MURmaxWindowRules.canonicalRow_and_integerSliding_window_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `164` | `MUR.MURVariableWindowRules.ceilDivExec` | `def` | `none (`[]`)` |
| `165` | `MUR.MURVariableWindowRules.IsDisjointLabelMatching` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `166` | `MUR.MURVariableWindowRules.matchedWindowCertificateInt` | `def` | `{propext, Quot.sound}` |
| `167` | `MUR.MURVariableWindowRules.waveCellLaterPrimeReserve` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `168` | `MUR.MURVariableWindowRules.baseSafeLowerSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `169` | `MUR.MURVariableWindowRules.freshTailActiveStages` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `170` | `MUR.MURVariableWindowRules.freshTailBlockedSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `171` | `MUR.MURVariableWindowRules.freshTailFirstMoment` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `172` | `MUR.MURVariableWindowRules.freshTailDoubleOverlapSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `173` | `MUR.MURVariableWindowRules.bc15PrimeLowerSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `174` | `MUR.MURVariableWindowRules.bc15SquareCofactorSlot` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `175` | `MUR.MURVariableWindowRules.bc15MixedCofactorSlot` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `176` | `MUR.MURVariableWindowRules.sub_half_non_resonance_zero_divisor_hits` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `177` | `MUR.MURVariableWindowRules.sub_half_prime_lower_auto_coprime_zero_gcd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `178` | `MUR.MURVariableWindowRules.unconditional_native_mirror_and_gpf_roughness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `179` | `MUR.MURVariableWindowRules.fourthRoot_partner_catalog_zero_slack` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `180` | `MUR.MURVariableWindowRules.matched_overlap_certificate_and_second_moment_floor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `181` | `MUR.MURVariableWindowRules.freshTail_cubic_overlap_credit_and_sqPred_qr_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `182` | `MUR.MURVariableWindowRules.bc15_cubic_primeSource_square_mixed_cofactor_balance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `183` | `MUR.MURVariableWindowRules.waveCellLaterPrimeReserve_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `184` | `MUR.MURWaveSymmetricSumRules.murSquaredHypotenuse` | `def` | `{propext}` |
| `185` | `MUR.MURWaveSymmetricSumRules.murEndpointTanThetaQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `186` | `MUR.MURWaveSymmetricSumRules.murRadiusTanPhiQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `187` | `MUR.MURWaveSymmetricSumRules.parabolaEvalZ` | `def` | `{propext}` |
| `188` | `MUR.MURWaveSymmetricSumRules.generalEndpointShearDelta` | `def` | `none (`[]`)` |
| `189` | `MUR.MURWaveSymmetricSumRules.murStep2WEntrantRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `190` | `MUR.MURWaveSymmetricSumRules.murWitnessRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `191` | `MUR.MURWaveSymmetricSumRules.murLostWitnesses` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `192` | `MUR.MURWaveSymmetricSumRules.murGainedCarriedWitnesses` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `193` | `MUR.MURWaveSymmetricSumRules.murEntrantWitnesses` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `194` | `MUR.MURWaveSymmetricSumRules.mur_wave_symmetric_linear_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `195` | `MUR.MURWaveSymmetricSumRules.mur_secant_product_identity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `196` | `MUR.MURWaveSymmetricSumRules.source_retained_wave_transport_and_upper_qr_carry` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `197` | `MUR.MURWaveSymmetricSumRules.parabola_hypotenuse_displacement_and_rational_tangent` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `198` | `MUR.MURWaveSymmetricSumRules.master_endpoint_shear_primeSelf_expiration_and_cassini_lock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `199` | `MUR.MURWaveSymmetricSumRules.esr6_signed_witness_balance_and_s14_reserve_continuation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `200` | `MUR.MURsummation.murWeightedMass` | `def` | `{propext, Quot.sound}` |
| `201` | `MUR.MURsummation.allExactSpecies14` | `def` | `{propext, Quot.sound}` |
| `202` | `MUR.MURsummation.nonUnitExactSpecies13` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `203` | `MUR.MURsummation.murEndpointSpeciesCell` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `204` | `MUR.MURsummation.pairedCatalanStep2WeightQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `205` | `MUR.MURsummation.murAdmissibleRadiiGe7` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `206` | `MUR.MURsummation.activeOddStrikersGe5` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `207` | `MUR.MURsummation.endpointStrikerHitCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `208` | `MUR.MURsummation.mkFiveTermMURLedger` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `209` | `MUR.MURsummation.murSummationLedger_winner_pos_of_upper_lt_lower` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `210` | `MUR.MURsummation.goldbach_pos_of_windowSelection_or_certificate_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `211` | `MUR.MURsummation.murWeightedMass_speciesMatrix_and_catalan_step2_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `212` | `MUR.MURsummation.fiveTerm_and_twoTier_mur_ledger_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `213` | `MUR.MURsummation.bilateralFTDM_speciesMatrix_and_catalan_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `214` | `OvercomingSelbergParity.binaryDivisibilityShadow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `215` | `OvercomingSelbergParity.bilateralOmegaExcess` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `216` | `OvercomingSelbergParity.osp01_selberg_symmetric_bound_cancels_to_zero` | `theorem` | `none (`[]`)` |
| `217` | `OvercomingSelbergParity.selberg_binary_shadow_indistinguishable` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `218` | `OvercomingSelbergParity.osp02_preclipped_cell_transpose_cap` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `219` | `OvercomingSelbergParity.osp03_quotient_shear_zero_slack_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `220` | `OvercomingSelbergParity.osp04_chain2_polarity_exclusion` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `221` | `OvercomingSelbergParity.bilateralOmegaExcess_eq_zero_iff_pa_pair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `222` | `OvercomingSelbergParity.osp06_winners_pos_of_parity_bypass` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `223` | `OvercomingSelbergParity.osp04_ftdm_sample_polarity_exclusion` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `224` | `OvercomingSelbergParity.osp05_ftdm_pair_omegaExcess_eq_zero_iff_PA_PA` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `225` | `OvercomingSelbergParity.osp06_winners_of_bilateralFTDM_margin` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
