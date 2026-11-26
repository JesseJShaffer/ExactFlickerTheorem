# Stage 8 (`Goldbach/`) — Kernel `#print axioms` & Build Receipt (`v1.7.0`)

- **Date:** `2026-11-21`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4750 jobs).` (**`0` errors, `0` warnings** across all **`114` active Main Backbone modules `#001`–`#114`**)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage08_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`72` public Stage 8 theorems + `32` audited definitions + `18` pure `rfl` checkpoints** (`627` cumulative public theorems across Stages 1–8)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**; `17` declarations completely `Classical.choice`-free including `11` zero-axiom `[]` definitions/theorems)
- **Discrete Spine Quarantine:** **`17 / 17` Stage 8 modules** (including `TernaryCrossover.lean`) are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**).

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,363` bytes, SHA-256 `2191cc974395d9eeb38c43fb67064bcfb760416d1b120ea823375272f5835e77`)

```toml
name = "ExactFlickerTheorem"
version = "0.8.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–8 activated: Topologies, PrimePulseGenerator, ExactSpecies, FlickerWaveform, FTDM_Orthogonal_WaveModulator, LimitsAndBounds, Operations & Goldbach library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform", "FTDM_Orthogonal_WaveModulator", "LimitsAndBounds", "Operations", "Goldbach"]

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

[[lean_lib]]
name = "Goldbach"
globs = ["Goldbach.+"]
#
# [[lean_lib]]
# name = "TwinPrimes"
#
# [[lean_lib]]
# name = "ExactFlickerTheorem"
```

---

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#098`–`#114`, `v1.7.0`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#098` | [EvenToMidpointRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/EvenToMidpointRelationships.lean) (`Goldbach.limits.EvenToMidpointRelationships`) | `false` | `481` | `23,445` | `8` | `4e323d565804b21f175d59d33c745cae7cda32241a378838afa0765fa0813ea3` |
| `#099` | [EvenToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/EvenToPrimeComplementRelationships.lean) (`Goldbach.limits.EvenToPrimeComplementRelationships`) | `false` | `112` | `5,452` | `4` | `34faebec75a70f3a7a466a78e7e66d1b0ad4abde9c0a7152bbcc4f082fe8676a` |
| `#100` | [MidpointToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/MidpointToPrimeComplementRelationships.lean) (`Goldbach.limits.MidpointToPrimeComplementRelationships`) | `false` | `151` | `7,686` | `3` | `d952531961f028dbdc140a837fbf5de57d464e71779aad63f884882ebe384e10` |
| `#101` | [PrimeToPrimeComplementRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/PrimeToPrimeComplementRelationships.lean) (`Goldbach.limits.PrimeToPrimeComplementRelationships`) | `false` | `53` | `2,248` | `2` | `947aaeb6e7f63bc14a416513c4e8a4d807501b22f9ab392c68e12825061a4831` |
| `#102` | [PureNDyadicPrimeSupply.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/PureNDyadicPrimeSupply.lean) (`Goldbach.limits.PureNDyadicPrimeSupply`) | `false` | `610` | `36,599` | `5` | `f96b70baffcc5a343bbb7a56def7c063f1127a6e337cc926679961975298bd47` |
| `#103` | [FibonacciAndEulerRelationships.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/limits/FibonacciAndEulerRelationships.lean) (`Goldbach.limits.FibonacciAndEulerRelationships`) | `false` | `37` | `1,522` | `1` | `a446e7660f5c726c34e0de7c89b86560a28cd17b1ca3f59ce1f31a322295ae4f` |
| `#104` | [GoldbachEvenSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/GoldbachEvenSpecies.lean) (`Goldbach.GoldbachEvenSpecies`) | `false` | `361` | `18,922` | `4` | `0c60924b6f7a484783cc4af744060310472320b5c67a5035353f90eeb73df820` |
| `#105` | [ValidGoldbachEvenRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ValidGoldbachEvenRules.lean) (`Goldbach.ValidGoldbachEvenRules`) | `false` | `113` | `5,796` | `5` | `6ecdccbdbd01fcce07c88d3e1781ea0fdd301c562e04942e2814ffa6b47504c9` |
| `#106` | [CountercaseGoldbachRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/CountercaseGoldbachRules.lean) (`Goldbach.CountercaseGoldbachRules`) | `false` | `357` | `20,908` | `6` | `247e96d0c7848428fbd012885e3e7da1d09d75e59897c15f4c6802835672c8f1` |
| `#107` | [SemiprimeWitness.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitness.lean) (`Goldbach.SemiprimeWitness`) | `false` | `194` | `9,512` | `3` | `f9351e83fd93a1a1ca8c8ae5ca43ce23b4bc7bbf32c7c64d7a3cc401292fcaa5` |
| `#108` | [SemiprimeWitnessLock.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SemiprimeWitnessLock.lean) (`Goldbach.SemiprimeWitnessLock`) | `false` | `60` | `2,977` | `2` | `f07c9e1e89c3c363630baea37a146f3ba12a230707373dad3dc02eb6d19ef038` |
| `#109` | [SecantParabola.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/SecantParabola.lean) (`Goldbach.SecantParabola`) | `false` | `35` | `1,275` | `2` | `827dfdab20551f30f0a6177619f56252feeddcf5b306ce178c6946653ed33a72` |
| `#110` | [CayleyTrianglesPyelotomy.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/CayleyTrianglesPyelotomy.lean) (`Goldbach.CayleyTrianglesPyelotomy`) | `false` | `199` | `9,404` | `2` | `5d1c368ec7e8649434d23615331529dfc6b92bd65a657740fe6b432aed397b7d` |
| `#111` | [OtherLocalLawsAndLimits.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/OtherLocalLawsAndLimits.lean) (`Goldbach.OtherLocalLawsAndLimits`) | `false` | `416` | `23,122` | `3` | `3bc4674519bdf234ee9fa19bc899fbe4c62f82c2f7fd411a456f0b200cae91b0` |
| `#112` | [FubiniCellTranspose6dPlacement.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/FubiniCellTranspose6dPlacement.lean) (`Goldbach.FubiniCellTranspose6dPlacement`) | `false` | `355` | `19,733` | `5` | `b0dbb45ffae94f093f571f420a11be57ac926789172066fa88a0ed8be80bcced` |
| `#113` | [ExactFlickerGeneralizedGoldbachBinary.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/ExactFlickerGeneralizedGoldbachBinary.lean) (`Goldbach.ExactFlickerGeneralizedGoldbachBinary`) | `false` | `388` | `23,307` | `8` | `e70391ba662e6450572511482f1b372ad011dcd88fefe859ed1587edbe53c24a` |
| `#114` | [TernaryCrossover.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/TernaryCrossover.lean) (`Goldbach.TernaryCrossover`) | `false` | `137` | `7,754` | `9` | `e31233ddc1aa25e5c67f72e9c3549e65b5dd46c5e35527247373f8210992435f` |
| **Total** | **`17` Stage 8 `.lean` Modules (`6` `limits/` + `11` root)** | **`0` Quarantined / `17` Discrete** | **`4,059`** | **`219,662`** | **`72`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (`0` `decide` / `native_decide`)

1. `limits.EvenToMidpointRelationships.midpointOf 60052 = 30026` (`rfl`)
2. `(limits.EvenToMidpointRelationships.midpointGenerationWave 7 {3, 5}).card = 3` (`rfl`)
3. `(limits.EvenToMidpointRelationships.midpointGenerationWave 7 {3, 5}).sum id = 18` (`rfl` — `{5, 6, 7}`)
4. `(limits.EvenToMidpointRelationships.midpointGenerationWave 7 {3, 5}).prod id = 210` (`rfl` — `5 * 6 * 7 = 210`)
5. `limits.EvenToMidpointRelationships.midpointSaturationDeficit 7 (midpointGenerationWave 7 {3, 5}) = 2` (`rfl`)
6. `(limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii 10).card = 1` (`rfl`)
7. `limits.PureNDyadicPrimeSupply.centralBinomial 4 = 70` (`rfl`)
8. `limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor 200 = 1` (`rfl`)
9. `limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor 500 = 7` (`rfl`)
10. `GoldbachEvenSpecies.catalanTreeCount 4 = 14` (`rfl`)
11. `GoldbachEvenSpecies.catalanTreeCount 5 = 42` (`rfl`)
12. `SecantParabola.secantProduct 10 3 = 91` (`rfl`)
13. `(CayleyTrianglesPyelotomy.pyelotomyOddCofactorWedge 20 1 15 3).card = 3` (`rfl`)
14. `OtherLocalLawsAndLimits.isPrimeSqrtExec 29759 = true` (`rfl` — Repair 4 lower witness at `M = 30,026`)
15. `OtherLocalLawsAndLimits.isPrimeSqrtExec 30293 = true` (`rfl` — Repair 4 upper witness at `M = 30,026`)
16. `OtherLocalLawsAndLimits.isPrimeSqrtExec 30023 = false` (`rfl` — `60,052 - 30,029 = 7 * 4,289`)
17. `OtherLocalLawsAndLimits.hasGoldbachMidpointExec 30026 = true` (`rfl`)
18. `FubiniCellTranspose6dPlacement.commonTargetBlockIndex 1 5 23 = 2` (`rfl`)

---

## 4. Complete Kernel `#print axioms` Table (`32` Audited Definitions + `72` Public Theorems)

| # | Declaration (`ExactFlickerTheorem.Goldbach.*`) | Kind | Kernel Axioms |
|---:|:---|:---:|:---|
| `1` | `limits.EvenToMidpointRelationships.midpointOf` | `def` | `none (`[]`)` |
| `2` | `limits.EvenToMidpointRelationships.midpointGenerationWave` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `3` | `limits.EvenToMidpointRelationships.midpointSaturationDeficit` | `def` | `{propext, Quot.sound}` |
| `4` | `limits.EvenToMidpointRelationships.even_eq_two_mul_midpointOf` | `theorem` | `{propext}` |
| `5` | `limits.EvenToMidpointRelationships.odd_candidate_radius_parity_law` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `6` | `limits.EvenToMidpointRelationships.midpoint_prime_immediate_goldbach` | `theorem` | `{propext}` |
| `7` | `limits.EvenToMidpointRelationships.mem_midpointGenerationWave_iff_pair_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `8` | `limits.EvenToMidpointRelationships.midpointWaveActivation_recovers_prime_pair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `9` | `limits.EvenToMidpointRelationships.midpointWaveActivation_of_nextPrimeAboveCutoff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `10` | `limits.EvenToMidpointRelationships.newPrime_midpoint_activation_and_deficit_transition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `11` | `limits.EvenToMidpointRelationships.midpoint_mod6_lighthouse_radius_lattice_and_frozen_strikers` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `12` | `limits.EvenToPrimeComplementRelationships.prime_not_dvd_even_imp_complement_coprime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `13` | `limits.EvenToPrimeComplementRelationships.prime_dvd_even_reflection_trap` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `14` | `limits.EvenToPrimeComplementRelationships.threeven_stream_sync_and_nonThreeven_mod3_halving` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `15` | `limits.EvenToPrimeComplementRelationships.prime_complement_minus_one_four_divisibility_buckets` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `16` | `limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `17` | `limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `18` | `limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii_card_eq_upperHalf_lowerPrimes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `19` | `limits.MidpointToPrimeComplementRelationships.consecutive_prime_anchor_kmin_and_esr6_turnover` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `20` | `limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `21` | `limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_subHalf_q_shear_unchanged` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `22` | `limits.PureNDyadicPrimeSupply.centralBinomial` | `def` | `none (`[]`)` |
| `23` | `limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor` | `def` | `{propext}` |
| `24` | `limits.PureNDyadicPrimeSupply.kummer_prime_pow_centralBinomial_le_two_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `25` | `limits.PureNDyadicPrimeSupply.not_prime_dvd_centralBinomial_of_two_mul_lt_three_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `26` | `limits.PureNDyadicPrimeSupply.odd_primorial_le_four_pow` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `27` | `limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor_le_subHalfLowerPrimeRadii_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `28` | `limits.PureNDyadicPrimeSupply.erdosDyadicPrimeFloor_pos_of_ge_200` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `29` | `limits.FibonacciAndEulerRelationships.bilateralCatalanGoldbachSum` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `30` | `limits.FibonacciAndEulerRelationships.bilateralCatalanGoldbach_term_sign_uniform` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `31` | `GoldbachEvenSpecies.mirroredSpeciesCellCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `32` | `GoldbachEvenSpecies.IsStrictlyDenserChordRatio` | `def` | `none (`[]`)` |
| `33` | `GoldbachEvenSpecies.catalanTreeCount` | `def` | `none (`[]`)` |
| `34` | `GoldbachEvenSpecies.mirroredSpecies_PA_PA_pos_imp_goldbachPrimePair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `35` | `GoldbachEvenSpecies.mirroredSpeciesCellCount_eq_bilateralFTDM_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `36` | `GoldbachEvenSpecies.nonSquarefree_oddCore_forces_active_striker_coalescence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `37` | `GoldbachEvenSpecies.dyadic_odd_power_E8_chords_squares_and_klein_orthogonality` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `38` | `ValidGoldbachEvenRules.goldbach_four` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `39` | `ValidGoldbachEvenRules.goldbach_six` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `40` | `ValidGoldbachEvenRules.goldbach_or_residualMidpoint` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `41` | `ValidGoldbachEvenRules.lower_prime_prefix_closes_four_through_twentysix` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `42` | `ValidGoldbachEvenRules.twin_anchor_bridge_E6_to_E8_and_E0_to_E2` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `43` | `CountercaseGoldbachRules.buildPeanoFivePopulationLedger` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `44` | `CountercaseGoldbachRules.no_goldbach_forces_antiShield_and_total_subHalf_obstruction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `45` | `CountercaseGoldbachRules.peano_single_step_unconditional_owner_escape` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `46` | `CountercaseGoldbachRules.buildPeanoFivePopulationLedger_membership_and_disjoint_unions` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `47` | `CountercaseGoldbachRules.peano_five_population_winner_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `48` | `CountercaseGoldbachRules.minimalCountercase_predecessor_blocking_identity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `49` | `CountercaseGoldbachRules.uniform_sixLane_countercase_and_k09_008_leastOwner_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `50` | `SemiprimeWitness.mkUpperCompositeFactorWitness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `51` | `SemiprimeWitness.upperCompositeFactorWitness_of_ftdm_hiSample` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `52` | `SemiprimeWitness.semiprime_plus_higherOmega_lt_supply_yields_goldbach` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `53` | `SemiprimeWitnessLock.parityBypass_on_subHalf_subset_yields_goldbachPrimePair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `54` | `SemiprimeWitnessLock.parityBypass_on_subHalf_yields_goldbachPrimePair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `55` | `SecantParabola.secantProduct` | `def` | `none (`[]`)` |
| `56` | `SecantParabola.secantProduct_strict_antitone_in_radius` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `57` | `SecantParabola.secantProduct_injective_on_radii` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `58` | `CayleyTrianglesPyelotomy.pyelotomyOddCofactorWedge` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `59` | `CayleyTrianglesPyelotomy.upper_composite_lpf_maps_into_pyelotomyWedge` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `60` | `CayleyTrianglesPyelotomy.cayley_retained_source_tangent_and_mod12_radius_classes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `61` | `OtherLocalLawsAndLimits.noDivisor6kLoop` | `def` | `none (`[]`)` |
| `62` | `OtherLocalLawsAndLimits.isPrimeSqrtExec` | `def` | `none (`[]`)` |
| `63` | `OtherLocalLawsAndLimits.hasGoldbach6kLoop` | `def` | `none (`[]`)` |
| `64` | `OtherLocalLawsAndLimits.hasGoldbachMidpointExec` | `def` | `none (`[]`)` |
| `65` | `OtherLocalLawsAndLimits.checkGoldbachRangeTree` | `def` | `none (`[]`)` |
| `66` | `OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `67` | `OtherLocalLawsAndLimits.regression_midpoint_30026_requires_prime_above_30030` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `68` | `OtherLocalLawsAndLimits.constructive_small_prefix_goldbach_closure` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `69` | `FubiniCellTranspose6dPlacement.commonTargetBlockIndex` | `def` | `none (`[]`)` |
| `70` | `FubiniCellTranspose6dPlacement.commonTargetCell` | `def` | `{propext, Quot.sound}` |
| `71` | `FubiniCellTranspose6dPlacement.commonTargetPrimeSlice` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `72` | `FubiniCellTranspose6dPlacement.commonTargetCompositeSlice` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `73` | `FubiniCellTranspose6dPlacement.commonTargetCompositeOwnerImage` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `74` | `FubiniCellTranspose6dPlacement.commonTargetGlobalOwnerFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `75` | `FubiniCellTranspose6dPlacement.preclipped_cell_composite_owner_bijOn` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `76` | `FubiniCellTranspose6dPlacement.preclipped_fubini_cell_transpose_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `77` | `FubiniCellTranspose6dPlacement.goldbachPrimePair_of_preclipped_fubini_margin` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `78` | `FubiniCellTranspose6dPlacement.murAdmissibleRadiiGe7_card_eq_closedFormChordCountGe7` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `79` | `FubiniCellTranspose6dPlacement.commonTargetCompositeOwnerImage_eq_ftdm_lpfDivisor_image` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `80` | `ExactFlickerGeneralizedGoldbachBinary.buildGoldbachModulatedCarrier` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `81` | `ExactFlickerGeneralizedGoldbachBinary.GoldbachModulatedCarrier.flickerPoly` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `82` | `ExactFlickerGeneralizedGoldbachBinary.FubiniFlickerMarginAbove` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `83` | `ExactFlickerGeneralizedGoldbachBinary.ZeroSlackQuotientShearPeanoMarginAbove` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `84` | `ExactFlickerGeneralizedGoldbachBinary.FiveTermMURMarginAbove` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `85` | `ExactFlickerGeneralizedGoldbachBinary.FTDMFlickerSelectorMarginAbove` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `86` | `ExactFlickerGeneralizedGoldbachBinary.MidpointWaveActivationAbove` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `87` | `ExactFlickerGeneralizedGoldbachBinary.goldbachPrimePair_of_ftdm_modulated_carrier` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `88` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_prefix_and_fubini_flicker` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `89` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_prefix_and_quotient_shear_bisection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `90` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_lowerPrefix_and_fiveTerm_mur_recovery` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `91` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_ftdm_flicker_selector_deconstruction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `92` | `ExactFlickerGeneralizedGoldbachBinary.ftdm_selector_margin_of_midpointWaveActivation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `93` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_wave_activation_and_ftdm_selector` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `94` | `ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `95` | `TernaryCrossover.IsThreeUnifiedPrimeSum` | `def` | `{propext}` |
| `96` | `TernaryCrossover.seven_is_three_prime_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `97` | `TernaryCrossover.ternary_goldbach_of_binary_goldbach` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `98` | `TernaryCrossover.ternary_goldbach_from_wave_activation_and_ftdm_selector` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `99` | `TernaryCrossover.ternary_goldbach_from_constructive_base_and_wave_activation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `100` | `TernaryCrossover.constructive_small_prefix_ternary_goldbach_closure` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `101` | `TernaryCrossover.ternary_goldbach_from_constructive_base_and_fubini_flicker` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `102` | `TernaryCrossover.ternary_goldbach_from_constructive_base_and_quotient_shear_bisection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `103` | `TernaryCrossover.ternary_goldbach_from_constructive_base_and_fiveTerm_mur_recovery` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `104` | `TernaryCrossover.ternary_goldbach_from_constructive_base_and_ftdm_selector` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
