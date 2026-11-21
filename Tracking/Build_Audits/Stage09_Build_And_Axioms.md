# Stage 9 (`TwinPrimes/`) — Kernel `#print axioms` & Build Receipt (`v1.8.0`)

- **Date:** `2026-11-20`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4750 jobs).` (**`0` errors, `0` warnings** across all **`118 / 118` published `MODULES_118` modules `#001`–`#118`**, `0` `.leanholder` stubs remaining)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage09_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`33` public Stage 9 theorems + `31` audited definitions + `13` pure `rfl` checkpoints** (`655` cumulative public theorems across all `118` Stages 1–9 modules)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**; `21` declarations completely `Classical.choice`-free including `14` zero-axiom `[]` definitions/theorems)
- **Discrete Spine Quarantine:** **`4 / 4` Stage 9 modules** are pure discrete `ℕ / ℤ / ℚ` (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**).

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,859` bytes, SHA-256 `ea62f797623f66905abe51df560d7424d53afb82d9b9c887397a37feb04eea1e`)

```toml
name = "ExactFlickerTheorem"
version = "0.9.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–9 activated: Topologies through Goldbach + TwinPrimes (118/118 MODULES_118 live; GoldbachResearch opt-in).
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform", "FTDM_Orthogonal_WaveModulator", "LimitsAndBounds", "Operations", "Goldbach", "TwinPrimes"]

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
globs = [
  "Goldbach.limits.+",
  "Goldbach.CayleyTrianglesPyelotomy",
  "Goldbach.CountercaseGoldbachRules",
  "Goldbach.ExactFlickerGeneralizedGoldbachBinary",
  "Goldbach.FubiniCellTranspose6dPlacement",
  "Goldbach.GoldbachEvenSpecies",
  "Goldbach.OtherLocalLawsAndLimits",
  "Goldbach.SecantParabola",
  "Goldbach.SemiprimeWitness",
  "Goldbach.SemiprimeWitnessLock",
  "Goldbach.TernaryCrossover",
  "Goldbach.ValidGoldbachEvenRules",
]

[[lean_lib]]
name = "TwinPrimes"
globs = ["TwinPrimes.+"]

[[lean_lib]]
name = "GoldbachResearch"
roots = ["Goldbach.Research"]
globs = ["Goldbach.Research.+"]
#
# [[lean_lib]]
# name = "ExactFlickerTheorem"
```

---

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#115`–`#118`, `v1.8.0`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#115` | [TwinWaveFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinWaveFunctions.lean) (`TwinPrimes.TwinWaveFunctions`) | `false` | `534` | `29,207` | `8` | `14173a4c2dbdce0cc2e06069084d9dfb215ac4d1445b1075278b8530ca29ad41` |
| `#116` | [TwinReciprocalSegmentReduction.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinReciprocalSegmentReduction.lean) (`TwinPrimes.TwinReciprocalSegmentReduction`) | `false` | `540` | `29,864` | `9` | `167157c96181dd4457275e502934181c29402dd1b61eba20803bbd155445ebdd` |
| `#117` | [TwinMod24ParityExclusion.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinMod24ParityExclusion.lean) (`TwinPrimes.TwinMod24ParityExclusion`) | `false` | `426` | `22,810` | `6` | `89f1944a4cfb33b4dcb5132cf3614a31e396f27c53b23e4090cfb1b4541c8afc` |
| `#118` | [TwinSegmentRelayAndBisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinSegmentRelayAndBisection.lean) (`TwinPrimes.TwinSegmentRelayAndBisection`) | `false` | `402` | `23,611` | `10` | `f6e1e332530bed876f93d7e88c675063a453a345030ce3c4127c241dbc42c977` |
| **Total** | **`4` Stage 9 `.lean` Modules (`TwinPrimes/`)** | **`0` Quarantined / `4` Discrete** | **`1,902`** | **`105,492`** | **`33`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (`0` `decide` / `native_decide`)

1. `TwinWaveFunctions.TwinMinus 1 = 5` (`rfl`)
2. `TwinWaveFunctions.TwinPlus 1 = 7` (`rfl`)
3. `(TwinWaveFunctions.pairedPrefixAdmissibleSlots 6).card = 1` (`rfl`)
4. `(TwinWaveFunctions.pairedPrefixAdmissibleSlots 30).card = 3` (`rfl` — `{11, 17, 29}`)
5. `TwinWaveFunctions.t2StageGainInt 10 3 7 = -1` (`rfl`)
6. `TwinWaveFunctions.t2DiscrepancyInt 6 10 5 11 = 5` (`rfl`)
7. `TwinReciprocalSegmentReduction.semiprimeRailSideOf 7 11 = .PlusTwo` (`rfl`)
8. `TwinReciprocalSegmentReduction.semiprimeRailLower 7 11 = 77` (`rfl`)
9. `TwinReciprocalSegmentReduction.semiprimeRailSideOf 7 7 = .MinusTwo` (`rfl`)
10. `TwinReciprocalSegmentReduction.semiprimeRailLower 7 7 = 47` (`rfl`)
11. `TwinReciprocalSegmentReduction.t5LocalDiscrepancyInt 41 154 5 = -46` (`rfl` — `R3` refutation witness)
12. `TwinReciprocalSegmentReduction.t5CumulativeDiscrepancyInt 10 8 9 7 = 17` (`rfl`)
13. `(TwinSegmentRelayAndBisection.twinCandidates 30 1 30).card = 3` (`rfl`)

---

## 4. Complete Kernel `#print axioms` Table (`31` Audited Definitions + `33` Public Theorems)

| # | Declaration (`ExactFlickerTheorem.TwinPrimes.*`) | Kind | Kernel Axioms |
|---:|:---|:---:|:---|
| `1` | `TwinWaveFunctions.TwinMinus` | `def` | `none (`[]`)` |
| `2` | `TwinWaveFunctions.TwinPlus` | `def` | `none (`[]`)` |
| `3` | `TwinWaveFunctions.IsTwinPrimeSlot` | `def` | `{propext}` |
| `4` | `TwinWaveFunctions.TwinAt` | `def` | `{propext}` |
| `5` | `TwinWaveFunctions.StructuralAt` | `def` | `none (`[]`)` |
| `6` | `TwinWaveFunctions.twinWaveLower` | `def` | `none (`[]`)` |
| `7` | `TwinWaveFunctions.twinWaveUpper` | `def` | `none (`[]`)` |
| `8` | `TwinWaveFunctions.pairedPrefixAdmissibleSlots` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `9` | `TwinWaveFunctions.canonicalQRoughPairWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `10` | `TwinWaveFunctions.t2StageGainInt` | `def` | `none (`[]`)` |
| `11` | `TwinWaveFunctions.t2DiscrepancyInt` | `def` | `none (`[]`)` |
| `12` | `TwinWaveFunctions.twinFiniteDensityModelQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `13` | `TwinWaveFunctions.WaveHitsMinus` | `def` | `none (`[]`)` |
| `14` | `TwinWaveFunctions.WaveHitsPlus` | `def` | `none (`[]`)` |
| `15` | `TwinWaveFunctions.WaveObstructsSlot` | `def` | `none (`[]`)` |
| `16` | `TwinWaveFunctions.ObstructedByActiveWave` | `def` | `{propext}` |
| `17` | `TwinWaveFunctions.InFirstWaveSegment` | `def` | `{propext}` |
| `18` | `TwinWaveFunctions.buildTwinModulatedWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `19` | `TwinWaveFunctions.wheel_6k_pm1_coprime_2_3` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `20` | `TwinWaveFunctions.single_wave_never_hits_both` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `21` | `TwinWaveFunctions.flicker_open_states_ge_three` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `22` | `TwinWaveFunctions.primorial_paired_capacity_and_unbounded_structural_starts` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `23` | `TwinWaveFunctions.external_prime_two_phases_and_t2_recurrence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `24` | `TwinWaveFunctions.k09_008_finite_twin_positivity_bridge_rat` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `25` | `TwinWaveFunctions.distinct_strike_iff_pos_eDepth_and_cube_witness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `26` | `TwinWaveFunctions.twinModulatedWindow_sound_and_PA_PA_iff_twinAt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `27` | `TwinReciprocalSegmentReduction.ReciprocalSegmentReduction` | `def` | `{propext}` |
| `28` | `TwinReciprocalSegmentReduction.semiprimeRailSideOf` | `def` | `none (`[]`)` |
| `29` | `TwinReciprocalSegmentReduction.semiprimeRailLower` | `def` | `none (`[]`)` |
| `30` | `TwinReciprocalSegmentReduction.t5LocalDiscrepancyInt` | `def` | `none (`[]`)` |
| `31` | `TwinReciprocalSegmentReduction.t5CumulativeDiscrepancyInt` | `def` | `none (`[]`)` |
| `32` | `TwinReciprocalSegmentReduction.completeCofactorCapacityQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `33` | `TwinReciprocalSegmentReduction.cofactorMaskForbiddenSet` | `def` | `{propext, Quot.sound}` |
| `34` | `TwinReciprocalSegmentReduction.cofactorMaskSurvivorSet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `35` | `TwinReciprocalSegmentReduction.minFac_ge_five_of_wheel` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `36` | `TwinReciprocalSegmentReduction.reciprocal_segment_reduction_proved` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `37` | `TwinReciprocalSegmentReduction.counter_case_gap_ge_four_expands_segment` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `38` | `TwinReciprocalSegmentReduction.first_order_wave_sum_twin_slot_identity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `39` | `TwinReciprocalSegmentReduction.cube_root_semiprime_rail_and_unique_mod3_orientation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `40` | `TwinReciprocalSegmentReduction.earlier_prime_single_forbidden_cofactor_residue` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `41` | `TwinReciprocalSegmentReduction.t5_signed_local_cumulative_and_flicker_decomposition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `42` | `TwinReciprocalSegmentReduction.cofactorMask_finset_partition_and_local_J` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `43` | `TwinReciprocalSegmentReduction.nextPrime_factorial_proper_first_owner_and_successor_gamma` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `44` | `TwinMod24ParityExclusion.twin_minus_never_square` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `45` | `TwinMod24ParityExclusion.twin_minus_chain2_pseudoSquare_immune` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `46` | `TwinMod24ParityExclusion.twinModulated_lower_6k_sub_1_pseudoSq_immune` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `47` | `TwinMod24ParityExclusion.twin_plus_square_forces_four_dvd_k` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `48` | `TwinMod24ParityExclusion.strict_first_segment_no_prime_squares` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `49` | `TwinMod24ParityExclusion.twin_center_mod4_mod12_and_even_gamma_balance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `50` | `TwinSegmentRelayAndBisection.FlickerWindowSurvival` | `def` | `{propext}` |
| `51` | `TwinSegmentRelayAndBisection.twinCandidates` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `52` | `TwinSegmentRelayAndBisection.twinSurvivors` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `53` | `TwinSegmentRelayAndBisection.twinFailed` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `54` | `TwinSegmentRelayAndBisection.inBilateralTwinStageCoset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `55` | `TwinSegmentRelayAndBisection.flicker_survival_of_quotient_shear_margin` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `56` | `TwinSegmentRelayAndBisection.flicker_survival_of_collimation_waste_margin` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `57` | `TwinSegmentRelayAndBisection.flicker_survival_of_five_window_filter` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `58` | `TwinSegmentRelayAndBisection.stage_bisected_first_segment_zero_pseudoSquares` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `59` | `TwinSegmentRelayAndBisection.twin_powerFree_lanes_zero_pseudoSquare_and_pureCube` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `60` | `TwinSegmentRelayAndBisection.r8_candidates_partition_strict_loss_and_return_transfer` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `61` | `TwinSegmentRelayAndBisection.arbitrary_twin_candidate_multiplicity_balance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `62` | `TwinSegmentRelayAndBisection.allH_twin_of_independent_unique_loss_bound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `63` | `TwinSegmentRelayAndBisection.counter_case_refuted_at_segment` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `64` | `TwinSegmentRelayAndBisection.unbounded_twin_primes_from_bisected_collimation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
