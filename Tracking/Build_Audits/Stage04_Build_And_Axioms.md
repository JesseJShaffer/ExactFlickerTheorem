# Stage 4 (`FlickerWaveform/`) — Kernel `#print axioms` & Build Receipt (`v1.5.4`)

- **Date:** `2026-11-19`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4605 jobs).` (**`0` errors, `0` warnings** across all `48` active modules `#001`–`#048`)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage04_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`115` public Stage 4 theorems + `15` computable definitions + `13` pure `rfl` checkpoints** (`294` cumulative public theorems across Stages 1–4)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**)
- **Discrete Spine Quarantine:** `15 / 15` Stage 4 modules are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**)

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,113` bytes, SHA-256 `cecbdd48bc5f93a55dcf0d4b30ea83a3c5e6ef92985cce4aa8cc4cdb7f8aa5e0`)

```toml
name = "ExactFlickerTheorem"
version = "0.5.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–4 activated: Topologies, PrimePulseGenerator, ExactSpecies & FlickerWaveform library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform"]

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
```

---

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#034`–`#048`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#034` | [PrefixCoset_Definition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrefixCoset_Definition.lean) (`FlickerWaveform.PrefixCoset_Definition`) | `false` | `155` | `6,865` | `8` | `721c52e197ca55783a311c50b3486a8a9842fc924ff6b4a2a19cd098fe1bea7d` |
| `#035` | [WaveSegmentDefinition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/WaveSegmentDefinition.lean) (`FlickerWaveform.WaveSegmentDefinition`) | `false` | `136` | `6,145` | `4` | `1d8cda9ee7ab251f5951e1b02506ef7aaef88eaa6036e55d12d5ff52fa19379d` |
| `#036` | [FactorialPrimorial_Anchor_Lighthouse.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/FactorialPrimorial_Anchor_Lighthouse.lean) (`FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse`) | `false` | `841` | `44,414` | `9` | `ac2708d50d7df6014f99f503d0419ee03246de4990a8a49a9523d2399001871d` |
| `#037` | [SquariorialCuborial_Anchor_Lighthouse.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean) (`FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse`) | `false` | `493` | `26,234` | `5` | `69e6414f201c3bc0aea461263dd81781595697f80731df3541f88b7eb14e15bf` |
| `#038` | [VariableAnchor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/VariableAnchor.lean) (`FlickerWaveform.VariableAnchor`) | `false` | `180` | `8,416` | `5` | `fa99fd96b1aa0635e96fd55942722128aa00905c7b3f1f86ed4f8227bd6f0ef8` |
| `#039` | [NumberLine_ObstructionDensity_Bisection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/NumberLine_ObstructionDensity_Bisection.lean) (`FlickerWaveform.NumberLine_ObstructionDensity_Bisection`) | `false` | `874` | `54,178` | `11` | `7a1ffb19c70ffaa00315fab355d288e9b633fc09feac134d29f9cb0bed4091d9` |
| `#040` | [PrimeFlicker_Definitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeFlicker_Definitions.lean) (`FlickerWaveform.PrimeFlicker_Definitions`) | `false` | `451` | `24,069` | `9` | `b107feb002bd2d6e94993e70901fc182df33eb8ab02440514e3361912c4bb6b5` |
| `#041` | [PrimeWavePulseFlickerBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/PrimeWavePulseFlickerBridge.lean) (`FlickerWaveform.PrimeWavePulseFlickerBridge`) | `false` | `283` | `14,593` | `4` | `15a657728b59b5ab1dc94fdfe18a47f7df95dbe8f0d225a7e8bd8d2773c43e44` |
| `#042` | [ExactSpeciesBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactSpeciesBridge.lean) (`FlickerWaveform.ExactSpeciesBridge`) | `false` | `874` | `53,783` | `13` | `9331a9fcb4c1de846b40203c293791507a538746c3cf5feb9793395143084b15` |
| `#043` | [ExactFlicker.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/ExactFlicker.lean) (`FlickerWaveform.ExactFlicker`) | `false` | `698` | `40,585` | `9` | `78cdc5d7e5cb9feee5c72f8976d4d3aeb73455d7f9df5c5d448d005f43e34d60` |
| `#044` | [FibonacciGearTransitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/FibonacciGearTransitions.lean) (`FlickerWaveform.Evolution.FibonacciGearTransitions`) | `false` | `598` | `29,702` | `13` | `4bb1b6a12a3f984f775d0d92fae784935698594f041f3ded335ea67de6867bbf` |
| `#045` | [LucasLimiters.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/LucasLimiters.lean) (`FlickerWaveform.Evolution.LucasLimiters`) | `false` | `274` | `14,930` | `8` | `fc34046ca323d6d3fcba14433f7760c6543856a4eeae58ac7ec726dce124350b` |
| `#046` | [PseudoFibonacciGearTransitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoFibonacciGearTransitions.lean) (`FlickerWaveform.Evolution.PseudoFibonacciGearTransitions`) | `false` | `342` | `18,807` | `4` | `308c4168cc4d7cd1441415a61eecd0d87d1b5a06f8a13f523c2d492fae252635` |
| `#047` | [PseudoLucasLimiters.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PseudoLucasLimiters.lean) (`FlickerWaveform.Evolution.PseudoLucasLimiters`) | `false` | `219` | `10,955` | `4` | `7c1f3b0440da2f29b6f714d1c2d00fdfdc4bc5e5f88b671c3fd33701d0b4f8b6` |
| `#048` | [PnPlusOneFlickerEvolution.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FlickerWaveform/Evolution/PnPlusOneFlickerEvolution.lean) (`FlickerWaveform.Evolution.PnPlusOneFlickerEvolution`) | `false` | `477` | `25,078` | `9` | `bc076eb1c1918fca9d61aa44f5e90e0ec7c5d4b58d272ccae9754f991263f207` |
| **Stage 4 Total** | **`15` Active `.lean` Modules (`FlickerWaveform/`)** | `0 QUAR / 15 Discrete` | **`6,895`** | **`378,754`** | **`115`** | — |
| **Cumulative (1–4)** | **`48` Active `.lean` Modules (`#001`–`#048`)** | `2 QUAR / 46 Discrete` | **`18,355`** | **`947,241`** | **`294`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (Zero `decide` / `native_decide`)

```lean
example : ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition.bFilterW 30 7 = 1 := rfl
example : ExactFlickerTheorem.FlickerWaveform.WaveSegmentDefinition.toThreeLevelWaveCoset 120 30 721 =
  { waveJ := 6, cosetC := 0, slotA := 1 } := rfl
example : ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.factorialLighthouse 5 = 120 := rfl
example : ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse.squareorialLighthouse 5 = 900 := rfl
example : ExactFlickerTheorem.FlickerWaveform.VariableAnchor.jointModulusWaveReturn 30 7 = 42 := rfl
example : ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial 4 = 210 := rfl
example : ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions.quotientTowerDigit 343 7 3 = 1 := rfl
example : ExactFlickerTheorem.FlickerWaveform.PrimeWavePulseFlickerBridge.squareOnsetPrimePulse 30 6 0 29 = 1 := rfl
example : ExactFlickerTheorem.FlickerWaveform.ExactSpeciesBridge.bilateralOddMURPhaseCount 30 7 1 = 2 := rfl
example : ExactFlickerTheorem.FlickerWaveform.ExactFlicker.offsetFromGPF 72 = 69 := rfl
example : ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions.fibGearStep^[12] (0, 1) = (144, 233) := rfl
example : ExactFlickerTheorem.FlickerWaveform.Evolution.LucasLimiters.lucasExec 12 = 322 := rfl
example : ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution.multiPrimeReturnDistance [11, 13, 17] = 2431 := rfl
```

---

## 4. `Classical.choice`-Free Declarations Summary (`28` Stage 4 Declarations)

| `#` | Module | Declaration | Kind | Exact Kernel `#print axioms` |
|---:|:---|:---|:---:|:---|
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `bFilterW` | `def` | `∅ (zero axioms)` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `gcd_add_mul_self` | `theorem` | `{propext, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `coprime_add_mul_self` | `theorem` | `{propext, Quot.sound}` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `toThreeLevelWaveCoset` | `def` | `∅ (zero axioms)` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `lighthouse_dipole_simultaneous_divisibility` | `theorem` | `{propext}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `jointModulusWaveReturn` | `def` | `∅ (zero axioms)` |
| `#038` | `FlickerWaveform.VariableAnchor` | `variableAnchor_grid_transport` | `theorem` | `{propext}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `shiftedClockCountNat` | `def` | `{propext}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `clockPeriod_pos` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec` | `def` | `∅ (zero axioms)` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibGearStep_iter` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibSquareGearStep_and_cubeGearStep_iter` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_coprime_succ` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_cassini_int` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_weighted_gap_generating_rec` | `theorem` | `∅ (zero axioms)` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_add` | `theorem` | `{propext}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_second_and_third_gear_scalar_recurrences` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `lucasExec` | `def` | `∅ (zero axioms)` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `lucasExec_eq_fib_add` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `fib_four_step_sq_diff_eq_three_fib_mul_lucas` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `reflectedFibStream_jumps_and_persistence` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `add_sq_sub_sq_eq_mul` | `theorem` | `{propext}` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `promoteExponent5Tuple` | `def` | `∅ (zero axioms)` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `pseudoSquareIntervalCap` | `def` | `∅ (zero axioms)` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `adjacent_square_gap_lucas_floor` | `theorem` | `{propext}` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `adjacent_cube_gap_floor` | `theorem` | `{propext}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `multiPrimeReturnDistance` | `def` | `∅ (zero axioms)` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_square_onset_lucas_jump` | `theorem` | `{propext}` |

---

## 5. Complete Kernel `#print axioms` Ledger (`115` Public Theorems + `15` Computable Defs)

| `#` | Module | Declaration | Kind | Kernel `#print axioms` |
|---:|:---|:---|:---:|:---|
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `bFilterW` | `def` | `∅ (zero axioms)` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `gcd_add_mul_self` | `theorem` | `{propext, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `coprime_add_mul_self` | `theorem` | `{propext, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `unitResidueFinset_card_eq_totient` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `one_mem_prefixCoset` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `symm_prefixCoset_reflect` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `sum_bFilterW_eq_conditionalAnchorCapacity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `card_prefixSurvivors_mul_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#034` | `FlickerWaveform.PrefixCoset_Definition` | `circular_bit_rotation_and_non_repeating_flicker` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `toThreeLevelWaveCoset` | `def` | `∅ (zero axioms)` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `waveSurvivorSegment_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `mem_waveSurvivorSegment_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `threeLevel_wave_coset_open_gap_displacement` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#035` | `FlickerWaveform.WaveSegmentDefinition` | `composite_in_squareHorizonSegment_minFac_le_p_curr` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `primorialLighthouse` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `primorialLighthouse_dvd_factorialLighthouse` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `primorial_zero_spine_vs_factorial_full_lighthouse` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `two_regime_lighthouse_numberLine_bisection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `waveExternalStrikeCount_prefix_diff_and_period_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `lighthouse_dipole_simultaneous_divisibility` | `theorem` | `{propext}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `lighthouse_dipole_prime_free_corridor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `factorial_shift_rotates_below_and_locks_from_nextPrime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `wave_to_prefix_cycle_reconstruction_poly` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#036` | `FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse` | `mod120_rough30_square_and_fourth_power_slots` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `horizonGradedSquariorial` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `squareorial_dual_band_phase_and_carry_lock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `cuborial_triadic_rsc_depth_lock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `horizonGraded_stage10_checkpoints` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `squareorial_and_cuborial_unit_group_compression` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#037` | `FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse` | `pseudoprime_diff_squares_mod24_and_cubes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `jointModulusWaveReturn` | `def` | `∅ (zero axioms)` |
| `#038` | `FlickerWaveform.VariableAnchor` | `variableAnchor_grid_transport` | `theorem` | `{propext}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `primorial_to_squareorial_refinement` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `squareorial_to_cuborial_refinement` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `jointModulusWaveReturn_invariance_and_specializations` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#038` | `FlickerWaveform.VariableAnchor` | `anchor_refinement_phase_window_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `stagePrimorial` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `bisection_disjoint_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `rough_prime_divisor_ge_q1` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `stagePrimeList_sound_and_inStageCoset_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `stage_coverage_strict_antitone_and_ninety_pct_threshold` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `stage_rough_species_birth_pushouts` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `cascading_exponent_staircase_antitone` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `modelB_rank_one_dichotomy_and_cube_split` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `squareHorizonGaitSafe` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `roughCoset_composite_minFac_gt_stage` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `roughCoset_sub_cubic_pure_semiprime_or_sqa` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#039` | `FlickerWaveform.NumberLine_ObstructionDensity_Bisection` | `prime_successor_cubic_cutoff_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `shiftedClockCountNat` | `def` | `{propext}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `f2_quotient_digit_tower_valuation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `clockPeriod_pos` | `theorem` | `{propext, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `clockPhaseInt_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `clockPhaseNat_lt_period` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `dvd_wave_iff_clock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `wavesetDepthPulse_eq_dvd_indicator` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `wavesetExactSelector_orthogonality_and_projection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `shiftedClockCountNat_eq_intFloor_and_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#040` | `FlickerWaveform.PrimeFlicker_Definitions` | `exactDepthFlickerCount_eq_card_exactDepth` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#041` | `FlickerWaveform.PrimeWavePulseFlickerBridge` | `squareOnsetPrimePulse` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#041` | `FlickerWaveform.PrimeWavePulseFlickerBridge` | `single_step_shiftedClockCount_eq_bPulse` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#041` | `FlickerWaveform.PrimeWavePulseFlickerBridge` | `squareOnsetPrimePulse_eq_prime_indicator` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#041` | `FlickerWaveform.PrimeWavePulseFlickerBridge` | `positiveWaveSurvivorBivariate_coeff_and_period` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#041` | `FlickerWaveform.PrimeWavePulseFlickerBridge` | `zero_windowPrimeWaveHitMass_imp_all_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `wavesetPulseRegisterTuple` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `wavesetPulseRegisters_reconstruct_indexedRSC5` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `wavesetLocalSpecies7Marker_specializes_to_5Marker` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `f22_sqrt_quotient_shear_closes_flicker` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `affine_bigOmega_mass_eq_sum_shiftedClockCount` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `exactSpeciesOf_ne_unit_of_ge_two` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `mem_thirteen_species_of_ne_unit` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `exactSpeciesOf_eq_PA_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `oddReflectedGoldbachSpeciesQuota_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `oddReflectedGoldbach_PA_eq_odd_primes_in_corridor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `mirrored_goldbach_reflected_quota_and_catalan_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `f39_bilateral_mur_valuation_lock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `pseudoModelAB_speciesFormulas_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#042` | `FlickerWaveform.ExactSpeciesBridge` | `mirroredGoldbachFlickerPoly_eval_one_PA_and_total` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `waveSpeciesTurnoverEntry` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `three_genealogical_tdm_distances_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `waveset_chi4_sign_transport` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `pulseGridFlickerPoly_eq_quotientZoneFlickerPoly` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `oddCarrier_gap_three_tier_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `tdm_parent_to_composite_offset_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `waveSpeciesTurnover_marginals_and_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `wave_adjacent_flicker_net_drift_and_turnover` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `exactFlicker_master_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#043` | `FlickerWaveform.ExactFlicker` | `exactFlicker_square_horizon_pure_PA` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec` | `def` | `∅ (zero axioms)` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibGearStep_iter` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibSquareGearStep_and_cubeGearStep_iter` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_coprime_succ` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_cassini_int` | `theorem` | `{propext, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_pos_of_pos` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_weighted_gap_generating_rec` | `theorem` | `∅ (zero axioms)` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibExec_add` | `theorem` | `{propext}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_second_and_third_gear_scalar_recurrences` | `theorem` | `{propext}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `f45_general_power_gear_binomial_update` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fibShell_midpoint_cover` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_catalan_gear_and_mod4_parity_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_ranks_of_apparition_and_mod840_return` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#044` | `FlickerWaveform.Evolution.FibonacciGearTransitions` | `fib_indexed_pnPlusOne_phase_and_temporal_locks` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `lucasExec` | `def` | `∅ (zero axioms)` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `lucasExec_eq_fib_add` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `fib_four_step_sq_diff_eq_three_fib_mul_lucas` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `reflectedFibStream_jumps_and_persistence` | `theorem` | `{propext}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `unconditional_four_step_lucas_escape` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `fibStride_lucas_value_and_gap_recurrence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `sq_eq_add_trapezoidWaveSum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `diff_sq_eq_endpoints_add_two_mul_interiorGapSum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#045` | `FlickerWaveform.Evolution.LucasLimiters` | `add_sq_sub_sq_eq_mul` | `theorem` | `{propext}` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `promoteExponent5Tuple` | `def` | `∅ (zero axioms)` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `promoteExponent5Tuple_matches_indexedRSC5Of` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `pseudoRankModelA_step_bound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `powerGearStep_factorization_and_square_step` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#046` | `FlickerWaveform.Evolution.PseudoFibonacciGearTransitions` | `even_power_fib_pseudoRanks` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `pseudoSquareIntervalCap` | `def` | `∅ (zero axioms)` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `chain2PseudoSquare_card_le_pseudoSquareIntervalCap` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `adjacent_square_gap_lucas_floor` | `theorem` | `{propext}` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `adjacent_cube_gap_floor` | `theorem` | `{propext}` |
| `#047` | `FlickerWaveform.Evolution.PseudoLucasLimiters` | `f32_odd_prime_power_spacing_cap` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `multiPrimeReturnDistance` | `def` | `∅ (zero axioms)` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_unique_struck_copy_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_survivor_card_evolution` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_square_onset_lucas_jump` | `theorem` | `{propext}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_square_frontier_certifies_primes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `pnPlusOne_first_nonUnit_survivor_is_p_after` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `fullSlot_wave_clock_and_nextPrime_first_owner` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `higher_power_clock_placement_and_species_cofactor_shift` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `multiPrime_return_and_aligned_residual_separation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#048` | `FlickerWaveform.Evolution.PnPlusOneFlickerEvolution` | `transported_flicker_roots_and_bilateral_pn1_continuance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
