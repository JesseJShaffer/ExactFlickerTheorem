# Stage 3 (`ExactSpecies/`) — Kernel `#print axioms` & Build Receipt (`v1.5.4`)

- **Date:** `2026-11-19`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4605 jobs).` (**`0` errors, `0` warnings** across all active modules)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage03_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`59` public Stage 3 theorems + `13` computable definitions + `12` pure `rfl` checkpoints** (`179` cumulative public theorems across Stages 1–3)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**)
- **Discrete Spine Quarantine:** `13 / 13` Stage 3 modules are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**)

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,052` bytes, SHA-256 `f8f2371c880198f519d82b0628d9c5b8cd18d6c2b559afe1330ddbbc313d964d`)

```toml
name = "ExactFlickerTheorem"
version = "0.5.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–3 activated: Topologies, PrimePulseGenerator & ExactSpecies library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies"]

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
```

---

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#021`–`#033`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#021` | [PrimeExDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/PrimeExDefinitions.lean) (`ExactSpecies.PrimeEX.PrimeExDefinitions`) | `false` | `642` | `30,894` | `5` | `763930bdfc8c87be58e7bf81c06b6adff746a85b357d18f13f3b61c03e8fe395` |
| `#022` | [ExSquareExCubeAbsorbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean) (`ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers`) | `false` | `148` | `7,203` | `4` | `5b60970b9a6c253b9fe6ab29ca60f0b2686f96d9614bbfb91040c6504d61e6ca` |
| `#023` | [DehydratingPrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/DehydratingPrimeEx.lean) (`ExactSpecies.PrimeEX.DehydratingPrimeEx`) | `false` | `66` | `2,672` | `2` | `ede5b3d8d86a062ebe9eb02eb18c3bb33e284cb74d92c458e49a5ce9be423422` |
| `#024` | [RehydratingPrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PrimeEX/RehydratingPrimeEx.lean) (`ExactSpecies.PrimeEX.RehydratingPrimeEx`) | `false` | `414` | `20,393` | `4` | `75364d65f83ebdcb97771deecd7c9c290c34a9741ecafcdbe7fdc0d1a4293365` |
| `#025` | [PvenDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PvenDefinitions.lean) (`ExactSpecies.PvenDefinitions`) | `false` | `270` | `13,835` | `2` | `88723b979a6eba23b26863ac3f2d066ef0e508829b0fb5b6cde6fc746be4f3b7` |
| `#026` | [RSC_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/RSC_canonicalDefinitions.lean) (`ExactSpecies.RSC_canonicalDefinitions`) | `false` | `873` | `47,899` | `6` | `08bc1e7246baaf57896adfd32316a5dc2bf2222e7c989340283625d2fd106333` |
| `#027` | [ExactSpecies_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/ExactSpecies_canonicalDefinitions.lean) (`ExactSpecies.ExactSpecies_canonicalDefinitions`) | `false` | `628` | `30,645` | `7` | `a92ee9175e9e06ef3e07b109fc810ce936c272cfdbb2c677740951a1f1c59474` |
| `#028` | [PseudoRSC_canonicalDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoRSC_canonicalDefinitions.lean) (`ExactSpecies.PseudoRSC_canonicalDefinitions`) | `false` | `453` | `23,857` | `3` | `c8ba57f61f37c3bcd34092f896d1de395fab78781b8ab9cf29a4488a34527b14` |
| `#029` | [PseudoExactSpeciesDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/PseudoExactSpeciesDefinitions.lean) (`ExactSpecies.PseudoExactSpeciesDefinitions`) | `false` | `203` | `10,082` | `3` | `b1a84fdca66c44ad011f03bc7ccefbc19ddda3e7b990706e6e48b7f450c6430e` |
| `#030` | [FourRailPrimeSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/FourRailPrimeSpecies.lean) (`ExactSpecies.FourRailPrimeSpecies`) | `false` | `442` | `21,689` | `4` | `68ff6805fdf5ba5c259e8e56e86a71e844765d91f387b6972e5ec72d099b5716` |
| `#031` | [SixRail_EvenSpecies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SixRail_EvenSpecies.lean) (`ExactSpecies.SixRail_EvenSpecies`) | `false` | `796` | `41,383` | `6` | `d34e42aeaa8de304480ca1b01911b3dc4ef40a5c56061691acf60e0e0824483d` |
| `#032` | [CatalanWeightingFunctions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/CatalanWeightingFunctions.lean) (`ExactSpecies.Catalan.CatalanWeightingFunctions`) | `false` | `285` | `14,915` | `5` | `77b764c34cbb76357bfe45dcf1971339430188f3870ae6195ee2f4f0d890f754` |
| `#033` | [AdditionalCatalan.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/Catalan/AdditionalCatalan.lean) (`ExactSpecies.Catalan.AdditionalCatalan`) | `false` | `792` | `49,479` | `8` | `30a3affa6b5029bd4f921a7a9b7160d70f95e102a72baef423d0b473d9863e56` |
| **Stage 3 Total** | **`13` Active `.lean` Modules (`ExactSpecies/`)** | `0 QUAR / 13 Discrete` | **`6,012`** | **`314,946`** | **`59`** | — |
| **Cumulative (1–3)** | **`33` Active `.lean` Modules (`#001`–`#033`)** | `2 QUAR / 31 Discrete` | **`11,460`** | **`568,487`** | **`179`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (Zero `decide` / `native_decide`)

```lean
example :
    ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue
      (ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat 72) = 72 := rfl
example :
    ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.fromSquareAbsorberPair 14 6 =
      (7, 3, 2) := rfl
example :
    (ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of 96) =
      { k := 1, j := 1, j0 := 0, ell := 1, c0 := 0, s := 1, B := 1 } := rfl
example :
    (ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.canonicalRSCOf (n := 72) (by norm_num)).S0 = 3 := rfl
example :
    (ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.canonicalRSCOf (n := 72) (by norm_num)).K_odd = 8 := rfl
example :
    ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf 96 = .P_C := rfl
example :
    ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf 96 = .PS_P_SQ_C := rfl
example :
    ExactFlickerTheorem.ExactSpecies.FourRailPrimeSpecies.primeSubfamilyOf 5 = some .P_Lower := rfl
example :
    ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.even36CellIndex 72 = ⟨27, by norm_num⟩ := rfl
example :
    ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.even36CellIndex 96 = ⟨31, by norm_num⟩ := rfl
example :
    ExactFlickerTheorem.ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 28 = 1 := rfl
example :
    ExactFlickerTheorem.ExactSpecies.Catalan.AdditionalCatalan.pairedPrefixIndicator 6 5 = 1 := rfl
```

---

## 4. `Classical.choice`-Free Declarations Summary (`11` Stage 3 Declarations)

| `#` | Module | Declaration | Kind | Exact Kernel `#print axioms` |
|---:|:---|:---|:---:|:---|
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `cbExp` | `def` | `∅ (zero axioms)` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `classifyLocalExponent` | `def` | `∅ (zero axioms)` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `fromSquareAbsorberPair` | `def` | `∅ (zero axioms)` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `local_seven_species_factorization` | `theorem` | `{propext}` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `local_seven_species_cleared_geometric_sum` | `theorem` | `{propext, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `rehydrateValue` | `def` | `{propext, Quot.sound}` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `mod12PrimeRailOf` | `def` | `∅ (zero axioms)` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `mulMod12Rail_self_eq_R1` | `theorem` | `∅ (zero axioms)` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `closedFormChordCountGe7` | `def` | `∅ (zero axioms)` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `pairedPrefixIndicator` | `def` | `∅ (zero axioms)` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `nextPrime_marked_euler_step_increment` | `theorem` | `{propext, Quot.sound}` |

---

## 5. Complete Kernel `#print axioms` Ledger (`59` Public Theorems + `13` Computable Defs)

| `#` | Module | Declaration | Kind | Kernel `#print axioms` |
|---:|:---|:---|:---:|:---|
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `cbExp` | `def` | `∅ (zero axioms)` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `classifyLocalExponent` | `def` | `∅ (zero axioms)` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `local_primeEx_reconstruct_and_exclusivity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `local_primeEx_source_balance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `cc5_pulse_registers_eq_natMin_registers` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `f17_same_source_mul_amplitude_conversion` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#021` | `ExactSpecies.PrimeEX.PrimeExDefinitions` | `primeEX_visibleDepth_legendre_and_qrPower_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `fromSquareAbsorberPair` | `def` | `∅ (zero axioms)` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `local_factors_prod_eq_pow` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `squareAbsorber_global_and_gcd_recovery` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `local_seven_species_factorization` | `theorem` | `{propext}` |
| `#022` | `ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers` | `local_seven_species_cleared_geometric_sum` | `theorem` | `{propext, Quot.sound}` |
| `#023` | `ExactSpecies.PrimeEX.DehydratingPrimeEx` | `lpfExactSignature` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#023` | `ExactSpecies.PrimeEX.DehydratingPrimeEx` | `lpfExactSignature_unique_history_free` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#023` | `ExactSpecies.PrimeEX.DehydratingPrimeEx` | `dehydrateNat_exponent_sum_eq_eDepthExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `rehydrateValue` | `def` | `{propext, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `rehydrateValue_dehydrateNat_eq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `rehydrateR_C_squarefree_and_coprime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `one_step_lpf_cofactor_dehydrate_law` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#024` | `ExactSpecies.PrimeEX.RehydratingPrimeEx` | `initial_lpf_ownership_duration_eq_eDepth` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#025` | `ExactSpecies.PvenDefinitions` | `disjointOwnedCompositePven_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#025` | `ExactSpecies.PvenDefinitions` | `gpfSmoothPositionPoly_next_prime_recurrence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `indexedRSC5Of` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `canonicalRSCOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `indexedRSC5_omega_and_bigOmega_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `sum_purePkSymmetricSum_eq_H_P` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `pureP1_P2_P3_newton_girard_formulas` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `minimal_purePk_births_primorial` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `specsheet3_fourteen_worked_fixtures` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#026` | `ExactSpecies.RSC_canonicalDefinitions` | `cc7_primeEX_to_indexedRSC_and_species_crosswalk` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `exactSpeciesOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `master_fourteen_species_partition_and_HP_HQ_decoupling` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `cc1_purePk_refines_PA_PB_and_semiprime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `cc4_gap_polynomial_identities_and_burau_energy` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `fixed_source_species_gap_factorization` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `sixMarkerSpeciesEulerProduct_eval_one_eq_H_PQC` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `cardinalPosition5MarkerPoly_coeff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#027` | `ExactSpecies.ExactSpecies_canonicalDefinitions` | `cc4_selector_and_weighted_gap_bridges` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#028` | `ExactSpecies.PseudoRSC_canonicalDefinitions` | `pseudoRankModelA_eq_sum_ceil_half` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#028` | `ExactSpecies.PseudoRSC_canonicalDefinitions` | `pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#028` | `ExactSpecies.PseudoRSC_canonicalDefinitions` | `cc3_local_indexedRSC_specializes_to_modelA_and_modelB` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#029` | `ExactSpecies.PseudoExactSpeciesDefinitions` | `pseudoSpeciesOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#029` | `ExactSpecies.PseudoExactSpeciesDefinitions` | `cc6_exclusive_fine14_vs_presence_coarse9_witnesses` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#029` | `ExactSpecies.PseudoExactSpeciesDefinitions` | `wholeSquare_closed_rational_gap_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#029` | `ExactSpecies.PseudoExactSpeciesDefinitions` | `pseudoModelPositionPoly_coeff_eq_rank_monomial` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `mod12PrimeRailOf` | `def` | `∅ (zero axioms)` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `five_in_lowerPrefix_and_rail_R5` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `mulMod12Rail_self_eq_R1` | `theorem` | `∅ (zero axioms)` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `rough_purePk_mod12_rail_determined_by_factors` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#030` | `ExactSpecies.FourRailPrimeSpecies` | `primeMinusOne_fourBuckets_klein_semiprime_and_chiral_parity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `closedFormChordCountGe7` | `def` | `∅ (zero axioms)` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `even_reconstruct_twoAdic_mul_oddCore` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `evenRail_routing_sound_and_complete` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `card_admissibleChordsGe7_eq_closedForm` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `closedFormChordCountGe7_pos_and_threeven_doubling` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `cc6_even36_cell_72_and_96` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#031` | `ExactSpecies.SixRail_EvenSpecies` | `even36CellIndex_not_mem_six_vacuous_cells` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `catalanEulerProductExec` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `catalanWeightQ_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `markedCatalanPowerSeries_eval_all_ones_eq_catalanPowerSeries` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `catalanEulerProductUpTo_eq_exec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `catalanEulerProduct_worked_rfl_checkpoints` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#032` | `ExactSpecies.Catalan.CatalanWeightingFunctions` | `catalanWeightQ_reflected_goldbach_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `pairedPrefixIndicator` | `def` | `∅ (zero axioms)` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `nextPrime_marked_euler_step_increment` | `theorem` | `{propext, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `exact_species_hadamard_prefix_wave_split` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `primorial_catalan_weighted_pnPlusOne_recurrence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `paired_catalan_signed_pnPlusOne_cycle` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `cc2_smooth_cardinal_eval_one_eq_sixMarker_euler` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `catalanOmegaDepthPoly_coeff_eq_catalanBigOmegaCoeff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `factorialOffsetLPFCatalanPoly_coeff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#033` | `ExactSpecies.Catalan.AdditionalCatalan` | `factorial_preserves_and_primorial_flips_chi4_sign` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
