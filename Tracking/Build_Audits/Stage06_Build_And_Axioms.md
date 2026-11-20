# Stage 6 (`LimitsAndBounds/`) — Kernel `#print axioms` & Build Receipt (`v1.6.1`)

- **Date:** `2026-11-19`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4706 jobs).` (**`0` errors, `0` warnings** across all `97` active modules `#001`–`#097`)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage06_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`120` public Stage 6 theorems + `105` audited definitions + `19` pure `rfl` checkpoints** (`472` cumulative public theorems across Stages 1–6)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**; `44` declarations completely `Classical.choice`-free including `14` zero-axiom `[]` definitions/theorems)
- **Discrete Spine Quarantine:** `17 / 17` Stage 6 modules are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports**; `kummer_centralBinomial_bertrand_witness` in `#073` proved in 100% pure `ℕ` with `0` `Mathlib.NumberTheory.Bertrand` imports)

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

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#065`–`#081`, `v1.6.1`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#065` | [CompositeKnowledgeRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/CompositeKnowledgeRules.lean) (`LimitsAndBounds.CompositeKnowledgeRules`) | `false` | `321` | `16,414` | `8` | `840b6f1c6b6969dd82779e3d76134b26104ecd00462569bdcbd0bd09c88dddb5` |
| `#066` | [LPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LPFownershipRules.lean) (`LimitsAndBounds.LPFownershipRules`) | `false` | `739` | `38,833` | `15` | `3efb7441f642086a22d14cf4a7334d5765bc12edd50d287b4bf2faa1f7d72f41` |
| `#067` | [PseudoLPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoLPFownershipRules.lean) (`LimitsAndBounds.PseudoLPFownershipRules`) | `false` | `516` | `29,207` | `4` | `5fde774ff5074e34df83023a9f7e554faec3c5a122b33b13cce9bf3d11f47287` |
| `#068` | [GPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/GPFownershipRules.lean) (`LimitsAndBounds.GPFownershipRules`) | `false` | `884` | `73,879` | `33` | `24dc61f8f3ef8175ae222f4fd4fbd55eff43fa912f9fa238c2084e2c90f76eb2` |
| `#069` | [PseudoGPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoGPFownershipRules.lean) (`LimitsAndBounds.PseudoGPFownershipRules`) | `false` | `675` | `41,124` | `11` | `9aac1267ea652860fb7e18d02fceeacd30772755dd5f034cf17e9a61171fe82c` |
| `#070` | [UniversalModularRestrictions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalModularRestrictions.lean) (`LimitsAndBounds.UniversalModularRestrictions`) | `false` | `51` | `1,888` | `3` | `0d81007f5f34217cf46ac5b48599c9fb55e752e7e2e4e00f27df6c9f7bcf772e` |
| `#071` | [LocalModularRestrictions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LocalModularRestrictions.lean) (`LimitsAndBounds.LocalModularRestrictions`) | `false` | `302` | `16,282` | `3` | `9d4ef2476b1d5f603519ebbde2e14393fafd2b5d5ccccb12cf1c72f7fa67e82a` |
| `#072` | [UniversalExactSpeciesDensities.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/UniversalExactSpeciesDensities.lean) (`LimitsAndBounds.UniversalExactSpeciesDensities`) | `false` | `897` | `70,487` | `8` | `53df3417a3b9dbffc91e2018c79d6652288d889ea69dbb03bd3748930fc2b4e8` |
| `#073` | [PrimeProgressionPnPlusOneRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeProgressionPnPlusOneRules.lean) (`LimitsAndBounds.PrimeProgressionPnPlusOneRules`) | `false` | `551` | `34,364` | `4` | `51957529546294655f4d7a422ade9254ef8a1dfc3dc4d1eb5a42ac08ea853dff` |
| `#074` | [PrimorialProgressionPnPlusOneRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimorialProgressionPnPlusOneRules.lean) (`LimitsAndBounds.PrimorialProgressionPnPlusOneRules`) | `false` | `101` | `5,264` | `4` | `dc192bec7a57f6d4204746b873bf4695c29d3102f1f8ba78279c6ba62d4ac7dc` |
| `#075` | [BilateralShieldCoalescence.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/BilateralShieldCoalescence.lean) (`LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence`) | `false` | `705` | `43,833` | `7` | `4894b1fa049bd9f539168d119e25ac886ae6bad65a996aee7edbc613b9de7c6a` |
| `#076` | [AntiShieldCountercaseCover.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/AntiShieldCountercaseCover.lean) (`LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover`) | `false` | `459` | `28,368` | `5` | `18a30e972cd52b405bf8975c5723257e261fb03c992fb791943e14d3e0bf0022` |
| `#077` | [ThreePrimeHorizonPincer.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/Shield_AntiShield/ThreePrimeHorizonPincer.lean) (`LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer`) | `false` | `353` | `21,894` | `4` | `ed3fb06677683ce68ed97ad87f07fb2cb2b8f663492de8643e3acc29945c68eb` |
| `#078` | [MaxNextPrimeGap.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGap.lean) (`LimitsAndBounds.PrimeGaps.MaxNextPrimeGap`) | `false` | `173` | `9,429` | `4` | `241629e1a3ae347f0aefc8833715454b87213fdeb935be9c852ef18286506351` |
| `#079` | [MaxNextPrimeGapInjectivity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxNextPrimeGapInjectivity.lean) (`LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity`) | `false` | `117` | `5,892` | `2` | `0ad87a74c8f39d8207e02e8fe2b1656643c108f9750c1bdc7e6109d6f1b92176` |
| `#080` | [MaxPrimeGapGenerator.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/MaxPrimeGapGenerator.lean) (`LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator`) | `false` | `111` | `6,225` | `2` | `7cba7467bf7f951ee4badebcb273b362c1b32380898c5c335c2405e9387dfd4d` |
| `#081` | [FibonacciGapGrowthRate.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimeGaps/FibonacciGapGrowthRate.lean) (`LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate`) | `false` | `58` | `3,037` | `3` | `10dd3241575db3dc465b05e99ed8b43a1d0671c96baf082b5a31ef8ace2fab21` |
| **Total** | **`17` Stage 6 `.lean` Modules (`10` root + `3` `Shield_AntiShield/` + `4` `PrimeGaps/`)** | **`0` `ℝ/ℂ`** | **`7,013`** | **`446,420`** | **`120`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (`0` `decide` / `native_decide`)

1. `CompositeKnowledgeRules.ilogBaseExec 3 81 = 4` (`rfl`)
2. `CompositeKnowledgeRules.reflectedQRWithBorrow 10 3 2 1 5 = (1, 7)` (`rfl`)
3. `LPFownershipRules.iterLPFCofactor 3 16 = 2` (`rfl`)
4. `LPFownershipRules.classifyJointCofactorRegime 2 0 = .PP` (`rfl`)
5. `PseudoLPFownershipRules.isSingletonLPFPeel 30 = true` (`rfl`)
6. `GPFownershipRules.irootExec 1000 3 = 10` (`rfl`)
7. `GPFownershipRules.irootExec 625 4 = 5` (`rfl`)
8. `GPFownershipRules.gpfAttachmentModeOf 96 = .LinearPAttach` (`rfl`)
9. `GPFownershipRules.speciesMinBirth .P_SQ_C 3 5 7 = 4725` (`rfl`)
10. `GPFownershipRules.fixedGPFSpeciesMinOdd .P_SQ_C 7 1 = 4725` (`rfl`)
11. `GPFownershipRules.basePrimeInteriorGap 7 3 = 13` (`rfl`)
12. `PseudoGPFownershipRules.altHistoryMinOnset 3 7 5 = 13125` (`rfl`)
13. `PseudoGPFownershipRules.sqCubeSameAndDistinctCounts 96 = (1, 0)` (`rfl` — `v1.6.1`)
14. `UniversalExactSpeciesDensities.gpfDepthAllCount 5 4 = 35` (`rfl`)
15. `UniversalExactSpeciesDensities.gpfDepthRepeatedCount 5 4 = 31` (`rfl`)
16. `Shield_AntiShield.BilateralShieldCoalescence.antiShieldRayPoint 30 4 7 = 127` (`rfl`)
17. `Shield_AntiShield.AntiShieldCountercaseCover.v58CanonicalOwnerKey 6 2 = (false, 2)` (`rfl`)
18. `(PrimeGaps.MaxPrimeGapGenerator.smallRootSurvivorSetRQ 5 3 25).card = 8` (`rfl` — `v1.6.1`)
19. `PrimeGaps.MaxPrimeGapGenerator.rawFutureStrikeBudgetTQ 3 3 25 = 1` (`rfl` — `v1.6.1`)

---

## 4. Complete Kernel `#print axioms` Table (`105` Audited Definitions + `120` Public Theorems)

| # | Declaration (`ExactFlickerTheorem.LimitsAndBounds.*`) | Kind | Kernel Axioms |
|---:|:---|:---:|:---|
| `1` | `CompositeKnowledgeRules.IsProperComposite` | `def` | `{propext}` |
| `2` | `CompositeKnowledgeRules.ilogBaseExec` | `def` | `none (`[]`)` |
| `3` | `CompositeKnowledgeRules.quotientBandFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `4` | `CompositeKnowledgeRules.reflectedQRWithBorrow` | `def` | `none (`[]`)` |
| `5` | `CompositeKnowledgeRules.scopeWindowByHeight` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `6` | `CompositeKnowledgeRules.scopeCarrierByHeight` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `7` | `CompositeKnowledgeRules.not_prime_of_proper_product` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `8` | `CompositeKnowledgeRules.isProperComposite_iff_balanced_factor_pair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `9` | `CompositeKnowledgeRules.composite_four_le` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `10` | `CompositeKnowledgeRules.prod_primePower_eq_self` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `11` | `CompositeKnowledgeRules.valuation_pow_le_and_bigOmega_height_ceilings` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `12` | `CompositeKnowledgeRules.quotientBand_card_and_sqrt_reciprocity` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `13` | `CompositeKnowledgeRules.signature_complement_qr_with_borrow` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `14` | `CompositeKnowledgeRules.scopeCarrierByHeight_valuation_and_depth_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `15` | `LPFownershipRules.lpfOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `16` | `LPFownershipRules.lpfCofactor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `17` | `LPFownershipRules.iterLPFCofactor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `18` | `LPFownershipRules.lpfSignature` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `19` | `LPFownershipRules.classifyJointCofactorRegime` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `20` | `LPFownershipRules.midpointOddRadiusFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `21` | `LPFownershipRules.pairProperOwner` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `22` | `LPFownershipRules.anchoredNewOwnerFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `23` | `LPFownershipRules.lpfOf_mul_lpfCofactor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `24` | `LPFownershipRules.natMin_eq_min` | `theorem` | `{propext}` |
| `25` | `LPFownershipRules.mem_midpointOddRadiusFinset_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `26` | `LPFownershipRules.bigOmega_mul_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `27` | `LPFownershipRules.bigOmega_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `28` | `LPFownershipRules.lpf_transfer_power_floor_and_terminal_reduction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `29` | `LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `30` | `LPFownershipRules.composite_lpfOf_le_lpfCofactor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `31` | `LPFownershipRules.odd_lpf_cell_at_most_one_hit` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `32` | `LPFownershipRules.nextPrime_prefixSafe_strike_is_exact_lpf_owner` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `33` | `LPFownershipRules.anchored_firstOwner_sieve_and_power_termination` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `34` | `LPFownershipRules.midpointOddRadiusFinset_eq_image` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `35` | `LPFownershipRules.midpointOddRadiusFinset_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `36` | `LPFownershipRules.jointOwner_four_regimes_square_budget_and_pairProperOwner` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `37` | `LPFownershipRules.scopedCarrier_lpfFiber_and_cofactor_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `38` | `PseudoLPFownershipRules.isSingletonLPFPeel` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `39` | `PseudoLPFownershipRules.properPrimeSupport` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `40` | `PseudoLPFownershipRules.pairProperSupport` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `41` | `PseudoLPFownershipRules.upperPrimeSources` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `42` | `PseudoLPFownershipRules.activeNonresonantLPFOwners` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `43` | `PseudoLPFownershipRules.blockedLowerCofactorCell` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `44` | `PseudoLPFownershipRules.lpf_cofactor_chain2PseudoSquare_imp_even_power` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `45` | `PseudoLPFownershipRules.esr4_stage_incidence_eq_covered_add_excess` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `46` | `PseudoLPFownershipRules.u1_nonresonant_cofactor_inversion_and_orientation_bridge` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `47` | `PseudoLPFownershipRules.isSingletonLPFPeel_iff_and_pseudoSq_false` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `48` | `GPFownershipRules.gpfOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `49` | `GPFownershipRules.gpfSignature` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `50` | `GPFownershipRules.gpfCofactor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `51` | `GPFownershipRules.gpfShellPrecursor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `52` | `GPFownershipRules.profileFloorProduct` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `53` | `GPFownershipRules.gpfAttachmentModeOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `54` | `GPFownershipRules.irootLoop` | `def` | `{propext}` |
| `55` | `GPFownershipRules.irootExec` | `def` | `{propext}` |
| `56` | `GPFownershipRules.speciesMinBirth` | `def` | `{propext}` |
| `57` | `GPFownershipRules.speciesGPFMaxBound` | `def` | `{propext}` |
| `58` | `GPFownershipRules.fixedGPFSpeciesMinGeneral` | `def` | `{propext}` |
| `59` | `GPFownershipRules.fixedGPFSpeciesMinOdd` | `def` | `{propext}` |
| `60` | `GPFownershipRules.speciesClippedRadiusWindow` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `61` | `GPFownershipRules.lowerEndpointGPFFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `62` | `GPFownershipRules.zeroOriginDestination` | `def` | `none (`[]`)` |
| `63` | `GPFownershipRules.zeroOriginPrefixCount` | `def` | `none (`[]`)` |
| `64` | `GPFownershipRules.basePrimePhysicalStep` | `def` | `none (`[]`)` |
| `65` | `GPFownershipRules.basePrimeInteriorGap` | `def` | `none (`[]`)` |
| `66` | `GPFownershipRules.windowGPFMax` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `67` | `GPFownershipRules.natMax_eq_max` | `theorem` | `{propext}` |
| `68` | `GPFownershipRules.mem_primeSupportFinset_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `69` | `GPFownershipRules.bigOmega_eq_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `70` | `GPFownershipRules.smallOmega_eq_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `71` | `GPFownershipRules.irootExec_spec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `72` | `GPFownershipRules.le_irootExec_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `73` | `GPFownershipRules.primeSupport_nonempty_of_two_le` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `74` | `GPFownershipRules.mem_primeSupport_le_gpfOf` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `75` | `GPFownershipRules.gpfOf_mem_primeSupport` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `76` | `GPFownershipRules.eDepthExec_prime_eq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `77` | `GPFownershipRules.bigOmega_prime_eq_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `78` | `GPFownershipRules.bigOmega_mul_prime_gpf` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `79` | `GPFownershipRules.gpfOf_prime_and_dvd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `80` | `GPFownershipRules.gpfCofactor_eq_one_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `81` | `GPFownershipRules.gpfOf_mul_transfer_and_dual_depth_envelope` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `82` | `GPFownershipRules.trackF_gpf_minimum_product_floors` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `83` | `GPFownershipRules.minFac_and_gpfOf_semiprime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `84` | `GPFownershipRules.dual_square_boundary_and_higher_pattern_gpf_horizons` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `85` | `GPFownershipRules.gpf_quotient_zone_bijection` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `86` | `GPFownershipRules.bigOmega_eq_one_imp_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `87` | `GPFownershipRules.B_eq_zero_of_j_eq_zero` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `88` | `GPFownershipRules.above_sqrt_eight_k_zero_species_extinction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `89` | `GPFownershipRules.speciesGPFMaxBound_sound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `90` | `GPFownershipRules.fixedGPFSpeciesMin_and_physical_radius_clipping` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `91` | `GPFownershipRules.fixedBase_species_progression_gap_and_power_step` | `theorem` | `{propext}` |
| `92` | `GPFownershipRules.composite_rough_gpfCofactor_ge_stage_next` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `93` | `GPFownershipRules.gpfFiber_pairwise_disjoint` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `94` | `GPFownershipRules.bigOmega_two_factor_unique` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `95` | `GPFownershipRules.isPurePk_two_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `96` | `GPFownershipRules.gpf_stage_semiprime_creation_count` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `97` | `GPFownershipRules.scopedCarrier_speciesBirth_and_gpfMax_clip` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `98` | `GPFownershipRules.gpfOf_eq_gpfMaxPrime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `99` | `GPFownershipRules.gpfAttachmentModeOf_and_windowGPFMax_spec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `100` | `PseudoGPFownershipRules.isSinglePrimePowerTower` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `101` | `PseudoGPFownershipRules.jointOwnerShellFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `102` | `PseudoGPFownershipRules.partAux` | `def` | `{propext, Quot.sound}` |
| `103` | `PseudoGPFownershipRules.partExec` | `def` | `{propext, Quot.sound}` |
| `104` | `PseudoGPFownershipRules.localHistoryCount` | `def` | `{propext, Quot.sound}` |
| `105` | `PseudoGPFownershipRules.historyMultiplicity` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `106` | `PseudoGPFownershipRules.historySurplus` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `107` | `PseudoGPFownershipRules.altHistoryMinOnset` | `def` | `{propext}` |
| `108` | `PseudoGPFownershipRules.sqCubeSameAndDistinctCounts` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `109` | `PseudoGPFownershipRules.posCompositions` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `110` | `PseudoGPFownershipRules.permFinsetAux` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `111` | `PseudoGPFownershipRules.evalPrimeSig` | `def` | `{propext, Quot.sound}` |
| `112` | `PseudoGPFownershipRules.isSinglePrimePowerTower_iff_omega_eq_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `113` | `PseudoGPFownershipRules.lpfOf_lt_gpfOf_of_multiPrime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `114` | `PseudoGPFownershipRules.gpfSignature_eq_reverse_lpfSignature_and_joint_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `115` | `PseudoGPFownershipRules.historySurplus_telescoping_and_altHistory_onsets` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `116` | `PseudoGPFownershipRules.eDepthExec_pow_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `117` | `PseudoGPFownershipRules.primeSupport_pow_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `118` | `PseudoGPFownershipRules.posCompositions_spec_and_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `119` | `PseudoGPFownershipRules.permFinsetAux_spec_and_card` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `120` | `PseudoGPFownershipRules.evalPrimeSig_roundtrip` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `121` | `PseudoGPFownershipRules.evalPrimeSig_of_n` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `122` | `PseudoGPFownershipRules.sqCubeSameAndDistinctCounts_sum_eq_prod` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `123` | `UniversalModularRestrictions.IsSquareImmuneResidue` | `def` | `none (`[]`)` |
| `124` | `UniversalModularRestrictions.mod6_five_isSquareImmune` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `125` | `UniversalModularRestrictions.mod12_five_seven_eleven_areSquareImmune` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `126` | `UniversalModularRestrictions.odd_sq_mod8_eq_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `127` | `LocalModularRestrictions.powerFreeUnitLanes` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `128` | `LocalModularRestrictions.powerFreeMURLaneSet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `129` | `LocalModularRestrictions.filterWindowPowerFreeMURLanes` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `130` | `LocalModularRestrictions.scopeCarrierPowerFreeMURLanes` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `131` | `LocalModularRestrictions.powerFreeUnitLane_excludes_chain2_and_pure_cubes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `132` | `LocalModularRestrictions.powerFreeMURLaneSet_simultaneous_five_species_extinction` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `133` | `LocalModularRestrictions.scopeCarrierPowerFreeMURLanes_five_species_empty` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `134` | `UniversalExactSpeciesDensities.exactSpeciesPrefixCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `135` | `UniversalExactSpeciesDensities.oddSpeciesPrefixCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `136` | `UniversalExactSpeciesDensities.piOddExec` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `137` | `UniversalExactSpeciesDensities.wheel6OddPrimeCap` | `def` | `none (`[]`)` |
| `138` | `UniversalExactSpeciesDensities.oddRailStrikeCount` | `def` | `none (`[]`)` |
| `139` | `UniversalExactSpeciesDensities.gpfDepthAllCount` | `def` | `none (`[]`)` |
| `140` | `UniversalExactSpeciesDensities.gpfDepthSquarefreeCount` | `def` | `none (`[]`)` |
| `141` | `UniversalExactSpeciesDensities.gpfDepthRepeatedCount` | `def` | `none (`[]`)` |
| `142` | `UniversalExactSpeciesDensities.gpfSignatureMultinomialCount` | `def` | `none (`[]`)` |
| `143` | `UniversalExactSpeciesDensities.interiorPrimeCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `144` | `UniversalExactSpeciesDensities.jointLPFGPFSupportDepthCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `145` | `UniversalExactSpeciesDensities.jointLPFGPFPatternCount` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `146` | `UniversalExactSpeciesDensities.chain2_prefix_count_eq_isqrtExec_sub_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `147` | `UniversalExactSpeciesDensities.sqa_prefix_count_eq_primes_le_isqrtExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `148` | `UniversalExactSpeciesDensities.odd_species_root_and_closed_sqsq_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `149` | `UniversalExactSpeciesDensities.odd_pureP2_disjoint_gpf_sum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `150` | `UniversalExactSpeciesDensities.cutoff_bounded_semiprime_and_lpf_rail_counts` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `151` | `UniversalExactSpeciesDensities.gpf_shell_squarefree_and_depth_three_identities` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `152` | `UniversalExactSpeciesDensities.joint_lpf_gpf_support_depth_and_pattern_counts` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `153` | `UniversalExactSpeciesDensities.oddRailStrikeCount_eq_card_odd_multiples` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `154` | `PrimeProgressionPnPlusOneRules.odd_prime_step_ge_two` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `155` | `PrimeProgressionPnPlusOneRules.kummer_centralBinomial_bertrand_witness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `156` | `PrimeProgressionPnPlusOneRules.exists_boundedNextPrimeClamp` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `157` | `PrimeProgressionPnPlusOneRules.generalized_square_onset_primality_and_omega_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `158` | `PrimorialProgressionPnPlusOneRules.primorial_gt_nextPrime_sq_propagation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `159` | `PrimorialProgressionPnPlusOneRules.coset_slice_coprime_step_single_hit` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `160` | `PrimorialProgressionPnPlusOneRules.high_primorial_pn1_corrected_continuance` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `161` | `PrimorialProgressionPnPlusOneRules.pnPlusOneContinuanceCertificate_witnessNext_pos` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `162` | `Shield_AntiShield.BilateralShieldCoalescence.IsFirstNonDivisorPrime` | `def` | `{propext}` |
| `163` | `Shield_AntiShield.BilateralShieldCoalescence.InGuardedUpperShieldZone` | `def` | `{propext}` |
| `164` | `Shield_AntiShield.BilateralShieldCoalescence.IsFirstMissingPrime` | `def` | `{propext}` |
| `165` | `Shield_AntiShield.BilateralShieldCoalescence.upperPrimeCandidates` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `166` | `Shield_AntiShield.BilateralShieldCoalescence.upperPrimeGoldbachWinners` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `167` | `Shield_AntiShield.BilateralShieldCoalescence.shieldProtectedTail` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `168` | `Shield_AntiShield.BilateralShieldCoalescence.remainingOwnerAlphabet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `169` | `Shield_AntiShield.BilateralShieldCoalescence.activeObstructionAlphabet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `170` | `Shield_AntiShield.BilateralShieldCoalescence.clippedBadUpperClass` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `171` | `Shield_AntiShield.BilateralShieldCoalescence.localRawShieldResidues` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `172` | `Shield_AntiShield.BilateralShieldCoalescence.localRawAntiShieldResidues` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `173` | `Shield_AntiShield.BilateralShieldCoalescence.antiShieldRayPoint` | `def` | `none (`[]`)` |
| `174` | `Shield_AntiShield.BilateralShieldCoalescence.targetShield_prime_complement_below_square` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `175` | `Shield_AntiShield.BilateralShieldCoalescence.guarded_upper_shield_prime_yields_goldbach_pair` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `176` | `Shield_AntiShield.BilateralShieldCoalescence.adaptive_firstNonDivisorPrime_iff_pnPlusOne` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `177` | `Shield_AntiShield.BilateralShieldCoalescence.qE_shield_auto_promotion` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `178` | `Shield_AntiShield.BilateralShieldCoalescence.protective_and_complete_shield_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `179` | `Shield_AntiShield.BilateralShieldCoalescence.quotientOne_twelve_rules_and_active_alphabet_coverage` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `180` | `Shield_AntiShield.BilateralShieldCoalescence.local_antiShield_rays_diameter_triangle_and_factorial_bracket` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `181` | `Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint` | `def` | `{propext}` |
| `182` | `Shield_AntiShield.AntiShieldCountercaseCover.AntiShieldCountercase` | `def` | `{propext}` |
| `183` | `Shield_AntiShield.AntiShieldCountercaseCover.v58PrimeProperStrike` | `def` | `{propext}` |
| `184` | `Shield_AntiShield.AntiShieldCountercaseCover.v58RayProperStrike` | `def` | `{propext}` |
| `185` | `Shield_AntiShield.AntiShieldCountercaseCover.v58CanonicalOwnerKey` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `186` | `Shield_AntiShield.AntiShieldCountercaseCover.v56BlockedOffsets` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `187` | `Shield_AntiShield.AntiShieldCountercaseCover.v56GoldbachWitnesses` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `188` | `Shield_AntiShield.AntiShieldCountercaseCover.v56AllBlocked` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `189` | `Shield_AntiShield.AntiShieldCountercaseCover.v58ProperBlockedOffsets` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `190` | `Shield_AntiShield.AntiShieldCountercaseCover.v58RawAntiShieldIncidences` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `191` | `Shield_AntiShield.AntiShieldCountercaseCover.v58RawCoveredRays` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `192` | `Shield_AntiShield.AntiShieldCountercaseCover.v58PerfectAntiShield` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `193` | `Shield_AntiShield.AntiShieldCountercaseCover.v58OwnerFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `194` | `Shield_AntiShield.AntiShieldCountercaseCover.v59IncidenceFiber` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `195` | `Shield_AntiShield.AntiShieldCountercaseCover.v59RedundancyExcess` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `196` | `Shield_AntiShield.AntiShieldCountercaseCover.antiShieldRawSafeH` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `197` | `Shield_AntiShield.AntiShieldCountercaseCover.antiShieldProperSurvC` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `198` | `Shield_AntiShield.AntiShieldCountercaseCover.antiShieldRescueD` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `199` | `Shield_AntiShield.AntiShieldCountercaseCover.residualMidpoint_six_le` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `200` | `Shield_AntiShield.AntiShieldCountercaseCover.antiShield_forces_empty_guarded_upper_shield_primes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `201` | `Shield_AntiShield.AntiShieldCountercaseCover.v58_perfectAntiShield_v59_redundancy_and_parabola_omega_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `202` | `Shield_AntiShield.AntiShieldCountercaseCover.september_HDC_v68_compensated_and_bilateral_overlap_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `203` | `Shield_AntiShield.AntiShieldCountercaseCover.master_antiShield_refutation_guarantees_goldbach` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `204` | `Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizonH3` | `def` | `{propext}` |
| `205` | `Shield_AntiShield.ThreePrimeHorizonPincer.catalogOnsetS1` | `def` | `{propext}` |
| `206` | `Shield_AntiShield.ThreePrimeHorizonPincer.catalogOnsetS2` | `def` | `{propext}` |
| `207` | `Shield_AntiShield.ThreePrimeHorizonPincer.catalogOnsetS3` | `def` | `{propext}` |
| `208` | `Shield_AntiShield.ThreePrimeHorizonPincer.threePrimeHorizon_at_most_two_composite_exceptions` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `209` | `Shield_AntiShield.ThreePrimeHorizonPincer.positive_prefix_surplus_and_esr6_transport_shield` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `210` | `Shield_AntiShield.ThreePrimeHorizonPincer.master_ten_route_shield_guarantees_goldbach` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `211` | `Shield_AntiShield.ThreePrimeHorizonPincer.catalogOnset_order_and_horizon_eq` | `theorem` | `{propext}` |
| `212` | `PrimeGaps.MaxNextPrimeGap.IsOddCompositeRun` | `def` | `{propext}` |
| `213` | `PrimeGaps.MaxNextPrimeGap.oddCompositeRun_active_lpf_bound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `214` | `PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `215` | `PrimeGaps.MaxNextPrimeGap.cube_root_cofactor_automatic_primality` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `216` | `PrimeGaps.MaxNextPrimeGap.scopedCarrier_subCubic_higherOmega_species_empty` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `217` | `PrimeGaps.MaxNextPrimeGapInjectivity.rough_odd_composite_lpf_injOn_short_cell` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `218` | `PrimeGaps.MaxNextPrimeGapInjectivity.rough_cell_antitone_cofactor_spacing_and_upper_floor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `219` | `PrimeGaps.MaxPrimeGapGenerator.smallRootSurvivorSetRQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `220` | `PrimeGaps.MaxPrimeGapGenerator.rawFutureStrikeBudgetTQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `221` | `PrimeGaps.MaxPrimeGapGenerator.origin_collimated_vs_decollimated_crt_modulus` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `222` | `PrimeGaps.MaxPrimeGapGenerator.rq_minus_tq_certifies_prime_survivors` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `223` | `PrimeGaps.FibonacciGapGrowthRate.prime_gap_square_onset_wave_sum_identity` | `theorem` | `{propext}` |
| `224` | `PrimeGaps.FibonacciGapGrowthRate.gap_ge_four_expands_square_segment` | `theorem` | `{propext}` |
| `225` | `PrimeGaps.FibonacciGapGrowthRate.fib_lucas_clamped_pocket_bounds` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
