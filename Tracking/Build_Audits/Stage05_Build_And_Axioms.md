# Stage 5 (`FTDM_Orthogonal_WaveModulator/`) — Kernel `#print axioms` & Build Receipt (`v1.5.5`)

- **Date:** `2026-11-19`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (4638 jobs).` (**`0` errors, `0` warnings** across all `64` active modules `#001`–`#064`)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage05_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`58` public Stage 5 theorems + `25` computable definitions + `16` pure `rfl` checkpoints** (`352` cumulative public theorems across Stages 1–5)
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**; `18` declarations completely `Classical.choice`-free including `3` zero-axiom `[]` computable definitions)
- **Discrete Spine Quarantine:** `16 / 16` Stage 5 modules are on the Main Discrete Backbone (`quarantined_rc: false`, **`0` direct or transitive `ℝ`/`ℂ` imports** across all `1,693` transitive Mathlib `.lean` files)

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1,216` bytes, SHA-256 `f6742b7fcb04ded6bc2bd8e462e32fb46b7b7ade94f389acfa0bcd1ba5bae8ac`)

```toml
name = "ExactFlickerTheorem"
version = "0.5.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–5 activated: Topologies, PrimePulseGenerator, ExactSpecies, FlickerWaveform & FTDM_Orthogonal_WaveModulator library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator", "ExactSpecies", "FlickerWaveform", "FTDM_Orthogonal_WaveModulator"]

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
#
# [[lean_lib]]
# name = "LimitsAndBounds"
#
# [[lean_lib]]
# name = "Operations"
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

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#049`–`#064`, `v1.5.5`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#049` | [BurauGapRepresentation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauGapRepresentation.lean) (`FTDM_Orthogonal_WaveModulator.BurauGapRepresentation`) | `false` | `552` | `27,219` | `11` | `0d2b5e3f70ed43310ff3a2d3dab0d08834b1adcef7cb006a48c0b21908a72788` |
| `#050` | [BurauPseudoGapRepresentation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/BurauPseudoGapRepresentation.lean) (`FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation`) | `false` | `225` | `12,226` | `8` | `4e9066a9e7fb6aea83d9539b6f329c5a057918880cc8ee9e8189dfce76e58955` |
| `#051` | [CosetTensorBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/CosetTensorBridge.lean) (`FTDM_Orthogonal_WaveModulator.CosetTensorBridge`) | `false` | `220` | `12,771` | `4` | `22b3f7fbf1d18efd5b2944c4441a6a7692409fea302efb69dbe3931c452b1ae3` |
| `#052` | [TimeDivisionGapMultiplexor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/TimeDivisionGapMultiplexor.lean) (`FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor`) | `false` | `231` | `11,751` | `4` | `66933eb03ec2bf4a07c0313b5350c52900e291435c9d280854f00c9edcb6fb8d` |
| `#053` | [OrthogonalFrequencyTDMmultiplexor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.lean) (`FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor`) | `false` | `83` | `3,402` | `5` | `8b5229910671d6159da68d3b158fc021119850a54db8f428218160105ab74895` |
| `#054` | [PrimeWavePulseFrequencyBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PrimeWavePulseFrequencyBridge.lean) (`FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge`) | `false` | `72` | `3,585` | `2` | `e08beedfee51d5119e39db0d6fcd70b490d9dbb6e3533b685a4e60064db7faf1` |
| `#055` | [ExactRSCBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactRSCBridge.lean) (`FTDM_Orthogonal_WaveModulator.ExactRSCBridge`) | `false` | `102` | `5,946` | `3` | `a9d593668d1d6f6306dbabcad8665a6044b8ff4a6948d50a789515f678881048` |
| `#056` | [PseudoRSCBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoRSCBridge.lean) (`FTDM_Orthogonal_WaveModulator.PseudoRSCBridge`) | `false` | `90` | `4,982` | `1` | `d428c070bd6504a28c885a99b67ade80832cd3955cc2395d6005582997c91358` |
| `#057` | [ExactFTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/ExactFTDMWaveform.lean) (`FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform`) | `false` | `58` | `2,805` | `2` | `c0ae30baaffbfbe32a32a296c89bd9ee684140c307bb58c44940ff12d377b2a2` |
| `#058` | [PseudoFTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/PseudoFTDMWaveform.lean) (`FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform`) | `false` | `86` | `4,016` | `2` | `8931a2e5df1dbf67f25485fd5b6c445d738b855d0f57a4d51572afb6592f16f1` |
| `#059` | [FTDMWaveform.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMWaveform.lean) (`FTDM_Orthogonal_WaveModulator.FTDMWaveform`) | `false` | `209` | `11,299` | `2` | `bf3ddeaf24f5c4ac14890ae1bc5fb10c598fec313d044cde5a388db5a8e1f935` |
| `#060` | [PrimePulseWaveSampler.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimePulseWaveSampler.lean) (`FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler`) | `false` | `107` | `5,074` | `4` | `20d91a3a4336e07699108dd3a7fff80e504c3a67111156802d82cb5f726e0669` |
| `#061` | [PrimeEX_oscilloscope.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeEX_oscilloscope.lean) (`FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope`) | `false` | `162` | `8,150` | `3` | `c6092b431694495abebd7d19ee32e820ed4949ea717da23a03ac2eed0635e5aa` |
| `#062` | [PrimeLike_Raster.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PrimeLike_Raster.lean) (`FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster`) | `false` | `85` | `4,369` | `1` | `3d9c8b0fd6a4a290af14865a91b8816f0f2404ae043e8190d0f0a82ab823f300` |
| `#063` | [PseudoPrimeLike_Raster.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/Experimental/PseudoPrimeLike_Raster.lean) (`FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster`) | `false` | `114` | `5,928` | `2` | `a06ec4d57c3f626a697f4fa9b37454df4b28a60f94eea4d0ca31b3875d8e14d6` |
| `#064` | [FTDMPulseLocalSet.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean) (`FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet`) | `false` | `520` | `28,822` | `4` | `a8e5ef1bb3030cd46898be12db0d0d0affa7e5158c454a88f1835503f6220965` |
| **Total** | **`16` Stage 5 `.lean` Modules (`12` root + `4` `Experimental/`)** | **`0` `ℝ/ℂ`** | **`2,916`** | **`152,345`** | **`58`** | — |

---

## 3. Pure Kernel `rfl` Reduction Checkpoints (`0` `decide` / `native_decide`)

1. `burauBraidWord (1 : ℤ) [0, 2] [5, -2, 6, -3, 7] = [3, 2, 1, 3, 4]` (`rfl`)
2. `coalesceAt 1 (coalesceAt 1 ([6, 6, 6, 6, 6, 6, 6, 2] : List ℤ)) = [6, 18, 6, 6, 6, 2]` (`rfl`)
3. `burauAtChannel3 (1 : ℤ) 0 [(2, 4, 6), (-1, -2, -3), (3, 5, 7)] = [(1, 2, 3), (1, 2, 3), (2, 3, 4)]` (`rfl`)
4. `(physicalGapLabelOf 96).species14 = .P_C` (`rfl`)
5. `prefixCosetOccupancyTensor 30 2 12 6 2 = 1` (`rfl`)
6. `wOrth 7 21 0 = 6` (`rfl`)
7. `scaledFreqPulse 7 21 = 7` (`rfl`)
8. `bandDecodedIndexedRSC5 12 = { k := 1, j := 1, j0 := 1, ell := 0, c0 := 0, s := 0, B := 1 }` (`rfl`)
9. `ftdmTriadicRankTriple 96 = (1, 1, 1)` (`rfl`)
10. `(decodeExactFTDMSample 6 _ 12).species = .P_SQ` (`rfl`)
11. `decodePseudoFTDMSample 36 = { n := 36, rankA := 2, rankB := 1, pseudoSpecies := .PS_SQ }` (`rfl`)
12. `gatedFreqWaveSampler [2, 3, 5, 7, 11] 29 = true` (`rfl`)
13. `(buildFTDMLocalWindowSet 12 10 25 _).activeChannels.card = 3` (`rfl`)
14. `s72 := decodeFTDMSample 30 72`: `(s72.waveQuot, s72.waveSlot, s72.oscSample, s72.gpfShellPrecursor, s72.chiralBigOmega, s72.species14, s72.pseudo9) = (2, 12, { n := 72, freqR := 1, amplitudeSq := 9, phaseCb := 8 }, 8, 0, .SQ_C, .PS_SQ_C)` (`rfl`)
15. `s96 := decodeFTDMSample 30 96`: `(s96.waveQuot, s96.waveSlot, s96.oscSample, s96.gpfShellPrecursor, s96.chiralBigOmega, s96.species14, s96.pseudo9) = (3, 6, { n := 96, freqR := 3, amplitudeSq := 4, phaseCb := 8 }, 32, 0, .P_C, .PS_P_SQ_C)` (`rfl`)
16. `s55 := decodeFTDMSample 12 55`: `(s55.waveQuot, s55.waveSlot, s55.chiralBigOmega, s55.species14, s55.mod12Rail) = (4, 7, 2, .P_B, some .R7)` (`rfl`)

---

## 4. Complete Kernel `#print axioms` Table (`25` Computable Definitions + `58` Public Theorems)

| # | Declaration (`ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.*`) | Kind | Kernel Axioms |
|---:|:---|:---:|:---|
| `1` | `BurauGapRepresentation.depthBand` | `def` | `{propext}` |
| `2` | `BurauGapRepresentation.reconstructedPulseNumerator` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `3` | `BurauGapRepresentation.burauBraidWord` | `def` | `{propext}` |
| `4` | `BurauPseudoGapRepresentation.burauAtChannel3` | `def` | `{propext}` |
| `5` | `BurauPseudoGapRepresentation.physicalGapLabelOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `6` | `CosetTensorBridge.prefixCosetOccupancyTensor` | `def` | `{propext}` |
| `7` | `TimeDivisionGapMultiplexor.chiLPF` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `8` | `TimeDivisionGapMultiplexor.mkBurauDepthTimeSlot` | `def` | `{propext}` |
| `9` | `OrthogonalFrequencyTDMmultiplexor.wOrth` | `def` | `none` (`[]`) |
| `10` | `PrimeWavePulseFrequencyBridge.scaledFreqPulse` | `def` | `none` (`[]`) |
| `11` | `ExactRSCBridge.bandDecodedIndexedRSC5` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `12` | `PseudoRSCBridge.ftdmTriadicRankTriple` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `13` | `ExactFTDMWaveform.decodeExactFTDMSample` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `14` | `PseudoFTDMWaveform.decodePseudoFTDMSample` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `15` | `FTDMWaveform.buildFTDMWindowDeconstruction` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `16` | `Experimental.PrimePulseWaveSampler.partialChannelSurvivor` | `def` | `none` (`[]`) |
| `17` | `Experimental.PrimePulseWaveSampler.partialFreqWaveSurvivor` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `18` | `Experimental.PrimePulseWaveSampler.gatedFreqWaveSampler` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `19` | `Experimental.PrimeEX_oscilloscope.readOscilloscopeSample` | `def` | `{propext, Quot.sound}` |
| `20` | `Experimental.PrimeEX_oscilloscope.readBandOscilloscopeSample` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `21` | `Experimental.PrimeLike_Raster.primeMod12RasterSlice` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `22` | `FTDMPulseLocalSet.decodeFTDMSample` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `23` | `FTDMPulseLocalSet.buildFTDMLocalWindowSet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `24` | `FTDMPulseLocalSet.FTDMLocalWindowSet.toScopedCarrier` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `25` | `FTDMPulseLocalSet.ScopedFTDMCarrier.filterBy` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `26` | `BurauGapRepresentation.depthBand_mul_of_lt` | `theorem` | `{propext, Quot.sound}` |
| `27` | `BurauGapRepresentation.depthBand_sq` | `theorem` | `{propext, Quot.sound}` |
| `28` | `BurauGapRepresentation.reconstructedPulseNumerator_eq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `29` | `BurauGapRepresentation.complete_depthBand_orthogonal` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `30` | `BurauGapRepresentation.complete_depthBand_sq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `31` | `BurauGapRepresentation.f11_f12_localized_affine_depthBand_gram` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `32` | `BurauGapRepresentation.burauBraidWord_length_and_span_invariant` | `theorem` | `{propext, Quot.sound}` |
| `33` | `BurauGapRepresentation.burauAt_involution_yang_baxter_and_far_comm` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `34` | `BurauGapRepresentation.burau_energy_crossing_coalescence_and_derivative_bridge` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `35` | `BurauGapRepresentation.primorialBurauStage_tower_and_cyclic_energy_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `36` | `BurauGapRepresentation.tdmCarry_chain_and_fibShell_shift` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `37` | `BurauPseudoGapRepresentation.complete_pseudoSquareBandSignal_zero_mean` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `38` | `BurauPseudoGapRepresentation.clipped_depthBand_cross_affine` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `39` | `BurauPseudoGapRepresentation.burauAtChannel3_projections_eq_burauAt` | `theorem` | `{propext}` |
| `40` | `BurauPseudoGapRepresentation.burauAtChannel3_yang_baxter` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `41` | `BurauPseudoGapRepresentation.markedInteriorGapPolynomial_coeff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `42` | `BurauPseudoGapRepresentation.interiorGapDegrees_speciesCount` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `43` | `BurauPseudoGapRepresentation.same_gap_different_species_nonconflation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `44` | `BurauPseudoGapRepresentation.oddPrimeGap_eq_X_sq_mul_compositeRun_comp_sq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `45` | `CosetTensorBridge.distinct_prime_depthBand_complete_orthogonal` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `46` | `CosetTensorBridge.f13_distinct_prime_localized_depthBand_cross` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `47` | `CosetTensorBridge.prefixCosetOccupancyTensor_nested_and_periodic` | `theorem` | `{propext, Quot.sound}` |
| `48` | `CosetTensorBridge.origin_collimation_vs_decollimated_scale_bound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `49` | `TimeDivisionGapMultiplexor.tdm_lpf_zero_crosstalk` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `50` | `TimeDivisionGapMultiplexor.tdm_lpf_sum_eq_one_of_ge_two` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `51` | `TimeDivisionGapMultiplexor.tdm_lpf_composite_sum_le_isqrtExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `52` | `TimeDivisionGapMultiplexor.directedGapPolynomial_eval_one_add_terminal` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `53` | `OrthogonalFrequencyTDMmultiplexor.tdm_fdm_zero_one_anchor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `54` | `OrthogonalFrequencyTDMmultiplexor.tdm_fdm_shear_covariance` | `theorem` | `{propext}` |
| `55` | `OrthogonalFrequencyTDMmultiplexor.depthBand_eq_gated_wOrth` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `56` | `OrthogonalFrequencyTDMmultiplexor.fdm_carrier_frame_identities` | `theorem` | `{propext, Quot.sound}` |
| `57` | `OrthogonalFrequencyTDMmultiplexor.localized_window_parseval_qr_tail_parabola` | `theorem` | `{propext, Quot.sound}` |
| `58` | `PrimeWavePulseFrequencyBridge.scaledFreqPulse_eq_q_mul_bPulse` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `59` | `PrimeWavePulseFrequencyBridge.zero_scaledFreqPulse_le_sqrt_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `60` | `ExactRSCBridge.bandDecodedDepth_eq_eDepthExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `61` | `ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `62` | `ExactRSCBridge.bandDecodedSpeciesBurauGaps_eq_canonical` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `63` | `PseudoRSCBridge.ftdmTriadicRankTriple_recovers_modelA_and_modelB` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `64` | `ExactFTDMWaveform.exactFTDMSample_prime_iff_zero_freq_pulses` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `65` | `ExactFTDMWaveform.decodeExactFTDMSample_sound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `66` | `PseudoFTDMWaveform.pseudoFTDMSample_chain2_bounded_by_lucasCap` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `67` | `PseudoFTDMWaveform.decodePseudoFTDMSample_sound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `68` | `FTDMWaveform.ftdmWindowDeconstruction_exact_partition` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `69` | `FTDMWaveform.ofm_three_regime_lighthouse_species_bridge` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `70` | `Experimental.PrimePulseWaveSampler.partialChannelSurvivor_antitone_append` | `theorem` | `{propext}` |
| `71` | `Experimental.PrimePulseWaveSampler.partialChannelSurvivor_sound_for_primes` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `72` | `Experimental.PrimePulseWaveSampler.partialChannelSurvivor_eq_partialFreqWaveSurvivor` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `73` | `Experimental.PrimePulseWaveSampler.gatedFreqWaveSampler_iff_unifiedPrime_and_PA` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `74` | `Experimental.PrimeEX_oscilloscope.oscilloscopeTraceAt_complete_eq_n` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `75` | `Experimental.PrimeEX_oscilloscope.oscilloscopeTraceAt_dvd_n` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `76` | `Experimental.PrimeEX_oscilloscope.readBandOscilloscopeSample_eq_native_and_reconstruct` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `77` | `Experimental.PrimeLike_Raster.primeMod12Raster_four_rail_union_eq_primes_in_waves` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `78` | `Experimental.PseudoPrimeLike_Raster.rough_chain2_pseudoSquare_confined_to_rail_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `79` | `Experimental.PseudoPrimeLike_Raster.pseudoSquareMod12Raster_empty_on_rails_5_7_11` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `80` | `FTDMPulseLocalSet.composite_unitYV4_mem_window_channels` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `81` | `FTDMPulseLocalSet.decodeFTDMSample_reconstruct_and_rsc_sound` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `82` | `FTDMPulseLocalSet.mkFTDMLocalWindowSet` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `83` | `FTDMPulseLocalSet.scopedFTDMCarrier_filterBy_and_gap_conservation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
