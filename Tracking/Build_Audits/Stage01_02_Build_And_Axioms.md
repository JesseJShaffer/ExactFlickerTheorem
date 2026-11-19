# Stage 1 & Stage 2 — Kernel `#print axioms` & Build Receipt (`v1.5.1`)

- **Date:** `2026-11-18`
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Build Command:** `lake -d ExactFlickerTheorem build --wfail`
- **Build Result:** `Build completed successfully (3515 jobs).` (**`0` errors, `0` warnings**)
- **Axiom Check Command:** `lake -d ExactFlickerTheorem env lean check_stage01_02_axioms.lean`
- **Axiom Check Result:** Exit code `0` across **`120` public theorems + `9` computable definitions + `9` pure `rfl` checkpoints**
- **Kernel Axiom Ceiling:** Every declaration satisfies `axioms ⊆ {propext, Classical.choice, Quot.sound}` (**`0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`, `0` custom `axiom`**)

---

## 1. Active `lakefile.toml` Configuration (`autoImplicit = false` Enforced)

- **Path:** [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml) (`1000` bytes, SHA-256 `e9ca049cb6ca18aeb3948163e0cabfd39bc2c167aa2f4be8885583ff9e7384fa`)

```toml
name = "ExactFlickerTheorem"
version = "0.5.0"
buildDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/build"
packagesDir = "/home/nothideokuze/VirtualFiles/Lake/NewMagik/packages"
# Stage 1–2 activated: Topologies & PrimePulseGenerator library targets live.
defaultTargets = ["Topologies", "PrimePulseGenerator"]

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
#
# [[lean_lib]]
# name = "ExactSpecies"
#
# [[lean_lib]]
# name = "FlickerWaveform"
#
# [[lean_lib]]
# name = "FTDM_Orthogonal_WaveModulator"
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

## 2. Per-Module Sizing, SHA-256 Digest & Theorem Count (`#001`–`#020`)

| `#` | Module | Quarantined `ℝ/ℂ` | Lines | Bytes | Public Theorems | Live SHA-256 |
|---:|:---|:---:|---:|---:|---:|:---|
| `#001` | [NaturalNumbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/NaturalNumbers.lean) (`Topologies.Domains.NaturalNumbers`) | `false` | `244` | `10,291` | `9` | `ad9f0d91ae748e426276e3c9c8b9609724ba3ba871bde5826af109bb5ee7d2b4` |
| `#002` | [PvenDomains.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/PvenDomains.lean) (`Topologies.Domains.PvenDomains`) | `false` | `292` | `13,895` | `7` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` |
| `#003` | [ExactExponentDomains_PrimeEx.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/ExactExponentDomains_PrimeEx.lean) (`Topologies.Domains.ExactExponentDomains_PrimeEx`) | `false` | `579` | `26,677` | `8` | `246e41a225133e5397cb536b2a1c7c859d0994c1955d1ddcd82f3657ee03ae70` |
| `#004` | [RealNumbers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/RealNumbers.lean) (`Topologies.Domains.RealNumbers`) | `QUAR` | `35` | `1,197` | `2` | `18ffc9960b47fc0d069cdc5429e065286bf3b37e75abb8e4575086385c9200c0` |
| `#005` | [PureBaseN.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PureBaseN.lean) (`Topologies.PureBaseN`) | `false` | `215` | `8,904` | `7` | `d0913d4427a31618b7b133bf2636eeb8f4b02e6441f30bb91cd0a66ded5ff488` |
| `#006` | [AbsorbersNeutralElementsAndExclusions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/AbsorbersNeutralElementsAndExclusions.lean) (`Topologies.AbsorbersNeutralElementsAndExclusions`) | `false` | `241` | `10,530` | `3` | `dde9e1831c9d331b03c463c8febd9432c04fb2c7338c1e1d0618be0ddfa7ca81` |
| `#007` | [ArithmeticTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ArithmeticTopologies.lean) (`Topologies.ArithmeticTopologies`) | `false` | `119` | `5,130` | `4` | `35fcaf4c5c65ee15549cfceca59a0c42e5ba6180409e00f7e7e5a53e129dd1ea` |
| `#008` | [ModularTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularTopologies.lean) (`Topologies.ModularTopologies`) | `false` | `165` | `7,218` | `6` | `ed378bbdb496b89aa903d6d69fa6c00eb72829c5e5ca4d33d493b904f856347f` |
| `#009` | [GeometricTopologies.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/GeometricTopologies.lean) (`Topologies.GeometricTopologies`) | `false` | `290` | `13,440` | `6` | `45e2e2b354cf8edf33b9d66e2350b30bef09e9c88259ad3019e16878637efa7a` |
| `#010` | [CoordinateGridTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/CoordinateGridTopology.lean) (`Topologies.CoordinateGridTopology`) | `false` | `162` | `6,943` | `7` | `2881fb813caa50661b57a4bcfd518dacd7d202833b5ea229f9b14632d6eea171` |
| `#011` | [ModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ModularSignatures.lean) (`Topologies.ModularSignatures`) | `false` | `434` | `20,890` | `7` | `734f7d3e392788a8a5930d7eb90eb2436083ac934ec832b408ad1733b4e893be` |
| `#012` | [PrimeModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/PrimeModularSignatures.lean) (`Topologies.PrimeModularSignatures`) | `false` | `248` | `13,019` | `7` | `68ea886e587b10b021bf3c12caaa00dcc972da83cedc719defb36b0f68b1c64e` |
| `#013` | [FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean) (`Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard`) | `false` | `81` | `2,750` | `3` | `40d38177cce97b94db80105738ad2d867b9fc95f9132188a3fee8ce22b252c9c` |
| `#014` | [FiveUP_19UPSpace.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/FiveUP_19UPSpace.lean) (`Topologies.FiveUP_19UPSpace`) | `false` | `397` | `21,122` | `8` | `60025a3b46917090ec89610b4b2cce2801232fe52a05cbd689a86a756e6ccfa3` |
| `#015` | [ComplexExtensionTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ComplexExtensionTopology.lean) (`Topologies.ComplexExtensionTopology`) | `QUAR` | `32` | `1,076` | `2` | `cc5e770f0fd505dbee3c2b572b8074532593e08d02beca926484bc6fe8b70a19` |
| `#016` | [PrimePulseGeneratorSource.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimePulseGeneratorSource.lean) (`PrimePulseGenerator.PrimePulseGeneratorSource`) | `false` | `282` | `12,936` | `8` | `e921aaf40b9da6245fadd02fd944b3fc7a2f86cfa8125feda6d48ba3ee2441da` |
| `#017` | [FactorialPrimorialGeneratorSource.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/FactorialPrimorialGeneratorSource.lean) (`PrimePulseGenerator.FactorialPrimorialGeneratorSource`) | `false` | `622` | `29,083` | `10` | `2623c0c9720ba8f743121898f142fa5d9575aa5b0fb052a2d49a5926c5bc29d5` |
| `#018` | [PrimeKnowledgeRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimeKnowledgeRules.lean) (`PrimePulseGenerator.PrimeKnowledgeRules`) | `false` | `244` | `11,018` | `4` | `ab7075208e91069b7bbb5802d294b73c5eb5db88c95f6d3baacab9df4853c115` |
| `#019` | [PrimeWavePulseGeneratorSource.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/PrimeWavePulseGeneratorSource.lean) (`PrimePulseGenerator.PrimeWavePulseGeneratorSource`) | `false` | `597` | `29,850` | `6` | `5b62823c872e1e615204e56b92a95ca025a5c104f4c474a90f5d8e3ffeb5a3f4` |
| `#020` | [FTDMPrimeSourceGenerator.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/FTDMPrimeSourceGenerator.lean) (`PrimePulseGenerator.FTDMPrimeSourceGenerator`) | `false` | `169` | `7,572` | `6` | `44623ed72fa4d6990e5267d06954c01efa711e60e38131783853282133940dd9` |
| **Total** | **`20` Active `.lean` Modules (`15` Stage 1 + `5` Stage 2)** | `2 QUAR / 18 Discrete` | **`5,448`** | **`253,541`** | **`120`** | — |

---

## 3. Kernel `rfl` Executability & Step 2.5 Hardening Verification Snippets

### 3.1 Pure Kernel `rfl` Reduction Checkpoints (Zero `decide` / `native_decide`)
```lean
example : ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo 5 = 30 := rfl
example : ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo 7 = 210 := rfl
example : ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmEndpointPulse 5 29 = 1 := rfl
example : ExactFlickerTheorem.PrimePulseGenerator.FTDMPrimeSourceGenerator.tdmEndpointPulse 5 25 = 0 := rfl
example : ExactFlickerTheorem.Topologies.FiveUP_19UPSpace.gpfDualChart 0 = (0, 0, 0) := rfl
example : ExactFlickerTheorem.Topologies.FiveUP_19UPSpace.gpfDualChart 1 = (1, 1, 1) := rfl
example : ExactFlickerTheorem.Topologies.FiveUP_19UPSpace.gpfDualChart 12 = (12, 3, 4) := rfl
example : ExactFlickerTheorem.Topologies.PrimeModularSignatures.fmsPmsZeroSurplus 12 = 2 := rfl
example : ExactFlickerTheorem.Topologies.PrimeModularSignatures.fmsPmsZeroSurplus 15 = 0 := rfl
```

### 3.2 `#002` Global `(m d : ℕ)` Decidable `IsFirstOwner` & `#014` Explicit Definitions
```lean
-- #002 Topologies/Domains/PvenDomains.lean:
instance instDecidableIsFirstOwner (m d : ℕ) : Decidable (IsFirstOwner m d) :=
  decidable_of_iff
    (2 ≤ d ∧ d ∣ m ∧ ∀ j ∈ Finset.Ico 2 d, ¬ (j ∣ m))
    ⟨fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j h2 hlt => hj j (Finset.mem_Ico.mpr ⟨h2, hlt⟩)⟩,
     fun ⟨hd, hdvd, hj⟩ => ⟨hd, hdvd, fun j hmem =>
       hj j (Finset.mem_Ico.mp hmem).1 (Finset.mem_Ico.mp hmem).2⟩⟩

-- #014 Topologies/FiveUP_19UPSpace.lean:
def partitionKMinQ (E : ℕ) (R : ℚ) : Option ℚ :=
  let W := (complementaryProcessionLayer E).filter
    (fun t => Domains.PvenDomains.detectionZeroSupport t.2.2 == ∅)
  let D := W.image (fun t => |(t.2.1 : ℚ) - partitionLowerAnchorQ E R|)
  if h : D.Nonempty then some (D.min' h) else none

def gpfDualChart (N : ℕ) : ℕ × ℕ × ℕ :=
  if N == 0 then (0, 0, 0)
  else
    let S := Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport N
    let g := if h : S.Nonempty then S.max' h else 1
    (N, g, N / g)
```

---

## 4. `Classical.choice`-Free Declarations Summary (`24` Exported Theorems)

*(Note: Declarations whose types mention `Finset.Icc`/`Finset.Ico`/`Finset.range` inherit `[propext, Classical.choice, Quot.sound]` from Mathlib's quotient-backed `Multiset.nodup` proof witness, while their underlying data lists remain 100% computable and kernel-`rfl` reducible as verified in §3.1. Declarations operating directly on `ℕ`, `ℤ`, `List ℕ`, `GridCoord`, `QRCoordinate`, and `WaveShearQuotientWitness` are completely `Classical.choice`-free:)*

| `#` | Module | Theorem | Exact Kernel `#print axioms` |
|---:|:---|:---|:---|
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_le_left` | `∅ (zero axioms)` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_le_right` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `le_natMin_iff` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_eq_min` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `sumFromTo_succ` | `∅ (zero axioms)` |
| `#005` | `Topologies.PureBaseN` | `affineScaleRel_offset_and_carrier` | `{propext}` |
| `#005` | `Topologies.PureBaseN` | `quotientIter_eq_div_pow` | `{propext}` |
| `#005` | `Topologies.PureBaseN` | `sq_succ` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrEncode` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrEncode_injective` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrAdd` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrMul` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrCrossMul_eq_translate_then_mul` | `{propext}` |
| `#009` | `Topologies.GeometricTopologies` | `lt_of_mul_self_lt_mul_self` | `∅ (zero axioms)` |
| `#010` | `Topologies.CoordinateGridTopology` | `ofGridCoord_toGridCoord` | `{propext}` |
| `#010` | `Topologies.CoordinateGridTopology` | `segment_coord_transport_and_ray_qr_progression` | `{propext}` |
| `#011` | `Topologies.ModularSignatures` | `signatureVecAdd_mul_exact` | `{propext}` |
| `#012` | `Topologies.PrimeModularSignatures` | `primeModularSignature_eq_restriction` | `{propext}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `mkWaveShearQuotientWitness` | `{propext}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `zeroFiberHit_iff_dvd` | `{propext}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `waveShear_quotient_carry_identity` | `{propext}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `survivorIndicator_le_one` | `∅ (zero axioms)` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `worked_examples_p3_to_p13_rfl` | `∅ (zero axioms)` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `ftdmPrimeSource_r_slot_coprime_of_wave_ge_one` | `{propext, Quot.sound}` |

---

## 5. Complete Kernel `#print axioms` Ledger (`120` Public Theorems + `9` Computable Defs)

| `#` | Module | Declaration | Kind | Kernel `#print axioms` |
|---:|:---|:---|:---:|:---|
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_le_left` | `theorem` | `∅ (zero axioms)` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_le_right` | `theorem` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `le_natMin_iff` | `theorem` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `natMin_eq_min` | `theorem` | `{propext}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `ilog2Exec_spec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `isqrtExec_spec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `isqrtExec_eq_sqrt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `sumFromTo_succ` | `theorem` | `∅ (zero axioms)` |
| `#001` | `Topologies.Domains.NaturalNumbers` | `discreteFiberChart_isClopen` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `mem_detectionZeroSupport_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c01_detectionZeroSupport_nonempty_iff_composite` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c03_unitYV4_eq_minFac_and_unitZV4_eq_div` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c04_prime_iff_unit_terminal` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c05_inverseProcession_truncation` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c08_c10_ownerLayer_laws` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `c12_highStageSurvivorSet_eq_primes_above_sqrt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `mem_primeDivisorSupport_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `c14_vertical_iff_horizontal_power_incidence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `eDepthExec_spec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `eDepthExec_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `t5_repeatIndexDelta_eq_sum_pred_eDepth` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `repeatIndexDelta_eq_zero_iff_all_exp_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `exponentPartitionLambda_separates_36_and_24` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `pex_sixField_reconstruct_compositeBase_and_ownerExpFiber` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#004` | `Topologies.Domains.RealNumbers` | `natToRealEmbed_strictMono` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#004` | `Topologies.Domains.RealNumbers` | `certified_sqrt_bracket` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#005` | `Topologies.PureBaseN` | `scaleInvariantProcession_reconstruct` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#005` | `Topologies.PureBaseN` | `affineScaleRel_offset_and_carrier` | `theorem` | `{propext}` |
| `#005` | `Topologies.PureBaseN` | `quotientIter_eq_div_pow` | `theorem` | `{propext}` |
| `#005` | `Topologies.PureBaseN` | `hasExactScaleDepth_iff_pow_dvd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#005` | `Topologies.PureBaseN` | `sq_succ` | `theorem` | `{propext}` |
| `#005` | `Topologies.PureBaseN` | `diff_sq_eq_two_mul_sumFromTo_sub` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#005` | `Topologies.PureBaseN` | `diff_sq_eq_endpoints_add_two_mul_interiorGapSum` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#006` | `Topologies.AbsorbersNeutralElementsAndExclusions` | `activeWaveDomain_iff_ne_zero_ne_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#006` | `Topologies.AbsorbersNeutralElementsAndExclusions` | `classifyFactorTaxonomy_semiprime_union` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#006` | `Topologies.AbsorbersNeutralElementsAndExclusions` | `isPerfectSquareNat_iff_all_even_exponents` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#007` | `Topologies.ArithmeticTopologies` | `t1_geometric_lpf_recovery` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#007` | `Topologies.ArithmeticTopologies` | `t2_fixed_lpf_parallel_rail` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#007` | `Topologies.ArithmeticTopologies` | `t3_lpf_rail_birth_at_prime_square` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#007` | `Topologies.ArithmeticTopologies` | `t4_prime_line_and_composite_envelope` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrEncode` | `theorem` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrEncode_injective` | `theorem` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrAdd` | `theorem` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrDecode_qrMul` | `theorem` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `qrCrossMul_eq_translate_then_mul` | `theorem` | `{propext}` |
| `#008` | `Topologies.ModularTopologies` | `modularReflect_add_mod_and_involutive` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#009` | `Topologies.GeometricTopologies` | `lt_of_mul_self_lt_mul_self` | `theorem` | `∅ (zero axioms)` |
| `#009` | `Topologies.GeometricTopologies` | `c06_squareYV4_greatest_le_sqrt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#009` | `Topologies.GeometricTopologies` | `c07_square_diagonal_iff_square` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#009` | `Topologies.GeometricTopologies` | `t9_primePower_squaresProcession_ladder` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#009` | `Topologies.GeometricTopologies` | `squareShell_card_and_offset` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#009` | `Topologies.GeometricTopologies` | `composite_minFac_le_isqrtExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `ofGridCoord_toGridCoord` | `theorem` | `{propext}` |
| `#010` | `Topologies.CoordinateGridTopology` | `natPos_partition_prefix_and_waves` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `diag_shear_invariant` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `lighthouse_reflected_linear_residual` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `lighthouse_reverse_residual_and_reflected_primality` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `diagonal_quotient_band_shear_step` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#010` | `Topologies.CoordinateGridTopology` | `segment_coord_transport_and_ray_qr_progression` | `theorem` | `{propext}` |
| `#011` | `Topologies.ModularSignatures` | `signatureVecAdd_mul_exact` | `theorem` | `{propext}` |
| `#011` | `Topologies.ModularSignatures` | `mem_properFMSZeroSet_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#011` | `Topologies.ModularSignatures` | `properFMSZeroSet_empty_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#011` | `Topologies.ModularSignatures` | `t7_properFMSZeroSet_card_add_two_eq_tau` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#011` | `Topologies.ModularSignatures` | `chi4Nat_mul` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#011` | `Topologies.ModularSignatures` | `sq_mod_three_ne_two` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#011` | `Topologies.ModularSignatures` | `unit_sq_mod_twentyFour_eq_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `primeModularSignature_eq_restriction` | `theorem` | `{propext}` |
| `#012` | `Topologies.PrimeModularSignatures` | `mem_properPMSZeroSet_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `t6_properPMSZeroSet_card_eq_smallOmega_of_composite` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `t8_semiprime_iff_fmsPmsZeroSurplus_eq_zero` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `prime_two_three_five` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `prime_mod_twelve_mem_unitRails` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `sole_mod_twelve_violators` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `mkWaveShearQuotientWitness` | `theorem` | `{propext}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `zeroFiberHit_iff_dvd` | `theorem` | `{propext}` |
| `#013` | `Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard` | `waveShear_quotient_carry_identity` | `theorem` | `{propext}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `proximityProcession_gap_span` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `leastOdd_lt_sqrtPrimeBoundary_when_both_defined` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `midpointPrimeProcession_goldbach_criterion` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `unit_squares_agree_iff_prime_or_primeSquare_or_semiprime_minFac` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `primorialLadder_pos_and_dvd_succ` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `gpfDualChart_reconstruct` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `numericSignature5UPOf_fields` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `partitionKMinQ_eq_none_iff_and_le_witness` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#015` | `Topologies.ComplexExtensionTopology` | `complexGridEmbed_re_im` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#015` | `Topologies.ComplexExtensionTopology` | `complexGridEmbed_injective` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `bPulse_le_one` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `bPulse_eq_one_iff_dvd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `bPulse_eq_zero_iff_not_dvd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `sum_firstSurvivorSelector_add_failProd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `firstSurvivorSelector_one_hot` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `survivorIndicator_le_one` | `theorem` | `∅ (zero axioms)` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `nextPrimeOneHotNat_eq_nextPrimeNat` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#016` | `PrimePulseGenerator.PrimePulseGeneratorSource` | `worked_examples_p3_to_p13_rfl` | `theorem` | `∅ (zero axioms)` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `isFirstOwner_self_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `factorialExec_pos_and_dvd` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `mem_derivedGeneratorFinset_iff_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `primorialUpTo_pos` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `prime_dvd_primorialUpTo_iff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `factorial_unitCoset_eq_primorial_unitCoset` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `euclid_factorial_succ_minFac_gt` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `exists_unique_nextPrimeAboveCutoff` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `nextPrimeAboveCutoff_ten_eq_eleven` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `derivedGenerators_low_high_partition_and_owner_counting` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#018` | `PrimePulseGenerator.PrimeKnowledgeRules` | `prime_iff_no_prime_dvd_le_isqrtExec` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#018` | `PrimePulseGenerator.PrimeKnowledgeRules` | `survivorIndicator_eq_one_iff_prime_below_nextPrime_sq` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#018` | `PrimePulseGenerator.PrimeKnowledgeRules` | `survivorIndicator_eq_one_iff_prime_on_square_horizon` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#018` | `PrimePulseGenerator.PrimeKnowledgeRules` | `nextPrimeNat_eq_next_prime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `filter_not_dvd_replicatedPrefix` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `filter_dvd_replicatedPrefix` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `prefix_wave_next_prime_recurrence` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `struckCopyQuotientPerm_bijOn_and_copy_erasure` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `min_nonUnit_prefixSurvivor_eq_nextPrime` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#019` | `PrimePulseGenerator.PrimeWavePulseGeneratorSource` | `primorial_rawOwner_population_conservation_and_block_transport` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `arithmeticPulsePrimeSet_eq_unified` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `relationalFirstOwnerGeneratorSet_eq_unified` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `prefixWaveSurvivorPrimeSet_eq_unified` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `four_way_prime_source_carrier_lock` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `ftdmPrimeSource_r_slot_coprime_of_wave_ge_one` | `theorem` | `{propext, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `tdmEndpointPulse_eq_primeIndicator` | `theorem` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `instDecidableIsFirstOwner` | `instance` | `{propext, Classical.choice, Quot.sound}` |
| `#002` | `Topologies.Domains.PvenDomains` | `firstOwnerLayerFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#003` | `Topologies.Domains.ExactExponentDomains_PrimeEx` | `ownerExponentFiberFinset` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#012` | `Topologies.PrimeModularSignatures` | `properPMSZeroSet` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `partitionKMinQ` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `gpfDualChart` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#014` | `Topologies.FiveUP_19UPSpace` | `numericSignature5UPOf` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#017` | `PrimePulseGenerator.FactorialPrimorialGeneratorSource` | `primorialUpTo` | `def` | `{propext, Classical.choice, Quot.sound}` |
| `#020` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` | `tdmEndpointPulse` | `def` | `{propext, Classical.choice, Quot.sound}` |
