# Run 8.1 Manifest — Worker 2 (`R8.1-W2`): Goldbach Pure `PA-PA` OMC 6-Cardinality Conservation, Disjoint `#067`/`#068`, `F37`, One-Arm Ratchet & `#043`/`#025` Exact Flicker

**Manifest Timestamp:** `2026-11-30T15:30:00Z`  
**Owner:** Worker `R8.1-W2`  
**Target Lab Folder:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_1_EFT_Native_Refit_Lab/`  
**Owned Files (Strictly 4 Files):**
1. `MANIFEST_R8_1_W2.md` (this file)
2. `probe_r8_1_w2_goldbach_omc_f37_ratchet.py`
3. `receipt_r8_1_w2.json`
4. `findings_r8_1_w2.md`

---

## 1. Read-Only Canonical Lean 4.36 Reference Map

All mathematical definitions, conservation laws, and witnesses in `probe_r8_1_w2_goldbach_omc_f37_ratchet.py` map directly to the following read-only canonical Lean modules (inspected prior to coding; zero `.lean` files modified, zero `lake`/`lean` invocations):

| EFT Kernel Module / Spec ID | Exact Lean Definitions & Theorems Inspected | Python Native Mapping in `probe_r8_1_w2` |
|---|---|---|
| `#010` `Topologies/CoordinateGridTopology.lean` | `GridCoord A`, `toGridCoord`, `ofGridCoord`, `prefixGridFinset`, `waveGridFinset` | `to_grid_coord(720, n) -> (t_wave, r_slot)`, `of_grid_coord(720, t, r) = 720 * t + r` |
| `#013` `Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean` | `WaveShearQuotientWitness` (`A * t_wave + r_slot = d * u_cof + rem`), `isZeroFiberHit` | `verify_wave_shear_witness(720, t_wave, r_slot, d, u_cof, rem)` executed on every composite obstruction across the full carrier (`wave_shear_live_carrier_checks`) |
| `#020` `PrimePulseGenerator/FTDMPrimeSourceGenerator.lean` & `#016` | `bPulse`, `tdmSquareOnsetFactor`, `tdmEndpointPulse`, `UnifiedPrimeCarrier`, `FTDMPrimeSource` | `b_pulse(q, x) = x // q - (x - 1) // q`, `tdm_square_onset_factor`, `tdm_endpoint_pulse`, Wave-0 (`[0, 720)`) $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER propagation (`A = 720`, Square Cutoff `q^2 <= x`) |
| `#067` `Operations/OMC/OMC5iBER_Definition.lean` & `Goldbach/Research/PairedContinuation/FactorialCosetOMCRatchet.lean` | `omcLowerPrimes`, `omcUpperPrimes`, `omcWitnessPA`, `omcMissSet`, `omcCCSet`, `omc_six_cardinality_conservation`, `lpfOwnerSlice`, `disjoint_lpf_owner_partition`, `omcChiralSignedCount`, `omc_chiral_mod4_split` | Exact 6-cardinality tuple `(|W_win|, |P_low|, |P_up|, |A_miss|, |CC|, W(E))` + chiral mod-4 split `(W_1, W_3)` on both `subHalfLowerPrimeRadii` (`[M//2 + 1, M - 1]`) and full odd carrier (`[3, M - 1]`); disjoint `H_q^{LPF}(E)` partition |
| `#068` `Operations/OMC/QuotientWaveShearCRT.lean` | `gpfMaxSupport`, `quotientShearCofactor`, `quotientShearUpperFiber`, `obstructed_card_eq_quotientShear_sum_zero_slack` | Top-down `QS_m(E)` fiber partition (`m = (E - a) // gpf(E - a)`), zero-slack sum verification `sum_m |QS_m(E)| == |A_miss|`, and `GPF > isqrt(E)` fiber breakdown |
| `#107` `Goldbach/SemiprimeWitness.lean` | `UpperCompositeFactorWitness`, `R_1`, `R_2`, `R_3`, `semiprime_plus_higherOmega_lt_supply_yields_goldbach` | Mapping `(R_1, R_2, R_3)` onto `P_low` and cross-tabulating `R_2` (`Omega = 2`) vs. `R_3` (`Omega >= 3`) inside disjoint `H_q^{LPF}` (`q <= 13` vs. `q > 13`) and `QS_m` |
| `F37` `Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean` | `EvenMod12Subfamily` (`E00..E10`), `ReflectedWaveAddress`, `lowerWavePhase`, `targetPhaseShift`, `upperWavePhaseInverted`, `upperWavePhase_eq_lower_add_targetShift`, `waveClockHitCountNat`, `upperWaveHitCount_eq_waveClockHitCountNat` | Manual binary exponentiation modular inverse (`phi(T) - 1`, zero 3-arg `pow` and zero Euclidean loop) verifying `beta^+ == (beta^- + Delta_{q,e}(E)) mod T` and `O(1)` `waveClockHitCountNat` against direct upper-arm `q^e`-hits |
| `Goldbach/Research/ForwardBitmapStepping.lean:215–262` & `FactorialCosetOMCRatchet.lean:487–550` | `middleIndices P = [P//8, 3*P//8]`, `forwardBitmapBit`, `replayed_middle`, `midpoint_repeating_middle_overlap_and_growth` | Verbatim bitmap retention `1 - Delta/(2H)` across consecutive prime-anchor resets up to `P <= 720`, plus `W(E)` partition across Repeating Middle (`[M//2 + 1, M - 1]` / `[H//4, 3*H//4]`) vs. Extremis sliver (`[3, M//2]`) and factorial Extremis banks |
| `A.9` / `A.10` `FactorialCosetOMCRatchet.lean:555–682` & `Goldbach_Unconditional_Theory_Tracker.md` | `properUpperShadowMult`, `voidPolyConstCoeff_eq_pa_pa`, `square_shell_linear_collapse`, `Phi_E^{Sh}(u_-, u_+; z; eta)`, `E -> E + 2` zero-persistence stepping | Mirrored OMC Void-Cardinality Polynomial `F_{P_E}^{OMC}(u, x, y; eta)` (`[u^0] == W(E)` + gap-interior check + `#128` square-shell linear collapse), Combined Shadow Band `Phi_E^{Sh}` with `E -> E + 2` zero-persistence stepping (`Supp_E^+(a)` disjoint from `Supp_{E+2}^+(a)`), and `#025`/`#027` Formula Set I |
| `#025`/`#027` `ExactSpecies/ExactSpecies_canonicalDefinitions.lean` & `ExactSpecies/RSC_canonicalDefinitions.lean` | `ExactSpecies14`, `classify5Tuple`, `indexedRSC5Of` (`B = sum sqExp`), `mkGlobalExactSpeciesFormulas` (`H_P..H_PQC -> D_PA..D_PSQC`), `master_fourteen_species_partition_and_HP_HQ_decoupling` | Exact `ExactSpecies14` classification of all `E - p` across `P_low` + exact `Fraction` Formula Set I evaluation verifying `1 + sum D == H_PQC` and comparing Euler-product predictions against empirical `ExactSpecies14` counts |

---

## 2. Read-Only Run 8 Baseline Ingestion & `NFF-LAW-1`–`NFF-LAW-2c` Compliance

- **Read-Only Baseline Source:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/receipt_r8_t3.json` (and `RESEARCH_LOG.md`), read purely to extract Run 8's inflated `S_1 / |P_low|` union-bound ratios (`0.62620..1.90316`, exceeding `1` on `11/12` targets) and verify exact `|P_low|` alignment (`1493..10645`) without computing any banned harmonic union sum in Run 8.1 Python code.
- **Strict `NFF-LAW-2c` Engineering:**
  - Wave-0 (`[0, 720)`) $\to$ Wave-$t$ (`0 <= t <= 720`) RASTER propagation stored as composite wave-slot dictionaries `wave_composites[t_wave][r_slot] = (q, u_cof, rem)` rather than a flat `[0..max_n]` table.
  - Zero Euclidean loops, zero 3-argument `pow`, zero Eratosthenes slicing, zero external symbolic number-theory shortcuts, zero textbook sieve proxies, zero shifted-denominator parseval formulas, and zero comma-separated tabular file outputs.
  - Two-pass AST + regex self-audit over all 4 owned files in `research/Run8_1_EFT_Native_Refit_Lab/` (`total_forbidden_hits == 0`).
