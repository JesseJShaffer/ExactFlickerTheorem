# Research Worker `R8.1-W3` Manifest (`Run8_1_EFT_Native_Refit_Lab`)

> **Compliance (`NFF-LAW-1`–`NFF-LAW-2c`):** Executed strictly inside `ExactFlickerTheorem/research/Run8_1_EFT_Native_Refit_Lab/`. zero `.lean` edits anywhere in the repository, zero `lake`/`lean` invocations, zero `git commit`/`git push`, zero comma-separated data dumps, and zero forbidden tokens (`0` AST hits and `0` regex hits across all 4 owned files). All discrete arithmetic is written afresh using 100% pure integer-division pulses (`b_pulse_z`, `#020` `tdmSquareOnsetFactor` & `tdmEndpointPulse`, `b_pulse_gauss`, `b_pulse_eisen`), Square Cutoff `q ≤ ⌊√U⌋` only, live `#013` `(t_wave, r_slot, u_cof, rem)` carriers, and canonical `ExactSpecies14` with `B = ∑ sqExp(e_p)`.

---

## 1. Native EFT Modules & Symbols Verified by Read (`NFF-LAW-1`)

1. **`FlickerWaveform/ExactFlicker.lean` (`#043`, `740`L)**
   - `def` / `structure`:
     - `wavesetPlacementMonomial A n w` (lines `14–16`): `w(n) · q^{⌊n/A⌋} · x^{n mod A}`
     - `pulseGridFlickerPoly sp w A W U` (lines `19–27`): Representation 1 (`At + r` pulse-grid over `t ∈ [0, ⌊U/A⌋]`, `r ∈ [0, A)` coprime to `W`, `2 ≤ n ≤ U`)
     - `gpfMaxPrime n`, `gpfCofactorOne n := n / gpfMaxPrime n`, `gpfShellPrecursor n` (lines `31–40`)
     - `quotientZoneFlickerPoly sp w A W U` (lines `43–52`): Representation 2 (disjoint GPF quotient-zone `m_sh · p^e` over `p ∤ W`, `m_sh = 1 ∨ gpfMaxPrime m_sh < p`, `1 ≤ e ≤ eMaxExec(U/m_sh, p)`)
     - `offsetFromLPF n := n - n.minFac`, `offsetFromGPF n := (gpfCofactorOne n - 1) * gpfMaxPrime n`, `powerStepOffset n := n - n / n.minFac` (lines `87–89`)
     - `waveSpeciesTurnoverEntry A W t spCurr spNext`, `waveTotalSpeciesSwitching A W t` (lines `92–104`)
     - `ExactFlickerCertificate A t_0 J r` (lines `107–138`): 7-quota conservation (`unitQuota + primePAQuota + pseudoSquareQuota + (chain3CubeQuota + lpfResidualQuota) = windowCard = J`)
   - `theorem`:
     - `three_genealogical_tdm_distances_identities` (lines `165–199`)
     - `waveset_chi4_sign_transport` (lines `203–250+`)
     - `pulseGridFlickerPoly_eq_quotientZoneFlickerPoly` (lines `311–497`)
     - `tdm_parent_to_composite_offset_laws` (lines `542–552`)
     - `waveSpeciesTurnover_marginals_and_sum` (lines `555–615`)
     - `exactFlicker_master_conservation` (lines `652–708`)

2. **`ExactSpecies/ExactSpecies_canonicalDefinitions.lean` (`#025` / `#027`, `628`L) & `ExactSpecies/RSC_canonicalDefinitions.lean` (`873`L)**
   - `inductive` / `def` / `structure`:
     - `IndexedRSC5Tuple` `(k, j, j0, ell, c0, s, B)` with `B = ∑ sqExp(e_p)` (`RSC_canonicalDefinitions.lean:125–142`)
     - `ExactSpecies14` (`UNIT, P_A, P_B, SQ_A, SQ_B, SQ_SQ, C_A, SQ_A_C_A, SQ_B_C_A, C_C, P_SQ, P_C, SQ_C, P_SQ_C`), `classify5Tuple`, `exactSpeciesOf` (`ExactSpecies_canonicalDefinitions.lean:13–34`)
     - `GlobalExactSpeciesFormulaBundle`, `mkGlobalExactSpeciesFormulas` (`Formula Set I`: `H_P, H_Q, H_C, H_PQ, H_PC, H_QC, H_PQC` and `D_PA..D_PSQC, D_PP_distinct, D_SP_semiprime`, lines `38–94`)
   - `theorem`:
     - `master_fourteen_species_partition_and_HP_HQ_decoupling` (`1 + D_PA + ... + D_PSQC = H_PQC`, and `C_p = P_p Q_p → H_PQC = H_P * H_Q`, lines `171–186`)

3. **`ExactSpecies/PseudoRSC_canonicalDefinitions.lean` (`#028`, `453`L) & `RiemannHypothesis/Research/EvenOmegaSquareAndPBExactFlicker.lean` (`885`L)**
   - `def`:
     - `pseudoRankModelA I := I.k + I.B + 2 * I.ell`, `pseudoRankModelB I := I.k + I.ell + natMin 1 (I.B + I.ell)`, `IsChain2PseudoSquare`, `pseudoModelBEulerProduct` (`PseudoRSC_canonicalDefinitions.lean:15–36`)
     - `smoothWindowSum`, `modelBRankWeight r w n := (r ^ (if B + ell = 0 then 0 else 1)) * w n` (`EvenOmegaSquareAndPBExactFlicker.lean:790–795`)
   - `theorem`:
     - `pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare` (`PseudoRSC_canonicalDefinitions.lean:76–250+`)
     - `euler_exact_and_pseudoModelB_evenOmega_factorization` (`EvenOmegaSquareAndPBExactFlicker.lean:537–551`)
     - `smoothWindowSum_modelB_neg_one_add_eq_two_sqf` (`S^{Model B}(-1) + S == 2 S_{sqf}`, restricting to `2 ∣ Ω` isolates `2 S_{EvenΩ-PB}`, `EvenOmegaSquareAndPBExactFlicker.lean:800–811`)

4. **`Operations/OMC/QuotientWaveShearCRT.lean` (`#068`, `892`L) & `#013` `WaveShearQuotientWitness`**
   - `def` / `structure`:
     - `WaveShearQuotientWitness` (`A, t_wave, r_slot, d, u_cof, rem` with `A * t_wave + r_slot = d * u_cof + rem`)
     - `gpfMaxSupport n`, `quotientShearCofactor n := n / gpfMaxSupport n`, `quotientShearUpperFiber M R_s m` (`QS_m`, lines `15–26`)
     - `PairedWaveShearAddress`, `buildBilateralFTDMPairCarrier` (lines `134–192`)
   - `theorem`:
     - `obstructed_card_eq_quotientShear_sum_zero_slack` (lines `273–384`, exact zero-slack partition by GPF cofactor `m` and `m < gpfMaxSupport` for `PureP(2)` semiprimes)

5. **`Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndRegime3.lean` (`451`L) & `PrimePulseGenerator/FTDMPrimeSourceGenerator.lean` (`#020`)**
   - `fourthRootCarrier S` (`T_{z4}(S)` on `[S²+1, (S+1)²-1]`, `isRoughZ (Nat.sqrt S) n`), `sqCutoffPrimeBand S` (`(⌊√S⌋, S] ∩ ℙ`), `divCount ≤ 3`
   - `tdmSquareOnsetFactor`, `tdmEndpointPulse`, `bPulse`.

---

## 2. Probe-to-EFT Symbol Mapping (`R8.1-W3`)

| Sub-Probe (`probe_r8_1_w3_exact_flicker_turnover_r11.py`) | Mathematical Objective | Native EFT `def` / `theorem` Anchors | Target Guardrails |
|---|---|---|---|
| **Part 1 (`#043` `ExactFlicker` Rep 1 == Rep 2 + `#025` Formula Set I + TDM Offsets + Live `#013` Carriers)** | Verify coefficient-for-coefficient equality `pulseGridFlickerPoly == quotientZoneFlickerPoly` across all `14` `ExactSpecies14` classes (`A = 720, W = 30`, `U ∈ {7200, 36000}`, `0` mismatches); verify `#025` Formula Set I (`H_P..H_PQC → D_PA..D_PSQC`) inclusion-exclusion & empirical match on `S`-smooth boxes + `[2, 36000]` breakdown; verify `offsetFromLPF`, `offsetFromGPF`, `powerStepOffset` & live `#013` `(t_wave, r_slot, u_cof, rem)` carriers on full coprime carrier. | `pulseGridFlickerPoly_eq_quotientZoneFlickerPoly`, `mkGlobalExactSpeciesFormulas`, `master_fourteen_species_partition_and_HP_HQ_decoupling`, `three_genealogical_tdm_distances_identities`, `WaveShearQuotientWitness` | `NFF-LAW-1`, `NFF-LAW-2c` |
| **Part 2 (`K_{σ, τ}(720, 30, t)` & `waveTotalSpeciesSwitching` Split by Mod-12 Rail on `U ≤ 36,000` & Prime-Square Shells `P_n ≤ 1,000`)** | Compute `K_{σ, τ}(720, 30, t)` and `waveTotalSpeciesSwitching` split across `R1, R5, R7, R11` on `U ≤ 36,000` (`t = 1..49`) and across prime-square shells `[P_n², P_{n+1}²)` (`P_n ≤ 1,000`), verifying marginal & diagonal+switching conservation (`48` slots/rail/wave) and `0` `SQ_A/SQ_B/SQ_SQ` entries on `R11` (`0` exceptions), plus `ExactFlickerCertificate` 7-quota checks. | `waveSpeciesTurnoverEntry`, `waveTotalSpeciesSwitching`, `waveSpeciesTurnover_marginals_and_sum`, `ExactFlickerCertificate` | `R8.1-GUARD-MIG1` |
| **Part 3 (`Model-B r = -1` 1D & 2D on `T_{z4} ∩ R11` + `QS_m` + Non-Circularity Audit)** | Compute `Model-B r = -1` squarefree isolation (`S^{Model B}(-1) + S == 2 S_{sqf}` and `EvenΩ` parity check) in 1D (`ℤ`) and 2D (`ℤ[i]`, `ℤ[ω]`) on `T_{z4} ∩ R11` across `S ∈ {50, 100, 316, 1000, 3162}`; audit why `R11` semiprimes are `P_B` (`EvenΩ-PB`) in 1D yet 100% odd-`Ω` (`PureP(3)`) in 2D (`EvenΩ-PB = 0` on `T_{z4} ∩ R11` in 2D!), and test whether `K_{σ, τ}`, `Model-B r = -1`, and `#068` `QS_m` yield any `Q_band`-free separation of `P_A` primes from `R11` semiprimes. | `smoothWindowSum_modelB_neg_one_add_eq_two_sqf`, `pseudoRankModelB`, `quotientShearCofactor`, `obstructed_card_eq_quotientShear_sum_zero_slack` | **`R8.1-GUARD-MIG1`** (superseding `R8-GUARD-MIG1`) |
