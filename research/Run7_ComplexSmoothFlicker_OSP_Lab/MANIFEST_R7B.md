# Track `R7-B` Native EFT Manifest (`MANIFEST_R7B.md`)

> **Scope & Compliance (`NFF-LAW-1` – `NFF-LAW-2b`):** Read-only symbol manifest written FIRST after inspecting live EFT Lean modules (`#013`, `#020`, `#067`, `#068`, `#097`, `#125`, `#128`, `#146`, `#147`, `G2.53`, `G2.63`, `G2.69`, `G2.70`) and Run 6 `R6-B` receipts/findings (`track_r6b_receipt.json`, `track_r6b_findings.md`). Zero `.lean` edits, zero `lake`/`lean` invocations, zero textbook sieve approximations, and zero `NFF-LAW-2`/`NFF-LAW-2b` forbidden shortcuts. Pure integer-division pulses (`tdmSquareOnsetFactor`, `tdmEndpointPulse`), Square Cutoff `q ≤ ⌊√U⌋` only, full `#013` `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, anchored prefix/tail bisection, and pure-`ℤ` signed mirror borrow `goldbachMirrorBorrow`.

---

## 1. Live Native EFT Modules & Exact Symbols Verified by Read

### 1.1 Stage 1–2 Pure-Pulse Prime Source & Wave-Shear Carriers (`#013`, `#020`)
1. `Topologies/` Module `#013` (`WaveShearQuotientWitness` CRT Bridge Guard)
   - **Defs:** `WaveShearQuotientWitness` (`A, t_wave, r_slot, d, u_cof, rem`, `h_grid_eq : A * t_wave + r_slot = d * u_cof + rem`), `WaveShearQuotientWitness.cardinal`, `WaveShearQuotientWitness.isZeroFiberHit`
   - **Theorems:** `mkWaveShearQuotientWitness`, `zeroFiberHit_iff_dvd`, `waveShear_quotient_carry_identity`
2. [FTDMPrimeSourceGenerator.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/FTDMPrimeSourceGenerator.lean) (`#020`)
   - **Defs:** `UnifiedPrimeCarrier`, `FTDMPrimeSource`, `tdmSquareOnsetFactor` (`if q * q ≤ n ∧ n % q = 0 then 0 else 1`), `tdmEndpointPulse` (`∏ q ∈ derivedGeneratorFinset cut, tdmSquareOnsetFactor q n`)
   - **Theorems:** `four_way_prime_source_carrier_lock`, `ftdmPrimeSource_r_slot_coprime_of_wave_ge_one`, `tdmEndpointPulse_eq_primeIndicator`

### 1.2 Stage 6–7 Disjoint LPF/GPF Ownership & Overcoming Selberg Parity (`#067`, `#068`, `#097`)
3. [OMC5iBER_Definition.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/OMC5iBER_Definition.lean) (`#067`)
   - **Defs:** `OMC5iBERCandidate`, `omcCanonicalPrimeSources`, `omcStrictOddPrimeSources`, `OMCComplementFiberEntry`, `mkOMCComplementFiberEntry`, `omcPrimeComplementFiber`, `omcActiveObstructionOwners`, `omcStrictFirstOwnerSlice`, `IsOMCSaturatedCountercase`, `omcSourceToRadius`
   - **Theorems:** `omc5iBER_sum_eq_two_mul_M`, `omc_fundamental_obstruction_conservation_and_adapterA`
4. [GPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/GPFownershipRules.lean) (`#068`)
   - **Defs:** `gpfOf`, `gpfSignature`, `gpfCofactor`, `gpfShellPrecursor`, `GPFAttachmentMode`, `gpfAttachmentModeOf`, `irootExec`, `speciesMinBirth`, `speciesGPFMaxBound`, `fixedGPFSpeciesMinGeneral`, `fixedGPFSpeciesMinOdd`
   - **Theorems:** `gpfOf_prime_and_dvd`, `gpfCofactor_eq_one_iff_prime`, `gpfOf_mul_transfer_and_dual_depth_envelope`, `trackF_gpf_minimum_product_floors`
5. [OvercomingSelbergParity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OvercomingSelbergParity.lean) (`#097`)
   - **Defs:** `binaryDivisibilityShadow`, `Symmetric1DSieveTrap`, `bilateralOmegaExcess`, `ParityBypassMechanism` (`M1_PreClipped2QupFubiniTranspose`, `M2_TopDownQuotientShearSeparation`, `M3_FTDMPrimeEXPolarityDeconstruct`, `M4_MultiStepPredecessorTurnover`), `ParityBypassCertificate`, `GroundedParityBypassCertificate`
   - **Theorems:** `selberg_binary_shadow_indistinguishable`, `osp01_selberg_symmetric_bound_cancels_to_zero`, `osp02_preclipped_cell_transpose_cap`, `osp03_quotient_shear_zero_slack_partition`, `osp04_chain2_polarity_exclusion`, `osp04_ftdm_sample_polarity_exclusion`, `bilateralOmegaExcess_eq_zero_iff_pa_pair`, `osp05_ftdm_pair_omegaExcess_eq_zero_iff_PA_PA`, `osp06_winners_pos_of_parity_bypass`, `osp06_grounded_winners_of_bilateralFTDM_margin`, `osp06_winners_of_bilateralFTDM_margin`

### 1.3 Stage 3 & Stage 12 Native $\Omega$ Quarter-Turn Rotor & Wheel Square Immunity (`#146`, `#147`)
6. [NativeOmegaV4_QuarterTurnRotor.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/NativeOmegaV4_QuarterTurnRotor.lean) (`#146`)
   - **Defs:** `omega5UP`, `bigOmega5UP`, `OmegaQuarterPhase`, `omegaQuarterPhaseOf`, `omegaQuarterTurnRotor` (`gaussI ^ bigOmegaVal`), `triadicIndexedRotor`, `IndexedRSCV4`, `indexedRSCV4Of`
   - **Theorems:** `bigOmega5UP_mul`, `omegaQuarterTurnRotor_add`, `omegaQuarterTurnRotor_mul_mag`, `omegaQuarterTurnRotor_eq_triadicIndexedRotor`, `omegaQuarterTurnRotor_normSq_eq_one`, `omegaQuarterTurnRotor_period_four`, `omegaQuarterTurnRotor_sq_eq_liouville_and_mod4`, `ownerCofactor_rotor_inverse_turn`
7. [NativeOmegaV4_OSPBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/NativeOmegaV4_OSPBridge.lean) (`#147`)
   - **Theorems:** `rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd`, `rotor_p2_and_sqa_eq_neg_one_real_vs_depth4`, `screened_cube_frontier_prime_iff_rotor_im_one`, `rough_lower_bound_pow_bigOmega`, `omc_wheel_three_tier_sq_immunity_and_e66_note` (`E % 6 = 4` → `8/8` Mod-30 square-immune lanes)

### 1.4 Stage 11 K-orial FTDM Filter Bank & Single-Square-Shell Capstone (`#125`, `#128`)
8. [KorialFTDMFilterBank.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/KorialFTDMFilterBank.lean) (`#125`)
   - **Defs:** `korial`, `korialTwinCenter`, `wOrthZ` (`if q ∣ n then q - 1 else -1`), `channelHitCount`, `parsevalE2Q` (`∑_{q ∈ Q} (h_q(R) - |R|/q)^2`)
   - **Theorems:** `wOrthZ_eq_ite_dvd`, `factorial_dvd_korial`, `korial_captures_window_primes`, `korial_half_factorial_captures_all_primes`, `korial_spectral_partition`, `wOrthZ_dc_locked_on_korial_frames`, `wOrthZ_ac_zero_mean_on_uncaptured`, `wOrthZ_pairwise_orthogonal_full_frame`, `parsevalE2Q_nonneg`, `parsevalE2Q_expand`, `parsevalE2Q_short_cell`, `parsevalE2Q_filter_bank_additive`
9. [LegendreSingleSquareShellCapstone.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreSingleSquareShellCapstone.lean) (`#128`)
   - **Defs:** `LegendreConjectureTarget`, `SingleSquareShell`, `bp1RoughSurvivors`, `bp2Primes`, `primesOnSubset`, `bp2ClosedOnSubset`, `bp2OwnerFiberOnSubset`, `bp2ClosedSlots`, `survivingPrimesInBP1`, `goldbachReflectedShellSubset`, `ThreeBandCapacityCert`, `LegendreThreeBandMarginAbove`
   - **Theorems:** `gate1_minFac_sq_le_of_composite`, `gate1_inactive_above_sqrt`, `subset_bp2_zero_self_overlap_and_exact_owner_witness`, `subset_single_square_shell_exact_partition`, `single_square_shell_exact_partition`, `subset_bp2_card_eq_sum_owner_fibers`, `prime_in_subset_of_owner_budget_lt`, `goldbach_pair_of_reflected_shell_owner_budget_lt`, `parsevalE2Q_short_cell_jammed_lower_bound`, `prime_exists_of_squareCutoff_capacity`, `legendre_conjecture_of_threeBandMargin`

### 1.5 Stage 8 Research Modules (`G2.53`, `G2.63`, `G2.69`, `G2.70`) & Run 6 Baseline
10. [LegendreActiveSupportH1AndLegGuardBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/LegendreActiveSupportH1AndLegGuardBridge.lean) (`G2.53`)
    - **Theorems:** `active_support_kappa_decoupling_and_leg_guard_03_04`, `active_support_h1_prime_floors_immune_to_empty_slots`, `hyperbola_clipped_cofactor_cap_and_gateG6_transfer`
11. [Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean) (`G2.63`)
    - **Defs:** `mixedTriprimeCap`, `phiCell`
    - **Theorems:** `legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`, `legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss`, `legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction`, `legendre_squareCutoff_subordination_and_cubeFrontier_rotor`
12. [LegendreFourthRootShadowFloorAndRegime3.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndRegime3.lean) (`G2.69`)
    - **Defs:** `isRoughZ`, `fourthRootCarrier`, `sqCutoffPrimeBand`, `divSetSq`, `divCount`, `shadowS1`, `shadowEPairs`, `regime3CofactorMult`
    - **Theorems:** `divCount_sqCutoffPrimeBand_le_three`, `divCount_sqCutoffPrimeBand_eq_zero_iff_prime`, `shadowS1_eq_sum_divCount`, `shadowEPairs_eq_sum_choose2`, `quadratic_shadow_floor_le_three_mul_primes`, `exists_prime_of_pos_quadratic_shadow_floor`, `regime3_pair_cofactor_primality`, `active_support_kappa_decoupling_pure_rat`, `regime3_cofactor_active_support_kappa_invariance`, `legendre_conjecture_of_pos_quadratic_shadow_floor`
13. [GoldbachReflectedFourthRootShadowBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/GoldbachReflectedFourthRootShadowBridge.lean) (`G2.70`)
    - **Defs:** `reflectedFourthRootCarrier`, `goldbachMirrorBorrow` (`if d ≤ 0 then 0 else if x % d > E % d then 1 else 0`)
    - **Theorems:** `reflectedFourthRootCarrier_subset`, `reflectedFourthRootCarrier_prime_iff_pa_pa`, `reflected_quadratic_shadow_floor`, `hasGoldbachPair_of_pos_reflected_quadratic_shadow_floor`, `goldbachMirrorBorrow_divmod`, `mkReflectedWaveAddress_borrow_eq_goldbachMirrorBorrow`, `reflected_shift_reduced_f37_bridge`, `upperWavePhaseInverted_target_shift`, `r5_guard_gb1_mod3_rail_flip_blocking`, `plus6_same_rail_mod3_retention`, `plus6_goldbach_pair_roughness_retention`
14. Run 6 `R6-B` Baseline (What `R7-B` Upgrades to Zero-Textbook-Sieve EFT-Native `OSP`):
    - [track_r6b_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/track_r6b_receipt.json) & [track_r6b_findings.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/track_r6b_findings.md): `R6-B3` tested `T_{z4}` `H_1` and `H_1 + (2/3) E_pairs` up to `S = 2,000` against external linear-sieve upper/lower bounds (`R6-GUARD-L1`). `R7-B` eliminates ALL textbook sieve functions and executes a pure EFT-native `#020` + `#097` `M1–M4` + `#146` `i^Ω` + `#125` `wOrthZ`/`parsevalE2Q` + `G2.53` + `G2.63` + `G2.69` + `G2.70` pipeline up to `S = 5,000` (`T_{z4}`) and across `E00..E10` reflected Goldbach `#128` shells.

---

## 2. Experiment-to-EFT-Target Map (`R7-B1` – `R7-B2`)

| Probe | Exact Scientific Target | Native EFT Symbols Used | Receipt Counters & Guardrails |
|---|---|---|---|
| **`R7-B1`** | Zero-textbook-sieve EFT-native `OSP` (`M1–M4`) + `#020` `tdmEndpointPulse` + `#146` `i^Ω` + `#125` `wOrthZ`/`parsevalE2Q` + `G2.53` `κ_+` + `G2.63` `mixedTriprimeCap` + `G2.69` `m = -2` shadow floor on `T_{z4}` (`S ∈ {50, 100, 250, 500, 1000, 2500, 5000}`) and consecutive-shell turnover `[S²+1, S²+2S] → [(S+1)²+1, (S+1)²+2(S+1)]`. | `tdmSquareOnsetFactor`, `tdmEndpointPulse`, `WaveShearQuotientWitness`, `omegaQuarterTurnRotor`, `omcStrictFirstOwnerSlice`, `gpfOf`, `gpfCofactor`, `wOrthZ`, `parsevalE2Q`, `parsevalE2Q_filter_bank_additive`, `active_support_kappa_decoupling_pure_rat`, `mixedTriprimeCap`, `quadratic_shadow_floor_le_three_mul_primes`, `OSP` `M1–M4` & `GroundedParityBypassCertificate` | `tdm_endpoint_pulse_calls`, `osp_m1_m4_cert_checks`, `quarter_turn_rotor_checks`, `parseval_e2q_checks`; honest `R7-GUARD-*` |
| **`R7-B2`** | Bilateral `#097` `OSP-06` `GroundedParityBypassCertificate` on reflected Goldbach `#128` shells & full bilateral `PA-PA` carriers across `E00..E10` (`+6` same-rail transfers honoring `R5-GUARD-GB1`, Mod-30 `8/8` square immunity), `#146` `i^Ω` complement rotor spectrum, `#125` `parsevalE2Q`, & pure-`ℤ` `goldbachMirrorBorrow`. | `tdmEndpointPulse`, `WaveShearQuotientWitness`, `bilateralOmegaExcess`, `GroundedParityBypassCertificate`, `osp06_grounded_winners_of_bilateralFTDM_margin`, `omegaQuarterTurnRotor`, `omc_wheel_three_tier_sq_immunity_and_e66_note`, `reflectedFourthRootCarrier`, `reflected_quadratic_shadow_floor`, `goldbachMirrorBorrow`, `r5_guard_gb1_mod3_rail_flip_blocking`, `plus6_same_rail_mod3_retention` | `mirror_borrow_checks`, `osp_m1_m4_cert_checks`, `quarter_turn_rotor_checks`, `parseval_e2q_checks`; honest `R7-GUARD-*` |
