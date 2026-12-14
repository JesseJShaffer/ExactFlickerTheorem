# Research Track `R4` Manifest — Twin Primes `TP-∞` Gates 1–4 (`Run5_DeepResearch_L3_T4`)

> **Compliance:** `NFF-LAW-1`–`NFF-LAW-6` strictly enforced. Zero `.lean` modifications, zero `lake`/`lean` runs, zero forbidden tokens (`math.gcd`, `pow(..., -1,`, `mobius_table_1d`, `mp.e1`, `Akatsuka`, `ES_Zeros`, `FiberSpace`, `FiveUP`). Pure integer-division pulses (`b_pulse_z`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, signed mirror borrow `b = [r_x > r_E]`.

---

## 1. Native EFT Modules & Exact Symbols Verified by Read

### 1.1 Twin Primes Gate 1–4 Spine (`TwinPrimes/Research/`)

1. **`TwinPrimes/Research/PolignacCubeFloorAndQuadraticCovariance.lean`**
   - `def`: `shiftW`, `shiftJ`, `IsPrimePairWithGap`, `InPolignacCubeFloorWing`, `ClearsShiftDecodersBelow`, `bilateralCovarianceInt`, `activeStageWaves`, `concreteBisectedSupply`, `activeMinusHits`, `activePlusHits`, `buildConcreteBilateralTwinBisectionLedger`, `polignacCubeFloorOddCenters`, `polignacCubeFloorCleared`, `OriginPinnedCubeFloorPolignacContract`
   - `theorem`: `shiftJ_identities_and_dvd_iff` (`R1.1`), `polignac_cubeFloor_zero_obstruction` (`R1.2`), `polignac_cubeFloor_iff_prime_pair` (`R1.3`), `twin_6k_cubeFloor_zero_obstruction_and_iff` (`R1.4`), `bilateral_m64_conservation_and_quadratic_covariance` (`R1.5`), `sum_filter_pos_add_pred`, `unbounded_twin_primes_of_bilateral_covariance_family` (`R1.7`), `polignac_cubeFloor_wing_supply_lower_bound` (`R1.8`), `unbounded_polignac_primes_of_cubeFloor_contract` (`R1.9`), `unbounded_twin_primes_of_cubeFloor_contract` (`R1.10`)

2. **`TwinPrimes/Research/TwinSquareHorizonAndSingleHitBridge.lean`**
   - `def`: `InPolignacSquareHorizonWing`, `polignacSquareHorizonOddCenters`, `polignacSquareHorizonCleared`, `OriginPinnedSquareHorizonPolignacContract`, `IsTwoResidueJacobsthalWindowAt`
   - `theorem`: `polignac_squareHorizon_zero_obstruction_and_iff` (`R3.1`), `polignac_squareHorizon_supply_and_twoResidue_jacobsthal_bridge` (`R3.2`), `short_window_linear_congruence_at_most_one_hit` (`R3.3`), `twin_subwindow_single_hit_injectivity_and_budget` (`R3.4`), `step151_threeven_w6_opposite_chirality_twin_weld` (`R3.5`), `discrete_siegel_zero_dichotomy_twin_capstone` (`R3.6`)

3. **`TwinPrimes/Research/HarmonicAntiSyncFourSpeciesCRT.lean`**
   - `def`: `harmonicBothOpen`, `harmonicHitRail`, `harmonicHitBoth`
   - `theorem`: `seed_alignment_2_3_4_and_four_species_twin_split` (`R4.1`), `affine_single_prime_full_period_counts`, `crt_periodic_filter_card_prod` (`R4.2`), `harmonic_crt_exact_counts_and_periodic_non_extinction` (`R4.3`), `finset_bernoulli_prod_one_sub_ge`, `even_recip_sq_sum_lt_tail`, `prime_tail_anti_synchronization_product_floor` (`R4.4`), `harmonic_full_period_covariance_anti_synchronization_floor` (`R4.5`), `four_species_both_twin_rails_anti_synchronized` (`R4.6`), `primorial_reciprocal_silence_and_active_band_cutoff` (`R4.7`)

4. **`TwinPrimes/Research/Korial3SemiprimeBijectionAndWindowVariance.lean`**
   - `def`: `korial3SemiprimeMinus`, `korial3SemiprimePlus`, `korial3BilateralSemiprimes`, `korial3AnchorPrimes`, `korial3SemiprimeRailAt`, `korial3RailMinusAt`, `korial3RailPlusAt`, `korial3RawCofactorRailAt`, `slidingWindowCount`, `periodicTotal`, `periodicAutocorr`, `windowClippingVarianceInt`, `twinAutocorrForbiddenCount`, `harmonicBothOpenInd`
   - `theorem`: `rough_semiprime_unique_ordered_factors`, `korial3_exact_semiprime_rail_bijection_and_conservation` (`R5.1`), `mem_foldT5Survivors_iff`, `korial3_t5_master_equation_and_gate2_survival` (`R5.2`), `sum_range_cyclic_shift`, `sliding_window_mean_variance_and_autocorr_identity` (`R5.3`), `discrete_paley_zygmund_and_chebyshev_window_bounds` (`R5.4`), `closed_form_crt_twin_autocorrelation` (`R5.5`)

5. **`TwinPrimes/Research/Gate23FubiniCancellationAndSubPoissonBounds.lean`**
   - `def`: `foldT5AggregateDiscrepancy`, `harmonicSingleOpenInd`
   - `theorem`: `fubini_swap_t5_weighted_local_sum` (`R6.1`), `anchor_residue_partition_of_t5_inner_sum` (`R6.2`), `crt_autocorr_generic_anti_bunching_and_resonance_laws` (`R6.3`), `crt_autocorr_strict_anti_bunching_on_nonresonant_lag`, `closed_form_crt_single_rail_autocorrelation` (`R6.4`), `closed_form_harmonic_window_survival_and_zero_desert_criterion` (`R6.5`), `unbounded_twin_primes_of_gate2_korial3_fubini_family` (`R6.6`)

6. **`TwinPrimes/Research/Gate3FTDMChannelBankSelection.lean`**
   - `def`: `ftdmPairedDepthBand`, `ftdmPairedMultiStrandTensor`, `liveFTDMChannels`
   - `theorem`: `centeredPairWave_eq_neg_ftdm_depthBand_and_wOrth_frame` (`R11.1`), `ftdm_multiStrand_parseval_and_frame_lock_mode_vanishing` (`R11.2`), `ftdm_channel_bank_exact_decomposition_and_distinct_shifts` (`R11.3`), `ftdm_channel_selection_pigeonhole_and_cauchy_schwarz_origin_bounds` (`R11.4`)

7. **`TwinPrimes/Research/Gate3SingleHitChernoffContraction.lean`**
   - `def`: `singleHitZeroDesertChernoffNum`
   - `theorem`: `single_hit_prime_exact_distribution_master_identity` (`R13.1`), `single_hit_all_order_falling_factorial_and_k_sub_poisson_inheritance` (`R13.2`), `single_hit_pure_nat_chernoff_contraction_and_zero_desert_bound` (`R13.3`)

8. **`TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean`**
   - `def`: `charFTDMLiveChannels`
   - `theorem`: `single_prime_periodic_fluctuation_bound_and_all_even_moments` (`R13.4`), `gate4_character_ftdm_channel_bank_higher_moment_origin_weld` (`R13.5`), `gate3b_gate4_korial3_origin_pinned_twin_survival_bridge` (`R13.6`), `gate4_character_ftdm_exponential_chernoff_origin_weld` (`R13a → R13b`)

9. **`TwinPrimes/Research/KorialKPrimorialFrechetAndGate4Bridge.lean`**
   - `def`: `twinModelBRankWeight`, `crt210` (private)
   - `theorem`: `bigOmega_eq_factorization_sum`, `korialK_rough_wing_exact_omega_and_bigOmega_partition` (`R14`), `twin_corridor_mod30_sqa_immunity_and_modelB_cancellation`, `twin_mod210_frechet_cell_partition_and_admissible_counts`, `korialK_primorial_mod210_to_gate4_origin_weld`

10. **`TwinPrimes/Research/Gate4Mod210InertSmallFrechetBridge.lean`**
    - `def`: `mod210TwinAdmissible`
    - `theorem`: `mod210TwinAdmissible_card_eq_15`, `mem_mod210TwinAdmissible_of_rough11`, `gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole` (`R15.1`), `korial3_rough_carrier_squarefree` (`R15.2`), `gate4_korial3_square_immunity_modelB_and_chernoff_mod210_weld` (`R15.3`)

### 1.2 Goldbach / Burau Grouped-Block Coalescence Modules (`Goldbach/Research/PairedContinuation/`)

11. **`Goldbach/Research/PairedContinuation/Batch10CoalescenceTelescopeAndTrimmedH1Transfers.lean`**
    - `def`: `removeSortedNat`, `deleteEnergyGainNat`, `deleteMergedGapNat`, `stagedDeleteSet`, `stagedCoalescenceSpend`
    - `theorem`: `anchoredTile_single_delete_step`, `staged_coalescence_telescope_and_batch_order_invariance`, `double_arm_redundant_event_and_jboth_decomposition`, `anchoredTile_coalescence_survival_iff`, `head_index_chart_zero_init_and_staged_survival_iff`, `twin_and_legendre_origin_pinned_coalescence_survival_receivers`, `exact_attained_cofactor_q_interval_iff`, `zero_support_trimming_moments_and_concentration_rescaling`, `legendre_h1_trimmed_cofactor_variance_transfer`

12. **`Goldbach/Research/PairedContinuation/V39SiblingSingleHitSemiprimeBandsAndPerKillCap.lean`**
    - `def`: `upperSemiprimeBand`, `upperSemiprimesRough`, `stagedKillCount`, `AllKillsBounded`, `stagedPerKillBudget`, `AllStagesKillsBounded`
    - `theorem`: `factorial_sibling_external_prime_single_hit`, `factorial_sibling_external_depth_single_hit`, `factorial_sibling_same_source_disjoint_donor_debit`, `prior_sliver_common_clip_exact`, `prior_sliver_two_seam_aperture_and_burau_maxStep_hit`, `upper_semiprime_lpf_band_iff`, `upper_semiprimes_disjoint_lpf_band_card`, `dividing_prime_semiprime_band_dead_on_reflected_primes`, `cubic_carrier_zero_slack_chen_vs_ambient_semiprime_bridge`, `staged_kill_count_and_uniform_per_kill_cap`, `staged_coalescence_dyadic_per_kill_cap`, `staged_coalescence_per_kill_cap_survival_receivers`

13. **`Goldbach/Research/PairedContinuation/Batch12BlockOccupancyAndGroupedVetoTransfers.lean`**
    - `def`: `blockGapCeiling`, `groupedVetoSurvivors`, `groupedVetoSignedFloor`, `groupedVetoFloorNat`
    - `theorem`: `dyadic_head_block_index_iff`, `dyadic_subtiling_coarsening_iff`, `block_occupancy_and_grouped_union_bounds`, `maxStep_anchoredTile_le_blockGapCeiling`, `two_mul_le_balanced_split`, `deleteEnergyGainNat_le_balanced_split_of_blocks`, `allKillsBounded_of_certifiedBlocks`, `batch12_stagewise_block_survival_receivers`, `groupedVeto_exact_and_sound`, `groupedVeto_mono_insert`, `disjoint_pair_partition_groupedVeto_and_twin_floor`

### 1.3 Stage 10 DH & Imaginary Pven-Burau Modules (`RiemannHypothesis/Research/`)

14. **`RiemannHypothesis/Research/DeuringHeilbronnToTwinGate4Bridge.lean`**
    - `theorem`: `page_1_div_385_and_tight_hemisphere_3698_bundle` (`GRH38.1`), `deuringHeilbronn_twin_gate4_siegel_character_dichotomy` (`GRH38.2`), `certified_28_discriminants_g3guard_and_rh_guard_08_16a_bridge` (`GRH38.3`)

15. **`RiemannHypothesis/Research/DistinctCharDeuringHeilbronnTightEngine.lean`** (`GRH61a` `1/42`)
    - `def`: `dhContractDistinct` (`c₁ = 1/258`, `c₂ = 1/800`, `δ_abs = 1/43`)
    - `theorem`: `unconditional_dh_distinct_tight_core`, `unconditional_deuring_heilbronn_distinct_chars_tight` (`min(1/42, ...)` / `min(1/43, ...)`), `dhContractDistinct_beats_unconditional`, `dhContractDistinct_strip_hypothesis_distinct_chars`, `dhContractDistinct_coupled_siegel_pocket_exclusion`, `dhContractDistinct_window_hemisphere_widening`, `dhContractDistinct_twin_gate4_and_circleSwitch_upgrade`

16. **`RiemannHypothesis/Research/ImaginaryPvenWellOrderAndBurauGapBridge.lean`**
    - `def`: `eisenLexKey`, `eisenLexLT`, `eisenLexLE`, `IsEisenLPF`, `IsEisenGPF`, `d23MemIdeal`, `d23IdealContained`, `gaussNormConj`, `eisenNormConj`, `oddPvenLabeledGapPolynomial`, `rowCompositeRunPolynomial`, `pvenToRunLengthHom`, `gaussLPFOf`, `rowBaseX`, `gaussRowPrimeIndices`, `gaussRowPvenGapPoly`
    - `theorem`: `isEisenLPF_unique`, `isEisenGPF_unique`, `exists_isEisenLPF`, `exists_isEisenGPF`, `eisenLPF_square_cutoff`, `eisenAnchoredVoronoi_firstOwner_partition`, `gauss_oddNorm_preFilter_classes_and_mod4`, `eisen_oddNorm_preFilter_classes`, `d23_dyadic_split_ideal_screen`, `pven_guard_e1_eisenstein_dyadic_priority`, `gaussWindow_derived_firstOwner_partition`, `gauss_conjugation_support_and_owner_flip_iff`, `pven_guard_conj_tie_witnesses`, `pvenToRunLengthHom_markedInteriorGapPolynomial`, `pvenToRunLengthHom_oddPvenLabeledGapPolynomial`, `oddPvenLabeledGapPolynomial_113_127_witness`, `gaussRowPvenGapPoly_scalar_collapse`, `gaussRowPvenGapPoly_y1_40_to_54_witness`, `imaginary_pven_well_order_and_burau_gap_summary`

### 1.4 Pre-Formalization Probe Reference (`Run5_PreFormalization_Probes/`)

17. **`research/Run5_PreFormalization_Probes/r5_d_twin_korial2_and_dh_calibration.py`**
    - `run_r5_d()`, `_cyclic_gaps`, `_eisen_column_lattice_clock`: verified `0` composite leaks on Korial-2 `[q, q²)`, confirmed `TP-GUARD-03` finite-window fluctuation persists under symmetric extensions, calibrated `GRH61a` (`1/42`) vs Heath-Brown (1983), and verified signed mirror borrow `b = [r_x > r_E]` and `FPSKRowClock` across Gaussian/Eisenstein/`D=23`.

---

## 2. Planned Deep-Research Probes (`track_r4_twin_probes.py`)

1. **`R4.1` (`Gate 3B`):** Combine `R11` Parallel FTDM Channel Banks (`ftdm_channel_bank_exact_decomposition_and_distinct_shifts`), `R13a` Exponential Chernoff Contraction (`single_hit_pure_nat_chernoff_contraction_and_zero_desert_bound`), and `G2.46a` Grouped-Block Burau Coalescence (`blockGapCeiling`, `two_mul_le_balanced_split`, `groupedVetoFloorNat`) on `Korial-2` (`[q, q²)`, up to `q = 317`) and `Korial-3` (`[q², q³)`, `q ∈ {13, 29, 53, 101}`). Map exact `a = 0` physical-origin `P_rem` vs `L` and grouped Pven-Burau energy bounds, diagnosing the exact origin gap (`R5-GUARD-T1`).
2. **`R4.2` (`Gate 4`):** Upgrade `DeuringHeilbronnToTwinGate4Bridge` (`1/385`) → `GRH61a` (`1/42`, `dhContractDistinct`) inside `R15` Mod-210 `15` twin-admissible classes (`mod210TwinAdmissible`: `S_mm`, `SplitSmall = 0`, `InertSmall_lo + InertSmall_hi` vs `|S_mm| + J_both`) across scales `Q` and concrete odd-prime discriminants `D ≡ 3 (mod 4)`, isolating the exact missing analytic bridge lemma for `InertSmall_lo + InertSmall_hi < |S_mm| + J_both` (Heath-Brown 1983) unconditionally from `GRH61a`.
3. **`R4.3` (`Gate 2`):** Compose `R5.2`/`R6.1`/`R6.2` (`korial3_t5_master_equation_and_gate2_survival`, `fubini_swap_t5_weighted_local_sum`, `anchor_residue_partition_of_t5_inner_sum`) on `Korial-3` (`q ∈ {13, 17, 29, 53}`) partitioning `∑_{p₁ ∈ Anch} J_ℓ(p₁)` simultaneously by Pven owner, `R15` Mod-210 class, and `R4` `(R5, R7)` square-immune vs `(R11, R1)` chirality, measuring exact conditioned discrepancy variance and diagnosing the `ϑ = 1/2` Bombieri–Vinogradov parity barrier (`R5-GUARD-T2`/`T3`).
