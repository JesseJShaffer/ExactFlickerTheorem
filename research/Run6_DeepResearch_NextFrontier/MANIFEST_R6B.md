# Track `R6-B` Native EFT Manifest (`MANIFEST_R6B.md`)

> **Scope & Compliance (`NFF-LAW-1` – `NFF-LAW-6`):** Read-only symbol manifest written FIRST after reading the live EFT Lean modules, Run 5 receipts/findings, and `v2_d_legendre_one_sided_deficit_and_slack.py`. Zero `.lean` edits, zero `lake`/`lean` commands, zero forbidden tokens (`math.gcd`, `pow(..., -1,`, `mobius_table_1d`, `mp.e1`, `Akatsuka`, `ES_Zeros`, `ESZeros`, `FiberSpace`, or standalone `FiveUP` — use `5UP` in prose). Pure integer-division pulses (`b_pulse_z`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, anchored prefix/tail bisection, signed mirror borrow `b = [r_x > r_E]`.

---

## 1. Live Native EFT Modules & Exact Symbols Verified by Read

### 1.1 Twin Gate 4 × `GRH61a` (`1/42`) × Mod-210 (`R15`) Spine
1. [DistinctCharDeuringHeilbronnTightEngine.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/DistinctCharDeuringHeilbronnTightEngine.lean) (`GRH61a`)
   - **Defs:** `dhContractDistinct` (`c₁ = 1/258`, `c₂ = 1/800`, `δ_abs = 1/43`)
   - **Theorems:**
     - `unconditional_dh_distinct_tight_core`, `unconditional_deuring_heilbronn_distinct_chars_tight` (`min(1/42, (1/129)/L · log((1/400)/((1-β₁)L))) ≤ 1 - ρ₂.re` / `1/43` wrapper)
     - `dhContractDistinct_beats_unconditional`, `dhContractDistinct_strip_hypothesis_distinct_chars`, `dhContractDistinct_coupled_siegel_pocket_exclusion` (`(D, D₀) = (77683, 3)`)
     - `dhContractDistinct_window_hemisphere_widening`, `dhContractDistinct_twin_gate4_and_circleSwitch_upgrade`
2. [DeuringHeilbronnToTwinGate4Bridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/DeuringHeilbronnToTwinGate4Bridge.lean) (`GRH38`)
   - **Theorems:** `page_1_div_385_and_tight_hemisphere_3698_bundle` (`GRH38.1`), `deuringHeilbronn_twin_gate4_siegel_character_dichotomy` (`GRH38.2`), `certified_28_discriminants_g3guard_and_rh_guard_08_16a_bridge` (`GRH38.3`, `1/18732 < 1/5200 < 1/3698`)
3. [Gate4CharacterFTDMOriginWeld.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/Gate4CharacterFTDMOriginWeld.lean) (`R13a→R13b`)
   - **Defs:** `charFTDMLiveChannels`
   - **Theorems:** `single_prime_periodic_fluctuation_bound_and_all_even_moments` (`R13.4`), `gate4_character_ftdm_channel_bank_higher_moment_origin_weld` (`R13.5`), `gate3b_gate4_korial3_origin_pinned_twin_survival_bridge` (`R13.6`), `gate4_character_ftdm_exponential_chernoff_origin_weld`
4. [Gate4Mod210InertSmallFrechetBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/Research/Gate4Mod210InertSmallFrechetBridge.lean) (`R15`)
   - **Defs:** `mod210TwinAdmissible`
   - **Theorems:** `mod210TwinAdmissible_card_eq_15`, `mem_mod210TwinAdmissible_of_rough11`, `gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole` (`R15.1`), `korial3_rough_carrier_squarefree` (`R15.2`), `gate4_korial3_square_immunity_modelB_and_chernoff_mod210_weld` (`R15.3`)

### 1.2 Smoothed Legendre `L⁴` & `ζ`-Zero Moment Spine (`GRH27`, `GRH28`, `GRH33`, `ShellIndexSlack`)
5. [ZeroCountingAndSmoothedLegendreDensity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ZeroCountingAndSmoothedLegendreDensity.lean) (`GRH28` Part 1)
   - **Defs:** `backlundMainTerm`, `backlundDyadicInc`, `backlundDyadicInvSqClosedBound`, `fejerTent`, `fejerShellWeight`, `hannTent`, `smoothedShellPrimeCountSum`, `smoothedShellThetaSum`, `smoothedShellPsiSum`, `fejerMellinTransform`
   - **Theorems:** `backlundMainTerm_nonneg_and_strictMono` (`GRH28.1a`), `backlundMainTerm_dyadic_diff_and_bounds` (`GRH28.1b`), `backlund_dyadic_inv_sq_summable_and_bound` (`GRH28.1c`), `fejerShellWeight_bounds_and_support` (`GRH28.2a`), `smoothedShellPrimeCountSum_le_primeCounting` (`GRH28.2b`)
6. [HemisphereZeroDensityToLegendreBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/HemisphereZeroDensityToLegendreBridge.lean) (`GRH27`)
   - **Defs:** `oddPowerCap` (`∑_{3 ≤ e ≤ log₂((S+1)²-1), e odd} (2/e) log(S+1)`)
   - **Theorems:** `oddDepthGeThree_shell_le_oddPowerCap` (`GRH27.4a`), `oddPowerCap_lt_two_mul_S` (`GRH27.4b`), `chebyshev_psi_theta_grh8_grh14_shell_identity` (`GRH27.4c`), `legendre_prime_free_countercase_forces_neg_twoS_spike` (`GRH27.4d`), `legendre_shell_prime_and_lcmAnchor_jump_of_psi_error` (`GRH27.4e`), `legendreConjectureTarget_of_shortInterval_psi_or_zeroSum` (`GRH27.4f`)
7. [ZeroCountingSmoothedToLegendreBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ZeroCountingSmoothedToLegendreBridge.lean) (`GRH28` Part 2)
   - **Theorems:** `oddPowerCap_lt_S_add_half` (`GRH28.4a`), `smoothedShellPsiSum_sub_theta_le_oddPowerCap` (`GRH28.4b`), `smoothed_legendre_prime_and_lcmAnchor_jump` (`GRH28.4c`), `grh24_crescent_filtered_zero_sum_split` (`GRH28.4d`), `legendreConjectureTarget_of_smoothed_or_grh24_zeroSum` (`GRH28.4e`)
8. [SmoothedLegendreL2VarianceAndPairCorrelation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SmoothedLegendreL2VarianceAndPairCorrelation.lean) (`GRH33`)
   - **Defs:** `fejerPairedDiagEnergy`, `fejerOffDiagComplexTerm`, `fejerPairedOffDiagTerm`, `shellMeanSq`, `fejerShellDelta`, `fejerCutoffT`, `backlundL2DyadicTerm`, `backlundL2TailClosedBound`, `fejerDiagL2Envelope`
   - **Theorems:** `fejerMellinTransform_conj_symmetry` (`GRH33.1a`), `fejerZeroShellSum_l2_diag_offdiag_and_cauchy_schwarz` (`GRH33.1b`), `fejerMellin_l2_pointwise_and_dyadic_decay` (`GRH33.2a`), `backlund_l2_dyadic_tail_summable_and_bound` (`GRH33.2b`), `fejerDiagL2Envelope_le_three_point_one_S_log_S_and_beats_mainSq` (`GRH33.2c`), `markov_chebyshev_exceptional_shells_bound` (`GRH33.4a`), `smoothedShell_prime_of_err_lt_margin_and_almost_all_density` (`GRH33.4b`), `rh_guard24_dyadic_l2_energy_exceeds_single_shell_margin` (`RH-GUARD-24`)
9. [ShellIndexSlack.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellIndexSlack.lean)
   - **Defs:** `shellTop`, `backwardShellSlack`
   - **Theorems:** `last_occupied_square_shell`, `zero_shell_slack_iff`, `shell_slack_twentieth_power` (`(d^20 < S)` via `S^{1/20}`)

### 1.3 Pure-Discrete `T_{z4}` `H_1`, `E_pairs`, Active-Support `κ_+` & Regime-3/Triprime Spine
10. [FourthRootBipartiteLegendreIdentity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean) (`G2.33`)
    - **Defs:** `divSet`, `ownerFiber`, `pairFiber`, `primeBand`, `legendreFourthRootCarrier` (`T_{⌊√S⌋}`), `cubicShellRoughCarrier`
    - **Theorems:** `pointwise_bipartite_lower_and_exact_iff`, `carrier_bipartite_prime_lower_bound`, `carrier_bipartite_prime_eq_of_split`, `legendre_fourthRoot_subset_bipartite_exact`, `legendre_fourthRoot_bipartite_exact_identity`, `legendre_bipartite_pair_pow6_gt_S7`, `legendre_bipartite_edge_card_le_one`, `legendre_bipartite_edge_zero_persistence`, `legendre_quadratic_sawtooth_identity`, `legendre_quadratic_sawtooth_cycle_sum_zero`
11. [CofactorPrimalityAndBatch7Transfers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/CofactorPrimalityAndBatch7Transfers.lean) (`G2.40`)
    - **Defs:** `PrefixMinSummary`
    - **Theorems:** `isRough_mul_iff_of_prime_gt`, `isGuardedRough_pair_mul_iff_cofactor`, `cofactor_regime_classification` (Regime 3: `z < k < (z+1)²`), `h1_odd_carrier_guarded_pair_hit_cofactor_prime_iff`, `legendre_exact_four_term_weighted_split_Q`, `h1_bipartite_lower_bound_with_four_term_cofactor_split`, `weighted_cauchy_schwarz_Q`, `weighted_cauchy_schwarz_pos_dev_Q`
12. [LegendreActiveSupportH1AndLegGuardBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/LegendreActiveSupportH1AndLegGuardBridge.lean) (`G2.53`)
    - **Theorems:** `active_support_kappa_decoupling_and_leg_guard_03_04` (`κ_g = (|C|/|C_pos|) κ_+`), `active_support_h1_prime_floors_immune_to_empty_slots`, `hyperbola_clipped_cofactor_cap_and_gateG6_transfer`
13. [Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean) (`G2.63`)
    - **Defs:** `mixedTriprimeCap` (`Nat.sqrt ((S+1)² / (h * Nat.sqrt S + 1))`), `phiCell`, `mixedSqPrime` (private)
    - **Theorems:** `legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`, `legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss`, `legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction`, `legendre_squareCutoff_subordination_and_cubeFrontier_rotor`
14. [ShellShadowMoments.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellShadowMoments.lean)
    - **Defs:** `physicalRowMargin` (`m ∈ {-2, -1, 0, 1}`)
    - **Theorems:** `physical_row_margin_values`, `shell_shadow_moment_floor` (`∑ (m² + 2m) ≤ 3 |P|`, i.e. `H_1 + (2/3) E_pairs`), `shell_shadow_second_moment_exact`

### 1.4 Run 5 & Run 6 v2 Baselines (What `R6-B` Extends Beyond)
- [track_r3_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_receipt.json) & [track_r3_findings.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r3_findings.md): `T_{z4}` up to `S = 50,000`, `L^2/L^4/L^6` up to `S = 4000`, Goldbach `#128` reflected shells.
- [track_r4_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_receipt.json) & [track_r4_findings.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/track_r4_findings.md): `R15` Mod-210 `InertSmall` on `q ∈ {13, 29, 53}`, `GRH61a` `dhContractDistinct` width benchmarks, `R5-GUARD-T3` diagnosis.
- [v2_d_legendre_one_sided_deficit_and_slack.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run6_RMT_SquierBurau_KatzSarnak_v2/v2_d_legendre_one_sided_deficit_and_slack.py): One-sided normalized-deficit `L⁴` up to `S = 3,000` (`n ≤ 9,006,001`).

---

## 2. Experiment-to-EFT-Target & Guardrail Map (`R6-B1` – `R6-B3`)

| Probe | Exact Scientific Target | Native EFT Symbols Targeted | Guardrails Targeted |
|---|---|---|---|
| **`R6-B1`** | Twin Gate 4 `G4-A` + `G4-B` Explicit Constant Calibration from `GRH61a` `1/42`: Selberg/Heath-Brown upper-bound `G4-B` constants vs. exact `InertSmall_lo + InertSmall_hi` and pure-pulse `S_mm` across `Korial-3` Mod-210 classes (`q ∈ {13, 19, 31, 47, 71, 101}`), plus exact `GRH61a` `1/42` repulsion/Brun–Titchmarsh threshold required for `G4-A` (`SplitSmall = o(\|S_mm\|)` + positive prime mass above `√(hi+2)`). | `dhContractDistinct`, `unconditional_deuring_heilbronn_distinct_chars_tight`, `dhContractDistinct_twin_gate4_and_circleSwitch_upgrade`, `gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole`, `gate3b_gate4_korial3_origin_pinned_twin_survival_bridge` | **`R5-GUARD-T3`** (`G4-A`, `G4-B`, `adversarial_above_sqrt`) |
| **`R6-B2`** | Dyadic Legendre One-Sided `L⁴` Scaled to `2 S₀ = 10,000` (`n ≤ 10⁸`) via Segmented Integer-Division Pulses + Explicit `ζ`-Zero 4-Point Decomposition: `S₀ ∈ {100, 500, 1000, 2500, 5000}` Fejér + `C¹` Hann one-sided normalized-deficit `L⁴` (`oddPowerCap`, `[S₀, 2 S₀]`), plus explicit `ζ`-zero 4-point decomposition (`K_zeros = 60` zeros, diagonal `2 L^{2,2}` vs. off-diagonal `(γ₁, γ₂, γ₃, γ₄)` resonance clusters) isolating the weakest 4-point hypothesis forcing `L⁴ < 1` / `< S^{1/20}`. | `oddPowerCap`, `oddPowerCap_lt_S_add_half`, `smoothedShellPsiSum_sub_theta_le_oddPowerCap`, `fejerTent`, `hannTent`, `fejerMellinTransform`, `fejerZeroShellSum_l2_diag_offdiag_and_cauchy_schwarz`, `markov_chebyshev_exceptional_shells_bound`, `shell_slack_twentieth_power` | **`RH-GUARD-24`**, **`R5-GUARD-L1-L4`** |
| **`R6-B3`** | Pure Discrete Non-Circular Lower Bound Test on `T_{z4}` `H_1 = \|T_{z4}\| - S_1` & `E_pairs`: under strict Square Cutoff `q ≤ S` (zero CubeShell proxies), test non-circular discrete lower bounds on `H_1` and `E_pairs` via `G2.53` active-support `κ_+`, `G2.63` `mixedTriprimeCap`, and anchored Wave-0 / Wave-tail `P_n#` bisection (`6# = 30`, `11# = 2310`, `13# = 30030`) across `S ∈ {50, 100, 200, 500, 1000, 2000}`, diagnosing the Buchstab parity barrier on `H_1` vs. `H_1 + (2/3) E_pairs` (`m = -2` floor). | `legendreFourthRootCarrier`, `legendre_fourthRoot_bipartite_exact_identity`, `cofactor_regime_classification`, `active_support_kappa_decoupling_and_leg_guard_03_04`, `mixedTriprimeCap`, `legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`, `shell_shadow_moment_floor` | **`LEG-GUARD-03/04`**, **`R6-GUARD-L*`** (Buchstab parity barrier on `T_{z4}` linear surplus) |
