# Track `R3` Native EFT Manifest (`MANIFEST_R3.md`)

> **Scope & Compliance (`NFF-LAW-1`):** Read-only symbol manifest mapping every mandatory EFT Lean module and `R5-C` probe before authoring Python probes in `ExactFlickerTheorem/research/Run5_DeepResearch_L3_T4/`. Zero `.lean` edits, zero `lake`/`lean` calls, zero `ES_Zeros`/`FiberSpace`/`FiveUP` imports.

---

## 1. Mandatory Native EFT `.lean` Modules (`13` + Cross-Referenced `#140`/`F37`)

### 1.1 [KorialFTDMFilterBank.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/KorialFTDMFilterBank.lean) (`#125`, `LegendreClosure`)
- **Defs:** `korial`, `korialTwinCenter`, `wOrthZ`, `channelHitCount`, `parsevalE2Q`
- **Theorems:**
  - `wOrthZ_eq_ite_dvd` (`wOrthZ q n = if q ∣ n then q - 1 else -1`)
  - `factorial_dvd_korial` (`#125.1`), `korial_captures_window_primes` (`#125.2`), `korial_half_factorial_captures_all_primes` (`#125.3`)
  - `korial_twin_corridor_composite`, `korial_twin_corridor_composite_of_natAbs_le` (`#125.4`)
  - `korial_spectral_partition` (`#125.5`: 4-band partition `P_base`, `P_sub`, `P_notch`, `P_high`)
  - `wOrthZ_dc_locked_on_korial_frames` (`#125.6`), `wOrthZ_ac_zero_mean_on_uncaptured` (`#125.7`), `wOrthZ_pairwise_orthogonal_full_frame` (`#125.8`)
  - `parsevalE2Q_nonneg` (`#125.9a`, `LEG-GUARD-04`), `parsevalE2Q_expand` (`#125.9b`), `parsevalE2Q_short_cell` (`#125.9c`)
  - `parsevalE2Q_filter_bank_additive` (`#125.10a`), `korial_lighthouse_dipole_coupling` (`#125.10b`)

### 1.2 [LegendreSingleSquareShellCapstone.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreSingleSquareShellCapstone.lean) (`#128`, `LegendreClosure`)
- **Defs / Structures:** `LegendreConjectureTarget`, `FirstIncidenceFloor`, `SingleSquareShell`, `bp1RoughSurvivors`, `bp2Primes`, `primesOnSubset`, `bp2ClosedOnSubset`, `bp2OwnerFiberOnSubset`, `bp2ClosedSlots`, `survivingPrimesInBP1`, `goldbachReflectedShellSubset`, `ThreeBandCapacityCert`, `LegendreThreeBandMarginAbove` (Open Gate `G6`)
- **Theorems:**
  - `gate1_minFac_sq_le_of_composite` (`#128.1a`), `gate1_inactive_above_sqrt` (`#128.1b`), `gate1_saddle_above_exact_two_hits` (`#128.2`), `gate1_saddle_below_at_least_four_hits` (`#128.3`)
  - `subset_bp2_zero_self_overlap_and_exact_owner_witness` (`#128.4`, retains `WaveShearQuotientWitness`)
  - `subset_single_square_shell_exact_partition` (`#128.5a`), `single_square_shell_exact_partition` (`#128.5b`)
  - `subset_bp2_card_eq_sum_owner_fibers` (`#128.6`)
  - `prime_in_subset_of_owner_budget_lt` (`#128.7`)
  - **`goldbach_pair_of_reflected_shell_owner_budget_lt` (`#128.8`)** (piggybacked Goldbach transfer on `goldbachReflectedShellSubset`)
  - `parsevalE2Q_short_cell_jammed_lower_bound` (`#128.9`)
  - `prime_exists_of_squareCutoff_capacity` (`#128.10a`, zero `hCube`), `prime_exists_of_threeBandCapacityCert` (`#128.10b`)
  - `legendre_finite_prefix_verified` (`#128.11`, `1 ≤ S ≤ 32`), **`legendre_conjecture_of_threeBandMargin` (`#128.12`, Gate `G6`)**
  - `nextPrime_gap_le_four_sqrt_add_two_of_legendre` (`#128.13`), `firstIncidenceFloor_of_gap_bound` (`#128.14a`), `firstIncidenceFloor_of_legendre` (`#128.14b`), `nextPrime_gate1_active_owner_and_kLike_floor` (`#128.15`)

### 1.3 [LegendreWaveSumAndPvenFreeWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean) (`#143`, `LegendreClosure`)
- **Theorems:**
  - `legendre_bracket_sq_step_eq_two_n_add_one` (`(n+1)^2 = n^2 + (2n+1)`)
  - `legendre_open_window_zero_squares` (zero `SQ-A` / `PS_SQ` squares inside `(n^2, (n+1)^2)`)
  - `legendre_composite_owned_by_pven_le_n` (`m.minFac ≤ n`, `m.minFac < m / m.minFac`, `inSignedPvenComp m.minFac m`)
  - `legendre_shell_bp1_survivor_prime_or_bp2_distinct_pven` (`bp1RoughSurvivors` element is prime or distinct-factor signed Pven composite in `(z3, S]`)

### 1.4 [ShellShadowMoments.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellShadowMoments.lean) (`MirroredMUR`)
- **Defs:** `physicalRowMargin` (signed physical score `m(n) ∈ {-2, -1, 0, 1}`)
- **Theorems:**
  - `physical_row_margin_values` (`-2 ≤ m ≤ 1` and `m = 1 ↔ n ∈ primesOnSubset T`)
  - **`shell_shadow_moment_floor`** (`∑ n ∈ D, ((m n)^2 + 2 * m n) ≤ 3 * (primesOnSubset T).card`, annihilating `m = -2` triples and keeping `m = -1` negative!)
  - `shell_shadow_second_moment_exact` (`∑ n ∈ D, ((m n)^2 + m n) = 2 * ((primesOnSubset T).card + |{m = -2}|)`)
  - `reflected_prime_card_eq_frame` (bijects primes in upper clip `T` with native `FlickerFTDMTransmission.frameWinners width (2 * M)`)
  - `received_frame_count_of_shadow_moments` (joint exact count + quadratic floor on reflected frame winners)

### 1.5 [ShellIndexSlack.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/MirroredMUR/ShellIndexSlack.lean) (`MirroredMUR`)
- **Defs:** `shellTop` (`S * (S + 2)`), `backwardShellSlack` (`S - (floorPrime (shellTop S)).sqrt`)
- **Theorems:**
  - `last_occupied_square_shell`, `zero_shell_slack_iff` (`backwardShellSlack S = 0 ↔ ∃ p, ...`)
  - `shell_slack_step_of_empty`, `empty_run_le_shell_slack`, `shell_slack_cost`
  - **`shell_slack_twentieth_power`** (`(shellTop S - floorPrime (shellTop S))^40 ≤ (shellTop S)^21 → (backwardShellSlack S)^20 < S`, i.e. `d < S^{1/20}` cap!)
  - `last_shell_prime_has_unit_amplitude`

### 1.6 [FourthRootBipartiteLegendreIdentity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean) (`G2.33`)
- **Defs:** `divSet`, `ownerFiber`, `pairFiber`, `primeBand`, `legendreFourthRootCarrier` (`T_{⌊√S⌋}`), `cubicShellRoughCarrier`
- **Theorems:**
  - `pointwise_bipartite_lower_and_exact_iff`, `sum_ownerFiber_card_eq_sum_divSet`, `sum_pairFiber_card_eq_sum_mul_divSet`
  - `carrier_bipartite_prime_lower_bound`, `carrier_bipartite_prime_eq_of_split`
  - `legendre_sqrt_le_cbrt_le_self`, `legendre_two_mul_le_cbrt_sq`
  - **`legendre_fourthRoot_subset_bipartite_exact`**, **`legendre_fourthRoot_bipartite_exact_identity`** (zero-slack `∀ S ≥ 1`)
  - `legendre_bipartite_pair_pow6_gt_S7`, `legendre_bipartite_edge_card_le_one` (`S ≥ 64`), `legendre_bipartite_edge_zero_persistence`, `legendre_bipartite_four_S_add_four_lt_pq` (`S ≥ 4103`)
  - `legendre_quadratic_sawtooth_identity`, `legendre_quadratic_sawtooth_cycle_sum_zero`
  - `cubic_shell_fourthRoot_bipartite_exact_identity` (`C ≥ 2`)
  - **`hasGoldbachPair_of_reflected_fourthRoot_bipartite_margin`** (reflected square-shell Goldbach bridge `#128`)

### 1.7 [CofactorPrimalityAndBatch7Transfers.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/CofactorPrimalityAndBatch7Transfers.lean) (`G2.40`)
- **Structures / Defs:** `PrefixMinSummary` (`.id`, `.single`, `.comp`, `.ofList`)
- **Theorems:**
  - `isRough_mul_iff_of_prime_gt`, `isGuardedRough_pair_mul_iff_cofactor`
  - **`cofactor_regime_classification`** (4-regime classification, especially **Regime 3**: `z < k < (z + 1)^2 ⇒ isGuardedRough z (p * q * k) ↔ k.Prime`)
  - **`h1_odd_carrier_guarded_pair_hit_cofactor_prime_iff`**
  - `legendre_exact_four_term_weighted_split_Q`, `h1_bipartite_lower_bound_with_four_term_cofactor_split`
  - `weighted_cauchy_schwarz_Q`, `weighted_cauchy_schwarz_pos_dev_Q`
  - `cubic_R2_goldbach_of_one_sided_energy_Q`, `cubic_R2_goldbach_of_square_guarded_energy_Q`
  - `phase_histogram_dispersion_and_max_sq_Q`, `progression_residue_multiplicity_le`, `distinct_phase_cell_energy_multiplicity_bound_Q`
  - `ratchet_signed_four_term_compilation`, `ratchet_full_sample_reset_replay`, `rail_quotient_reflection_and_signed_step`, `extremis_child_clip_mono`, `prefixMinSummary_monoid_and_exact_chain_min`, `conditional_pair_sum_inclusion_exclusion_Q`

### 1.8 [LegendreActiveSupportH1AndLegGuardBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/LegendreActiveSupportH1AndLegGuardBridge.lean) (`G2.53`)
- **Theorems:**
  - **`active_support_kappa_decoupling_and_leg_guard_03_04`** (`κ_g = (|C| / |C_pos|) * κ_+`, `1 ≤ κ_+`, uniform-weight `κ_+ = 1` immunity to `LEG-GUARD-03/04`)
  - **`active_support_h1_prime_floors_immune_to_empty_slots`** (uncentered & centered Cauchy–Schwarz on `S_act = S_P ∪ S_Cpos` strictly dominates geometric `S_C`)
  - `hyperbola_clipped_cofactor_cap_and_gateG6_transfer` (hyperbola bracket + `#150` `RationalPincer` + primorial IE + `#128` Gate `G6`)

### 1.9 [Batch18PredictiveLPFCapAndAnchorSwitching.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Batch18PredictiveLPFCapAndAnchorSwitching.lean) (`G2.56`)
- **Theorems:**
  - **`goldbach_predictive_firstOwner_lpf_cap_and_retention_gate`** (`B_set.card ≤ B_head.card + ∑ p ∈ P_tail, U p`, moving-carrier balance `W1 + K + B = W0 + J + R`)
  - **`goldbach_reduced_f37_shift_congruence_exact`** (`(A/g) * Δ ≡ s/g [MOD v/g] ↔ A * Δ ≡ s [MOD v]`, `k`-step lifting without large modular inverses)
  - **`legendre_frozenPartition_anchor_switching_and_60060_tie`** (whole-shell frozen-partition anchor switching + `{210, 420, 2310, 4620, 60060}` tie)

### 1.10 [Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean) (`G2.63`)
- **Defs:** `mixedTriprimeCap` (`Nat.sqrt ((S + 1)^2 / (h * Nat.sqrt S + 1))`), `phiCell`, `mixedSqPrime` (private)
- **Theorems:**
  - **`legendre_mixedTriprime_singleHit_and_natTruncation_ceiling`** (`p^2 * q` unique factorization, single-hit cap `2S + 1 < (h√S + 1)^2 ≤ p^2`, extinction at `S = 81 (h=2), 4119 (h=4), 262239 (h=8)`)
  - `legendre_cellwise_parityLoss_exact_and_T_le_two_zeroLoss` (`2 * min D_K (P_K / 2)` parity loss, `T_K ≤ 2` zero-loss rigidity)
  - `legendre_noncircular_typeII_bridge_and_zeroPrime_obstruction` (Type-II `∑ Q_K < ∑ T_K → ∃ p`, `#128` Gate `G6`, zero-prime obstruction)
  - `legendre_squareCutoff_subordination_and_cubeFrontier_rotor` (`isqrtExec ((S+1)^2 - 1) = S`, `#147` `omegaQuarterTurnRotor`)

### 1.11 [ZeroCountingSmoothedToLegendreBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ZeroCountingSmoothedToLegendreBridge.lean) (`GRH28` Part 2)
- **Re-exported Defs/Thms:** `backlundMainTerm`, `backlundDyadicInc`, `fejerTent`, `fejerShellWeight`, `hannTent`, `smoothedShellPrimeCountSum`, `smoothedShellThetaSum`, `smoothedShellPsiSum`, `fejerMellinTransform`, `fejerZeroShellSum`, `rh_guard19a_fejer_low_zero_barrier`, `grh24_crescent_zero_exclusion_and_damping`, `smoothed_ibp_eliminates_endpoint_jump`, `zeroDensity_crossovers_and_rh_guard19b`, `rh_guard19c_grh24_edge_obstruction`
- **Own Theorems:**
  - `oddPowerCap_lt_S_add_half` (`GRH28.4a`, `∀ S ≥ 1`)
  - `smoothedShellPsiSum_sub_theta_le_oddPowerCap` (`GRH28.4b`)
  - `smoothed_legendre_prime_and_lcmAnchor_jump` (`GRH28.4c`)
  - `grh24_crescent_filtered_zero_sum_split` (`GRH28.4d`)
  - `legendreConjectureTarget_of_smoothed_or_grh24_zeroSum` (`GRH28.4e`)

### 1.12 [SmoothedLegendreL2VarianceAndPairCorrelation.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SmoothedLegendreL2VarianceAndPairCorrelation.lean) (`GRH33`)
- **Defs:** `fejerPairedDiagEnergy`, `fejerOffDiagComplexTerm`, `fejerPairedOffDiagTerm`, `shellMeanSq`, `fejerShellDelta`, `fejerCutoffT`, `backlundL2DyadicTerm`, `backlundL2TailClosedBound`, `fejerDiagL2Envelope`, `sincPi`, `montgomeryPairKernel`, `montgomeryFormFactor`, `gueLinearStatVariance`, `goldstonMontgomeryAlpha`, `selbergClusterFactor`
- **Theorems:**
  - `fejerMellinTransform_conj_symmetry` (`GRH33.1a`)
  - `fejerZeroShellSum_l2_diag_offdiag_and_cauchy_schwarz` (`GRH33.1b`)
  - `fejerMellin_l2_pointwise_and_dyadic_decay` (`GRH33.2a`), `backlund_l2_dyadic_tail_summable_and_bound` (`GRH33.2b`), `fejerDiagL2Envelope_le_three_point_one_S_log_S_and_beats_mainSq` (`GRH33.2c`)
  - `montgomeryPairKernel_and_formFactor_bounds` (`GRH33.3a`), `gueLinearStatVariance_non_aliasing_identity_and_reduction` (`GRH33.3b`), `goldstonMontgomery_mainBand_highTail_vs_selberg` (`GRH33.3c`)
  - `markov_chebyshev_exceptional_shells_bound` (`GRH33.4a`), `smoothedShell_prime_of_err_lt_margin_and_almost_all_density` (`GRH33.4b`)
  - **`rh_guard24_dyadic_l2_energy_exceeds_single_shell_margin`** (`RH-GUARD-24`: `(X + 1/2)^2 < (1/3) X^2 log X` for `X ≥ 24`)

### 1.13 [ImaginaryPvenWellOrderAndBurauGapBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ImaginaryPvenWellOrderAndBurauGapBridge.lean) (`#14a`)
- **Defs:** `eisenLexKey`, `eisenLexLT`, `eisenLexLE`, `IsEisenLPF`, `IsEisenGPF`, `d23MemIdeal`, `d23IdealContained`, `gaussNormConj`, `eisenNormConj`, **`oddPvenLabeledGapPolynomial`**, `rowCompositeRunPolynomial`, `pvenToRunLengthHom`, `gaussLPFOf`, `rowBaseX`, `gaussRowPrimeIndices`, `gaussRowPvenGapPoly`
- **Theorems:**
  - `exists_isEisenLPF`, `exists_isEisenGPF`, `eisenLPF_square_cutoff`, `eisenAnchoredVoronoi_firstOwner_partition`
  - `gauss_oddNorm_preFilter_classes_and_mod4`, `eisen_oddNorm_preFilter_classes`, `d23_dyadic_split_ideal_screen`, `pven_guard_e1_eisenstein_dyadic_priority`
  - `gaussWindow_derived_firstOwner_partition`, `gauss_conjugation_support_and_owner_flip_iff`, `pven_guard_conj_tie_witnesses`
  - `pvenToRunLengthHom_markedInteriorGapPolynomial`, **`pvenToRunLengthHom_oddPvenLabeledGapPolynomial`**, `oddPvenLabeledGapPolynomial_113_127_witness`, `gaussRowPvenGapPoly_y1_40_to_54_witness`, `imaginary_pven_well_order_and_burau_gap_summary`

### 1.14 Cross-Referenced Mod-12 & Signed Mirror Borrow (`#140` / `F37`)
- [Mod12SquareImmunityAndF37.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Goldbach/Research/PairedContinuation/Mod12SquareImmunityAndF37.lean): `HasGoldbachPair`, `EvenMod12Subfamily` (`E00, E02, E04, E06, E08, E10`), `classifyEvenMod12`, `trackOfSubfamily`, `mod30WheelSquareImmunityTier`, `ReflectedWaveAddress`, `mkReflectedWaveAddress` (signed mirror borrow `borrow = if E % A < rL then 1 else 0`), `lowerWavePhase`, `targetPhaseShift`, `upperWavePhaseInverted`, `upperWavePhase_eq_lower_add_targetShift` (`F37`), `waveClockHitCountNat`, `upperWaveHitCount_eq_waveClockHitCountNat`.

---

## 2. Baseline `R5-C` Python Probe ([r5_c_legendre_short_window_and_pven_moment.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run5_PreFormalization_Probes/r5_c_legendre_short_window_and_pven_moment.py))
- **Already covered in `R5-C` (`run_r5_c`):**
  - Direction `L-A`: Fejér-smoothed fluctuations `Δ_Fej(S)` on `S ∈ [100..2000]`, short-window `L^2` over `H = ⌊√S₀⌋` and dyadic `L^2`/`L^4` kurtosis (`2.857–3.156`) for `S₀ ∈ {250, 500, 1000, 1500}`, locking **`R5-GUARD-L1`**.
  - Direction `L-B`: Exact `T_{z4}` quadratic shadow floor `⌈(H_2 + 2 H_1)/3⌉` (`99.34%–100.00%` capture) and odd Pven-labeled Burau owner counts for `S ∈ {100, 316, 1000, 1500}`.
- **What Track `R3` extends cleanly beyond `R5-C`:**
  1. **`R3.1`:** Scales pure-pulse `T_{z4}` up to `S = 50,000` (`(S+1)² ≈ 2.5×10⁹`) via exact `(S², (S+1)²)` interval integer-division pulse arithmetic (no `2.5e9` arrays!), computes `|T_{z4}|`, `S_1(T_{z4})`, `E_pairs(T_{z4})`, `H_1`, `H_2`, triple annihilation, capture ratio, Pven-Burau gap statistics, AND tests non-circular lower bounds on `E_pairs(T_{z4})` fusing `G2.53` `κ_+`, `G2.40` Regime-3 prime-cofactor equivalence, and `G2.63` `mixedTriprimeCap` while checking `LEG-GUARD-03/04` immunity.
  2. **`R3.2`:** Evaluates `GRH33` `L^2`, `L^4`, `L^6` moments for BOTH Fejér and `C¹` Hann (`GRH28`) kernels across `H = S^θ` (`θ ∈ {1/4, 1/2, 3/4}`) and dyadic blocks, comparing empirical exceptional-shell counts `N_exc` against `ShellIndexSlack`'s `S^{1/20}` cap (`(B-p)^40 ≤ B^21 ⇒ d^20 < S`) and mapping where `L^4`/`L^6` clears `RH-GUARD-24`/`R5-GUARD-L1`.
  3. **`R3.3`:** Piggybacked Goldbach `#128` reflected square shells across all 6 Mod-12 rails (`E00/E06`, `E04/E10`, `E02/E08`) combining `T_{z4}` `m = -2` quadratic triple-annihilation, signed mirror borrow `b = [r_x > r_E]`, and `G2.56` reduced `F37` `+2` shifts under strictly pure `PA-PA` (`0` `P-2`/`SQ-A` leakage).
