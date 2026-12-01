# Research Track `R7-A` Manifest (`Run7_ComplexSmoothFlicker_OSP_Lab`)

> **Compliance (`NFF-LAW-1`–`NFF-LAW-2b`):** Executed strictly inside `ExactFlickerTheorem/research/Run7_ComplexSmoothFlicker_OSP_Lab/`. Zero `.lean` modifications anywhere in the repository, zero `lake`/`lean` invocations, zero forbidden shortcut tokens (`0` AST hits and `0` regex hits across all files). All discrete prime/composite/clock arithmetic uses pure integer-division pulses (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners, and anchored bisection.

---

## 1. Native EFT Modules & Receipts Verified by Read (`NFF-LAW-1`)

1. **`ExactSpecies/PrimeEX/DehydratingPrimeEx.lean`** & **`ExactSpecies/PrimeEX/RehydratingPrimeEx.lean`**
   - `def`: `primeSupportFinset`, `CanonicalSourceRow`, `lpfExactSignature`, `gpfExactSignature`, `DehydratedPrimeEx`, `dehydrateNat`, `rehydrateR`, `rehydrateS`, `rehydrateC`, `rehydrateValue`, `peelOneExponentRole`
   - `theorem`: `lpfExactSignature_unique_history_free`, `dehydrateNat_exponent_sum_eq_eDepthExec`, `one_step_lpf_cofactor_dehydrate_law`, `initial_lpf_ownership_duration_eq_eDepth`

2. **`ExactSpecies/PrimeEX/ExSquareExCubeAbsorbers.lean`**
   - `def`: `localRFactor`, `localSFactor`, `localCFactor`, `toSquareAbsorberPair`, `fromSquareAbsorberPair`, `localSQBTrunc`, `localSQBCATrunc`
   - `theorem`: `local_factors_prod_eq_pow`, `squareAbsorber_global_and_gcd_recovery`, `local_seven_species_factorization`, `local_seven_species_cleared_geometric_sum`

3. **`RiemannHypothesis/Research/SmoothFlickerPSJacobiThetaBridge.lean`**
   - `def`: `smoothWaveSetGroupSum`
   - `theorem`: `smoothWaveSetGroupSum_eq_grid_tsum`, `sum_divisors_moebius_eq_ite_one`, `sum_divisors_moebius_div_eq_totient_div`, `eDepthExec_eq_factorization`, `bigOmega_mul`, `rsc_linExp_cbExp_zero_iff_even`, `isGroup1PseudoSquare_iff_exists_sq_ge_two`, `isSquarefree_iff_rsc_B_ell_zero`, `smoothFlicker_PS_SQ_jacobiTheta_exact`

4. **`RiemannHypothesis/Research/SmoothFlickerThetaAndDilatedConvBridge.lean`**
   - `def`: `smoothModelBEvenOmegaSum`
   - `theorem`: `isGroup1SQA_iff_exists_prime_sq`, `isGroup2PureP2_iff_exists_two_primes`, `smoothFlicker_evenOmega_squareDilated_convolution_and_modelB`, `smoothFlicker_newtonGirard_P2_identity`

5. **`RiemannHypothesis/Research/SmoothFlickerWaveSetPoissonAndSphereBridge.lean`**
   - `def`: `wavesetOrthogonalBand` (`H_{p,e}`), `fiveMarkerAssignment`, `zEFT5Marker`
   - `theorem`: `waveset_pulse_and_bandpass_poisson_smoothing`, `zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge`

6. **`RiemannHypothesis/Research/UnifiedColumnLatticeFPSKClockBridge.lean`**
   - `def`: `ColumnLatticeClock`, `inColumnLattice`, `columnLatticeRowScan`, `columnLatticePulse`, `ofGaussFPSKClock`, `mkEisenColumnLatticeClock`, `ofIdealHNF`, `mirrorBorrow`
   - `theorem`: `inColumnLattice_iff_rowScan`, `columnLatticePulse_eq_one_iff`, `columnLatticePulse_eq_zero_or_one`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, `eisen_column_lattice_witnesses`, `ofIdealHNF_inColumnLattice_iff_rowScan`, `d23_p2_split_ideal_column_lattice_witnesses`, `signed_mirror_borrow_divmod`, `mirrorBorrow_witnesses`, `unified_column_lattice_fpsk_and_mirror_borrow_summary`

7. **`RiemannHypothesis/Research/KatzSarnakGRH8SymplecticFamilyBridge.lean`**
   - `def`: `dirichletCosSum`, `hannFamilyWeight`, `boxcarFamilyAvg`, `hannFamilyAvg`, `fejerTestHat`, `uspOneLevelDensity`, `SymplecticOneLevelDensityChannels`, `BeyondWaxmanFPSKRestorationContract`
   - `theorem`: `hecke_neg_logDeriv_eq_tsum`, `heckePsi_ramified_two`, `heckePsi_gaussConj`, `heckePsi_split_eq_exp`, `hecke_threeChannel_logDeriv_and_grh43b_grh8_wiring`, `dirichletCosSum_mul_sin_half`, `dirichletCosSum_eq_of_sin_ne_zero`, `hannFamilyWeight_nonneg_and_sum_eq_one`, `hannFamilyAvg_eq_dirichletCosSum_diff`, `r6_guard_ks1_boxcar_sidelobe_and_hann_cancellation`, `fejerTestHat_props`, `uspOneLevelDensity_identities`, `beyond_waxman_fpsk_explicit_formula_and_zero_free_wiring`, `katz_sarnak_grh8_symplectic_family_summary`

8. **`RiemannHypothesis/Research/StechkinHigherCosineStripWideningEngine.lean`**
   - `theorem`: `riemannZeta_stechkin_k4_zero_free_1820`, `xiUnitDiskH_hemisphere_crescent_zero_free_tight_1820`, `dirichletL_nonreal_stechkin_k4_zero_free`, `dirichletL_real_stechkin_zero_free_off_real_15000`, `q2_obs_trigPoly_logarithmic_pinch`, `q2_obs_cayley_u1_tangential_pinch`

9. **`RiemannHypothesis/Research/BohrLandauPrimeExMollifierZeroDensityEngine.lean`**
   - `def`: `wheelOneAF`, `wheelMoebiusAF`, `primeExMollifier`
   - `theorem`: `bohrLandau_box_jensen_zero_density`, `bohrLandau_zeta_collar_zero_density`, `primeEx_mollifier_convolution_and_L2_improvement`, `q2_obs_measure_zero_collar_obstruction`

10. **`RiemannHypothesis/Research/DistinctCharDeuringHeilbronnTightEngine.lean`**
    - `theorem`: `unconditional_dh_distinct_tight_core`, `unconditional_deuring_heilbronn_distinct_chars_tight`, `dhContractDistinct_beats_unconditional`, `dhContractDistinct_strip_hypothesis_distinct_chars`, `dhContractDistinct_coupled_siegel_pocket_exclusion`, `dhContractDistinct_window_hemisphere_widening`, `dhContractDistinct_twin_gate4_and_circleSwitch_upgrade`

11. **Prior Run-6 Receipts & Shared Primitives:**
    - `research/Run6_DeepResearch_NextFrontier/{track_r6a_receipt.json, track_r6a_findings.md, RESEARCH_LOG.md}`
    - `research/C4_Gamorial_LowFreq_v4/v4_common.py` (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`, `gauss_primes_and_factorizations`, `eisen_primes_and_factorizations`, `prime_ex_registers`, `_bezout_pos`)

---

## 2. Experiment-to-EFT Symbol & Guardrail Mapping (`R7-A1` – `R7-A3`)

| Probe | Mathematical Objective | Native EFT `def` / `theorem` Anchors | Target Guardrails |
|---|---|---|---|
| **`R7-A1`** (`track_r7a_complex_smooth_flicker_probes.py`) | **2D `ComplexSmoothFlicker` Lossless Dehydrate/Rehydrate, `(u, R, S, C) ↔ (u', A_sq, T)`, All-`k` Absorber Timing & 2D `H_{π,e}` Poisson Bandpass (`N ≤ 25,000`):** Across all primary `ℤ[i]` (`Q1`) and `ℤ[ω]` (`S6`) addresses with `N ≤ 25,000`: (a) verify `100%` lossless 2D `dehydrateNat` / `rehydrateValue` and `(u, R, S, C) ↔ (u', A_sq, T)` (`fromSquareAbsorberPair ∘ toSquareAbsorberPair`), (b) verify all-`k` absorber timing offsets (`ColumnLatticeClock` period/advance congruence, norm scaling `N(d^k) = N(d)^k`, 1-bit chiral carry `{1, -i}` / `{1, -ω}`, zero Hecke phase drift `ψ_k(u) = 1`), (c) verify **2D Smooth Square-Dilated Convolution** + **Model-B `r = -1` cancellation** (`S_EvenΩ_ModelB(-1) + S_EvenΩ == 2 * S_EvenΩPB`, `err ≤ 1e-13`), and (d) verify **2D `H_{π,e}` Poisson bandpass** (`DC = 0`, `\overline{π} ∣ k*` annihilation) on `ℤ[i]` (`4k`) & `ℤ[ω]` (`6k`). | `dehydrateNat`, `rehydrateValue`, `toSquareAbsorberPair`, `fromSquareAbsorberPair`, `squareAbsorber_global_and_gcd_recovery`, `ColumnLatticeClock`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, `smoothFlicker_evenOmega_squareDilated_convolution_and_modelB`, `wavesetOrthogonalBand`, `waveset_pulse_and_bandpass_poisson_smoothing` | `R6-GUARD-P1`, `PVEN-GUARD-E1` |
| **`R7-A2`** (`track_r7a_complex_smooth_flicker_probes.py`) | **2D `ComplexSmoothFlicker` Radial-Angular Hecke-Theta Smoothing (`e^{-π|z|²/X} z^{4k}` & `z^{6k}`) + `H_{π,e}` Bandpass vs `R6-A1` Sharp Cutoff (`α ∈ {0.5, 0.9, 1.25, 1.5, 1.9}`, `K ∈ {100, 200}`):** Replace `R6-A1`'s sharp prime-norm cutoff `p ≤ exp(α L_avg)` with smooth 2D Hecke-theta weight `exp(-π N(z) / X_α) · ψ_k(z)` (both scale-matched `X_α = π exp(α L_avg)` and canonical theta `X_α = exp(α L_avg)`) plus `H_{π,e}` bandpass verification, comparing split-prime `p¹` lift, `USp` prediction `1 - ∫₀¹ ĝ(u) du`, variance `Diag + OffDiag` (`[0, π/K]`, `(π/K, 3π/K]`, `(3π/K, 4π/K]`), and `R6-GUARD-KS2` Poisson onset threshold `α_thresh` against sharp Fejér. | `heckeTheta4k`, `heckeHarmonicCoeff`, `hecke_harmonic_lattice_reality`, `heckePsi_split_eq_exp`, `hannFamilyWeight_nonneg_and_sum_eq_one`, `r6_guard_ks1_boxcar_sidelobe_and_hann_cancellation`, `uspOneLevelDensity_identities`, `BeyondWaxmanFPSKRestorationContract`, `waveset_pulse_and_bandpass_poisson_smoothing` | `R6-GUARD-KS1`, **`R6-GUARD-KS2`** |
| **`R7-A3`** (`track_r7a_complex_smooth_flicker_probes.py`) | **SmoothFlicker `C¹` Hann & `C^∞` Gaussian-Mellin Integration Over `GRH61a` (`1/42`) + `GRH60b` Zero-Density Collar vs `R6-GUARD-T4`:** Replace unsmoothed pointwise `G4-A` bounds with genuine Mellin-weighted integrals (`C¹` Hann `O((1+|γ|)^{-3})` and `C^∞` Gaussian-Mellin `exp(σ_v^2((1-β)^2 - γ^2)/2)`) over `1 - β(γ)` combining `GRH61a`'s `1/42` strip (`unconditional_dh_distinct_tight_core`) + `GRH60b` Stechkin (`1/1410`, `1/15000`) + Bohr–Landau (`O(T)`) & zero-density collars (`Q^{A(1-σ)}`), comparing effective smoothed `k_req(ε)` against `R6-GUARD-T4`'s `1,162.9`. | `unconditional_dh_distinct_tight_core`, `dhContractDistinct_beats_unconditional`, `dirichletL_nonreal_stechkin_k4_zero_free`, `dirichletL_real_stechkin_zero_free_off_real_15000`, `bohrLandau_box_jensen_zero_density`, `primeEx_mollifier_convolution_and_L2_improvement`, `zEFT5Marker_deriv_u_zero_and_sphere_weil_bridge` | **`R6-GUARD-T4`**, `R7-GUARD-*` |
