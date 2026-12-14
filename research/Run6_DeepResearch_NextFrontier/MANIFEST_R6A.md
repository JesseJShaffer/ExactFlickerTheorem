# Research Track `R6-A` Manifest (`Run6_DeepResearch_NextFrontier`)

> **Compliance (`NFF-LAW-1`–`NFF-LAW-6`):** Strictly isolated inside `ExactFlickerTheorem/research/Run6_DeepResearch_NextFrontier/`. Zero `.lean` modifications anywhere in the repository, zero `lake`/`lean` invocations, zero forbidden shortcut calls or banned legacy module references. All discrete prime/composite/clock arithmetic uses pure integer-division pulses (`b_pulse_z`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`), Square Cutoff `q ≤ ⌊√U⌋` only, full `(t_wave, r_slot, u_cof, rem)` carriers, disjoint Pven owners `q > 2`, and oriented `a > b > 0` Squier selection.

---

## 1. Native EFT Modules & Receipts Verified by Read (`NFF-LAW-1`)

1. **`RiemannHypothesis/Research/HeckeAllKThreeFourOneZeroFreeBridge.lean`**
   - `def` / symbols referenced: `zetaQi`, `heckeLFunction`, `heckeLogTermDeriv`, `heckePsiSum`
   - `theorem`: `hecke_three_four_one_logDeriv_nonneg`, `hecke_three_four_one_norm_prod_ge_one`, `heckeLFunction_ne_zero_of_re_eq_one`, `heckeLFunction_deLaValleePoussin_zero_free`, `hecke_allK_threeFourOne_zeroFree_summary`

2. **`RiemannHypothesis/Research/GuinandWeilHorizontalCapDecayBridge.lean`**
   - `def`: `layerEnumRho`, `layerEnumMult`, `dirichletArchAndPoleSide`, `zetaArchAndPoleSide`
   - `theorem`: `pigeonhole_good_height`, `completedLFunction_good_height_and_horiz_bound`, `xiZeta_good_height_and_horiz_bound`, `tendsto_logSq_add_exp_mul_gauss_zero`, `summable_log_mul_gauss_nat`, `primitive_dirichlet_contourResidueShiftContract_discharge`, `riemannZeta_contourResidueShiftContract_discharge`, `primitive_dirichlet_weilExplicitFormula_unconditional_discharge`, `riemannZeta_weilExplicitFormula_unconditional_discharge`, `guinandWeil_wall1_unconditional_discharge_summary`

3. **`RiemannHypothesis/Research/UnifiedColumnLatticeFPSKClockBridge.lean`**
   - `def`: `ColumnLatticeClock`, `inColumnLattice`, `columnLatticeRowScan`, `columnLatticePulse`, `ofGaussFPSKClock`, `mkEisenColumnLatticeClock`, `ofIdealHNF`, `mirrorBorrow`
   - `theorem`: `inColumnLattice_iff_rowScan`, `columnLatticePulse_eq_one_iff`, `columnLatticePulse_eq_zero_or_one`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, `eisen_column_lattice_witnesses`, `ofIdealHNF_inColumnLattice_iff_rowScan`, `d23_p2_split_ideal_column_lattice_witnesses`, `signed_mirror_borrow_divmod`, `mirrorBorrow_witnesses`, `unified_column_lattice_fpsk_and_mirror_borrow_summary`

4. **`RiemannHypothesis/Research/AllKPowerAbsorberEulerAndLogFreeRatioBridge.lean`**
   - `def`: `isKPowerFree`, `kFreePart`, `kRootPart`, `isKthPower`, `ppFinset`, `ppOddDepth1`, `ppEvenDepth`, `ppOddDepthGe3`
   - `theorem`: `allK_powerAbsorber_unique_factorization`, `eft_allK_logFree_euler_reconstitution`, `allK_powerAbsorber_euler_decoupling_on_re_gt_one`, `ppFinset_lcmAnchor_and_grh8_partition`, `rationalFlickerCharRatio_ppFinset_lcmAnchor_law`, `allK_circleSwitch_and_deuringHeilbronn_hemisphere_bridge`

5. **`RiemannHypothesis/Research/FiniteCutoffEvenDepthPsiFolding.lean`**
   - `def`: `psiChi`, `thetaDepthOneChi`, `isOddPrimePowGeThree`, `isEvenPrimePow`, `oddDepthGeThreeChi`, `cubeRootPrimeCount`
   - `theorem`: `psiChi_exact_three_way_even_depth_split` (`GRH8.1`), `psiChi_recursive_two_pow_root_tower_unfolding` (`GRH8.2`), `norm_oddDepthGeThreeChi_le_half_primeCount_cbrt_mul_log` (`GRH8.3`), `psiChi_sub_thetaDepthOneChi_sqrt_bound_and_grh_equiv` (`GRH8.4`), `even_depth_LSeries_analytic_and_pole_isolation_on_half_plane` (`GRH8.5`)

6. **`RiemannHypothesis/Research/ImaginaryPvenWellOrderAndBurauGapBridge.lean`**
   - `def`: `eisenLexKey`, `eisenLexLT`, `eisenLexLE`, `IsEisenLPF`, `IsEisenGPF`, `d23MemIdeal`, `d23IdealContained`, `gaussNormConj`, `eisenNormConj`, `oddPvenLabeledGapPolynomial`, `rowCompositeRunPolynomial`, `pvenToRunLengthHom`, `gaussLPFOf`, `rowBaseX`, `gaussRowPrimeIndices`, `gaussRowPvenGapPoly`
   - `theorem`: `isEisenLPF_unique`, `isEisenGPF_unique`, `exists_isEisenLPF`, `exists_isEisenGPF`, `eisenLPF_square_cutoff`, `eisenAnchoredVoronoi_firstOwner_partition`, `gauss_oddNorm_preFilter_classes_and_mod4`, `eisen_oddNorm_preFilter_classes`, `d23_dyadic_split_ideal_screen`, `pven_guard_e1_eisenstein_dyadic_priority`, `gaussWindow_derived_firstOwner_partition`, `gauss_conjugation_support_and_owner_flip_iff`, `pven_guard_conj_tie_witnesses`, `pvenToRunLengthHom_markedInteriorGapPolynomial`, `pvenToRunLengthHom_oddPvenLabeledGapPolynomial`, `oddPvenLabeledGapPolynomial_113_127_witness`, `gaussRowPvenGapPoly_scalar_collapse`, `gaussRowPvenGapPoly_y1_40_to_54_witness`, `imaginary_pven_well_order_and_burau_gap_summary`

7. **`FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean`**
   - `def`: `orthCombWeightInt`, `burauStep`, `burau4Left`, `burau4Right`, `chi4BurauParam`, `gaussFTDMWeight`, `gaussTripleHolomorphicEnergy`, `gaussTripleHermitianEnergy`
   - `theorem`: `orthCombWeightInt_nat_compat`, `orthCombWeightInt_neg_refl`, `burauStep_iter_two`, `burauStep_iter_four_eq_id_of_absorber_poly`, `burau4_yang_baxter`, `chi4BurauParam_sq_eq_chi4`, `chi4BurauParam_iter_four_eq_id`, `burauStep_gaussConj_comm`, `inert_prime_step_two_middle_neg`, `gaussFTDMWeight_holomorphic_vs_hermitian_energy`, `gaussFTDMWeight_neg_refl`, `gaussBurau_i_energy_absorption`, `gaussMirror_even_real_and_odd_imag_neg_sq`

8. **Prior Run-6 Receipts & Shared Primitives:**
   - `RiemannHypothesis/Research/GaussianNineChannelFPSKAndHRegBridge.lean` (`heckePsi`, `heckePsi_conjugate_split_separation`, `heckeHarmonicCoeff`, `heckeLambda`, `c5_guard_1_hecke_strip`)
   - `research/Run6_RMT_SquierBurau_KatzSarnak_v2/{run6_v2_receipt.json, v2_a_burau_hecke_local_factor_and_transport.py, v2_b_owner_sensitive_nonbacktracking_burau.py, v2_c_eft_waxman_and_beyond_alpha1.py}`
   - `research/Run6_Imaginary5UP_DualProcessions/imaginary_5up_dual_processions_receipt.json`
   - `research/C4_Gamorial_LowFreq_v4/v4_common.py`

---

## 2. Experiment-to-EFT Symbol & Guardrail Mapping (`NFF-LAW-4`)

| Probe | Mathematical Objective | Native EFT `def` / `theorem` Anchors | Target Guardrails |
|---|---|---|---|
| **`R6-A1`** (`track_r6a_waxman_eisenstein_ldl_probes.py`) | **Beyond-Waxman `α > 1` `FPSK` Collision Decomposition & Eisenstein Weight-`6k` Smooth-Hann Family:** (a) On `ℤ[i]` (`4kθ_p`, `K ∈ {150, 300}`, `α ∈ {1.25, 1.50, 1.90}`), decompose both the 1-level smooth-Hann lift `+(α - 1)^2 / (2α)` across `K·4θ_p` resonant bands and the 2nd-moment split-prime pair variance `E_k[(S_split)^2]` binned by `|4(θ_{p₁} ± θ_{p₂})|` into diagonal (`p₁ = p₂`), near-resonant `FPSK` collision pairs, and non-resonant bulk; (b) Construct pure-pulse Eisenstein `ℤ[ω]` primes (`a² - ab + b²`, inert `q ≡ 2 (mod 3)`, ramified `p = 3`, weight `6k` character `ψ_k(z) = z^{6k} / N(z)^{3k}`), run smooth-Hann family averages across `α ∈ {0.5, 0.9, 1.25, 1.50, 1.90}` (`K ∈ {150, 300}`), and test `1 - α/2` vs `1/(2α)` + `+(α - 1)^2/(2α)`. | `hecke_three_four_one_logDeriv_nonneg`, `heckeLFunction_deLaValleePoussin_zero_free`, `primitive_dirichlet_weilExplicitFormula_unconditional_discharge`, `allK_powerAbsorber_euler_decoupling_on_re_gt_one`, `psiChi_exact_three_way_even_depth_split` (`GRH8.1`), `even_depth_LSeries_analytic_and_pole_isolation_on_half_plane` (`GRH8.5`), `heckePsi`, `heckePsi_conjugate_split_separation` | `R6-GUARD-KS1` (`-1/K` pole sidelobe in boxcar vs smooth Hann), **`R6-GUARD-KS2`** (finite-`K` Poisson shift `2/L_avg`, `p=2` inert vs ramified shift in `ℤ[ω]`, and `α > 1` Bateman–Horn / bilinear sieve threshold) |
| **`R6-A2`** (`track_r6a_waxman_eisenstein_ldl_probes.py`) | **Moving-Prime `LDL^†` `T_{12}` Ordered Wave-Product Spectra & Owner-Erasure Control:** Using strictly pure-pulse (`b_pulse_z`-only) Hybrid `5UP` `F_sq` streams (`a > b > 0`), form closed moving-prime transported Burau words `W_N = T_{N,1} ∏_{r=1}^N (T_{r-1,r} M_{j_r}(t_r))` across `N ∈ {20, 50, 100, 250, 500}` Squier-cone primes (`u^4 + v^4 > 6 u^2 v^2`): verify `100%` unit-circle lock (`max ||λ| - 1| < 1e-9`), run mandatory owner-erasure controls (Pven owners replaced by `1` + constant `t = 1`, and Pven-only erasure), compare eigenangle spacings / `M_3(2k)` vs `U(3)` Haar / CUE, verify `det` `m=3` resonance elimination vs `V2-B`, and measure `Tr(W_N^m) ↔ ∑ ψ_k(π)` and exact determinant-Hecke product correlation. | `burauStep`, `burauStep_iter_four_eq_id_of_absorber_poly`, `burau4_yang_baxter`, `chi4BurauParam_sq_eq_chi4`, `gaussBurau_i_energy_absorption`, `oddPvenLabeledGapPolynomial_113_127_witness`, `gaussRowPvenGapPoly_y1_40_to_54_witness`, `pven_guard_conj_tie_witnesses` | `R6-GUARD-S3` (untransported moving-seed unit-circle failure fixed by `LDL^†`), `V2-B` `m=3` fixed-seed `det` resonance, `PVEN-GUARD-CONJ` |
| **`R6-A3`** (`track_r6a_waxman_eisenstein_ldl_probes.py`) | **Large-Norm Hybrid `5UP` Cayley-Circle & `ColumnLatticeClock` Coupling (`N ≤ 50,000`):** Across all `ℤ[i]` (`Q1`) and `ℤ[ω]` (`S6`) primaries with `2 ≤ N(α) ≤ 50,000` using pure integer-division pulses (`b_pulse_gauss`, `b_pulse_eisen`, zero stdlib gcd), measure `|R_□| = 1` split Cayley circle vs `|R_□| = p` inert barrier, literal-square density via exact `F_sq` fibers, and `ColumnLatticeClock` `(row_step, period, advance)` coupling (`ofGaussFPSKClock` & `mkEisenColumnLatticeClock`) on every divisor in the square-cutoff pool and every `Q1`/`S6` prime `≤ 50,000`, extracting Run-7 Lean-ready candidate specs. | `ColumnLatticeClock`, `columnLatticePulse_eq_one_iff`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, `eisen_column_lattice_witnesses`, `signed_mirror_borrow_divmod`, `exists_isEisenLPF`, `eisenLPF_square_cutoff`, `eisen_oddNorm_preFilter_classes`, `gauss_oddNorm_preFilter_classes_and_mod4`, `pven_guard_e1_eisenstein_dyadic_priority` | `R6-GUARD-P1` (multi-balanced `F_sq` squares), `PVEN-GUARD-E1` (dyadic `⟨2, 0⟩` vs `⟨2, 1⟩` priority), `PVEN-GUARD-CONJ` |
