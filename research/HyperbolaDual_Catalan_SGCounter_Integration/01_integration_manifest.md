# Phase 1 Integration Manifest — Hyperbola Dual, Catalan Weighting, 2D Grid & `SGCounter` Integration (`v1.16.0`)

## 1. Pre-Flight Toolchain & Run 1 Baseline Alignment
- **Lean Toolchain:** `Lean (version 4.36.0-rc1, x86_64-unknown-linux-gnu, commit c9afcddf514a6772bd4d649f7cfc04eff0b9f15e, Release)`. All `lake` commands run strictly serially via `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem ...`.
- **Run 1 Modules (6 split zero-debt files under `RiemannHypothesis/Research/` + 2 wired Stage-10 hubs + `AxiomAudit.lean`):**
  1. `ImaginaryModularSignatureAndSpeciesBridge.lean` (`635`L, `LAW-4` pure discrete `0` `ℝ`/`ℂ`): `GaussQRSignature` (`2 N(r) ≤ N(β)`), `gaussQRSignature_reconstruct`, `gaussQRSignature_normSq_bound`, `gaussQRSignature_second_clock_proj`, `gaussPrimaryDecompose`, `EisenInt`, `EisenQRSignature` (`3 N(r) ≤ N(β)`), `eisenQRSignature_reconstruct`, `eisenQRSignature_normSq_bound`, `chi3Int`, `mod12JointCharSplit`.
  2. `GaussianSpeciesRSCAndHNFBridge.lean` (`609`L, `LAW-4` pure discrete `0` `ℝ`/`ℂ`): `isGaussPrimaryPrime`, `gaussPrime_iff_squareCutoff`, `gauss_t8_zeroSurplus_eq_zero_iff_omega2`, `FullGaussRSC`, `evalFullGaussRSC_mkCanonical`, `fullGaussRSC_unitGaugeStabilizer_card_16`, `omega2_hinge_unified_theorem`, `IdealHNF`, `idealNorm`, `IdealQRSignature`, `idealQRSignature_reconstruct`, `d23_element_nonUFD_counterexample`, `hurwitz_and_lipschitz_boundary_controls`.
  3. `WeightOneComplexGammaAnchorEngine.lean` (`679`L): general weight-1 Mellin anchor engine (`weightOneLambdaAnchor`, `weightOneXiAnchor`, duality & `∂_A ≡ 0`).
  4. `FlattenedDiskAndGaussianComplexGammaAnchorBridge.lean` (`391`L): `dilatedKRootDiskU`, `kRootCircle_outside_unrescaled_unitDisk`, `zEFT5Marker_quarterTurn_euler`, `gaussian_squarefree_catalan_link`, `gaussLatticeTheta`, `gaussWaveW`, `lambdaZiComplexAnchor`, `xiZiComplexAnchor`, `xiZiComplexAnchor_duality_invariance_and_deriv_zero`.
  5. `ClockToThetaComplexAnchorBridge.lean` (`706`L): complex-`A` (`0 < A.re`) lift of `#122` `completedXiAbsorber` and `completedCharAbsorber`.
  6. `UniversalEpsteinComplexGammaAnchorBridge.lean` (`702`L): `epsteinComplexWaveS`, `lambdaDedekindComplexAnchor`, `xiDedekindComplexAnchor`, `epsteinComplexAnchor_duality_invariance_and_deriv_zero`, `epsteinComplexAnchor_eq_zeta_L_strip_and_rightHalf`.
  7. **Stage-10 Hubs:** `DeterministicFTDMExactSpeciesRHBridge.lean` (`591`L), `ExternalMathStage10CrossWiringBridge.lean` (`641`L), and `Tracking/Build_Audits/AxiomAudit.lean` (`1172`L).

---

## 2. Upstream Kernel Grid, Geometric & Catalan Compatibility Matrix

| Module | Path | `LAW-4` (`0` `ℝ`/`ℂ`) | Key Exported Connectors |
|---|---|---|---|
| `#010` | `Topologies/CoordinateGridTopology.lean` (`162`L) | Pure discrete | `GridCoord A`, `toGridCoord`, `ofGridCoord`, `prefixGridFinset`, `waveGridFinset`, `transportWaveCosetPair`, `ofGridCoord_toGridCoord`, `segment_coord_transport_and_ray_qr_progression` |
| `#013` | `Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean` (`81`L) | Pure discrete | `WaveShearQuotientWitness`, `WaveShearQuotientWitness.cardinal`, `isZeroFiberHit`, `mkWaveShearQuotientWitness`, `zeroFiberHit_iff_dvd`, `waveShear_quotient_carry_identity` |
| `SignedGrid` | `Topologies/SignedCoordinateGridTopology.lean` (`290`L) | Pure discrete | `SignedGridCoord A`, `bangZeroGridCoord`, `toSignedGridCoord`, `ofSignedGridCoord`, `transportSignedWaveCosetPair`, `toSignedGridCoord_nonneg_compat`, `ofSignedGridCoord_toSignedGridCoord`, `bangZero_grid_reflection_split` |
| `#009` | `Topologies/GeometricTopologies.lean` (`290`L) | Pure discrete | `HyperbolaDivisorPair n` (`d`, `u`, `h_prod`, `h_le`), `squareYV4`, `squareZV4`, `squareGap`, `c06_squareYV4_greatest_le_sqrt`, `c07_square_diagonal_iff_square`, `composite_minFac_le_isqrtExec` |
| `#031` | `ExactSpecies/Catalan/CatalanWeightingFunctions.lean` (`285`L) | Pure discrete | `catalanWeightQ` (`chi4Nat n / n^2`), `catalanPowerSeriesTrunc`, `markedCatalanPowerSeriesTrunc`, `catalanEulerProductUpTo`, `catalanWeightQ_mul`, `catalanEulerProduct_worked_rfl_checkpoints` |
| `#032` | `ExactSpecies/Catalan/AdditionalCatalan.lean` (`792`L) | Pure discrete | `catalanBigOmegaCoeff`, `catalanOmegaDepthPoly`, `integerCatalan6MarkerTerm`, `primorial_catalan_weighted_pnPlusOne_recurrence`, `paired_catalan_signed_pnPlusOne_cycle`, `cc2_smooth_cardinal_eval_one_eq_sixMarker_euler`, `factorial_preserves_and_primorial_flips_chi4_sign` |
| `#085` | `Operations/ReciprocityRules/ComplexReciprocalRules.lean` (`400`L) | Imports `ℂ` | `mobiusUnitDiskU`, `kRootTowerGridLift`, `hilbert90GridUnit_normSq_and_secant_re_im`, `kRootTowerGridLift_maps_to_evenRoot_line`, `bangZeroCircleSwitch` (`-R^2 / z`, `!0`-totalized), `bangZeroCircleSwitch_involutive` |
| `ProjRat` | `RiemannHypothesis/Research/ProjRatHemisphereBridge.lean` (`248`L) | Imports `ℂ` | `projRatToCircle`, `projRatToCircle_norm_eq_one`, `projRatToCircle_eq_of_equiv`, `cayleyUpperHalfToUnitDisk_at_half_rat`, `mobiusUnitDiskU_criticalLine_eq_neg_projRatToCircle` (wrapping pure-discrete `ProjRat` / `MobiusZ2` / `CayleyCone`) |

### `1/15000` Strip Replacement Target
- `StechkinHigherCosineStripWideningEngine.lean` (`752`L) exports `dirichletL_real_stechkin_zero_free_off_real_15000` (L461).
- `ExternalMathStage10CrossWiringBridge.lean` (`641`L) uses it in the 7th conjunct of `grh61c_grh60b_stechkin_southPole_and_strip_bridge` (L158–167). `AxiomAudit.lean` L953 is the only external consumer of `grh61c_grh60b_stechkin_southPole_and_strip_bridge`, making the drop-in upgrade from `1/15000` to `1/4300` clean and non-breaking.

---

## 3. Source Audits (`ProjectiveCircle_MobiusCover_HyperbolaDual` & `SGCounter`)

### `research/ProjectiveCircle_MobiusCover_HyperbolaDual/`
- `CODIFIED_PRINCIPLES_AND_INTEGRATION_SPEC.md` codifies `PC-1`–`PC-8` and guardrails `PC-GUARD-1`–`PC-GUARD-3`:
  - `PC-GUARD-1`: Raw Möbius ring has Jacobian det `-1` and loses global sign / linear order across `∞`; perform analysis on the orientable double cover (`S¹` / `#085` disk `|u| < 1`).
  - `PC-GUARD-2`: Same-norm Gaussian integers (`N = 25`: `(3, 4)` vs `(5, 0)`; `N = 50`: `(1, 7)` vs `(5, 5)`) differ in `(τ_G, ω_G)` divisor counts.
  - `PC-GUARD-3`: Unscaled `(u + d) / 2` fails on `49.8522%` of divisor pairs in `[1, 2000]` and `100%` of `n ≡ 2 (mod 4)`; always use scaled `(u + d)^2 - (u - d)^2 = 4n`.
- `verify_projective_circle_mobius_hyperbola.py` ran cleanly (exit `0`, `all_checks_ok: true` in `verification_receipt.json`).

### `research/SGCounter/`
- `C3PairedOffAxisWidening.lean` (`256`L): `0` forbidden tokens; exports `dirichletL_real_stechkin_zero_free_off_real_4300` and `dirichletEulerTail_ne_zero_real_stechkin_off_real_4300`. Single import: `RiemannHypothesis.Research.DirichletEulerTailGRHBridge`.
- `C3RealCandidates.lean` (`212`L): `0` forbidden tokens; exports `dirichletL_real_siegel_zero_at_most_one_simple_1100` and `dirichletL_no_real_zero_iff_endpoint_pos_1100`. Imports: `DirichletEulerTailGRHBridge`, `EstermannSplitAbelEngine`, `Mathlib.Analysis.Complex.RealDeriv`, `Mathlib.Analysis.Calculus.LocalExtr.Basic`.
- `HyperbolaCharacterFold.lean` (`45`L): exports `epsteinDivisorSum_doubled_fold`, `hyperbola_pair_of_character_neg_one`, `epsteinDivisorSum_zero_of_character_neg_one`. **Requires cleanup before `LAW-4`/`LAW-5` porting:** replace 2 `omega` calls (L32 & L41) with `linarith` and decouple from `ExactFlickerEpsteinSiegelPositivityBridge` (which imports `ℝ`) in pure-discrete Module 1B by defining pure-discrete `epsteinDivisorSumDiscrete`, then bridging by `rfl` in analytic Module 2.
- `gaussian_species_owner_bridge.md`: verified via `check_gaussian_species.py` (exit `0`); `b * χ_{-4} = μ`, `Q(k) = 1_{k mod 4 ∈ {1,2}}`, exact quotient projection `M(X) = ∑ b(n) Q(⌊X/n⌋)`, and exact square-frontier split-prime recursion.
- `projective_hyperbola_countercase.md`: verified via `check_projective_hyperbola.py` (exit `0`) and `check_real_period_mellin.py` (exit `0`: `156/156` discriminants `|d| ≤ 256`, `69` neg + `73` pos Fekete polynomial certificates, `14` Abel closures across `35` dyadic boxes, SHA-256 `bf8279cc26c0395f75596ab8c517044cdc6ce7f7e22c1a7ce965864d2d1cd06b` of `real_period_certificates.csv`). Note `verify_real_period_certificates.py` requires `sympy` (not installed in system Python), so Run 2 provides a pure-stdlib verifier.
- `complex_gamma_anchor.md`: finite prime-step local orders verified for `688` steps / `704,512` orders (`check_gamma_anchor.py` second half requires `mpmath`, not installed in system Python), imaginary-axis trace `S(R)` & Mellin `π / (2 sin(π s/2) ζ(s))`, `R_m = [Γ(m+1/2)/Γ(m)]^4` bounds and `|S''(R)| ≤ 3π/R`, plus honest RH-equivalence guardrail for `S(R_m) ≤ C_ε R_m^{1/2+ε}`.
