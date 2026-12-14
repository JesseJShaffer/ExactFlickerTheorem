# Research Track `R8-T4` Manifest (`Run8_WaveSum_RSC_Migration_Lab`)

> **Compliance (`NFF-LAW-1`–`NFF-LAW-6` + `NFF-LAW-2b`):** Executed strictly inside `ExactFlickerTheorem/research/Run8_WaveSum_RSC_Migration_Lab/`. Zero `.lean` edits anywhere in the repository, zero `lake`/`lean` invocations, zero `git commit`/`git push`, and zero forbidden tokens (`0` AST hits and `0` regex hits across all 4 owned files). All discrete arithmetic is written afresh using 100% pure integer-division pulses (`b_pulse_z`, `#020` `tdmEndpointPulse`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`), Square Cutoff `q ≤ ⌊√U⌋` only, full `#013` `(t_wave, r_slot, u_cof, rem)` carriers, and canonical `ExactSpecies14` with `B = ∑ sqExp(e_p)`.

---

## 1. Native EFT Modules & Symbols Verified by Read (`NFF-LAW-1`)

1. **`PrimePulseGenerator/SquareOnsetWaveSumBridge.lean` (`#131`) & `Goldbach/Research/PairedContinuation/SignedWaveSum.lean`**
   - `def`: `intervalSum`, `endpointSumFromTo` (`S(a, b)`), `signedWave`
   - `theorem`: `diff_sq_eq_two_mul_endpointSumFromTo_sub`, `signedWave_eq`, `signedWave_join`, `signedWave_eq_gap_mul_sum`, `reflected_factor_wave`
   - Denominator-free `CommRing` lifts (`#14`): `T_hat(z) = z(z+1)`, `S_hat(a, b) = (b - a + 1)(a + b)`, plus Method 2 inclusive signed walk `W(X)` and `I(a, b)` (`#15`).

2. **`RiemannHypothesis/Research/SquierLDLMetricTransportAndNewtonBridge.lean` & `RiemannHypothesis/Research/SquierPsi1BurauLocalEulerFactorBridge.lean`**
   - Squier unitary cone `b⁴ + a⁴ > 6 a² b²` (`0 < a < b` for `p = a² + b² ≡ 1 (mod 4)`), denominator-free `S_hat` cone equivalence `4(S_hat(a, b) - (a + b))² > (S_hat(b - a, b + a) - 2b)²`, `gaussRatToComplex`, `squierH3InvC`, `LDLᴴ` metric transport.

3. **`Goldbach/SemiprimeWitness.lean` (`#107`), `Goldbach/SemiprimeWitnessLock.lean`, `Goldbach/limits/MidpointToPrimeComplementRelationships.lean`, & `Goldbach/Research/SemiprimeDifference.lean`**
   - `def`: `UpperCompositeFactorWitness`, `subHalfLowerPrimeRadii`, `matchingRectangles`
   - `theorem`: `mkUpperCompositeFactorWitness`, `upperCompositeFactorWitness_of_ftdm_hiSample`, `semiprime_plus_higherOmega_lt_supply_yields_goldbach`, `parityBypass_on_subHalf_subset_yields_goldbachPrimePair`, `fixed_target_rectangle_area`, `no_cube_on_one_mod_three`, `high_cototient_fiber_iff`

4. **`ExactSpecies/ExactSpecies_canonicalDefinitions.lean`, `ExactSpecies/RSC_canonicalDefinitions.lean`, `ExactSpecies/PrimeEX/PrimeExDefinitions.lean`, & `RiemannHypothesis/Research/ImaginaryNativeOmegaAndFlatteningBridge.lean`**
   - `def`: `ExactSpecies14`, `classify5Tuple`, `exactSpeciesOf`, `cbExp`, `linExp`, `sqExp`, `sqInd`, `sharedInd`, `IndexedRSC5Tuple` (with canonical `B = ∑ sqExp(e_p)`), `weightedPrimeSum`
   - Exact `14×14` odd `ℤ → ℤ[i]` and coprime-3 `ℤ → ℤ[ω]` channel-invariance & 6 non-identity rank-doubling transitions (`{P_A→P_B, SQ_A→SQ_SQ, SQ_B→SQ_SQ, C_A→C_C, SQ_A_C_A→C_C, SQ_B_C_A→C_C}`), plus `Q1`-primary `(-i)^{Ω_{1(4)}}` & `S6`-primary `(-ω)^{Ω_{1(3)}}` gauge crosswalks.

5. **`RiemannHypothesis/Research/UnifiedColumnLatticeFPSKClockBridge.lean` & `RiemannHypothesis/Research/ComplexSmoothFlickerAndPseudoAbsorberBridge.lean`**
   - `def`: `ColumnLatticeClock`, `inColumnLattice`, `columnLatticeRowScan`, `columnLatticePulse`, `ofGaussFPSKClock`, `mkEisenColumnLatticeClock`, `bPulseGauss`, `bPulseEisen`
   - `theorem`: `inColumnLattice_iff_rowScan`, `columnLatticePulse_eq_one_iff`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, 2D `H_{π,e}` Poisson bandpass (`DC = 0`, `π̄ ∣ k*` annihilation) and 3-channel 2D Gaussian RSC telescoping `(tR_g, tS_g, tC_g)`.

6. **`RiemannHypothesis/Research/DistinctCharDeuringHeilbronnTightEngine.lean`, `RiemannHypothesis/Research/BohrLandauPrimeExMollifierZeroDensityEngine.lean`, & `RiemannHypothesis/Research/GRH61aTwinGate4EnvelopeAndGuardT4Bridge.lean`**
   - `GRH61a` (`1/42`) `unconditional_dh_distinct_tight_core`, `GRH60b` Stechkin (`1/1410`) + `Q^{A(1-σ)}` zero-density collar, `C^∞` Gaussian-Mellin `shiftedGaussianConv` quadrature (`R7-A3` conventions).

---

## 2. Probe-to-EFT Symbol & Guardrail Mapping (`R8-T4`)

| Sub-Probe (`probe_r8_t4_complex_shat_and_g4a.py`) | Mathematical Objective | Native EFT `def` / `theorem` Anchors | Target Guardrails |
|---|---|---|---|
| **Part 1 (`S_hat`/`T_hat` Squier Cone & Method 2 Walk)** | Verify denominator-free `CommRing` identities for `T_hat(z) = z(z+1)` and `S_hat(a, b) = (b - a + 1)(a + b)`, verify `4(S_hat(a, b) - (a + b))² > (S_hat(b - a, b + a) - 2b)² ↔ b⁴ + a⁴ > 6a²b²` across all `2,549` rational split primes `p ≡ 1 (mod 4) ≤ 50,000` (`5,098` `Q1`-primary Gaussian split primes, `0` mismatches), and verify Method 2 inclusive walk `W(X)` & `I(a, b)` identities over `[-50, 50]`. | `endpointSumFromTo`, `signedWave`, `signedWave_eq_gap_mul_sum`, `squierH3InvC`, `bPulseGauss` | `SQUIER-CONE-1` |
| **Part 2A (2D Complex `SemiprimeWitness` Mod-12 Rank Lock)** | Across `60,060 + {0, 2, 4, 6, 8, 10}` (`p, q > 3`): verify channel invariance (`P_B → P_B` in `ℤ[i]` & `ℤ[ω]`) and deterministic `(Ω_{ℤ[i]}(pq), Ω_{ℤ[ω]}(pq))` Mod-12 lock (`E00→(3,3)`, `E04→(3,2)`, `E08→(3,4)`, `E02→({2,4},4)`, `E06→({2,4},3)`, `E10→({2,4},2)`, `0` exceptions); compare `(Ω_{ℤ[i]}, Ω_{ℤ[ω]})` distribution on Goldbach `R_1` vs blocked Role-A `R_2`/`R_3` (`p·(M+r)`); measure split-prime Squier-cone fraction in Goldbach witnesses. | `UpperCompositeFactorWitness`, `subHalfLowerPrimeRadii`, `semiprime_plus_higherOmega_lt_supply_yields_goldbach`, `parityBypass_on_subHalf_subset_yields_goldbachPrimePair`, `no_cube_on_one_mod_three` | `R7-GUARD-GB1`, `R5-GUARD-GB1` |
| **Part 2B (Full `14×14` Migration, Gauge Crosswalks & 2D Gaussian RSC vs `H_{π,e}`)** | Across `N ≤ 50,000` + `{5^7, 7^7}`: verify canonical `B = ∑ sqExp` (`0` `Ω` failures) vs exact `max_B` failure count; verify strictly the 6 odd `ℤ[i]` & 6 coprime-3 `ℤ[ω]` non-identity transitions (`{P_A→P_B, SQ_A→SQ_SQ, SQ_B→SQ_SQ, C_A→C_C, SQ_A_C_A→C_C, SQ_B_C_A→C_C}`); verify `u = 1 ↔ (-i)^{Ω_{1(4)}}` & `(-ω)^{Ω_{1(3)}}` gauge crosswalks; measure 3-channel 2D Gaussian RSC `(tR_g, tS_g, tC_g)` along `ColumnLatticeClock` scan lines vs `H_{π,e}` bandpass energy (`b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`). | `ExactSpecies14`, `classify5Tuple`, `IndexedRSC5Tuple`, `sqExp`, `ColumnLatticeClock`, `ofGaussFPSKClock_spec`, `mkEisenColumnLatticeClock_spec`, `wavesetOrthogonalBand` | `R8-GUARD-MIG1` |
| **Part 3 (`R7-GUARD-T5` Zero-Density Sweep & `σ_v` Optimization)** | Re-run `R7-A3`'s `C^∞` Gaussian-Mellin + `GRH61a` (`1/42`) + `GRH60b` `Q^{A(1-σ)}` quadrature across `A ∈ {2.40, 30/13, 2.15, 2.00}`, `log10(Q) ∈ {6, 12, 24}`, `ε ∈ {1e-3, 1e-4, 1e-6}` (`vs_siegel` & `vs_eps_100`), matching `R7-A3` at `A = 2.40, σ_v = 1.0`, and test 2-parameter `σ_v ∈ [0.1, 4.0]` optimization honestly over full `γ ∈ [0, 200]` tail. | `unconditional_dh_distinct_tight_core`, `dhContractDistinct_beats_unconditional`, `bohrLandau_zeta_collar_zero_density` | **`R7-GUARD-T5`**, `R6-GUARD-T4` |
