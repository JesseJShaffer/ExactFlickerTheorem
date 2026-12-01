# Manifest — Run 8 Track `R8-T1` (Legendre `R11` Dual-Ring Zero-Jump Filter, 3-Channel RSC Shell Energy & Non-Circularity Audit)

> **Compliance (`NFF-LAW-1`–`NFF-LAW-6` + `NFF-LAW-2b`):** All probes in `probe_r8_t1_legendre_r11_3ch.py` are written afresh for Run 8 using 100% pure-pulse native EFT arithmetic (`b_pulse`, `#020` `tdmEndpointPulse`, `b_pulse_gauss`, `b_pulse_eisen`, `ColumnLatticeClock`, `#013` `WaveShearQuotientWitness`, `#146` `omegaQuarterTurnRotor`, `#131` `endpointSumFromTo`, `#125` `parsevalE2Q`, canonical `ExactSpecies14` with `B = sum sqExp(e_p)`, and Square Cutoff `q <= floor(sqrt(U))`). Zero edits to `.lean`, `lakefile.toml`, or `Tracking/**`.

---

## 1. Probe-to-EFT Symbol & Lean Module Mapping

| Probe Component (`R8-T1`) | EFT Spec / Gate | Live Lean Module(s) & Canonical Symbols |
|---|---|---|
| **Pure-Pulse Prime & Fourth-Root Carrier `T_{z4}(S)`** | `#020`, `G2.69`, `OSP-06` | `PrimePulseGenerator.FTDMPrimeSourceGenerator` (`#020`: `tdmSquareOnsetFactor`, `tdmEndpointPulse`), `Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3` (`isRoughZ`, `fourthRootCarrier`, `sqCutoffPrimeBand`, `divCount_sqCutoffPrimeBand_le_three`, `divCount_sqCutoffPrimeBand_eq_zero_iff_prime`), `LegendreClosure.LegendreSingleSquareShellCapstone` (`#128`: `SingleSquareShell`, `subset_single_square_shell_exact_partition`) |
| **#013 Quotient-Shear Carrier** | `#010`, `#013` (`GUARD-44`) | `Topologies.CoordinateGridTopology` (`#010`: `GridCoord`), `Topologies.5UP_WaveShear_Quotient_CRT_BridgeGuard` (`#013`: `WaveShearQuotientWitness`, `A * t_wave + r_slot == d * u_cof + rem`) |
| **Dual-Ring `Z[i] x Z[omega]` Mod-12 Rail & `Delta_joint` Filter** | `#030`, `#031`, `#146`, `Update #13 #16` | `ExactSpecies.FourRailPrimeSpecies` (`#030`: `Mod12PrimeRail` `R1, R5, R7, R11`, `mulMod12Rail`), `ExactSpecies.NativeOmegaV4_QuarterTurnRotor` (`#146`: `bigOmega5UP`, `omegaQuarterTurnRotor`), `Operations.OMC.NativeOmegaV4_OSPBridge` (`#147`: `screened_cube_frontier_prime_iff_rotor_im_one`), `Operations.OvercomingSelbergParity` (`#097`: `OSP-06`), `ExactSpecies.ExactSpecies_canonicalDefinitions` (`#027`: `ExactSpecies14`, `classify5Tuple`) |
| **`S >= 4` Sharpness Lock & `#8` Cross-Ordering** | `Update #13 #7, #8`, `Run 8 §R2` | `LegendreClosure.LegendreWaveSumAndPvenFreeWindow` (`#143`), `Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3` (`z_4 = floor(sqrt(S)) >= 2` forcing odd `T_{z4}`, `[S/2, S]` double-hits forcing odd `z_4`-rough cofactors `(c_a, c_a + 2)`, hyperbola cross-ordering `p_a < p_c => p_d < p_b` for `S >= 4`) |
| **3-Channel Cross-Species RSC Telescoping `(tR, tS, tC)`** | `#026`, `#131`, `Update #13 #2, #3, #13` | `ExactSpecies.RSC_canonicalDefinitions` (`#026`: `CanonicalRSC`, `IndexedRSC5Tuple`, `B = sum sqExp(e_p)`), `PrimePulseGenerator.SquareOnsetWaveSumBridge` (`#131`: `endpointSumFromTo`, `diff_sq_eq_two_mul_endpointSumFromTo_sub`, `nextPrime_sq_onset_eq_endpoints_add_interiorGapZeros`), Update `#13` item `#13` `(tR, tS, tC)` with `N_B - N_A = tR + tS + tC` |
| **Parseval Dispersion `R7-GUARD-L2` & Non-Circularity Audit `R8-GUARD-MIG1`** | `#125`, `G2.53`, `G2.63`, `G2.69`, `R7-GUARD-L2`, `R8-GUARD-MIG1` | `LegendreClosure.KorialFTDMFilterBank` (`#125`: `wOrthZ`, `parsevalE2Q`, `parsevalE2Q_filter_bank_additive`), `Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity` (`mixedTriprimeCap`), `ExactSpecies` 2D pulses (`b_pulse_gauss`, `b_pulse_eisen`, `H_{pi,e}` Poisson bandpass, `ColumnLatticeClock`) |

---

## 2. Owned Deliverables (`R8-T1`)

1. `MANIFEST_R8_T1.md` (this manifest)
2. `probe_r8_t1_legendre_r11_3ch.py` (fresh pure-pulse Python probe + built-in AST & regex self-audit over the 4 owned files)
3. `receipt_r8_t1.json` (compact audited JSON receipt with `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `native_operator_receipts > 0`, `< 20 s` runtime)
4. `findings_r8_t1.md` (quantitative findings matching `receipt_r8_t1.json` + honest `R8-GUARD-MIG1` non-circularity assessment)
