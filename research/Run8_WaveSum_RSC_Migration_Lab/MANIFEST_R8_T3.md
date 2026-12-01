# Track `R8-T3` Native EFT Manifest (`MANIFEST_R8_T3.md`)

> **Scope & Compliance (`NFF-LAW-1` – `NFF-LAW-6` + `NFF-LAW-2b`):** Read-only symbol manifest written FIRST after inspecting live EFT Lean modules (`#013`, `#020`, `#067`, `#068`, `#097`, `#107`, `#125`, `#128`, `#131`, `#146`, `#147`, `G2.63`, `G2.69`, `G2.70`, `ExactSpecies14`, `CanonicalRSC`, `SemiprimeWitnessLock`, `SemiprimeDifference`) and Run 7 `R7-B` receipts/findings (`R7-GUARD-GB1`). Zero `.lean` edits, zero `lake`/`lean` invocations, zero `git commit`/`git push`, zero banned tokens or shortcuts, and strictly `> 0` `native_operator_receipts` across every exercised EFT operator.

---

## 1. Live Native EFT Modules & Exact Symbols Verified by Read

1. **Stage 1–2 Pure-Pulse Prime Source & Wave-Shear Carriers (`#013`, `#020`):**
   - `WaveShearQuotientWitness` (`A * t_wave + r_slot = d * u_cof + rem`), `mkWaveShearQuotientWitness`
   - `tdmSquareOnsetFactor` (`0` iff `q^2 <= n` and `q | n` via `pure_divmod`, else `1`), `tdmEndpointPulse` (`b_pulse(d, x) = x // d - (x - 1) // d` across `q <= floor(sqrt(U))`)
2. **Stage 3 & 12 `ExactSpecies14`, `CanonicalRSC`, Quarter-Turn Rotor & Wheel Immunity (`#146`, `#147`):**
   - `CanonicalRSC` (`n = R * S^2 * C^3` with `R, C` squarefree and `gcd(R, S*C) = 1`), `IndexedRSC5Tuple` (`B = sum sqExp(e_p)`), `classify5Tuple`, `ExactSpecies14`
   - `omegaQuarterTurnRotor` (`i^Omega`), `omc_wheel_three_tier_sq_immunity_and_e66_note` (`E % 6 = 4` -> `8/8` Mod-30 square-immune lanes)
3. **Stage 6–7 Disjoint LPF/GPF Ownership, `OSP-06`, `#107` `SemiprimeWitness` & `SemiprimeWitnessLock`:**
   - `subHalfLowerPrimeRadii M` (`{r in [1, (M - 1) // 2] | 3 <= M - r and Prime(M - r)}`)
   - `UpperCompositeFactorWitness M r` (`d = minFac(M+r)`, `u = (M+r)//d`, `3 <= d <= u`, `d` prime, `d \nmid 2M`), `mkUpperCompositeFactorWitness`, `upperCompositeFactorWitness_of_ftdm_hiSample`, `semiprime_plus_higherOmega_lt_supply_yields_goldbach` (`(R_1, R_2, R_3)` partition)
   - `parityBypass_on_subHalf_subset_yields_goldbachPrimePair` (`S_sel <= subHalfLowerPrimeRadii M`, `ParityBypassCertificate`), `omcStrictFirstOwnerSlice`, `gpfOf`, `gpfCofactor`
4. **Stage 8 `SemiprimeDifference` & Operational `#131` Update `#13` Identities (`#2`, `#8`, `#9`, `#13`):**
   - `fixed_target_rectangle_area` (`(M - r)*(M + r) + r^2 = M^2 = 2*S(r, M) - (r + M) + r^2`), `unitYV4`, `squareYV4`, `matchingRectangles`, `matching_rectangles_count`, `clipped_rectangle_sets`, `no_cube_on_one_mod_three`, `high_cototient_fiber_iff` (`n + 1 = phi(n) + E`)
   - `#131` `endpointSumFromTo` `S(a, b)` & `T(X) = S(0, X)`:
     - Identity `#9`: `M + r = d * u = 2 * S((u - d) // 2, (u + d) // 2) - u`
     - Identity `#13` 3-Channel RSC Telescoping (`N_B = M + r`, `N_A = p = M - r` with `R_A = p, S_A = 1, C_A = 1`): `2r = tR + tS + tC` where `tR = R_B - p`, `tS = (2*S(1, S_B) - (1 + S_B))*R_B`, `tC = (C_B - 1)*(4*T(C_B) - 2*S(1, C_B) + 1)*R_B*S_B^2`
     - Identity `#2 -> #8` Collapse on consecutive Goldbach witnesses `(p_1, q_1), (p_2, q_2)`: `p_2*q_2 - p_1*q_1 = 2*S(r_2, r_1) - (r_2 + r_1) = (p_2 - p_1)*(q_1 - p_2)`
5. **Stage 8 & 11 `#125` `parsevalE2Q`, `#128` Reflected Shells, `G2.63`, `G2.69`, `G2.70`:**
   - `wOrthZ`, `parsevalE2Q`, `parsevalE2Q_filter_bank_additive`, `mixedTriprimeCap`
   - `fourthRootCarrier`, `sqCutoffPrimeBand`, `shadowS1`, `shadowEPairs`, `quadratic_shadow_floor_le_three_mul_primes`
   - `reflectedFourthRootCarrier`, `reflected_quadratic_shadow_floor`, `goldbachMirrorBorrow`, `goldbachMirrorBorrow_divmod`, `r5_guard_gb1_mod3_rail_flip_blocking`, `plus6_same_rail_mod3_retention`

---

## 2. Experiment-to-EFT-Target Map (`R8-T3` Parts 1 & 2)

| Sub-Task | Target Set & Scope | Native EFT Operators Exercised | Verified Assertions & Guardrails |
|---|---|---|---|
| **Part 1 (`SemiprimeWitness` + `SemiprimeDifference` + 3-Ch RSC + Dual-Ring Mod-12)** | `2*13# = 60,060 + {0,2,4,6,8,10}` & `(6!)^2 = 518,400 + {0,2,4,6,8,10}` (`12` targets) | `tdmEndpointPulse`, `b_pulse`, `WaveShearQuotientWitness`, `UpperCompositeFactorWitness`, `CanonicalRSC`, `ExactSpecies14`, `endpointSumFromTo`, `matchingRectangles`, `goldbachMirrorBorrow`, `omegaQuarterTurnRotor` | `0` exceptions on Identity `#9`, `2r = tR + tS + tC`, `(tS == 0 and tC == 0) <-> Squarefree(M+r)`, `tC > 0 => R_3`, `R_2` `tS > 0` = `0` on `E04/E10`, `0` cubic rows on `E04/E10` & `T_clipped`, `high_cototient_fiber_iff`, Identity `#2 -> #8` collapse, `R11` `Delta_joint = 2` on `R_2`, `Z[i] x Z[omega]` Mod-12 rank lock, `8/8` Mod-30 square immunity on `E04/E10`, `+2` `R5-GUARD-GB1` vs `+6` retention |
| **Part 2 (Multi-Shell Anchored Bisection `SemiprimeWitnessLock`)** | `K in {1, 4, 8, 16}` consecutive reflected shells `T_E^{(K)}` (`G2.70` / `#128`) & anchored `S_sel <= subHalfLowerPrimeRadii M` (`W_{13}`-rough `q in [3,13]` absorption vs non-squarefree `tS + tC > 0` exclusion vs `4 W_4` / `6!` Wave-0/Wave-tail bisection) | `tdmEndpointPulse`, `parsevalE2Q`, `parsevalE2Q_filter_bank_additive`, `mixedTriprimeCap`, `reflectedFourthRootCarrier`, `parityBypass_on_subHalf_subset_yields_goldbachPrimePair` | Exact `C_asym_parseval_split / (A_supply + C_credit)` across all `6` rails `E00..E10`, honest logging of any remaining obstruction as `R8-GUARD-GB2` |
