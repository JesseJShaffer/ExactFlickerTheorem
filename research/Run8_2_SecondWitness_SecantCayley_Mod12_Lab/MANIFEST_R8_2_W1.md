# Run 8.2 Manifest — Worker 1 (`R8.2-W1`): Second-Witness Formulations Updated for the Second Composite (`CC` Bilateral `bothComposite` & `R_3` Multi-Factor Nested Return)

**Manifest Timestamp:** `2026-11-30T17:05:00Z`  
**Owner:** Worker `R8.2-W1`  
**Target Lab Folder:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run8_2_SecondWitness_SecantCayley_Mod12_Lab/`  
**Owned Files (Strictly 4 Files):**
1. `MANIFEST_R8_2_W1.md` (this file)
2. `probe_r8_2_w1_second_composite_witness.py`
3. `receipt_r8_2_w1.json`
4. `findings_r8_2_w1.md`

---

## 1. Read-Only Canonical Lean 4.36 Reference Map

All definitions, identities, and structural verifications in `probe_r8_2_w1_second_composite_witness.py` map directly to read-only canonical/research Lean 4.36 modules (zero `.lean` edits, zero `lake`/`lean` invocations):

| EFT Kernel Module / Spec ID | Exact Lean Definitions & Theorems Inspected | Python Native Mapping in `probe_r8_2_w1` |
|---|---|---|
| `#010` / `#013` `Topologies/CoordinateGridTopology.lean`, `FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean` | `GridCoord A`, `WaveShearQuotientWitness` (`A * t_wave + r_slot = d * u_cof + rem`) | Live `(t_wave, r_slot, u_cof, rem)` verification across Wave-0 $\xrightarrow{\Phi_{0 \to t}}$ Wave-$t$ RASTER (`A = 720`, `max_n = 518,410`) and every `CC`, `R_2`, `R_3` composite slot (`wave_shear_live_carrier_checks`) |
| `#020` `FTDMPrimeSourceGenerator.lean` & `#016` | `bPulse`, `tdmSquareOnsetFactor`, `tdmEndpointPulse` | `b_pulse(q, x) = x // q - (x - 1) // q`, `tdm_square_onset_factor`, `tdm_endpoint_pulse` with Square Cutoff `q <= isqrt(U)` only |
| `#067` / `#068` `Operations/OMC/OMC5iBER_Definition.lean`, `QuotientWaveShearCRT.lean` | `omc_six_cardinality_conservation`, `lpfOwnerSlice`, `quotientShearCofactor`, `quotientShearUpperFiber` | Exact 6-cardinality conservation on `primitiveRows`, `fullOdd`, and `subHalf` carriers; disjoint `(d_1, d_2)` LPF and `(m_1, m_2)` GPF `QS` fiber partitions on `CC = bothComposite M` (`disjoint_lpf_gpf_cc_checks`) |
| `Goldbach/Research/PairedContinuation/CayleyShieldCensus.lean` | `primitiveRows`, `bothComposite`, `offDiagonalWinners`, `offDiagonalCensus`, `fullCensus`, `winnerOfPlacedOverlap` | Exact verification of `W_off(2M) + |primitiveRows(M)| + omega(2M) == pi(2M - 2) + |bothComposite(M)|` (`omc_offdiag_census_checks`), prime-support disjointness `supp(a) & supp(2M-a) == set()` (zero `gcd`), and `(Omega_lo, Omega_hi)` classification on `CC` (`bilateral_cc_second_composite_checks`) |
| `Goldbach/SemiprimeWitness.lean` (`#107`) | `UpperCompositeFactorWitness`, `semiprime_plus_higherOmega_lt_supply_yields_goldbach` | Role-A `(R_1, R_2, R_3)` decomposition on `subHalfLowerPrimeRadii M` |
| `Goldbach/Research/PairedContinuation/SemiprimeWitnessReturn.lean` | `witness_size`, `shift_from_witness`, `donors`, `bank`, `mem_return`, `return_product_budget` | Standard `R_2` centers `F_1 = d + u_cof`, nested `R_3` outer (`F_1_outer`), balanced (`F_bal`, `F_sq`), inner (`F_2 = v_1 + v_2`), and recursive peel centers, plus `CC` dual centers `(F_- = d_1 + u_1, F_+ = d_2 + u_2)`; exact `O(1)` bitmask `donors(F)` & `bank` evaluation (`nested_r3_second_composite_return_checks`) |
| `Goldbach/Research/PairedContinuation/SemiprimeWitnessPacking.lean` | `odd_factor_coordinates`, `square_procession_extremizes_rectangle` | Simultaneous verification of `c_-^2 - d_-^2 = M - r = 2 S(d_-, c_-) - (d_- + c_-)` and `c_+^2 - d_+^2 = M + r = 2 S(d_+, c_+) - (d_+ + c_+)` + `signedWave` on both `CC` arms (`odd_factor_wave_sum_checks`), plus Identities `#10`, `#11`, `#12` on `R_3` |
| `#025` / `#027` `ExactSpecies_canonicalDefinitions.lean` | `ExactSpecies14` (`B = sum sqExp(e_p)`), `classify5Tuple` | Exact `ExactSpecies14` classification of `CC` arms and `R_3` cofactors `u_cof` |

---

## 2. Scale Grids & `NFF-LAW-2c` Compliance

- **Targets (`12` Even Targets across all `6` Mod-12 rails `E00..E10`):**
  - `2 * 13# + {0, 2, 4, 6, 8, 10} = {60060, 60062, 60064, 60066, 60068, 60070}`
  - `(6!)^2 + {0, 2, 4, 6, 8, 10} = {518400, 518402, 518404, 518406, 518408, 518410}`
- **Strict `NFF-LAW-2c` Discipline:**
  - Zero flat `[0..max_n]` LPF/SPF lookup arrays, zero Eratosthenes slicing, zero library or Euclidean divisor loops, zero 3-argument `pow`, zero external CAS number-theory shortcuts, zero textbook sieve proxies, zero comma-separated tabular files.
  - Built-in two-pass AST + regex self-audit over all `4` owned files (`total_forbidden_hits == 0`).
