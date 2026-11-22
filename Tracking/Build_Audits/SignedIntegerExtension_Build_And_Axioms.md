# Signed Integer, Gaussian-Integer, `!0` Circle-Switch, Signed P-vens, Negative PseudoPrime & `v1.13.1` Spine/GRH Audit Receipt (`v1.13.1`)

- **Date:** `2026-11-21`
- **Kernel Version:** `v1.13.1` (`145 / 145` canonical modules: `126` Main Backbone + `5` TwinPrimes + `1` Stage 10 discrete core `#119` + `7` Stage 10 strictly quarantined `ComplexBridge` `#120`–`#123`, `#141`, `#144`, `#145` + `6` Stage 11 pure-discrete `LegendreClosure` `#124`–`#128`, `#143`, plus opt-in `RiemannHypothesisResearch`)
- **Toolchain:** `leanprover/lean4:v4.36.0` + pinned Mathlib `v4.36.0`
- **Architecture:** **4-Tier Carrier-Preserving Ring Tower** $\mathbb{N} \hookrightarrow \mathbb{Z} \hookrightarrow \mathrm{GaussInt}\,(\mathbb{Z}[i]) \hookrightarrow \mathbb{C}$, uniting:
  - **`v1.1` (`#129`–`#136`, `#015`, `#085`, `#119`, `G7b`):** Signed integer/Gaussian domains, dual-clock carry, square-onset wave-sum, `i`-complexity-aware Gaussian FTDM/Burau, `!0`-anchored grid/OMC/rotor/circle-switch.
  - **`v1.2` (`#137`–`#138`, `#085` append):** Bilateral signed P-vens ($V_d^{\mathrm{comp},\pm}$), Mod-30 `!0`-invariant base slots, sync/desync OMC fold, `DualBandpassPvenLedger`, and mandatory `i`-cofactor in `S` for negative `R * S^2 * C^3`.
  - **Addendum `v1.3` (`G0b`, `G8` `#139`, `G9` `#140`, `G10` `#141`):** Pure-ASCII `GaussCanonicalRSC` forced imaginary root (`S = ±iT`), $\mathbb{Z}[X]$ quadratic irreducibility & same-ray indivisibility, Dirichlet $\chi_4$ dipole restoration (`R1/+1` vs. `R11/-1`), Twin-Prime `6k + 5` positive-square immunity, Goldbach OMC 2-lane quarantine & **6-of-8 Mod-30 wheel lane immunity**, and the **Arithmetic (`-T^2`) $\leftrightarrow$ Critical-Line Spectral Absorber (`A = -t^2` / `spectralAbsorberA > 1/4`) Isomorphism** under strict 4-Wall `RiemannHypothesisComplexBridge` quarantine.
  - **Hardening `v1.13.1` (`G0c`, `R1`–`R4`, `S9` `#142`, `S11` `#143`, `GRH-1` `#144`, `GRH-2` `#145`, `LOCK-GOLDBACH-ASTRA`):** Symmetric `!0` modulus totalization in `#130` (`F = 0`), `d < 2` guard + 7-way exact `SignedPvenExactClass` soundness & `#020` pulse link in `#137`, certified gap-zero primality coupling in `#131`, exact 3-tier (`8/8`, `7/8`, `6/8`) `3-ven`/`5-ven` Mod-30 wheel extinction in `#140`, Stage-9 `6k+5` distinct-factor weld `#142`, Stage-11 Legendre square-free P-ven horizon weld `#143`, Stage-10 bilateral conjugate-character root-number absorption (`W * W_bar = 1`) `#144`, and 3-regime GRH trichotomy + Siegel `(0, 1/4)` non-oscillation + strict-margin bilateral zero exclusion `#145` (zero edits under `Goldbach/**`; deferred handoff at [Astra_Deferred_Goldbach_Patch_v1_13_1.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Astra_Deferred_Goldbach_Patch_v1_13_1.md)).

---

## 1. Gate `G0` (`v1.2`, `6 / 6`), Gate `G0b` (`v1.3`, `4 / 4`) & Gate `G0c` (`v1.13.1`, `3 / 3`) Python Pre-Audit Receipts (`13 / 13` Suites Passed)

- **`G0` (`v1.2` — untouched):** [verify_signed_kernel_extension.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_signed_kernel_extension.py) (`--workers 6`, `0.763s`) → [audit_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt.json)
- **`G0b` (`v1.3` — untouched):** [verify_negative_pseudoprime_rsc_v1_3.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_negative_pseudoprime_rsc_v1_3.py) (`--workers 6`, `252.72 ms`) → [audit_receipt_v1_3.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt_v1_3.json)
- **`G0c` (`v1.13.1`):** [verify_v1_13_1_repairs_and_grh.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/verify_v1_13_1_repairs_and_grh.py) (`--workers 6`, `411.23 ms`) → [audit_receipt_v1_13_1_grh.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Python/signed_extension_audit/audit_receipt_v1_13_1_grh.json)

| Suite | Scope | Verified Checks | Result |
|---|---|---|---:|
| **Suite 1 (`signed_qr_and_dual_clocks`)** | Dual clocks `mod p` / `mod p^2`, signed negation carry, pure `SQ-A` `±p^2` isolation | `1,100,011` checks across `11` primes (`2..31`) | **PASS** |
| **Suite 2 (`wave_sum_sq_onset`)** | Mod-30 OMC bitwise sieve + first-order `q^2 - p^2` wave-sum & interior-gap identities | `10,000` consecutive prime pairs up to `104,743` | **PASS** |
| **Suite 3 (`gauss_burau_four_cycle`)** | Exact `ℤ[i]` `t_p^2 = χ_4(p)`, `B_{t_p}^4 = I`, step-2 `-d₂`, conjugation & Yang–Baxter | `1,228` odd primes up to `9,973` | **PASS** |
| **Suite 4 (`clock_to_theta_absorber`)** | Opposite-`q1Sign` reinforcement, `Θ_{χ_4}(t) = t^{-3/2} Θ_{χ_4}(1/t)`, `cosh` evenness in `A = z^2` | `max_reciprocal_rel_err = 2.00e-16`, `max_even_series_err = 6.11e-16` | **PASS** |
| **Suite 5 (`omc_bang0_and_circle_switch`)** | `!0` OMC `(-c) % q = (q - c % q) % q`, mod `4/6/12/24/30/120` polarization, `J_R` & `unitCircleRotor` | `1,200,000` OMC defect checks, `m ≤ 10,000`, `2,500` exact rational factor pairs | **PASS** |
| **Suite 6 (`signed_pvens_and_dual_bandpass`)** | Bilateral `V_d^{comp,±}` partition, Mod-30 `15+5+2+8 = 30` `!0`-invariant slots, sync/desync OMC fold, negative RSC, `BP1`/`BP2` | `400,008` signed P-ven checks + `20,001` signed `BP1`/`BP2` conservation | **PASS** |
| **Suite 7 (`forced_imag_rsc`)** | `GaussCanonicalRSC` forced imaginary `S = ±iT`, exhaustive box uniqueness, `X^2 + T^2 > 0` | `2,500` Negative PseudoPrimes (`T = 1..2500`, exhaustive box `T ≤ 60`) | **PASS** |
| **Suite 8 (`chi4_dipole_restoration`)** | `χ_4(+T^2) = +1`, `χ_4(-T^2) = -1`, dipole zero sum, Mod-12 `R1` (`+T^2`) vs `R11` (`-T^2`) | `5,000` odd squares (`m = 1..9999`) | **PASS** |
| **Suite 9 (`twin_and_goldbach_lane_immunity`)** | Zero positive squares on `6k + 5` up to `1,200,005`; rough `-T^2 ≡ 5 (mod 6)`; Goldbach 6-of-8 wheel immunity | `200,001` twin slots + all `15` even residues `E mod 30` (`min_immune = 6/8`) | **PASS** |
| **Suite 10 (`spectral_isomorphism`)** | Arithmetic `-T^2` $\leftrightarrow$ Spectral `A = z^2` (`A.im = 0 ∧ A.re < 0 ↔ z.re = 0 ∧ z.im ≠ 0`) | `6` on-line & off-line complex modes | **PASS** |
| **Suite 11 (`bang0_fix_and_exact_pven`)** | `!0` negative-input regression (`F = 0`, `d < 2`) & 7-way `SignedPvenExactClass` soundness | `440,011` `(d, x)` pairs over `[-20000, 20000]` | **PASS** |
| **Suite 12 (`three_tier_wheel_and_legendre`)** | Exact `8/8`, `7/8`, `6/8` Mod-30 wheel immunity, `6k+5` distinct factors (`k < 50k`), Legendre `(n^2,(n+1)^2)` (`n ≤ 350`) | `15` even residues + `50,000` twin slots + `110,938` Legendre composites | **PASS** |
| **Suite 13 (`grh_characters_and_siegel`)** | Primitive $\chi \bmod q$ ($\epsilon \in \{0,1\}$), $W(\chi)W(\bar{\chi}) = 1$, $\Theta$ FE (`< 1e-12`), Siegel `A ∈ (0, 1/4)` non-oscillation | `5` primitive characters (incl. order-4 complex $\chi_5$) + Siegel ray samples | **PASS** |

---

## 2. Lean 4.36 Kernel Build, Hygiene & `#print axioms` Matrix (`21` New / Upgraded Modules)

- **Full 13-Library Build Command:**
  `lake --dir /home/nothideokuze/NewMagik/ExactFlickerTheorem build Topologies PrimePulseGenerator ExactSpecies FlickerWaveform FTDM_Orthogonal_WaveModulator LimitsAndBounds Operations Goldbach TwinPrimes RiemannHypothesisDiscrete RiemannHypothesisComplexBridge RiemannHypothesisResearch LegendreClosure --wfail`
- **Build Verdict:** **`Build completed successfully (7850 jobs).`** (`0` errors, `0` warnings under `--wfail`, `0` `sorryAx`).
- **Strict Hygiene & Transitive Mathlib Quarantine Command:**
  `python3 /home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --write-json --strict-mathlib`
- **Audit Verdict:**
  `ExactFlickerTheorem Audit v1.13.1: passed=True | modules=145 (backbone=126, twin=5, rh_discrete=1, rh_complex_quarantined=7, legendre_discrete=6) | stubs=0 | active_lean=145 | specsheets=145/145 | namespaces=True | DAG_acyclic=True | RC_quarantine=True (mathlib_files=1704)`

| Gate | Index | Module | Quarantine | Lines | Public Theorems | `#print axioms` Clean | Forbidden Tokens |
|---|---:|---|---|---:|---:|---:|---:|
| **G1** | `#129` | [SignedIntegerDomains.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/Domains/SignedIntegerDomains.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `262` | `14` | `11 / 11` | `0` |
| **G2a** | `#130` | [SignedModularSignatures.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/SignedModularSignatures.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `182` | `7` | `7 / 7` | `0` |
| **G2b** | `#135` | [SignedCoordinateGridTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/SignedCoordinateGridTopology.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `297` | `8` | `8 / 8` | `0` |
| **G3** | `#015` | [ComplexExtensionTopology.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Topologies/ComplexExtensionTopology.lean) | Quarantined `ℝ`/`ℂ` (Upgraded) | `97` | `7` | `4 / 4` | `0` |
| **G3b** | `#137` | [SignedPvenDefinitions.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedPvenDefinitions.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `252` | `7` | `7 / 7` | `0` |
| **G4** | `#131` | [SquareOnsetWaveSumBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/PrimePulseGenerator/SquareOnsetWaveSumBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `91` | `6` | `6 / 6` | `0` |
| **G5a** | `#132` | [SignedRSC_CarrierBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedRSC_CarrierBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `251` | `6` | `6 / 6` | `0` |
| **G5b** | `#134` | [SignedMURReflection.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/MUR/SignedMURReflection.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `77` | `6` | `6 / 6` | `0` |
| **G5c** | `#136` | [SignedOMC5iBER_Arithmetic.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/SignedOMC5iBER_Arithmetic.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `145` | `8` | `8 / 8` | `0` |
| **G6** | `#133` | [SignedFTDMGaussBurauBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/FTDM_Orthogonal_WaveModulator/SignedFTDMGaussBurauBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`, `i`-aware) | `282` | `13` | `13 / 13` | `0` |
| **G6b** | `#138` | [SignedPvenFTDMBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/SignedPvenFTDMBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`) | `141` | `5` | `5 / 5` | `0` |
| **G7a** | `#119` | [SingleSourceFlickerAndGaussBurau.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/SingleSourceFlickerAndGaussBurau.lean) | Pure Discrete (`0` `ℝ`/`ℂ`, Deduplicated) | `871` | `16` | Inherited clean | `0` |
| **G7b** | Opt-In | [SignedClockToThetaAbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/SignedClockToThetaAbsorberBridge.lean) | Opt-In `RiemannHypothesisResearch` | `294` | `7` | `7 / 7` | `0` |
| **G7c** | `#085` | [ComplexReciprocalRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/ReciprocityRules/ComplexReciprocalRules.lean) | Quarantined `ℝ`/`ℂ` (Upgraded `v1.2`) | `417` | `17` | `17 / 17` | `0` |
| **G8** | `#139` | [SignedPseudoRSC_AbsorberBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/ExactSpecies/SignedPseudoRSC_AbsorberBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`, Pure ASCII) | `205` | `7` | `7 / 7` | `0` |
| **G9** | `#140` | [NegativePseudoPrimeParityBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Operations/OMC/NegativePseudoPrimeParityBridge.lean) | Pure Discrete (`0` `ℝ`/`ℂ`, Pure ASCII) | `161` | `4` | `4 / 4` | `0` |
| **G10** | `#141` | [NegativePseudoPrimeSpectralBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/NegativePseudoPrimeSpectralBridge.lean) | Stage 10 `ComplexBridge` QUARANTINED (Pure ASCII) | `88` | `3` | `3 / 3` | `0` |
| **S9** | `#142` | [TwinLowerRailSquareImmunityWeld.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/TwinPrimes/TwinLowerRailSquareImmunityWeld.lean) | Stage 9 `TwinPrimes` Pure Discrete (Pure ASCII) | `150` | `2` | `2 / 2` | `0` |
| **S11** | `#143` | [LegendreWaveSumAndPvenFreeWindow.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean) | Stage 11 `LegendreClosure` Pure Discrete (Pure ASCII) | `140` | `4` | `4 / 4` | `0` |
| **GRH-1** | `#144` | [GeneralizedDirichletThetaAbsorber.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/GeneralizedDirichletThetaAbsorber.lean) | Stage 10 `ComplexBridge` QUARANTINED (Pure ASCII) | `90` | `4` | `4 / 4` | `0` |
| **GRH-2** | `#145` | [GRHSiegelZeroAndQuadrupoleBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/ComplexBridge/GRHSiegelZeroAndQuadrupoleBridge.lean) | Stage 10 `ComplexBridge` QUARANTINED (Pure ASCII) | `131` | `4` | `4 / 4` | `0` |
| **Total** | — | **`21` Modules (`14` New Discrete + `3` New Quarantined + `3` Upgraded + `1` Opt-In Research; incl. `R1`–`R4`)** | **`135` Discrete / `10` Quarantined** | **`4,947`** | **`162`** | **`140 / 140` Clean** | **`0`** |

---

## 3. Guardrail Compliance Summary

- **Zero Forbidden Tokens (`LAW-5`):** `0` `omega`, `0` `sorry`, `0` `admit`, `0` `decide`, `0` `native_decide`, `0` `bv_decide`, `0` custom `axiom` across all `17` modules (`119 / 119` `#print axioms` $\subseteq$ `{propext, Classical.choice, Quot.sound}`). All `3` Addendum `v1.3` modules (`#139`–`#141`) are `100%` pure ASCII (`0` non-ASCII characters).
- **Strict 4-Wall $\mathbb{R}/\mathbb{C}$ Quarantine (`LAW-4`):** `#129`–`#140` and `#119` live strictly in $\mathbb{N}/\mathbb{Z}/\mathbb{Z}[i]$ with `0` transitive $\mathbb{R}/\mathbb{C}$ leaks verified across `1,704` Mathlib source files. `#141` (`RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge`) lives inside the Wall-2 `RiemannHypothesisComplexBridge` quarantine — never in `defaultTargets`, zero edits to `lakefile.toml` (SHA-256 preserved).
- **Zero Index Renumbering & Zero Signature Breakage:** Indices `#001`–`#138` remain untouched; `audit_receipt.json` (`v1.2`) untouched alongside `audit_receipt_v1_3.json` (`v1.3`).
- **Governance Parity (`v1.13.0`):** Updated [Stage12_SignedIntegerExtension_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage12_SignedIntegerExtension_Specsheet.md), [00_Master_Specsheet_Index.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/00_Master_Specsheet_Index.md), [Canonical_Namespace_Tracker.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Canonical_Namespace_Tracker.md), [audit_eft_skeleton_and_hygiene.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py), and regenerated JSON ledgers (`Crosswalk_Ledger_v1.json`, `Canonical_Namespace_Tracker.json`, `Theory_Tracker_v1.json`, `baseline_audit_v1.json`).
