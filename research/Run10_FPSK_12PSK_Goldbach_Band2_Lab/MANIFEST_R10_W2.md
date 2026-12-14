# Manifest `R10-W2` — Goldbach `J2` Multi-Center `phase_of_shift` Bank & Legendre `M5`/`#097 M4` Lab

**Worker:** W2 (`R2`)  
**Run ID:** `Run10-FPSK-12PSK-Goldbach-Band2-Lab-R10-W2`  
**Lab Directory:** `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`  
**Runtime Environment:** Pure stdlib Python (`OPENBLAS_NUM_THREADS=1 python3 -B`), `18.45s` (`< 180s`)

## 1. Owned Deliverable Files (4 Files)

| File | Role | Status |
|---|---|---|
| `probe_r10_w2_goldbach_j2_multicenter_and_legendre_m5.py` | Pure stdlib EFT-native probe (`b_pulse_z`, `WaveRasterCarrier`, `#013` prefix-to-tail transport, J2 matched multi-center banks, `M7` `R_3` ceilings, `#097 M4` + `G2.69` + `M5` `parsevalE2Q` `denom=q` + `Q_hi` Type-I) | `PASS` (`0` violations) |
| `receipt_r10_w2.json` | Deterministic machine-checked JSON receipt (`all_checks_ok: true`, `8` positive integer `native_operator_receipts`, byte-identical `"results"` across 2 consecutive fresh runs) | `PASS` (`0` violations) |
| `findings_r10_w2.md` | Full scientific report covering `J2` `G6` matched control/multi-center/adapter results and `Legendre Gate G6` scaling + `R10-GUARD-L1` | Complete |
| `MANIFEST_R10_W2.md` | File inventory, Lean contract cross-reference, and audit attestation | Complete |

## 2. Lean 4.36 Reference Mapping (Strictly Read-Only)

- **Goldbach `J2` (`G6`):**
  - `Goldbach/Research/PairedContinuation/SemiprimeWitnessReturn.lean` (`donors`, `bank`, `phase_of_shift` `L70`, `return_product_budget` `L77`)
  - `Goldbach/Research/PairedContinuation/CofactorWindow.lean` (`upperProducts`, `frame_product_budget` `L79`)
  - `Goldbach/Research/PairedContinuation/BilateralOMCRatchetAndSecondCompositeBridge.lean` (`M7`: `r3_second_composite_universal_ceilings` `L327`, `r3_second_composite_fits_half_target` `L335`)
- **Legendre `Gate G6`:**
  - `Goldbach/Research/PairedContinuation/NativeOSPFtdmParsevalTypeIBridge.lean` (`M5`: `osp_m4_consecutive_shell_turnover_pq_gt_4S_add_4` `L331`, `qLoBand`/`qHiBand` `L346–L351`, `worthz_first_moment_and_parsevalE2Q_denom_q_exact` `L402`, `r81_guard_l2_honest_parseval_typeI_accounting` `L539`)
  - `Goldbach/Research/PairedContinuation/LegendreFourthRootShadowFloorAndRegime3.lean` (`fourthRootCarrier`, `sqCutoffPrimeBand`, `quadratic_shadow_floor_le_three_mul_primes` `G2.69`)
  - `Goldbach/Research/PairedContinuation/Batch24LegendreTriprimeCeilingAndZeroLossRigidity.lean` (`mixedTriprimeCap` `L47`)

## 3. Native Operator Receipts (`receipt_r10_w2.json`)

- `b_pulse_and_tdm_checks`: `2,330,639`
- `wave_shear_live_carrier_checks`: `224,496`
- `prefix_to_tail_transport_checks`: `60`
- `phase_of_shift_checks`: `1,152`
- `j2_donor_bank_and_budget_checks`: `108`
- `r3_second_composite_ceiling_checks`: `75,404`
- `legendre_m4_turnover_checks`: `845`
- `worthz_parseval_type1_checks`: `3,811`

## 4. Guardrails & Verification Checklist

- **New Guardrail Logged:** `R10-GUARD-L1` (honest single-shell invariance vs. 2-shell `#097 M4` dispersion reduction and Oppermann-span scope boundary).
- **Isolation:** Zero edits outside `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`; zero `.csv` files; zero `lake`/`lean`/`git commit` invocations.
- **Audit Status:** `audit_nff_research_lab.py` passes on `probe_r10_w2_goldbach_j2_multicenter_and_legendre_m5.py` (`--mode exploratory` and `--mode eft`) and `receipt_r10_w2.json` (`--mode eft`) with `0` violations.
