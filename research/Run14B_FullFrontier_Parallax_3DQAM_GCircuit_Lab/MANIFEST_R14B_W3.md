# Manifest — Run 14B Worker 3 (`R14B-W3`)

- **Worker:** `R14B-W3` (`W3`)
- **Tracks / Gates:**
  - **Section A:** Legendre / Oppermann Pure-`ℚ` `Plog_step` / `P_{n+1}` Continuation (zero `ln 2`), Path L-A (`crossParsevalQ` per-prime & `#013` boundary-phase / hyperuniformity anatomy, `denom = q` strictly), and Path L-B (Direct `Plog`-anchored `Q_lo` Type-I period & Cauchy–Schwarz gap audit) across `S ∈ {100, 250, 500, 1000, 2000, 5000, 10000, 20000}`.
  - **Section B:** Binary Goldbach Pure-`ℚ` 3-Band Split (`GB-AUDIT-1`, pure `PA-PA`, Mod-12 rails `R1/R5/R7/R11`, Square Cutoff `q ≤ ⌊√E⌋`, disjoint LPF first-ownership, OMC 6-cardinality conservation) & Reflected `#097 M4/M5` (`G-2`, `E` vs `E + 12` + disjoint contiguous arm-bisection control) across core targets `E ∈ {720, 5040, 40320, 60060, 120000, 362880, 518400}` plus Band-1b-active extensions `2·17# = 1,021,020` and `10! = 3,628,800`.
  - **Section C:** Active Track `G-CIRCUIT` (Closed-Circuit Sliding MUR Triangle + Factorial `N!` Wave Auto-Stepping via `#016`/`#013` `WaveRasterCarrier` on `A = 720` up to `520,500`, `23,800` `+2` steps across `6!→7!→8!` and four `1,000`-step straddling windows at `8!`, `60,060`, `9!`, `(6!)^2`).
- **Deliverables Owned strictly inside `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`:**
  1. `probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py` — 100% Python 3 stdlib `NFF-LAW-2c+` producer implementing `#016`/`#020` division-difference pulses, live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear transport and `WaveRasterCarrier` (`A = 720`, zero `bytearray` sieves, zero flat `lpf`/`spf` tables), exact `Fraction` `Plog` harmonic/survival arithmetic, `#125` `parsevalE2Q` & `crossParsevalQ` (`denom = q` strictly), full OMC 6-cardinality & 3-band disjoint LPF accounting, and native `1 & 1` ForwardBitmapStepping MUR triangle stepping.
  2. `receipt_r14b_w3.json` — Deterministic machine-verifiable receipt (`all_checks_ok: true`, `11` strictly positive integer `native_operator_receipts`, `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`, canonical `"results_sha256": "ad3edd0de2e26ea7c8c2aaf1cf2057f291cc71d7e25ec3eb7cbeaaf8d4f70bcb"`).
  3. `findings_r14b_w3.md` — Neutral scientific findings report matching `receipt_r14b_w3.json` verbatim with disjoint tags (`R14-POS-L1`, `R14-POS-L2`, `R14-GUARD-L1`, `R14-POS-GB1`, `R14-GUARD-GB1`, `R14-POS-GB2`, `R14-POS-GB3`).
  4. `MANIFEST_R14B_W3.md` — This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Fresh Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B`):**
   - Run 1 elapsed: `5.465 s`, `"results_sha256"`: `ad3edd0de2e26ea7c8c2aaf1cf2057f291cc71d7e25ec3eb7cbeaaf8d4f70bcb`
   - Run 2 elapsed: `5.558 s`, `"results_sha256"`: `ad3edd0de2e26ea7c8c2aaf1cf2057f291cc71d7e25ec3eb7cbeaaf8d4f70bcb`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, `< 180 s` (`~5.5 s`).
2. **NFF-LAW-2c+ Audit (`--mode eft --json`):**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w3_legendre_plog_goldbach_z4_and_gcircuit.py --mode eft --json` -> **`PASS`** (`passed: true`, `violation_count: 0`)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/receipt_r14b_w3.json --mode eft --json` -> **`PASS`** (`passed: true`, `violation_count: 0`)
3. **Native Operator Receipts (`receipt_r14b_w3.json`):**
   - `b_pulse_and_tdm_checks`: `1,216,227`
   - `wave_shear_live_carrier_checks`: `33,853`
   - `prefix_to_tail_transport_checks`: `80`
   - `pure_q_plog_fraction_checks`: `108`
   - `parseval_and_cross_cov_checks`: `512`
   - `legendre_m4_and_phase_checks`: `3,996`
   - `goldbach_omc_six_card_checks`: `72`
   - `goldbach_g2_reflected_checks`: `275`
   - `gcircuit_zero_lockin_checks`: `3,130`
   - `gcircuit_step_conservation_checks`: `47,600`
   - `gcircuit_core_retention_checks`: `22`
4. **Isolation & Hygiene:**
   - Strictly `4` files owned inside `research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`; zero `.csv`, zero `PREREQUISITES.md`, zero `__pycache__`, zero edits to `.lean`, `Tracking/**`, or `lakefile.toml`, zero `git commit`/`git push`.
