# Manifest — Run 11 Worker 2 (`R11-W2`)

- **Worker:** `worker_p2_w2` (`W2`)
- **Tracks / Gates:** Legendre `Gate G6` (2-Shell Oppermann `T_2` + `#097 M4` + `Q_lo` Stratification) & Twin Primes `Gate 4` (`R8-GUARD-T5` Multi-Scale / Character-Averaged Collars & `TP-GUARD-03`)
- **Deliverables Owned strictly inside `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/`:**
  1. `probe_r11_w2_legendre_2shell_m4_and_twin_g4a_multiscale.py` — Pure Python 3 stdlib `NFF-LAW-2c+` producer implementing `#016`/`#020` division-difference pulses, live `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear transport (including arithmetic-progression `q * u` indexing for `S = 100..20,000`), `#125` `parsevalE2Q` (`denom = q` strictly) on `Q_lo` + direct Type-I on `Q_hi`, `#097 M4` consecutive-shell turnover, `Q_lo` geometric/dyadic/bilinear stratification, pure-stdlib 8-point Gauss-Legendre 2D quadrature (`R8-GUARD-T5` + multi-scale mixtures + character-averaged collars), and `#016`/`#013` `TP-GUARD-03` nested-window parity & `phaseScaledVar` surplus reversals.
  2. `receipt_r11_w2.json` — Deterministic machine-verifiable receipt (`all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `8` strictly positive integer `native_operator_receipts`, `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`, compact canonical `"results"` SHA-256 `97d5c788b34e27383abb7594536baf281b9f6b88cb7f9cc366ad629717e38ebd`).
  3. `findings_r11_w2.md` — Scientific report matching every JSON receipt value verbatim with neutral framing (`R11-POS-L1`, `R11-POS-L2`, `R11-GUARD-L1`, `R11-GUARD-T1`, `R11-POS-T1`, `R11-GUARD-T2`).
  4. `MANIFEST_R11_W2.md` — This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B`):**
   - Run 1 elapsed: `13.040 s`, compact canonical `"results"` SHA-256: `97d5c788b34e27383abb7594536baf281b9f6b88cb7f9cc366ad629717e38ebd`
   - Run 2 elapsed: `15.393 s`, compact canonical `"results"` SHA-256: `97d5c788b34e27383abb7594536baf281b9f6b88cb7f9cc366ad629717e38ebd`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, `< 180 s`.
2. **NFF-LAW-2c+ Audit (`--mode eft`):**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w2_legendre_2shell_m4_and_twin_g4a_multiscale.py --mode eft` -> `PASS` (`py=1`, `violations=0`)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w2.json --mode eft` -> `PASS` (`receipts=1`, `violations=0`)
3. **Producer Isolation & Hygiene:**
   - Zero byte-array marking sieves, zero flat `lpf`/`spf` tables, zero `.csv` files, zero prerequisites docs, zero edits outside `research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/`.
