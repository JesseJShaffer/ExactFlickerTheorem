# Manifest — Run 10 Worker 1 (`R10-W1`)

- **Worker:** `teamwork_worker_w1`
- **Track / Route:** Goldbach `J1` Protected Route (pure `ℕ` `PA-PA`, zero `J-ESC` mixing)
- **Deliverables Owned inside `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`:**
  1. `probe_r10_w1_goldbach_j1_prewinner_band2.py` — Pure stdlib `NFF-LAW-2c+` producer implementing Wave-0 `[1, 5040)` freeze, `#016`/`#020` `b_pulse_z` division-difference pulses, `#013` `(t_wave, r_slot, u_cof, rem)` prefix-to-tail Flicker transport, `A.4` clipped Flicker pulse checks, strict Band 1 (`q <= 29`) / staged Band 2 (`29 < q <= floor(sqrt(M))`) / Upper Tail Band 2b (`floor(sqrt(M)) < q <= floor(sqrt(E))`) partitioning, pre-winner placement bounds, crossing-row tracking, `M6` `A+B` (`norm % 12 = 1` + `secantJ`), and `M7` `phiShEval` + `offDiagonalCensus` checks across `24` targets (`2·13#`, `(6!)²`, `2·17#`, and `2·19#` sub-window).
  2. `receipt_r10_w1.json` — Deterministic machine-verifiable receipt (`all_checks_ok: true`, `9` positive integer `native_operator_receipts`, compact canonical `"results"` SHA-256 `09196a893f6aaf80fb9db8b8da8b7fb95aa96d018c9fd32d7f36bdd0042ca1c2`, `114` logged `R10-GUARD-GB1` records, `24` full target ledgers).
  3. `findings_r10_w1.md` — Scientific report summarizing exact Band-2/2b cutoffs, pre-winner placement bounds, crossing-row seams, `R10-GUARD-GB1`, `M6` `A+B` ablation, and `M7` `phiShEval` results.
  4. `MANIFEST_R10_W1.md` — This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B`):**
   - Run 1 elapsed: `58.6853 s`, compact canonical `"results"` SHA-256: `09196a893f6aaf80fb9db8b8da8b7fb95aa96d018c9fd32d7f36bdd0042ca1c2`
   - Run 2 elapsed: `60.29 s`, compact canonical `"results"` SHA-256: `09196a893f6aaf80fb9db8b8da8b7fb95aa96d018c9fd32d7f36bdd0042ca1c2`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, `< 180 s`.
2. **NFF-LAW-2c Audit:**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w1_goldbach_j1_prewinner_band2.py --mode exploratory` -> `PASS` (`0` violations)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/receipt_r10_w1.json --mode eft` -> `PASS` (`0` violations)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/` -> `PASS` (`0` violations, `0` `.csv` files)
3. **Git Isolation:**
   - Zero changes outside `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`.
