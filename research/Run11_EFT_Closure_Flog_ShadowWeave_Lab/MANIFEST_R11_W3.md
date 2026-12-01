# Run 11 Worker W3 Manifest (`MANIFEST_R11_W3.md`)

- **Run / Worker:** Run 11 (`v1.18.0` Pure-Math Hybrid Run) — Worker `W3` (`R3`, `R4` `W3`)
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`–`#152`, or `research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/**`; zero `.csv` files; strict `NFF-LAW-2c+` compliance (`0` banned tokens, `0` flat marking sieves or flat `lpf`/`spf` tables).

## Deliverables Produced (Strictly `4` Files)

1. `probe_r11_w3_fullq1_fpsk_qam_glog_tailbias.py`
   - Pure-EFT `#016`/`#020` division-difference pulses (`b_pulse_z`, `b_pulse_gauss`) + live `#013` `(t_wave, r_slot, u_cof, rem)` `WaveRasterCarrier` (`A = 720 = 6!`, `P_max = 1,100,000`, `85,713` odd primes, `42,817` split primes) + `FPSKRowClock` + `bandpass2D` + `#151` `anchor60`/`anchor420`.
   - **Section A (`C1`):** Full-`Q_1` `(0, 2π)` `FPSK` Gram scaling across `M ∈ {16, 32, 64, 128, 256, 512}` with `P_max = max(5000, 4 M²)` (`≤ 1,048,576`, eliminating Run 10's `329`-prime ceiling artifact) + `L(s, χ_{-4})` on-line vs. off-line zero sensitivity.
   - **Section B (`C3`):** Prime-native multiplicative QAM vector states `z(n) = R(n) e^{i Θ(n)}` factored strictly via `#016`/`#013` Wave-Shear (`1 ≤ n ≤ 5,000`), exact multiplicativity (`240` pairs, `< 2.8e-15`), exact Euler-product preservation (`10^9` smooth horizon & `#151` `anchor60`/`anchor420` peeling, `< 1.8e-14`), critical-strip tail acceleration, and 50-dps complex `Glog(z) = Γ⁻¹(z) - 1` vs. Run 10 `W4` `Γ(1+w)` × `bandpass2D` duality + `R10-GUARD-RH2` verification.
   - **Section C (`Eq. (7)` `tailBiasD`):** 50-dps `mpmath` `tailBiasD` (`s = 2` Euler descent `< 6.1e-51` & sign flips) and critical-strip `1/2 < σ < 1`, `t ∈ [0, 30]` signed corrected prefixes across `χ_{-4}, χ_{+12}, χ_{-3}`, zero vs. near-zero separation, and joint `12k` strip-widening test past `1/15000`.
2. `receipt_r11_w3.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `1,016,284` positive integer `native_operator_receipts`, deterministic compact canonical `"results"` SHA-256 `bbb59a8b88b4177be4cb7f4f737405aa2b0542770480112027c989f0ca691cf2`, with `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`.
3. `findings_r11_w3.md`
   - Complete scientific findings matching `receipt_r11_w3.json` verbatim, with `R11-POS-RH1/2` and `R11-GUARD-RH1/2/3`.
4. `MANIFEST_R11_W3.md`
   - This manifest.

## Verification Log

- **Fresh Run 1 (`OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w3_fullq1_fpsk_qam_glog_tailbias.py`):** Exit `0`, `elapsed=19.1875s`, `results_sha256=bbb59a8b88b4177be4cb7f4f737405aa2b0542770480112027c989f0ca691cf2`, `checks=1,016,284`.
- **Fresh Run 2 (consecutive fresh process):** Exit `0`, `elapsed=19.0907s`, `results_sha256=bbb59a8b88b4177be4cb7f4f737405aa2b0542770480112027c989f0ca691cf2` (`2×` byte-identical `"results"`), `checks=1,016,284`.
- **`NFF-LAW-2c+` Audit (`python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w3_fullq1_fpsk_qam_glog_tailbias.py --mode eft --json`):** `PASS`, `violation_count=0`, `csv=0`.
- **`NFF-LAW-2c+` Receipt Audit (`python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w3.json --mode eft --json`):** `PASS`, `violation_count=0`, `all_checks_ok=true`.
