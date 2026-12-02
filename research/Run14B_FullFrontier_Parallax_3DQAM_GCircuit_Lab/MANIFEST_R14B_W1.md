# Run 14B Worker W1 Manifest (`MANIFEST_R14B_W1.md`)

- **Run / Worker:** Run 14B (`Phase B` — Full Frontier Empirical Bisection Lab) — Worker `W1` (`R14B-W1`, aligned with sealed `14A-M1` `DualCrescentFlickerBeltramiAndEulerBallBridge.lean`, `14A-M2` `ERHThreeChannelDecoupledAlignmentBridge.lean`, and `RH-GUARD-42` `WeilDynamicAnchorGuard42AndSchurBridge.lean`).
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`–`#152`, or prior `research/Run*` directories; zero `.csv` files; zero `__pycache__`; strict `NFF-LAW-2c+` compliance (`0` banned tokens, `0` flat marking sieves, `0` flat lookup tables, `0` GCD/`e1`/CAS calls).

## Deliverables Produced (Strictly `4` Files)

1. `probe_r14b_w1_erh_3dqam_signed_weil_and_rmhb_aliasing.py`
   - Pure-EFT `#016`/`#020` division-difference pulses (`b_pulse_z`, `b_pulse_gauss`, `tdm_endpoint_pulse`) + live `#013` `(t_wave, r_slot, u_cof, rem)` `WaveRasterCarrier` (`A = 720 = 6!`, `P_max = 65,536 = max(5000, 4 · 128²)`, `6,542` `k=1` primes, `93` `k≥2` prime powers, `6,540` 4-rail algebraic decompositions across `ℤ[i]`, `ℤ[ω]`, `ℤ[√3]`) + `FPSKRowClock`.
   - **Section A:** Reproduces `12B W3`'s frozen `r₀ = 1.0` pinch bug (`κ = 3.5970e+09` at `M = 16`, `1.3142e+14` at `M = 128`), benchmarks all 4 equator-centered / `#085` `flickerCompress` meridian mappings (`i_flog_equator_scaled`, `ii_plog_step_equator`, `iii_glog_gamorial_equator`, `iv_log_log_mertens`) preserving all 4 Mod-12 rails (`R1, R5, R7, R11`) across `M ∈ {16, 32, 64, 128}` against `RH-GUARD-42` (`576 M²`), and verifies `14A-M1` 2D-leaf `beltramiTensor(μ)` (`|det A - 1| < 1e-14`, `κ(A) ≤ 9` on `‖μ‖ ≤ 1/2`) plus `4,032` disjoint nested `1!..8!` Horn-Torus leaf pairs (`3592105.pdf` §12).
   - **Section B:** Computes the exact `60`-dps signed Guinand–Weil difference matrix `W = W_Arch - (W_Prime^{(k=1)} + W_Prime^{(k≥2)}) - W_Pole_signed` on `K = ℚ(ζ₁₂)` (`ζ`, `χ_{-4}`, `χ_{+12}`; `M ∈ {16, 32, 64}`) cross-checked against `55` live-verified `60`-dps zeros per channel (`|L(ρ, χ)| < 1e-48`, `‖W - Z‖_max ≤ 8.13e-29`), plus adversarial off-line quartet injection (`1/2 ± δ ± i γ₁`, `δ ∈ {0.05, 0.10, 0.25}`) on both standard smooth and `M = 4` node-targeted oscillatory QAM Weil bases verifying `14A-M2` `weilSignedDiscrepancy < 0`.
   - **Section C:** Forms Wang–Yan–Dai `RMHB` low-order collocation `E` (`ℓ = 0..3`), dual `E^* = (E^H E)^{-1} E^H`, and combined spillover `E_1 = [E_1^{(mer)}(\ell=4..7), E_1^{(pp)}(k \ge 2)]` across `M ∈ {16, 32, 64, 128}` and all 5 meridian variants, verifying `14A-M2` `rmhb_collocation_aliasing_split` to `< 1e-12` and reporting `‖E_A‖_max`, `‖E_A‖_F`, and `% entries > 1e-3`.
2. `receipt_r14b_w1.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `61,044` positive integer `native_operator_receipts`, deterministic compact canonical `"results"` SHA-256 `dc3efa8066de755ae8a7d89fd659c8d35ae78dc3bbbbdb2a885ec2ea9aaefd77`, with `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`.
3. `findings_r14b_w1.md`
   - Complete scientific findings matching `receipt_r14b_w1.json` verbatim, documenting disjoint IDs `R14-POS-C1A..C1C` and `R14-GUARD-C1A..C1C`.
4. `MANIFEST_R14B_W1.md`
   - This manifest.

## Verification Log

- **Fresh Run 1 (`OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B research/Run14B_FullFrontier_Parallax_3DQAM_GCircuit_Lab/probe_r14b_w1_erh_3dqam_signed_weil_and_rmhb_aliasing.py`):** Exit `0`, `elapsed=62.13s`, `results_sha256=dc3efa8066de755ae8a7d89fd659c8d35ae78dc3bbbbdb2a885ec2ea9aaefd77`, `checks=61044`.
- **Fresh Run 2 (consecutive fresh process):** Exit `0`, `elapsed=61.38s` (`61.3833s` in receipt), `results_sha256=dc3efa8066de755ae8a7d89fd659c8d35ae78dc3bbbbdb2a885ec2ea9aaefd77` (`2×` byte-identical `"results"`), `checks=61044`.
- **`NFF-LAW-2c+` Script Audit (`python3 -B Tracking/Build_Audits/audit_nff_research_lab.py .../probe_r14b_w1_erh_3dqam_signed_weil_and_rmhb_aliasing.py --mode eft --json`):** `PASS`, `passed=true`, `violation_count=0`, `csv_files_found=[]`.
- **`NFF-LAW-2c+` Receipt Audit (`python3 -B Tracking/Build_Audits/audit_nff_research_lab.py .../receipt_r14b_w1.json --mode eft --json`):** `PASS`, `passed=true`, `violation_count=0`, `all_checks_ok=true`.
