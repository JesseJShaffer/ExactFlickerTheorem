# Run 10 Worker W4 Manifest (`MANIFEST_R10_W4.md`)

- **Run / Worker:** Run 10 (`v1.17.0` baseline) — Worker W4 (`R4`)
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, `#001`–`#152`, or any prior `research/Run*` directory; zero `.csv` files; zero `lake`/`lean`/`sympy` usage.

## Deliverables Produced

1. `probe_r10_w4_plucker_m9_gamorial_siloab.py`
   - Pure-EFT `b_pulse_z` + `b_pulse_gauss` + `#013` `(t_wave, r_slot, u_cof, rem)` Wave-0-to-Wave-`t` `WaveRasterCarrier` (`A = 720 = 6!`, `p_max = 350,000`) + `FPSKRowClock` + `bandpass2D`.
   - Uncapped Plücker band `K² det² ≤ 4 p q` & dyadic `I×I / C×C` decomposition (`K ∈ {20, 30, 50, 80}`, `α ∈ {0.60, 0.80, 1.00, 1.15, 1.30, 1.45}`).
   - `M9` 1-level density `C.splitOffDiagHann(K, α)` vs. Waxman 2nd-moment variance (`K ∈ {20, 30, 50, 80, 150}`).
   - Complex non-integer Gamorial `Γ(1+w)` × `FPSK` × `bandpass2D` + `#085` crescent geometry + Even-Omega `Model-B r = -1` stitch across `[-1, +1]`.
   - Silo-A × Silo-B `C1` (`RH-GUARD-42` vs. `Squier LDL^H` + `FPSK` + Hankel) & `C2` (`RH-GUARD-43` vs. `Model-B r = -1` + `Γ(1+w)`).
2. `receipt_r10_w4.json`
   - Verified `all_checks_ok: true`, `245,190` total positive-integer `native_operator_receipts`, deterministic `"results"` SHA-256 `70d075515c951f1d34436fb46a4ab8270e9928a9935dc7d3e7948eb2f2e313a7`.
3. `findings_r10_w4.md`
   - Complete scientific findings and new guardrails `R10-GUARD-KS1`, `R10-GUARD-RH1`, `R10-GUARD-RH2`.
4. `MANIFEST_R10_W4.md`
   - This manifest.

## Verification Log

- **Fresh Run 1 (`OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B research/Run10_FPSK_12PSK_Goldbach_Band2_Lab/probe_r10_w4_plucker_m9_gamorial_siloab.py`):** Exit `0`, `elapsed=26.22s`, `results_sha256=70d075515c951f1d...`, `checks=245190`.
- **Fresh Run 2 (consecutive fresh process):** Exit `0`, `elapsed=25.72s`, `results_sha256=70d075515c951f1d...` (byte-identical `"results"`), `checks=245190`.
- **NFF-LAW-2c Audit (`--mode exploratory` on `.py`):** `PASS`, `violations=0`, `csv=0`.
- **NFF-LAW-2c Audit (`--mode eft` on `receipt_r10_w4.json`):** `PASS`, `violations=0`, `all_checks_ok=True`.
