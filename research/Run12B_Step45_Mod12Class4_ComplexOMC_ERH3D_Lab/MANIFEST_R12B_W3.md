# Run 12B Worker W3 Manifest (`MANIFEST_R12B_W3.md`)

- **Run / Worker:** Run 12B (`Step 4.5` — Full-Weapon Pure-Math Research Lab) — Worker `W3` (aligned with `v1.19.0` `12A` `L2` and `L4b`)
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, canonical `#001`–`#152`, or prior `research/Run*` directories; zero `.csv` files; strict `NFF-LAW-2c+` compliance (`0` banned tokens, `0` flat marking sieves or flat `lpf`/`spf` tables).

## Deliverables Produced (Strictly `4` Files)

1. `probe_r12b_w3_erh_3d_horntorus_fpsk_and_lemniscate_ctz.py`
   - Pure-EFT `#016`/`#020` division-difference pulses (`b_pulse_z`, `b_pulse_gauss`) + live `#013` `(t_wave, r_slot, u_cof, rem)` `WaveRasterCarrier` (`A = 720 = 6!`, `P_max = 300,000 ≥ 4 · 256²`, `25,996` odd primes, `12,980` split Gaussian primes) + `FPSKRowClock`.
   - **Section A:** 3D Horn-Torus `FPSK` Gram operators across `M ∈ {16, 32, 64, 128, 256}` under `3D-GUARD-PINCH` (`‖X‖ ≥ ε_pinch`), testing Additive Coupled/Tensor, Conformal Horn-Torus `inv3D` Latitude × Meridian, and Mellin-Collared `FPSK` bases; checks `κ(G_M)` vs. `RH-GUARD-42` (`576 M²`) and scale-invariant Rayleigh separation (`R11-GUARD-RH1`) on `60`-dps `L(s, χ_{-4})` and `L(s, χ_{+12})` zero vectors (`δ ∈ {0, 0.10, 0.25}`).
   - **Section B1:** Exact `Fraction` verification of `12A L2` `Route 3D-C` (`inv3D_involutive`, `inv3D_cylinder_to_hornTorus`, `hornTorus_nested_flog_disjoint` across `1!..6!`, `inv3D_divisorHyperbola_to_lemniscate` with `Rsq²/N = R⁴/N` on live `#013` hyperbolas) and split/inert norm curves across `ℚ(i)`, `ℚ(ω)`, and `ℚ(√3)`.
   - **Section B2:** Lemniscate petal separation & Squier `C`/`I` split coupled to multiplicative QAM (`R11-POS-RH2`) up to `N = 5,000`.
   - **Section B3:** `60`-dps (`≥ 50`-dps) `mpmath` verification (`< 1e-47`) of `CTZ-1`, `CTZ-2`, `CTZ-3` (`RH-GUARD-08` unit-disk leak `|u| < 1` and `|u - 1/2| = 1/2` boundary exclusion from `C_{#085}`), and pinch-collar scaling `|u(ρ_k)-1| = 1/|ρ_k|` and `|u(CTZ1_k)-1| = ln p / (2π k)`.
2. `receipt_r12b_w3.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `268,023` positive integer `native_operator_receipts`, deterministic compact canonical `"results"` SHA-256 `644e2c8fe1c83943e4275b7167e67d38fd0d3e7f331f15f3af0140e6d373357c`, with `"elapsed_seconds"` and `"timings_seconds"` strictly outside `"results"`.
3. `findings_r12b_w3.md`
   - Complete scientific findings matching `receipt_r12b_w3.json` verbatim, documenting `R12-GUARD-ERH1`, `R12-POS-ERH1`, and `R12-POS-ERH2`.
4. `MANIFEST_R12B_W3.md`
   - This manifest.

## Verification Log

- **Fresh Run 1 (`OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w3_erh_3d_horntorus_fpsk_and_lemniscate_ctz.py`):** Exit `0`, `elapsed=3.81s`, `results_sha256=644e2c8fe1c83943e4275b7167e67d38fd0d3e7f331f15f3af0140e6d373357c`, `checks=268023`.
- **Fresh Run 2 (consecutive fresh process):** Exit `0`, `elapsed=3.82s` (`3.8195s` in receipt), `results_sha256=644e2c8fe1c83943e4275b7167e67d38fd0d3e7f331f15f3af0140e6d373357c` (`2×` byte-identical `"results"`), `checks=268023`.
- **`NFF-LAW-2c+` Script Audit (`audit_nff_research_lab.py probe_r12b_w3_...py --mode eft --json`):** `PASS`, `violation_count=0`, `csv=0`.
- **`NFF-LAW-2c+` Receipt Audit (`audit_nff_research_lab.py receipt_r12b_w3.json --mode eft --json`):** `PASS`, `violation_count=0`, `all_checks_ok=true`.
