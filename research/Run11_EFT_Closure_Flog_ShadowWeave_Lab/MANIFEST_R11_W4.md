# Manifest — Run 11 Worker 4 (`R11-W4`)

- **Worker:** `worker_p2_w4` (`W4`)
- **Track / Scope:** Pure-Math `NFF-LAW-2c+` Braid Phase-Transport Engine (`#013` Wave-Shear + `B_3`/`B_4` Squier `H_2`/`H_3` + Universal `LKB` `n = 4, 5, 6` + importable `W1` Part B API)
- **Workspace Isolation:** All deliverables reside strictly inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/`. Zero edits to `.lean`, `lakefile.toml`, `Tracking/**`, `#001`–`#152`, or any prior `research/Run*` directory; zero `.csv` files; zero `sympy`/`numpy` usage.

## Deliverables Produced (`4` Files)

1. `probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py`
   - Pure Python 3 stdlib `NFF-LAW-2c+` producer using `#016` `b_pulse_z` pulses, `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear witnesses, exact `\mathbb{Z}[t, t^{-1}]` / `\mathbb{Z}[s, s^{-1}]` / `\mathbb{Z}[q^{\pm 1}, t^{\pm 1}]` Laurent polynomial rings, and exact `GaussRat` Squier cone arithmetic.
   - Publishes `if __name__ == "__main__":`-guarded importable API for `W1` Part B: `transport_wave_shadow_braid(...)` and `BraidShadowWeaveTransport(...)` across modes `("B3_SQUIER", "B4_SQUIER", "LKB4", "LKB5", "LKB6")`.
2. `receipt_r11_w4.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `65,108` total positive non-bool integer `native_operator_receipts`, timings strictly outside `"results"`, compact canonical `"results"` SHA-256 `93774aaf46fdb97d41279ca1223c3e13aea275926fdac8efbfa11c9d74a84f27`.
3. `findings_r11_w4.md`
   - Scientific report matching every JSON receipt value verbatim, documenting `R11-GUARD-BR1`, `R11-GUARD-BR2`, `R11-POS-BR1`, and `R11-POS-BR2`.
4. `MANIFEST_R11_W4.md`
   - This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py`):**
   - Run 1 elapsed: `17.979 s`, compact canonical `"results"` SHA-256: `93774aaf46fdb97d41279ca1223c3e13aea275926fdac8efbfa11c9d74a84f27`
   - Run 2 elapsed: `18.147 s`, compact canonical `"results"` SHA-256: `93774aaf46fdb97d41279ca1223c3e13aea275926fdac8efbfa11c9d74a84f27`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, strictly `< 180 s`.
2. **NFF-LAW-2c+ Audit:**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/probe_r11_w4_pn1_braid_b3_b4_lkb_engine.py --mode eft` -> `PASS` (`0` violations)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run11_EFT_Closure_Flog_ShadowWeave_Lab/receipt_r11_w4.json --mode eft` -> `PASS` (`0` violations)
3. **Import & Side-Effect Check:**
   - Clean import takes `~0.047 s` with `0` file writes and `0` CLI execution; all `5` modes (`B3_SQUIER`, `B4_SQUIER`, `LKB4`, `LKB5`, `LKB6`) and `BraidShadowWeaveTransport` verified.
