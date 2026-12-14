# Manifest — Run 12B Worker 2 (`R12B-W2`)

- **Worker:** `teamwork_worker_w2` (`W2`)
- **Scope & Lean Alignment:** Aligned with `12A` `L2` (`ComplexOMCAndRational3DInversionBridge.lean`), `PVEN-GUARD-E1` (`ImaginaryPvenWellOrderAndBurauGapBridge.lean`), and Squier `H_3` cone (`OddChannelInvarianceMod12AndSquierConeBridge.lean`): (A) 2D Complex OMC on `ℤ[i]` & `ℤ[ω]`, (B) Exact `Fraction` Cayley-Angle `X^k` harmonics, `#013` `p^k` shear-ray periods, Chebyshev `T_k` notching & Newton Shadow Bomb, (C) `Ω`-depth, external squarefull & smooth-tail decay up to `(6!)² = 518,400`.
- **Workspace Isolation:** Strictly `4` files owned inside `/home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/`. Zero edits to `W1`/`W3` files, `.lean`, `lakefile.toml`, `Tracking/**`, `#001`–`#152`, or prior `research/Run*` directories; zero `.csv` files; zero extra helper `.py` files; zero `git commit` or `git push`.

## Deliverables Owned (`4` Files)

1. `probe_r12b_w2_complex_omc_zi_zw_cayley_xk_flog_decay.py`
   - Pure Python 3 stdlib only (`math`, `fractions`, `json`, `hashlib`, `time`, `ast`, `collections`, `dataclasses`, `pathlib`, `typing`).
   - `NFF-LAW-2c+` compliant: zero `bytearray` marking sieves, zero flat `lpf`/`spf` tables, zero `math.gcd`/Euclidean `while` tuple swaps/3-arg `pow`/variable-step slices; uses `#016` `b_pulse_z` / `b_pulse_gauss` / `b_pulse_eisen` pulses and `#013` `(t_wave, r_slot, u_cof, rem)` Wave-Shear transport.
2. `receipt_r12b_w2.json`
   - Verified `all_checks_ok: true`, `audit_passed: true`, `total_forbidden_hits: 0`, `9` positive non-bool integer `native_operator_receipts` totaling `39,188,425`, timings stored strictly outside `"results"`, compact canonical `"results"` SHA-256 `85fbd149e1e0d55e77eef53f01b2a3152966d0f9cd60d6357a0ddb4d58b24a07`.
3. `findings_r12b_w2.md`
   - Scientific report matching `receipt_r12b_w2.json` verbatim with neutral framing (`R12-POS-OMC1`, `R12-POS-CAY1`, `R12-POS-FLOG1`, `R12-GUARD-ZW1`, `R12-GUARD-SATHE1`).
4. `MANIFEST_R12B_W2.md`
   - This file inventory and verification manifest.

## Verification Commands & Results

1. **Consecutive Determinism & Runtime Check (`OPENBLAS_NUM_THREADS=1 python3 -B research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w2_complex_omc_zi_zw_cayley_xk_flog_decay.py`):**
   - Run 1 elapsed: `9.3546 s`, compact canonical `"results"` SHA-256: `85fbd149e1e0d55e77eef53f01b2a3152966d0f9cd60d6357a0ddb4d58b24a07`
   - Run 2 elapsed: `9.5353 s`, compact canonical `"results"` SHA-256: `85fbd149e1e0d55e77eef53f01b2a3152966d0f9cd60d6357a0ddb4d58b24a07`
   - Result: **`BYTE_IDENTICAL_RESULTS=TRUE`**, strictly `< 180 s`.
2. **`NFF-LAW-2c+` Audit (`--mode eft --json`):**
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/probe_r12b_w2_complex_omc_zi_zw_cayley_xk_flog_decay.py --mode eft --json` → `PASS` (`violation_count: 0`, `csv_files_found: []`)
   - `python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run12B_Step45_Mod12Class4_ComplexOMC_ERH3D_Lab/receipt_r12b_w2.json --mode eft --json` → `PASS` (`violation_count: 0`)
